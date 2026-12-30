/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.GroupTheory.CrossedCocycle.AffineAction
import Mathlib.RingTheory.Invariant.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import TauCeti.RingTheory.Invariant.Orbit.Separation

/-!
# Actions on a group algebra twisted by a cocycle of characters

Let a group `Γ` act by automorphisms on a monoid `X`, through `α`, and let `k` be a commutative
semiring. When `X` is a commutative group, the characters `X →* kˣ` are the `k`-points of the
diagonalizable group with character group `X`. The group `Γ` acts on them by
`MonoidHom.dualAction`, and a crossed cocycle `c` for this action gives the affine action
`θ ↦ c γ * γ θ`. On the monoid algebra `k[X]`, the functions on the characters, the corresponding
action is

```text
γ ⋆ [x] = c γ (γ x)⁻¹ [γ x].
```

An invariant is constant on each affine orbit. The character twist by `a`, which
is translation of functions by the point `a`, carries the invariants for the gauge transform
`a • c` onto the invariants for `c`.

When `X` is a commutative group, `Γ` is finite and `k` is an algebraically closed field, the
characters of the algebra of invariants are the affine orbits of `c` on `X →* kˣ`.

## Main definitions

* `TauCeti.CrossedCocycle.monoidAlgebraAction`: the twisted action on `k[X]`.
* `TauCeti.CrossedCocycle.monoidAlgebraInvariants`: its algebra of invariants.
* `TauCeti.CrossedCocycle.monoidAlgebraInvariantsEquivOfEqSMul`: the isomorphism from the invariants
  for `c' = a • c` to those for `c`, the restriction of `MonoidAlgebra.charTwist a`.
* `TauCeti.CrossedCocycle.affineOrbitsEquivAlgHom`: for a commutative group `X`, finite `Γ`
  and an algebraically closed field, the affine orbits are the characters of the algebra of
  invariants.
* `TauCeti.CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul`: under the same hypotheses and for
  `c' = a • c`, the parameter of a character of the algebra of invariants for `c'`, an affine orbit
  for `c`.

## Main results

* `TauCeti.CrossedCocycle.mem_monoidAlgebraInvariants_iff_coeff`: the invariants in terms of
  coefficients.
* `TauCeti.CrossedCocycle.point_affineAction`: compatibility with evaluation.
* `TauCeti.CrossedCocycle.evalAffineOrbit_injective`: for commutative `X`, finite `Γ` and values in
  an integral domain, the invariants separate the affine orbits.

The semilinear analogue, for the action of a Galois group on the coefficients as well, is
`TauCeti.GaloisDescent.groupAlgebraTwistedAction`.
-/

public section

open TauCeti.DiagonalizableGroup

namespace TauCeti.CrossedCocycle

variable {Γ X k : Type*}

section Action

variable [Monoid Γ] [Monoid X] [CommSemiring k] {α : Γ →* MulAut X}
  (c : CrossedCocycle (α.dualAction kˣ))

/-- The action of `Γ` on `k[X]` **twisted by a cocycle of characters** `c`: the element `γ` acts by
`[x] ↦ c γ (γ x)⁻¹ [γ x]`. -/
noncomputable def monoidAlgebraAction : Γ →* (MonoidAlgebra k X ≃ₐ[k] MonoidAlgebra k X) where
  toFun γ := (MonoidAlgebra.domCongr k k (α γ)).trans (MonoidAlgebra.charTwist (c γ)⁻¹)
  map_one' := by
    ext f x
    simp [MulAut.one_def]
  map_mul' γ δ := by
    ext f x
    simp [c.apply_mul, MulAut.mul_def, mul_left_comm, mul_assoc]

@[simp]
theorem monoidAlgebraAction_single (γ : Γ) (x : X) (r : k) :
    c.monoidAlgebraAction γ (.single x r) = .single (α γ x) (↑(c γ (α γ x))⁻¹ * r) := by
  simp [monoidAlgebraAction]

@[simp]
theorem coeff_monoidAlgebraAction (γ : Γ) (f : MonoidAlgebra k X) (x : X) :
    (c.monoidAlgebraAction γ f).coeff x = ↑(c γ x)⁻¹ * f.coeff ((α γ).symm x) := by
  simp [monoidAlgebraAction]

/-- The action twisted by the unit cocycle is the action through `α`. -/
@[simp]
theorem monoidAlgebraAction_one (γ : Γ) :
    (1 : CrossedCocycle (α.dualAction kˣ)).monoidAlgebraAction γ =
      MonoidAlgebra.domCongr k k (α γ) := by
  ext f x
  simp

/-- **The twist by `a` is equivariant** from the action for the gauge transform `a • c` to the
action for `c`. -/
theorem charTwist_monoidAlgebraAction_smul (a : X →* kˣ) (γ : Γ) (f : MonoidAlgebra k X) :
    MonoidAlgebra.charTwist a ((a • c).monoidAlgebraAction γ f) =
      c.monoidAlgebraAction γ (MonoidAlgebra.charTwist a f) := by
  ext x
  simp only [MonoidAlgebra.coeff_charTwist, coeff_monoidAlgebraAction, smul_apply,
    _root_.mul_apply, _root_.inv_apply, MonoidHom.dualAction_apply, mul_inv, inv_inv,
    Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]

end Action

section Invariants

variable [Group Γ] [Monoid X] [CommSemiring k] {α : Γ →* MulAut X}
  (c : CrossedCocycle (α.dualAction kˣ))

/-- The algebra of **invariants** of the action on `k[X]` twisted by `c`. -/
noncomputable def monoidAlgebraInvariants : Subalgebra k (MonoidAlgebra k X) :=
  FixedPoints.subalgebra k (MonoidAlgebra k X) c.monoidAlgebraAction.range

/-- The defining equation of `TauCeti.CrossedCocycle.monoidAlgebraInvariants`. -/
theorem monoidAlgebraInvariants_def : c.monoidAlgebraInvariants =
    FixedPoints.subalgebra k (MonoidAlgebra k X) c.monoidAlgebraAction.range :=
  (rfl)

variable {c}

theorem mem_monoidAlgebraInvariants {f : MonoidAlgebra k X} :
    f ∈ c.monoidAlgebraInvariants ↔ ∀ γ, c.monoidAlgebraAction γ f = f := by
  simp [monoidAlgebraInvariants_def, FixedPoints.mem_subalgebra, Subgroup.smul_def]

/-- The invariants for the unit cocycle are the functions invariant under the action through
`α`. -/
theorem mem_monoidAlgebraInvariants_one_iff {f : MonoidAlgebra k X} :
    f ∈ (1 : CrossedCocycle (α.dualAction kˣ)).monoidAlgebraInvariants ↔
      ∀ γ, MonoidAlgebra.domCongr k k (α γ) f = f := by
  simp [mem_monoidAlgebraInvariants]

/-- A function is invariant for the twisted action exactly when a set of generators of the group
fixes it. -/
theorem mem_monoidAlgebraInvariants_iff_of_closure_eq_top {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    {f : MonoidAlgebra k X} :
    f ∈ c.monoidAlgebraInvariants ↔ ∀ γ ∈ S, c.monoidAlgebraAction γ f = f := by
  let _ : MulAction Γ (MonoidAlgebra k X) := .compHom _ c.monoidAlgebraAction
  -- This holds by definition of the instance `MulAction.compHom` just introduced.
  have hsmul (γ : Γ) : γ • f = c.monoidAlgebraAction γ f := rfl
  have h := forall_mem_closure_smul_eq_self_iff (s := S) (x := f)
  simp only [hS, Subgroup.mem_top, forall_true_left, hsmul] at h
  exact mem_monoidAlgebraInvariants.trans h

/-- A function is invariant for the twisted action exactly when its coefficients satisfy
`f (γ x) = c γ (γ x)⁻¹ f x`. -/
theorem mem_monoidAlgebraInvariants_iff_coeff {f : MonoidAlgebra k X} :
    f ∈ c.monoidAlgebraInvariants ↔
      ∀ γ x, f.coeff (α γ x) = ↑(c γ (α γ x))⁻¹ * f.coeff x := by
  refine mem_monoidAlgebraInvariants.trans (forall_congr' fun γ ↦ ?_)
  rw [MonoidAlgebra.ext_iff, Finsupp.ext_iff, (α γ).surjective.forall]
  simp [eq_comm]

/-- The twist by `a` carries exactly the invariants for `a • c` to invariants for `c`. -/
@[simp]
theorem charTwist_mem_monoidAlgebraInvariants_iff {a : X →* kˣ} {f : MonoidAlgebra k X} :
    MonoidAlgebra.charTwist a f ∈ c.monoidAlgebraInvariants ↔
      f ∈ (a • c).monoidAlgebraInvariants := by
  simp only [mem_monoidAlgebraInvariants, ← charTwist_monoidAlgebraAction_smul,
    EmbeddingLike.apply_eq_iff_eq]

variable {c' : CrossedCocycle (α.dualAction kˣ)} {a : X →* kˣ}

/-- **The twist by `a` identifies the invariants for the gauge transform `c' = a • c` with those
for `c`.** For the Satake transform and `c = 1` it is the multiplication by the square root of the
modulus character, which makes the unnormalized transform invariant. -/
noncomputable def monoidAlgebraInvariantsEquivOfEqSMul (h : c' = a • c) :
    c'.monoidAlgebraInvariants ≃ₐ[k] c.monoidAlgebraInvariants :=
  ((MonoidAlgebra.charTwist a).subalgebraMap _).trans <| Subalgebra.equivOfEq _ _ <| by
    ext f
    obtain ⟨f, rfl⟩ := (MonoidAlgebra.charTwist a).surjective f
    simp [h]

@[simp]
theorem coe_monoidAlgebraInvariantsEquivOfEqSMul (h : c' = a • c) (f : c'.monoidAlgebraInvariants) :
    (monoidAlgebraInvariantsEquivOfEqSMul h f : MonoidAlgebra k X) =
      MonoidAlgebra.charTwist a (f : MonoidAlgebra k X) :=
  (rfl)

@[simp]
theorem coe_monoidAlgebraInvariantsEquivOfEqSMul_symm (h : c' = a • c)
    (f : c.monoidAlgebraInvariants) :
    ((monoidAlgebraInvariantsEquivOfEqSMul h).symm f : MonoidAlgebra k X) =
      MonoidAlgebra.charTwist a⁻¹ (f : MonoidAlgebra k X) := by
  rw [← MonoidAlgebra.charTwist_symm, AlgEquiv.eq_symm_apply,
    ← coe_monoidAlgebraInvariantsEquivOfEqSMul h, AlgEquiv.apply_symm_apply]

end Invariants

section Points

variable [Group Γ]

section CommSemiring

variable [Monoid X] [CommSemiring k] {α : Γ →* MulAut X} (c : CrossedCocycle (α.dualAction kˣ))

/-- **The twisted action on functions is dual to the affine action on points**: evaluating `γ ⋆ f`
at `γ ⋆ θ` is evaluating `f` at `θ`. -/
theorem point_affineAction (γ : Γ) (θ : X →* kˣ) (f : MonoidAlgebra k X) :
    point (c.affineAction γ θ) (c.monoidAlgebraAction γ f) =
      point θ f := by
  suffices ((point (c.affineAction γ θ)).comp
      (c.monoidAlgebraAction γ : MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X)) =
      point θ from DFunLike.congr_fun this f
  ext x
  simp

/-- Evaluation of invariant functions at an affine orbit of points. -/
noncomputable def evalAffineOrbit (O : c.AffineOrbits) : c.monoidAlgebraInvariants →ₐ[k] k :=
  MulAction.orbitRelQuotientLift (fun θ ↦ (point θ).comp c.monoidAlgebraInvariants.val)
    (by
      rintro ⟨_, γ, rfl⟩ θ
      ext f
      have h := c.point_affineAction γ θ f
      rw [mem_monoidAlgebraInvariants.mp f.property γ] at h
      simpa [Subgroup.smul_def] using h) O

@[simp]
theorem evalAffineOrbit_mk (θ : X →* kˣ) (f : c.monoidAlgebraInvariants) :
    c.evalAffineOrbit (Quotient.mk'' θ) f = point θ (f : MonoidAlgebra k X) := by
  rw [evalAffineOrbit, Quotient.mk''_eq_mk, MulAction.orbitRelQuotientLift_mk, AlgHom.comp_apply,
    Subalgebra.val_apply]

variable {c} in
/-- Evaluation at an orbit is compatible with translation: for `c' = a • c`, the value of an
invariant for `c'` at the translate by `a` of an orbit for `c` is the value of its twist by `a` at
the orbit. -/
@[simp]
theorem evalAffineOrbit_affineOrbitsEquivOfEqSMul {c' : CrossedCocycle (α.dualAction kˣ)}
    {a : X →* kˣ} (h : c' = a • c) (O : c.AffineOrbits) (f : c'.monoidAlgebraInvariants) :
    c'.evalAffineOrbit (affineOrbitsEquivOfEqSMul h O) f =
      c.evalAffineOrbit O (monoidAlgebraInvariantsEquivOfEqSMul h f) := by
  obtain ⟨θ, rfl⟩ := Quotient.mk''_surjective O
  simp

end CommSemiring

variable [Finite Γ]

/-- **Invariant functions separate the affine orbits** of a finite group on the characters of a
commutative monoid `X`, for values in an integral domain. -/
theorem evalAffineOrbit_injective [CommMonoid X] [CommRing k] [IsDomain k] {α : Γ →* MulAut X}
    (c : CrossedCocycle (α.dualAction kˣ)) : Function.Injective c.evalAffineOrbit := by
  intro O O' h
  obtain ⟨θ, rfl⟩ := Quotient.mk''_surjective O
  obtain ⟨θ', rfl⟩ := Quotient.mk''_surjective O'
  have : Finite c.monoidAlgebraAction.range := Set.finite_range _
  obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := (FixedPoints.forall_mem_subalgebra_eq_iff
    (G := c.monoidAlgebraAction.range) (χ := point θ)
    (ψ := point θ')).mp
    fun p hp ↦ by
      rw [← monoidAlgebraInvariants_def] at hp
      simpa using DFunLike.congr_fun h ⟨p, hp⟩
  refine affineOrbits_mk_eq_mk_iff.mpr ⟨γ, ?_⟩
  suffices h : point (R := k) (c.affineAction γ θ') = point θ from
    MonoidHom.ext fun x ↦ Units.ext (by simpa using congr($h (.single x 1)))
  refine AlgHom.ext fun f ↦ ?_
  obtain ⟨f, rfl⟩ := (c.monoidAlgebraAction γ).surjective f
  rw [point_affineAction]
  simpa [Subgroup.smul_def] using (DFunLike.congr_fun hγ f).symm

variable [CommGroup X] [Field k] [IsAlgClosed k] {α : Γ →* MulAut X}
  (c : CrossedCocycle (α.dualAction kˣ))

/-- For a finite group `Γ`, a commutative group `X` and an algebraically closed field `k`, every
character of the algebra of invariants is evaluation at exactly one affine orbit. -/
theorem evalAffineOrbit_bijective : Function.Bijective c.evalAffineOrbit := by
  refine ⟨c.evalAffineOrbit_injective, fun ψ ↦ ?_⟩
  have : Finite c.monoidAlgebraAction.range := Set.finite_range _
  have : Algebra.IsIntegral c.monoidAlgebraInvariants (MonoidAlgebra k X) := by
    rw [monoidAlgebraInvariants_def]
    exact Algebra.IsInvariant.isIntegral _ _ c.monoidAlgebraAction.range
  obtain ⟨χ, hχ⟩ := AlgHom.exists_algHom_comp_eq_of_isIntegral c.monoidAlgebraInvariants.val ψ
    (algebraMap_isIntegral_iff.mpr this) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
      exact bot_le)
  refine ⟨Quotient.mk'' (pointEquiv χ), AlgHom.ext fun f ↦ ?_⟩
  rw [evalAffineOrbit_mk, ← pointEquiv_symm_apply, Equiv.symm_apply_apply]
  simpa using DFunLike.congr_fun hχ f

/-- **The affine orbits of points are the characters of the algebra of invariants**, for a finite
group `Γ`, a commutative group `X` and an algebraically closed field `k`. -/
noncomputable def affineOrbitsEquivAlgHom :
    c.AffineOrbits ≃ (c.monoidAlgebraInvariants →ₐ[k] k) :=
  .ofBijective c.evalAffineOrbit c.evalAffineOrbit_bijective

@[simp]
theorem affineOrbitsEquivAlgHom_apply (O : c.AffineOrbits) :
    c.affineOrbitsEquivAlgHom O = c.evalAffineOrbit O :=
  (rfl)

@[simp]
theorem affineOrbitsEquivAlgHom_symm_evalAffineOrbit (O : c.AffineOrbits) :
    c.affineOrbitsEquivAlgHom.symm (c.evalAffineOrbit O) = O := by
  rw [← affineOrbitsEquivAlgHom_apply, Equiv.symm_apply_apply]

@[simp]
theorem evalAffineOrbit_affineOrbitsEquivAlgHom_symm (ψ : c.monoidAlgebraInvariants →ₐ[k] k) :
    c.evalAffineOrbit (c.affineOrbitsEquivAlgHom.symm ψ) = ψ := by
  rw [← affineOrbitsEquivAlgHom_apply, Equiv.apply_symm_apply]

variable {c} {c' : CrossedCocycle (α.dualAction kˣ)} {a : X →* kˣ}

/-- **The parameter of a character of the algebra of invariants** for `c' = a • c`, relative to `c`:
evaluation at the affine orbit of `θ` for `c'` has as parameter the affine orbit of `a⁻¹ * θ` for
`c`. For `c = 1` the parameter is an ordinary orbit. If moreover `c'` is the cocycle of an
unramified group, then the characters are those of the spherical Hecke algebra, through the
unnormalized Satake isomorphism, and the parameters are their Satake parameters. -/
noncomputable def algHomEquivAffineOrbitsOfEqSMul (h : c' = a • c) :
    (c'.monoidAlgebraInvariants →ₐ[k] k) ≃ c.AffineOrbits :=
  c'.affineOrbitsEquivAlgHom.symm.trans (affineOrbitsEquivOfEqSMul h).symm

@[simp]
theorem algHomEquivAffineOrbitsOfEqSMul_evalAffineOrbit (h : c' = a • c) (θ : X →* kˣ) :
    algHomEquivAffineOrbitsOfEqSMul h (c'.evalAffineOrbit (Quotient.mk'' θ)) =
      Quotient.mk'' (a⁻¹ * θ) := by
  simp [algHomEquivAffineOrbitsOfEqSMul]

/-- The character with parameter `O` is the evaluation at `O` of the twist by `a`. -/
@[simp]
theorem algHomEquivAffineOrbitsOfEqSMul_symm_apply (h : c' = a • c) (O : c.AffineOrbits)
    (f : c'.monoidAlgebraInvariants) :
    (algHomEquivAffineOrbitsOfEqSMul h).symm O f =
      c.evalAffineOrbit O (monoidAlgebraInvariantsEquivOfEqSMul h f) := by
  simp [algHomEquivAffineOrbitsOfEqSMul]

end Points

end TauCeti.CrossedCocycle
