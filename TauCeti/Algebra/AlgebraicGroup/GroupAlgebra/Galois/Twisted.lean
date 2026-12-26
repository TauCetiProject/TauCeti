/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Invariants
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.RepresentationTheory.GaloisDescent.FixedSubalgebra
public import TauCeti.RingTheory.Invariant.Basic
public import TauCeti.RingTheory.Invariant.FixedSubalgebra

/-!
# Galois actions on a group algebra twisted by a crossed cocycle

Let `L/k` be an extension of commutative semirings and let `M` be an abelian group with an
integral representation `rho` of `Γ = L ≃ₐ[k] L`. The group `Γ` acts on the `L`-points
`Multiplicative M →* Lˣ` of the diagonalizable group `D(M)` by
`Representation.diagonalizablePointsAction`. A crossed cocycle `c` for this action satisfies
`c (σ * τ) = c σ * σ • c τ`. It twists `TauCeti.GaloisDescent.groupAlgebraAction`: the action at
`σ` is `groupAlgebraAction rho σ` followed by the character twist
`MonoidAlgebra.charTwist (c σ)⁻¹`,

```text
σ ⋆ (a X^m) = σ(a) c_σ(σ m)⁻¹ X^(σ m).
```

On the points, this is the action `t ↦ c_σ σ(t)`: evaluation at `c σ * σ • t` takes `σ ⋆ f` to
`σ` applied to the value of `f` at `t` (`lift_groupAlgebraTwistedAction`).

For the unit cocycle this is `groupAlgebraAction rho`, and the fixed `k`-subalgebra is
`groupAlgebraInvariants rho`. Over fields, the descent results of
`TauCeti.RepresentationTheory.GaloisDescent.FixedSubalgebra` and
`TauCeti.RingTheory.Invariant.FixedSubalgebra` hold for every action that is semilinear over `L`,
so they apply to the twisted action. Over a finite Galois extension, the scalar extension of the
fixed subalgebra to `L` is `L[Multiplicative M]`. When `L/k` is of finite type and `M` is
finitely generated, the fixed subalgebra is of finite type over `k`.

When `M` is a finite-rank free lattice, `D(M)_L` is a split torus and `L[Multiplicative M]` is the
coordinate algebra of the trivial torsor under it. The twisted action is the semilinear descent
action `x ↦ c_σ σ(x)` on that trivial torsor, so the fixed subalgebra is the coordinate algebra
of the torsor over `k` that the cocycle `c` defines. This file does not prove that its spectrum
is a torsor, nor that the class of `c` determines it.

## Main declarations

* `TauCeti.GaloisDescent.groupAlgebraTwistedAction`: the twisted action on `L[Multiplicative M]`,
  with `coeff_groupAlgebraTwistedAction` and `groupAlgebraTwistedAction_one`.
* `TauCeti.GaloisDescent.lift_groupAlgebraTwistedAction`: the twisted action on points.
* `TauCeti.GaloisDescent.groupAlgebraTwistedInvariants`: its fixed `k`-subalgebra, with
  `groupAlgebraTwistedInvariants_eq_fixedPoints`, `mem_groupAlgebraTwistedInvariants_iff_coeff`
  and `groupAlgebraTwistedInvariants_one`.
* `TauCeti.GaloisDescent.groupAlgebraTwistedInvariantsBaseChangeEquiv`: its scalar extension to
  `L` is `L[Multiplicative M]`.
* `TauCeti.GaloisDescent.instFiniteTypeGroupAlgebraTwistedInvariants`: it is of finite type.
* `Representation.IntertwiningMap.groupAlgebraTwistedInvariantsAlgHom`: an equivariant map of the
  exponent
  groups that carries one cocycle to the other induces a homomorphism of the twisted invariants,
  with its identity and composition laws and its scalar extension to `L`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50, Theorem 12.23 and Appendix A.64.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

universe u_k u_L u_M

variable {k : Type u_k} {L : Type u_L} {M : Type u_M}

section CommSemiring

variable [CommSemiring k] [CommSemiring L] [Algebra k L] [AddCommGroup M]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M}

/-- The coefficient formula for `groupAlgebraAction` followed by a character twist. -/
private theorem coeff_groupAlgebraAction_trans_charTwist
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) (m : Multiplicative M) :
    ((groupAlgebraAction rho σ).trans
        ((MonoidAlgebra.charTwist (c σ)⁻¹).restrictScalars k) x).coeff m =
      σ (x.coeff (.ofAdd (rho σ⁻¹ m.toAdd))) * ↑(c σ m)⁻¹ := by
  rw [mul_comm, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    MonoidAlgebra.coeff_charTwist, coeff_groupAlgebraAction, inv_apply (c σ)]

/-- The action of `L ≃ₐ[k] L` on `L[Multiplicative M]` twisted by the crossed cocycle `c`: at `σ`
it is `groupAlgebraAction rho σ` followed by the character twist by `(c σ)⁻¹`, so
`σ ⋆ (a X^m) = σ(a) c_σ(σ m)⁻¹ X^(σ m)` (`groupAlgebraTwistedAction_single`). On points it is
`t ↦ c_σ σ(t)` (`lift_groupAlgebraTwistedAction`). -/
noncomputable def groupAlgebraTwistedAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    (L ≃ₐ[k] L) →* (MonoidAlgebra L (Multiplicative M) ≃ₐ[k]
      MonoidAlgebra L (Multiplicative M)) where
  toFun σ :=
    (groupAlgebraAction rho σ).trans ((MonoidAlgebra.charTwist (c σ)⁻¹).restrictScalars k)
  map_one' := AlgEquiv.ext fun x ↦ by
    ext m
    simp
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by
    ext m
    simp only [AlgEquiv.mul_apply, coeff_groupAlgebraAction_trans_charTwist]
    -- The cocycle identity `c (σ τ) = c σ * σ • c τ`, read at `m`.
    simp only [c.apply_mul, mul_apply, mul_inv_rev, Units.val_mul,
      Representation.coe_inv_diagonalizablePointsAction_apply, mul_inv_rev, map_mul,
      mul_apply_eq_comp, toAdd_ofAdd]
    ring

/-- The twisted action at `σ` is `groupAlgebraAction rho σ` followed by the character twist by
`(c σ)⁻¹`. -/
theorem groupAlgebraTwistedAction_apply
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTwistedAction c σ x =
      MonoidAlgebra.charTwist (c σ)⁻¹ (groupAlgebraAction rho σ x) := by
  rw [groupAlgebraTwistedAction, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply]

/-- The coefficient formula for the twisted action: the coefficient at `m` is read at the inverse
translate of `m` and divided by `c σ m`. -/
@[simp]
theorem coeff_groupAlgebraTwistedAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) (m : Multiplicative M) :
    (groupAlgebraTwistedAction c σ x).coeff m =
      σ (x.coeff (.ofAdd (rho σ⁻¹ m.toAdd))) * ↑(c σ m)⁻¹ :=
  coeff_groupAlgebraAction_trans_charTwist c σ x m

/-- The twisted action on a monomial. -/
@[simp]
theorem groupAlgebraTwistedAction_single
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (m : Multiplicative M) (a : L) :
    groupAlgebraTwistedAction c σ (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (.ofAdd (rho σ m.toAdd)) (σ a * ↑(c σ (.ofAdd (rho σ m.toAdd)))⁻¹) := by
  rw [groupAlgebraTwistedAction_apply, groupAlgebraAction_single, MonoidAlgebra.charTwist_single,
    inv_apply (c σ), mul_comm]

/-- The twisted action is semilinear over `L`: scalars are moved by the same automorphism. -/
@[simp]
theorem groupAlgebraTwistedAction_smul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (a : L) (x : MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTwistedAction c σ (a • x) = σ a • groupAlgebraTwistedAction c σ x := by
  rw [groupAlgebraTwistedAction_apply, groupAlgebraTwistedAction_apply, groupAlgebraAction_smul,
    map_smul]

/-- On points, the twisted action is `t ↦ c_σ σ(t)`: evaluating `σ ⋆ f` at the point
`c σ * σ • t` gives `σ` applied to the value of `f` at `t`. A point `t` is evaluated through
`MonoidAlgebra.lift`. -/
theorem lift_groupAlgebraTwistedAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (t : Multiplicative M →* Lˣ) (x : MonoidAlgebra L (Multiplicative M)) :
    MonoidAlgebra.lift L L (Multiplicative M)
        ((Units.coeHom L).comp (c σ * rho.diagonalizablePointsAction σ t))
        (groupAlgebraTwistedAction c σ x) =
      σ (MonoidAlgebra.lift L L (Multiplicative M) ((Units.coeHom L).comp t) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single m a =>
      simp only [groupAlgebraTwistedAction_single, MonoidAlgebra.lift_single, smul_eq_mul,
        MonoidHom.comp_apply, Units.coeHom_apply, mul_apply,
        Representation.coe_diagonalizablePointsAction_apply, toAdd_ofAdd,
        Representation.inv_self_apply, ofAdd_toAdd, mul_assoc, Units.inv_mul_cancel_left,
        map_mul]

/-- For the unit cocycle, the twisted action is `groupAlgebraAction`. -/
@[simp]
theorem groupAlgebraTwistedAction_one :
    groupAlgebraTwistedAction
        (1 : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) =
      groupAlgebraAction rho :=
  MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ by
    rw [groupAlgebraTwistedAction_apply, CrossedCocycle.one_apply, inv_one,
      MonoidAlgebra.charTwist_one,
      AlgEquiv.coe_refl, id_eq]

/-- The twisted action `σ • x = groupAlgebraTwistedAction c σ x`. It differs from the
coefficientwise action found by instance search, so it is not an instance; it is meant to be used
as a local instance together with `groupAlgebraTwistedMulSemiringAction`. -/
-- An `abbrev`, so that instance search unfolds it when it is a local instance.
noncomputable abbrev groupAlgebraTwistedSMul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    SMul (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
  SMul.comp _ (groupAlgebraTwistedAction c)

/-- The twisted action as a multiplicative semiring action, whose scalar action is
`groupAlgebraTwistedSMul`. -/
-- An `abbrev`, like `groupAlgebraTwistedSMul`, so that both local instances agree.
noncomputable abbrev groupAlgebraTwistedMulSemiringAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    MulSemiringAction (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
  MulSemiringAction.compHom _ (groupAlgebraTwistedAction c)

/-- Under `groupAlgebraTwistedSMul`, the automorphism `σ` acts by
`groupAlgebraTwistedAction c σ`. -/
theorem groupAlgebraTwistedSMul_smul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) :
    letI := groupAlgebraTwistedSMul c
    σ • x = groupAlgebraTwistedAction c σ x :=
  (rfl)

/-- The action `groupAlgebraTwistedSMul` is `k`-linear. -/
theorem smulCommClass_groupAlgebraTwistedSMul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    letI := groupAlgebraTwistedSMul c
    SMulCommClass (L ≃ₐ[k] L) k (MonoidAlgebra L (Multiplicative M)) :=
  SMul.comp.smulCommClass (groupAlgebraTwistedAction c)

/-- The fixed `k`-subalgebra of `L[Multiplicative M]` for the action twisted by `c`. -/
noncomputable def groupAlgebraTwistedInvariants
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Subalgebra k (MonoidAlgebra L (Multiplicative M)) :=
  letI := groupAlgebraTwistedSMul c
  letI := groupAlgebraTwistedMulSemiringAction c
  haveI := smulCommClass_groupAlgebraTwistedSMul c
  FixedPoints.subalgebra k (MonoidAlgebra L (Multiplicative M)) (L ≃ₐ[k] L)

/-- The twisted invariants are the fixed-point subalgebra of
`groupAlgebraTwistedMulSemiringAction`. -/
theorem groupAlgebraTwistedInvariants_eq_fixedPoints
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    letI := groupAlgebraTwistedSMul c
    letI := groupAlgebraTwistedMulSemiringAction c
    haveI := smulCommClass_groupAlgebraTwistedSMul c
    groupAlgebraTwistedInvariants c =
      FixedPoints.subalgebra k (MonoidAlgebra L (Multiplicative M)) (L ≃ₐ[k] L) :=
  (rfl)

/-- Membership in the twisted invariants means being fixed by every twisted automorphism. -/
@[simp]
theorem mem_groupAlgebraTwistedInvariants_iff
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (x : MonoidAlgebra L (Multiplicative M)) :
    x ∈ groupAlgebraTwistedInvariants c ↔ ∀ σ, groupAlgebraTwistedAction c σ x = x :=
  Iff.rfl

/-- Coefficientwise characterization of the twisted invariants. -/
theorem mem_groupAlgebraTwistedInvariants_iff_coeff
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (x : MonoidAlgebra L (Multiplicative M)) :
    x ∈ groupAlgebraTwistedInvariants c ↔
      ∀ (σ : L ≃ₐ[k] L) (m : Multiplicative M),
        σ (x.coeff (.ofAdd (rho σ⁻¹ m.toAdd))) * ↑(c σ m)⁻¹ = x.coeff m := by
  simp only [mem_groupAlgebraTwistedInvariants_iff, MonoidAlgebra.ext_iff, Finsupp.ext_iff,
    coeff_groupAlgebraTwistedAction]

end CommSemiring

section Field

variable [CommSemiring k] [Field L] [Algebra k L] [AddCommGroup M]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M}

/-- `L[Multiplicative M]` is finite as a module over the twisted invariants when the
automorphism group of `L/k` is finite. -/
instance instModuleFiniteGroupAlgebraTwistedInvariantsMonoidAlgebra [Finite (L ≃ₐ[k] L)]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Module.Finite (groupAlgebraTwistedInvariants c) (MonoidAlgebra L (Multiplicative M)) :=
  MonoidHom.moduleFinite_fixedSubalgebra _ (groupAlgebraTwistedAction_smul c) _
    fun x ↦ (mem_groupAlgebraTwistedInvariants_iff c x).mpr

end Field

section CommRing

variable [CommRing k] [Field L] [Algebra k L] [AddCommGroup M]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M}

/-- Scalar extension of the inclusion of the twisted invariants is surjective when the
automorphism group of `L/k` is finite. -/
theorem liftEquiv_groupAlgebraTwistedInvariants_surjective [Finite (L ≃ₐ[k] L)]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Function.Surjective
      (AlgHom.liftEquiv k L (groupAlgebraTwistedInvariants c)
        (MonoidAlgebra L (Multiplicative M)) (groupAlgebraTwistedInvariants c).val) :=
  MonoidHom.liftEquiv_fixedSubalgebra_surjective _ (groupAlgebraTwistedAction_smul c) _
    fun x ↦ (mem_groupAlgebraTwistedInvariants_iff c x).mpr

end CommRing

variable [Field k] [Field L] [Algebra k L] [AddCommGroup M]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M}

/-- For the unit cocycle, the twisted invariants are `groupAlgebraInvariants`. -/
@[simp]
theorem groupAlgebraTwistedInvariants_one :
    groupAlgebraTwistedInvariants
        (1 : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) =
      groupAlgebraInvariants rho := by
  ext x
  simp

/-- For a field extension of finite type and a finitely generated `M`, the twisted invariants
are of finite type over `k`. -/
instance instFiniteTypeGroupAlgebraTwistedInvariants [Algebra.FiniteType k L]
    [Module.Finite ℤ M]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Algebra.FiniteType k (groupAlgebraTwistedInvariants c) :=
  have : Group.FG (Multiplicative M) :=
    AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  MonoidHom.finiteType_fixedSubalgebra _ _
    fun x ↦ (mem_groupAlgebraTwistedInvariants_iff c x).mpr

/-- Over a Galois extension, possibly infinite, scalar extension of the inclusion of the twisted
invariants is injective. -/
theorem liftEquiv_groupAlgebraTwistedInvariants_injective [IsGalois k L]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Function.Injective
      (AlgHom.liftEquiv k L (groupAlgebraTwistedInvariants c)
        (MonoidAlgebra L (Multiplicative M)) (groupAlgebraTwistedInvariants c).val) :=
  MonoidHom.liftEquiv_fixedSubalgebra_injective _ (groupAlgebraTwistedAction_smul c) _
    fun x ↦ (mem_groupAlgebraTwistedInvariants_iff c x).mp

variable [FiniteDimensional k L] [IsGalois k L]

/-- Over a finite Galois extension, the scalar extension of the twisted invariants to `L` is
`L[Multiplicative M]`. -/
noncomputable def groupAlgebraTwistedInvariantsBaseChangeEquiv
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    L ⊗[k] groupAlgebraTwistedInvariants c ≃ₐ[L] MonoidAlgebra L (Multiplicative M) :=
  (groupAlgebraTwistedAction c).fixedSubalgebraBaseChangeEquiv (groupAlgebraTwistedAction_smul c)
    _ (mem_groupAlgebraTwistedInvariants_iff c)

/-- The equivalence sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem groupAlgebraTwistedInvariantsBaseChangeEquiv_tmul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) (a : L)
    (x : groupAlgebraTwistedInvariants c) :
    groupAlgebraTwistedInvariantsBaseChangeEquiv c (a ⊗ₜ[k] x) =
      a • (x : MonoidAlgebra L (Multiplicative M)) :=
  MonoidHom.fixedSubalgebraBaseChangeEquiv_tmul _ (groupAlgebraTwistedAction_smul c) _
    (mem_groupAlgebraTwistedInvariants_iff c) a x

/-- The inverse equivalence sends a twisted invariant `x` to `1 ⊗ x`. -/
@[simp]
theorem groupAlgebraTwistedInvariantsBaseChangeEquiv_symm_apply
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (x : groupAlgebraTwistedInvariants c) :
    (groupAlgebraTwistedInvariantsBaseChangeEquiv c).symm x.val = 1 ⊗ₜ[k] x :=
  MonoidHom.fixedSubalgebraBaseChangeEquiv_symm_apply _ (groupAlgebraTwistedAction_smul c) _
    (mem_groupAlgebraTwistedInvariants_iff c) x

end TauCeti.GaloisDescent

open TauCeti TauCeti.GaloisDescent

namespace Representation.IntertwiningMap

section

universe u_N u_P

variable {N : Type u_N} {P : Type u_P}
variable [CommSemiring k] [CommSemiring L] [Algebra k L]
variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M} {tau : Representation ℤ (L ≃ₐ[k] L) N}
variable {upsilon : Representation ℤ (L ≃ₐ[k] L) P}
variable {c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction}
variable {d : CrossedCocycle (H := Multiplicative N →* Lˣ) tau.diagonalizablePointsAction}
variable {e : CrossedCocycle (H := Multiplicative P →* Lˣ) upsilon.diagonalizablePointsAction}

/-- Let the equivariant map `f` of exponent groups carry the cocycle `d` to the cocycle `c`, that
is, `c σ m = d σ (f m)`. Then the map of group algebras induced by `f` intertwines the two twisted
actions.

This is not a `simp` lemma: `c` does not occur in its left side. -/
theorem groupAlgebraTwistedAction_mapDomainBialgHom (f : Representation.IntertwiningMap rho tau)
    (h : ∀ σ m, c σ (.ofAdd m) = d σ (.ofAdd (f m)))
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTwistedAction d σ
        (MonoidAlgebra.mapDomainBialgHom L f.toLinearMap.toAddMonoidHom.toMultiplicative x) =
      MonoidAlgebra.mapDomainBialgHom L f.toLinearMap.toAddMonoidHom.toMultiplicative
        (groupAlgebraTwistedAction c σ x) := by
  have hc : c σ = (d σ).comp f.toLinearMap.toAddMonoidHom.toMultiplicative :=
    MonoidHom.ext fun m ↦ h σ m.toAdd
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a => simp [hc, f.isIntertwining]

/-- The homomorphism of twisted invariants induced by an equivariant map `f` of exponent groups
that carries the cocycle `d` to the cocycle `c`. When `L/k` is a finite Galois extension of
fields, on spectra it goes from the twisted form of `D(N)` given by `d` to the twisted form of
`D(M)` given by `c`. -/
noncomputable def groupAlgebraTwistedInvariantsAlgHom (f : Representation.IntertwiningMap rho tau)
    (h : ∀ σ m, c σ (.ofAdd m) = d σ (.ofAdd (f m))) :
    groupAlgebraTwistedInvariants c →ₐ[k] groupAlgebraTwistedInvariants d :=
  letI := groupAlgebraTwistedSMul c
  letI := groupAlgebraTwistedSMul d
  letI := groupAlgebraTwistedMulSemiringAction c
  letI := groupAlgebraTwistedMulSemiringAction d
  haveI := smulCommClass_groupAlgebraTwistedSMul c
  haveI := smulCommClass_groupAlgebraTwistedSMul d
  AlgHom.fixedPointsAlgHom k (L ≃ₐ[k] L)
    ((MonoidAlgebra.mapDomainBialgHom L
      f.toLinearMap.toAddMonoidHom.toMultiplicative).toAlgHom.restrictScalars k)
    fun σ x ↦ (groupAlgebraTwistedAction_mapDomainBialgHom f h σ x).symm

/-- The induced homomorphism is the restriction of the map of group algebras. -/
@[simp]
theorem coe_groupAlgebraTwistedInvariantsAlgHom (f : Representation.IntertwiningMap rho tau)
    (h : ∀ σ m, c σ (.ofAdd m) = d σ (.ofAdd (f m))) (x : groupAlgebraTwistedInvariants c) :
    (groupAlgebraTwistedInvariantsAlgHom f h x : MonoidAlgebra L (Multiplicative N)) =
      MonoidAlgebra.mapDomainBialgHom L f.toLinearMap.toAddMonoidHom.toMultiplicative
        (x : MonoidAlgebra L (Multiplicative M)) := by
  unfold groupAlgebraTwistedInvariantsAlgHom
  let := groupAlgebraTwistedSMul c
  let := groupAlgebraTwistedMulSemiringAction c
  have := smulCommClass_groupAlgebraTwistedSMul c
  let := groupAlgebraTwistedSMul d
  let := groupAlgebraTwistedMulSemiringAction d
  have := smulCommClass_groupAlgebraTwistedSMul d
  exact AlgHom.coe_fixedPointsAlgHom_apply ..

/-- The identity exponent map induces the identity of the twisted invariants. -/
@[simp]
theorem groupAlgebraTwistedInvariantsAlgHom_id
    (h : ∀ σ m, c σ (.ofAdd m) = c σ (.ofAdd (Representation.IntertwiningMap.id rho m))) :
    groupAlgebraTwistedInvariantsAlgHom (Representation.IntertwiningMap.id rho) h =
      AlgHom.id k (groupAlgebraTwistedInvariants c) := by
  have hid : (Representation.IntertwiningMap.id rho).toLinearMap.toAddMonoidHom.toMultiplicative =
      MonoidHom.id (Multiplicative M) :=
    MonoidHom.ext fun _ ↦ by simp
  exact AlgHom.ext fun x ↦ Subtype.ext <| by
    simp only [AlgHom.id_apply, coe_groupAlgebraTwistedInvariantsAlgHom, hid,
      MonoidAlgebra.mapDomainBialgHom_id, BialgHom.id_apply]

/-- The homomorphisms of twisted invariants respect composition of exponent maps.

This is not a `simp` lemma: the intermediate cocycle `d` and the hypotheses `hf`, `hg` occur in the
left side only inside a proof argument, so `simp` cannot determine them. -/
theorem groupAlgebraTwistedInvariantsAlgHom_comp (f : Representation.IntertwiningMap rho tau)
    (g : Representation.IntertwiningMap tau upsilon)
    (hf : ∀ σ m, c σ (.ofAdd m) = d σ (.ofAdd (f m)))
    (hg : ∀ σ n, d σ (.ofAdd n) = e σ (.ofAdd (g n))) :
    groupAlgebraTwistedInvariantsAlgHom (g.comp f) (fun σ m ↦ (hf σ m).trans (hg σ (f m))) =
      (groupAlgebraTwistedInvariantsAlgHom g hg).comp
        (groupAlgebraTwistedInvariantsAlgHom f hf) := by
  have hgf : (g.comp f).toLinearMap.toAddMonoidHom.toMultiplicative =
      g.toLinearMap.toAddMonoidHom.toMultiplicative.comp
        f.toLinearMap.toAddMonoidHom.toMultiplicative :=
    MonoidHom.ext fun _ ↦ by simp
  exact AlgHom.ext fun x ↦ Subtype.ext <| by
    simp only [AlgHom.comp_apply, coe_groupAlgebraTwistedInvariantsAlgHom, hgf,
      MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_apply]

end

section

variable {N : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M] [AddCommGroup N]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M} {tau : Representation ℤ (L ≃ₐ[k] L) N}
variable [FiniteDimensional k L] [IsGalois k L]

/-- Under `groupAlgebraTwistedInvariantsBaseChangeEquiv`, the scalar extension of
`groupAlgebraTwistedInvariantsAlgHom` is the map of group algebras induced by `f`. -/
@[simp]
theorem groupAlgebraTwistedInvariantsBaseChangeEquiv_map
    {c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction}
    {d : CrossedCocycle (H := Multiplicative N →* Lˣ) tau.diagonalizablePointsAction}
    (f : Representation.IntertwiningMap rho tau)
    (h : ∀ σ m, c σ (.ofAdd m) = d σ (.ofAdd (f m)))
    (t : L ⊗[k] groupAlgebraTwistedInvariants c) :
    groupAlgebraTwistedInvariantsBaseChangeEquiv d
        (Algebra.TensorProduct.map (AlgHom.id L L) (groupAlgebraTwistedInvariantsAlgHom f h) t) =
      MonoidAlgebra.mapDomainBialgHom L f.toLinearMap.toAddMonoidHom.toMultiplicative
        (groupAlgebraTwistedInvariantsBaseChangeEquiv c t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end

end Representation.IntertwiningMap
