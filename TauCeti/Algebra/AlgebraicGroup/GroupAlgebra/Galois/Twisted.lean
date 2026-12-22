/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.FiniteType
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Group algebras twisted by a crossed cocycle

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
`σ` applied to the value of `f` at `t` (`lift_twistedGroupAlgebraAction`).

For the unit cocycle this is `groupAlgebraAction rho`, and the fixed `k`-subalgebra is
`groupAlgebraInvariants rho`. Over fields, the descent results of `Galois/BaseChange.lean` and
`Galois/FiniteType.lean` hold for every action that is semilinear over `L`, so they apply to the
twisted action. Over a finite Galois extension, the scalar extension of the fixed subalgebra to
`L` is `L[Multiplicative M]`. When `L/k` is of finite type and `M` is finitely generated, the
fixed subalgebra is of finite type over `k`.

When `M` is a finite-rank free lattice, `D(M)_L` is a split torus and `L[Multiplicative M]` is the
coordinate algebra of the trivial torsor under it. The twisted action is the semilinear descent
action `x ↦ c_σ σ(x)` on that trivial torsor, so the fixed subalgebra is the coordinate algebra
of the torsor over `k` that the cocycle `c` defines. This file does not prove that its spectrum
is a torsor, nor that the class of `c` determines it.

## Main declarations

* `TauCeti.GaloisDescent.twistedGroupAlgebraAction`: the twisted action on `L[Multiplicative M]`,
  with `coeff_twistedGroupAlgebraAction` and `twistedGroupAlgebraAction_one`.
* `TauCeti.GaloisDescent.lift_twistedGroupAlgebraAction`: the twisted action on points.
* `TauCeti.GaloisDescent.twistedGroupAlgebraInvariants`: its fixed `k`-subalgebra, with
  `twistedGroupAlgebraInvariants_eq_fixedPoints`, `mem_twistedGroupAlgebraInvariants_iff_coeff`
  and `twistedGroupAlgebraInvariants_one`.
* `TauCeti.GaloisDescent.twistedGroupAlgebraInvariantsBaseChangeEquiv`: its scalar extension to
  `L` is `L[Multiplicative M]`.
* `TauCeti.GaloisDescent.instFiniteTypeTwistedGroupAlgebraInvariants`: it is of finite type.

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

/-- The inverse of `σ • t` at `m` is `σ` applied to the inverse of `t` at `σ⁻¹ m`. -/
private theorem coe_inv_diagonalizablePointsAction_apply (σ : L ≃ₐ[k] L)
    (t : Multiplicative M →* Lˣ) (m : Multiplicative M) :
    (↑(rho.diagonalizablePointsAction σ t m)⁻¹ : L) = σ ↑(t (.ofAdd (rho σ⁻¹ m.toAdd)))⁻¹ := by
  rw [← MonoidHom.inv_apply, ← map_inv, Representation.coe_diagonalizablePointsAction_apply,
    MonoidHom.inv_apply]

/-- The coefficient formula for `groupAlgebraAction` followed by a character twist. -/
private theorem coeff_groupAlgebraAction_trans_charTwist
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) (m : Multiplicative M) :
    ((groupAlgebraAction rho σ).trans
        ((MonoidAlgebra.charTwist (c σ)⁻¹).restrictScalars k) x).coeff m =
      σ (x.coeff (.ofAdd (rho σ⁻¹ m.toAdd))) * ↑(c σ m)⁻¹ := by
  rw [mul_comm, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    MonoidAlgebra.coeff_charTwist, coeff_groupAlgebraAction, MonoidHom.inv_apply]

/-- The action of `L ≃ₐ[k] L` on `L[Multiplicative M]` twisted by the crossed cocycle `c`: at `σ`
it is `groupAlgebraAction rho σ` followed by the character twist by `(c σ)⁻¹`, so
`σ ⋆ (a X^m) = σ(a) c_σ(σ m)⁻¹ X^(σ m)` (`twistedGroupAlgebraAction_single`). On points it is
`t ↦ c_σ σ(t)` (`lift_twistedGroupAlgebraAction`). -/
noncomputable def twistedGroupAlgebraAction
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
    simp only [c.apply_mul, MonoidHom.mul_apply, mul_inv_rev, Units.val_mul,
      coe_inv_diagonalizablePointsAction_apply, mul_inv_rev, map_mul, mul_apply_eq_comp,
      toAdd_ofAdd]
    ring

/-- The twisted action at `σ` is `groupAlgebraAction rho σ` followed by the character twist by
`(c σ)⁻¹`. -/
theorem twistedGroupAlgebraAction_apply
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) :
    twistedGroupAlgebraAction c σ x =
      MonoidAlgebra.charTwist (c σ)⁻¹ (groupAlgebraAction rho σ x) := by
  rw [twistedGroupAlgebraAction, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply]

/-- The coefficient formula for the twisted action: the coefficient at `m` is read at the inverse
translate of `m` and divided by `c σ m`. -/
@[simp]
theorem coeff_twistedGroupAlgebraAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) (m : Multiplicative M) :
    (twistedGroupAlgebraAction c σ x).coeff m =
      σ (x.coeff (.ofAdd (rho σ⁻¹ m.toAdd))) * ↑(c σ m)⁻¹ :=
  coeff_groupAlgebraAction_trans_charTwist c σ x m

/-- The twisted action on a monomial. -/
@[simp]
theorem twistedGroupAlgebraAction_single
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (m : Multiplicative M) (a : L) :
    twistedGroupAlgebraAction c σ (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (.ofAdd (rho σ m.toAdd)) (σ a * ↑(c σ (.ofAdd (rho σ m.toAdd)))⁻¹) := by
  rw [twistedGroupAlgebraAction_apply, groupAlgebraAction_single, MonoidAlgebra.charTwist_single,
    MonoidHom.inv_apply, mul_comm]

/-- The twisted action is semilinear over `L`: scalars are moved by the same automorphism. -/
@[simp]
theorem twistedGroupAlgebraAction_smul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (a : L) (x : MonoidAlgebra L (Multiplicative M)) :
    twistedGroupAlgebraAction c σ (a • x) = σ a • twistedGroupAlgebraAction c σ x := by
  rw [twistedGroupAlgebraAction_apply, twistedGroupAlgebraAction_apply, groupAlgebraAction_smul,
    map_smul]

/-- On points, the twisted action is `t ↦ c_σ σ(t)`: evaluating `σ ⋆ f` at the point
`c σ * σ • t` gives `σ` applied to the value of `f` at `t`. A point `t` is evaluated through
`MonoidAlgebra.lift`. -/
theorem lift_twistedGroupAlgebraAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (t : Multiplicative M →* Lˣ) (x : MonoidAlgebra L (Multiplicative M)) :
    MonoidAlgebra.lift L L (Multiplicative M)
        ((Units.coeHom L).comp (c σ * rho.diagonalizablePointsAction σ t))
        (twistedGroupAlgebraAction c σ x) =
      σ (MonoidAlgebra.lift L L (Multiplicative M) ((Units.coeHom L).comp t) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single m a =>
      simp only [twistedGroupAlgebraAction_single, MonoidAlgebra.lift_single, smul_eq_mul,
        MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.mul_apply,
        Representation.coe_diagonalizablePointsAction_apply, toAdd_ofAdd,
        Representation.inv_self_apply, ofAdd_toAdd, mul_assoc, Units.inv_mul_cancel_left,
        map_mul]

/-- For the unit cocycle, the twisted action is `groupAlgebraAction`. -/
@[simp]
theorem twistedGroupAlgebraAction_one :
    twistedGroupAlgebraAction
        (1 : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) =
      groupAlgebraAction rho :=
  MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ by
    rw [twistedGroupAlgebraAction_apply, CrossedCocycle.one_apply, inv_one,
      MonoidAlgebra.charTwist_one,
      AlgEquiv.coe_refl, id_eq]

/-- The twisted action `σ • x = twistedGroupAlgebraAction c σ x`. It differs from the
coefficientwise action found by instance search, so it is not an instance; it is meant to be used
as a local instance together with `twistedGroupAlgebraMulSemiringAction`. -/
noncomputable abbrev twistedGroupAlgebraSMul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    SMul (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
  ⟨fun σ x ↦ twistedGroupAlgebraAction c σ x⟩

/-- The twisted action as a multiplicative semiring action, whose scalar action is
`twistedGroupAlgebraSMul`. -/
noncomputable abbrev twistedGroupAlgebraMulSemiringAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    MulSemiringAction (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
  MulSemiringAction.compHom _ (twistedGroupAlgebraAction c)

/-- Under `twistedGroupAlgebraSMul`, the automorphism `σ` acts by
`twistedGroupAlgebraAction c σ`. -/
theorem twistedGroupAlgebraSMul_smul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) :
    letI := twistedGroupAlgebraSMul c
    σ • x = twistedGroupAlgebraAction c σ x :=
  (rfl)

/-- The action `twistedGroupAlgebraSMul` is `k`-linear. -/
theorem smulCommClass_twistedGroupAlgebraSMul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    letI := twistedGroupAlgebraSMul c
    SMulCommClass (L ≃ₐ[k] L) k (MonoidAlgebra L (Multiplicative M)) :=
  letI := twistedGroupAlgebraSMul c
  ⟨fun σ r x ↦ map_smul (twistedGroupAlgebraAction c σ) r x⟩

/-- The fixed `k`-subalgebra of `L[Multiplicative M]` for the action twisted by `c`. -/
noncomputable def twistedGroupAlgebraInvariants
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Subalgebra k (MonoidAlgebra L (Multiplicative M)) :=
  letI := twistedGroupAlgebraSMul c
  letI := twistedGroupAlgebraMulSemiringAction c
  haveI := smulCommClass_twistedGroupAlgebraSMul c
  FixedPoints.subalgebra k (MonoidAlgebra L (Multiplicative M)) (L ≃ₐ[k] L)

/-- The twisted invariants are the fixed-point subalgebra of
`twistedGroupAlgebraMulSemiringAction`. -/
theorem twistedGroupAlgebraInvariants_eq_fixedPoints
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    letI := twistedGroupAlgebraSMul c
    letI := twistedGroupAlgebraMulSemiringAction c
    haveI := smulCommClass_twistedGroupAlgebraSMul c
    twistedGroupAlgebraInvariants c =
      FixedPoints.subalgebra k (MonoidAlgebra L (Multiplicative M)) (L ≃ₐ[k] L) :=
  (rfl)

/-- Membership in the twisted invariants means being fixed by every twisted automorphism. -/
@[simp]
theorem mem_twistedGroupAlgebraInvariants_iff
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (x : MonoidAlgebra L (Multiplicative M)) :
    x ∈ twistedGroupAlgebraInvariants c ↔ ∀ σ, twistedGroupAlgebraAction c σ x = x :=
  Iff.rfl

/-- Coefficientwise characterization of the twisted invariants. -/
theorem mem_twistedGroupAlgebraInvariants_iff_coeff
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (x : MonoidAlgebra L (Multiplicative M)) :
    x ∈ twistedGroupAlgebraInvariants c ↔
      ∀ (σ : L ≃ₐ[k] L) (m : Multiplicative M),
        σ (x.coeff (.ofAdd (rho σ⁻¹ m.toAdd))) * ↑(c σ m)⁻¹ = x.coeff m := by
  simp only [mem_twistedGroupAlgebraInvariants_iff, MonoidAlgebra.ext_iff, Finsupp.ext_iff,
    coeff_twistedGroupAlgebraAction]

end CommSemiring

variable [Field k] [Field L] [Algebra k L] [AddCommGroup M]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M}

/-- For the unit cocycle, the twisted invariants are `groupAlgebraInvariants`. -/
@[simp]
theorem twistedGroupAlgebraInvariants_one :
    twistedGroupAlgebraInvariants
        (1 : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) =
      groupAlgebraInvariants rho := by
  ext x
  simp

/-- Scalar extension of the inclusion of the twisted invariants is surjective when the
automorphism group of `L/k` is finite. -/
theorem liftEquiv_twistedGroupAlgebraInvariants_surjective [Finite (L ≃ₐ[k] L)]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Function.Surjective
      (AlgHom.liftEquiv k L (twistedGroupAlgebraInvariants c)
        (MonoidAlgebra L (Multiplicative M)) (twistedGroupAlgebraInvariants c).val) :=
  MonoidHom.liftEquiv_fixedSubalgebra_surjective _ (twistedGroupAlgebraAction_smul c) _
    (mem_twistedGroupAlgebraInvariants_iff c)

/-- `L[Multiplicative M]` is finite as a module over the twisted invariants when the
automorphism group of `L/k` is finite. -/
instance instModuleFiniteTwistedGroupAlgebraInvariantsMonoidAlgebra [Finite (L ≃ₐ[k] L)]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Module.Finite (twistedGroupAlgebraInvariants c) (MonoidAlgebra L (Multiplicative M)) :=
  MonoidHom.moduleFinite_fixedSubalgebra _ (twistedGroupAlgebraAction_smul c) _
    (mem_twistedGroupAlgebraInvariants_iff c)

/-- For a field extension of finite type and a finitely generated `M`, the twisted invariants
are of finite type over `k`. -/
instance instFiniteTypeTwistedGroupAlgebraInvariants [Algebra.FiniteType k L]
    [Module.Finite ℤ M]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Algebra.FiniteType k (twistedGroupAlgebraInvariants c) :=
  have : Group.FG (Multiplicative M) :=
    AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  MonoidHom.finiteType_fixedSubalgebra _ _ (mem_twistedGroupAlgebraInvariants_iff c)

/-- Over a Galois extension, possibly infinite, scalar extension of the inclusion of the twisted
invariants is injective. -/
theorem liftEquiv_twistedGroupAlgebraInvariants_injective [IsGalois k L]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    Function.Injective
      (AlgHom.liftEquiv k L (twistedGroupAlgebraInvariants c)
        (MonoidAlgebra L (Multiplicative M)) (twistedGroupAlgebraInvariants c).val) :=
  MonoidHom.liftEquiv_fixedSubalgebra_injective _ (twistedGroupAlgebraAction_smul c) _
    (mem_twistedGroupAlgebraInvariants_iff c)

variable [FiniteDimensional k L] [IsGalois k L]

/-- Over a finite Galois extension, the scalar extension of the twisted invariants to `L` is
`L[Multiplicative M]`. -/
noncomputable def twistedGroupAlgebraInvariantsBaseChangeEquiv
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) :
    L ⊗[k] twistedGroupAlgebraInvariants c ≃ₐ[L] MonoidAlgebra L (Multiplicative M) :=
  AlgEquiv.ofBijective
    (AlgHom.liftEquiv k L (twistedGroupAlgebraInvariants c)
      (MonoidAlgebra L (Multiplicative M)) (twistedGroupAlgebraInvariants c).val)
    ⟨liftEquiv_twistedGroupAlgebraInvariants_injective c,
      liftEquiv_twistedGroupAlgebraInvariants_surjective c⟩

/-- The equivalence sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem twistedGroupAlgebraInvariantsBaseChangeEquiv_tmul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction) (a : L)
    (x : twistedGroupAlgebraInvariants c) :
    twistedGroupAlgebraInvariantsBaseChangeEquiv c (a ⊗ₜ[k] x) =
      a • (x : MonoidAlgebra L (Multiplicative M)) :=
  (AlgEquiv.ofBijective_apply _ _ _).trans (AlgHom.liftEquiv_tmul _ a x)

/-- The inverse equivalence sends a twisted invariant `x` to `1 ⊗ x`. -/
@[simp]
theorem twistedGroupAlgebraInvariantsBaseChangeEquiv_symm_apply
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)
    (x : twistedGroupAlgebraInvariants c) :
    (twistedGroupAlgebraInvariantsBaseChangeEquiv c).symm x.val = 1 ⊗ₜ[k] x := by
  apply (twistedGroupAlgebraInvariantsBaseChangeEquiv c).injective
  simp

end TauCeti.GaloisDescent
