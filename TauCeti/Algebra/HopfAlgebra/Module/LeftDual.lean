/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.InverseAntipode
public import TauCeti.Algebra.HopfAlgebra.Module.Dual

/-!
# Inverse-antipode contragredient representations

For a bijective antipode, the left contragredient acts by
`(a φ)(v) = φ(ρ(S⁻¹(a))v)`. It complements the `S`-contragredient
`AlgHom.hopfDual`. Taking these two contragredients in either order gives
the original representation on its double dual, under ordinary evaluation.
For reflexive modules, evaluation is therefore an intertwining linear
equivalence. These are the representation-level comparisons underlying
left and right Hopf-module duality.

For modules rather than representations, `TauCeti.BialgebraModule.LeftDual` is a type synonym of
the native dual carrying the inverse-antipode contragredient action. On a reflexive module,
`TauCeti.BialgebraModule.leftDualEvalEquiv` is evaluation as an `H`-linear equivalence with the
`S`-contragredient `TauCeti.BialgebraModule.Dual` of this left contragredient. It identifies the
module with the right dual of its left dual, from which left duals of finite-dimensional
modules are obtained. When a unit `g` implements the square of the antipode, `S²(a) = g a g⁻¹`,
then `S⁻¹(a) = g⁻¹ S(a) g`, and `TauCeti.BialgebraModule.unitLeftDualEquivDual` identifies
`LeftDual` with `Dual` as `H`-modules by `ψ ↦ (m ↦ ψ(g⁻¹ m))`; for `U_q(sl₂)` the pivot `K⁻¹`
gives `ψ ↦ (m ↦ ψ(K m))`. No finiteness is needed. When the antipode is involutive (for example
over a commutative or cocommutative Hopf algebra), `S⁻¹ = S`, and
`TauCeti.BialgebraModule.leftDualEquivDual` is the case `g = 1`, the identity of the native
dual.

The construction follows `AlgHom.hopfDual`, reusing Mathlib's
`Module.Dual.transpose` and `Module.evalEquiv`. See C. Kassel,
*Quantum Groups*, Chapter III, for the dual action conventions.
-/

public noncomputable section

open Module TauCeti.HopfAlgebra

namespace AlgHom

section HopfLeftDual

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V]

/-- The contragredient representation defined by the inverse antipode. -/
def hopfLeftDual (ρ : H →ₐ[R] Module.End R V)
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    H →ₐ[R] Module.End R (Dual R V) :=
  .ofLinearMap (Dual.transpose.comp (ρ.toLinearMap.comp (inverseAntipode hS)))
    (by ext φ v; simp [Dual.transpose_apply])
    (fun a b => by
      ext φ v
      simp [Dual.transpose_apply, inverseAntipode_mul, mul_apply_eq_comp])

/-- The left contragredient precomposes a functional with the inverse antipode action. -/
@[simp]
theorem hopfLeftDual_apply (ρ : H →ₐ[R] Module.End R V)
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (a : H) (φ : Dual R V) (v : V) :
    ρ.hopfLeftDual hS a φ v = φ (ρ (inverseAntipode hS a) v) := (rfl)

/-- Taking the inverse-antipode dual after the antipode dual cancels their twists on evaluation. -/
@[simp]
theorem hopfDual_hopfLeftDual_eval (ρ : H →ₐ[R] Module.End R V)
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (a : H) (v : V) :
    (ρ.hopfDual.hopfLeftDual hS) a (Dual.eval R V v) = Dual.eval R V (ρ a v) := by
  ext φ
  simp

/-- Taking the antipode dual after the inverse-antipode dual cancels their twists on evaluation. -/
@[simp]
theorem hopfLeftDual_hopfDual_eval (ρ : H →ₐ[R] Module.End R V)
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (a : H) (v : V) :
    (ρ.hopfLeftDual hS).hopfDual a (Dual.eval R V v) = Dual.eval R V (ρ a v) := by
  ext φ
  simp

section Reflexive

variable [Module.IsReflexive R V]

/-- On a reflexive module, inverse evaluation intertwines the mixed double dual with the
original representation, when the inverse-antipode dual is taken last. -/
@[simp]
theorem hopfDual_hopfLeftDual_evalEquiv_symm (ρ : H →ₐ[R] Module.End R V)
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (a : H) (Φ : Dual R (Dual R V)) :
    (Module.evalEquiv R V).symm ((ρ.hopfDual.hopfLeftDual hS) a Φ) =
      ρ a ((Module.evalEquiv R V).symm Φ) := by
  obtain ⟨v, rfl⟩ := (Module.evalEquiv R V).surjective Φ
  simp only [Module.evalEquiv_apply, hopfDual_hopfLeftDual_eval]
  simp only [← Module.evalEquiv_apply, LinearEquiv.symm_apply_apply]

/-- On a reflexive module, inverse evaluation intertwines the mixed double dual with the
original representation, when the antipode dual is taken last. -/
@[simp]
theorem hopfLeftDual_hopfDual_evalEquiv_symm (ρ : H →ₐ[R] Module.End R V)
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (a : H) (Φ : Dual R (Dual R V)) :
    (Module.evalEquiv R V).symm ((ρ.hopfLeftDual hS).hopfDual a Φ) =
      ρ a ((Module.evalEquiv R V).symm Φ) := by
  obtain ⟨v, rfl⟩ := (Module.evalEquiv R V).surjective Φ
  simp only [Module.evalEquiv_apply, hopfLeftDual_hopfDual_eval]
  simp only [← Module.evalEquiv_apply, LinearEquiv.symm_apply_apply]

end Reflexive

end HopfLeftDual

end AlgHom

namespace LinearMap

/-- The transpose of a map intertwining `S⁻¹(a)` intertwines the inverse-antipode contragredient
actions of `a` in the reverse direction. -/
theorem hopfLeftDual_intertwines {R H V W : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ρ : H →ₐ[R] Module.End R V} {σ : H →ₐ[R] Module.End R W} (f : V →ₗ[R] W)
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (a : H)
    (hf : ∀ v : V, f (ρ (inverseAntipode hS a) v) = σ (inverseAntipode hS a) (f v))
    (φ : Dual R W) :
    f.dualMap (σ.hopfLeftDual hS a φ) = ρ.hopfLeftDual hS a (f.dualMap φ) := by
  ext v
  simp [hf]

end LinearMap

namespace TauCeti.BialgebraModule

/-- The linear dual over `R`, with a separate carrier for the inverse-antipode contragredient
action `(a φ)(m) = φ(S⁻¹(a) m)` of a Hopf algebra `H` with bijective antipode.

As for `Dual`, the synonym keeps the `H`-action apart from other actions on the native dual,
the base action is restriction of the `H`-action along the algebra map, and `leftDualEquiv`
identifies it with the native dual. -/
def LeftDual (R H M : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [AddCommMonoid M] [Module R M]
    (_hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :=
  Module.Dual R M

instance (R H M : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M]
    [Module R M] (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    AddCommMonoid (LeftDual R H M hS) :=
  inferInstanceAs (AddCommMonoid (Module.Dual R M))

instance (R H M : Type*) [CommRing R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M]
    [Module R M] (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    AddCommGroup (LeftDual R H M hS) :=
  inferInstanceAs (AddCommGroup (Module.Dual R M))

section Action

variable (R H M : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M]
  (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
  [Module H M] [IsScalarTower R H M]

/-- The inverse-antipode contragredient module structure on the dual carrier. -/
@[no_expose] noncomputable instance : Module H (LeftDual R H M hS) :=
  Module.compHom (Module.Dual R M) ((Algebra.lsmul R R M).hopfLeftDual hS).toRingHom

/-- The base action is restriction of the contragredient action along the algebra map.
The priority keeps this presentation ahead of generic natural and integer scalar actions. -/
noncomputable instance (priority := 1100) : Module R (LeftDual R H M hS) :=
  Module.compHom (LeftDual R H M hS) (algebraMap R H)

/-- The inverse-antipode contragredient module is compatible with its base scalar action. -/
instance : IsScalarTower R H (LeftDual R H M hS) :=
  IsScalarTower.of_compHom R H (LeftDual R H M hS)

/-- The underlying `R`-linear identification with the native dual. -/
noncomputable def leftDualEquiv : LeftDual R H M hS ≃ₗ[R] Module.Dual R M :=
  let e : LeftDual R H M hS ≃+ Module.Dual R M := AddEquiv.refl _
  e.toLinearEquiv fun r φ =>
    LinearMap.congr_fun (((Algebra.lsmul R R M).hopfLeftDual hS).commutes r) φ

/-- An element of `H` acts on a functional by precomposition with the action of its inverse
antipode. -/
@[simp]
theorem leftDualEquiv_smul_apply (h : H) (φ : LeftDual R H M hS) (m : M) :
    leftDualEquiv R H M hS (h • φ) m = leftDualEquiv R H M hS φ (inverseAntipode hS h • m) :=
  (rfl)

/-- Two elements of the inverse-antipode contragredient agree if their underlying functionals agree
pointwise. -/
@[ext]
theorem LeftDual.ext {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [AddCommMonoid M] [Module R M]
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    [Module H M] [IsScalarTower R H M]
    {φ ψ : LeftDual R H M hS}
    (h : ∀ m, leftDualEquiv R H M hS φ m = leftDualEquiv R H M hS ψ m) : φ = ψ :=
  (leftDualEquiv R H M hS).injective (LinearMap.ext h)

/-- The inverse-antipode contragredient module is finite over the base when the native dual is. -/
instance [Module.Finite R (Module.Dual R M)] : Module.Finite R (LeftDual R H M hS) :=
  Module.Finite.equiv (leftDualEquiv R H M hS).symm

/-- The inverse-antipode contragredient is projective over the base when the native dual is. -/
instance [Module.Projective R (Module.Dual R M)] : Module.Projective R (LeftDual R H M hS) :=
  Module.Projective.of_equiv (leftDualEquiv R H M hS).symm

end Action

section Pivot

variable (R H M : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))

/-- The underlying linear equivalence `ψ ↦ (m ↦ ψ(g⁻¹ m))` of `unitLeftDualEquivDual`. -/
private noncomputable def unitLeftDualLinearEquiv (g : Hˣ) :
    LeftDual R H M hS ≃ₗ[R] Dual R H M :=
  .ofLinearMap
    ((dualEquiv R H M).symm.toLinearMap ∘ₗ (Algebra.lsmul R R M (↑g⁻¹ : H)).dualMap ∘ₗ
      (leftDualEquiv R H M hS).toLinearMap)
    ((leftDualEquiv R H M hS).symm.toLinearMap ∘ₗ (Algebra.lsmul R R M (g : H)).dualMap ∘ₗ
      (dualEquiv R H M).toLinearMap)
    (by ext φ m; simp [Algebra.lsmul_coe, smul_smul])
    (by ext ψ m; simp [Algebra.lsmul_coe, smul_smul])

private theorem dualEquiv_unitLeftDualLinearEquiv_apply (g : Hˣ) (ψ : LeftDual R H M hS)
    (m : M) :
    dualEquiv R H M (unitLeftDualLinearEquiv R H M hS g ψ) m =
      leftDualEquiv R H M hS ψ ((↑g⁻¹ : H) • m) := by
  simp [unitLeftDualLinearEquiv, Algebra.lsmul_coe]

private theorem leftDualEquiv_unitLeftDualLinearEquiv_symm_apply (g : Hˣ) (φ : Dual R H M)
    (m : M) :
    leftDualEquiv R H M hS ((unitLeftDualLinearEquiv R H M hS g).symm φ) m =
      dualEquiv R H M φ ((g : H) • m) := by
  simp [unitLeftDualLinearEquiv, Algebra.lsmul_coe]

/-- If the unit `g` implements the square of the antipode, `S²(a) = g a g⁻¹`, then
`S⁻¹(a) = g⁻¹ S(a) g`, and `ψ ↦ (m ↦ ψ(g⁻¹ m))` is an `H`-linear equivalence from the
inverse-antipode contragredient `LeftDual R H M hS` to the contragredient `Dual R H M`. Its inverse
is `φ ↦ (m ↦ φ(g m))`. -/
noncomputable def unitLeftDualEquivDual (g : Hˣ)
    (hg : ∀ a : H, HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = g * a * ↑g⁻¹) :
    LeftDual R H M hS ≃ₗ[H] Dual R H M :=
  { unitLeftDualLinearEquiv R H M hS g with
    map_smul' a ψ := by
      ext m
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
        RingHom.id_apply, dualEquiv_smul_apply, dualEquiv_unitLeftDualLinearEquiv_apply,
        leftDualEquiv_smul_apply, inverseAntipode_eq_of_antipode_antipode hS hg, smul_smul]
      simp [mul_assoc] }

/-- The comparison sends `ψ` to the functional `m ↦ ψ(g⁻¹ m)`. -/
@[simp]
theorem dualEquiv_unitLeftDualEquivDual_apply (g : Hˣ)
    (hg : ∀ a : H, HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = g * a * ↑g⁻¹)
    (ψ : LeftDual R H M hS) (m : M) :
    dualEquiv R H M (unitLeftDualEquivDual R H M hS g hg ψ) m =
      leftDualEquiv R H M hS ψ ((↑g⁻¹ : H) • m) :=
  dualEquiv_unitLeftDualLinearEquiv_apply R H M hS g ψ m

/-- The inverse comparison sends `φ` to the functional `m ↦ φ(g m)`. -/
@[simp]
theorem leftDualEquiv_unitLeftDualEquivDual_symm_apply (g : Hˣ)
    (hg : ∀ a : H, HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = g * a * ↑g⁻¹)
    (φ : Dual R H M) (m : M) :
    leftDualEquiv R H M hS ((unitLeftDualEquivDual R H M hS g hg).symm φ) m =
      dualEquiv R H M φ ((g : H) • m) :=
  leftDualEquiv_unitLeftDualLinearEquiv_symm_apply R H M hS g φ m

end Pivot

section Involutive

variable (R H M : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]

/-- When the antipode is involutive, `S⁻¹ = S`, so the inverse-antipode contragredient
`LeftDual R H M hinv.bijective` agrees `H`-linearly with the contragredient `Dual R H M` by the
identity of the underlying linear dual. This is `unitLeftDualEquivDual` for the unit `1`. -/
noncomputable def leftDualEquivDual
    (hinv : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    LeftDual R H M hinv.bijective ≃ₗ[H] Dual R H M :=
  unitLeftDualEquivDual R H M hinv.bijective 1 (by simp [hinv _])

/-- On underlying linear functionals, `leftDualEquivDual` is the identity. -/
@[simp]
theorem dualEquiv_leftDualEquivDual
    (hinv : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H))
    (φ : LeftDual R H M hinv.bijective) :
    dualEquiv R H M (leftDualEquivDual R H M hinv φ) =
      leftDualEquiv R H M hinv.bijective φ := by
  ext m
  simp [leftDualEquivDual]

/-- On underlying linear functionals, the inverse of `leftDualEquivDual` is the identity. -/
@[simp]
theorem leftDualEquiv_leftDualEquivDual_symm
    (hinv : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H)) (φ : Dual R H M) :
    leftDualEquiv R H M hinv.bijective ((leftDualEquivDual R H M hinv).symm φ) =
      dualEquiv R H M φ := by
  ext m
  simp [leftDualEquivDual]

end Involutive

section Evaluation

variable (R H M : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M]
  (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
  [Module H M] [IsScalarTower R H M] [Module.IsReflexive R M]

/-- Evaluation identifies a reflexive module with the antipode contragredient of its
inverse-antipode contragredient: `m` is sent to the functional `φ ↦ φ m`. -/
noncomputable def leftDualEvalEquiv : M ≃ₗ[H] Dual R H (LeftDual R H M hS) :=
  { (Module.evalEquiv R M).trans
      ((leftDualEquiv R H M hS).dualMap.trans (dualEquiv R H (LeftDual R H M hS)).symm) with
    map_smul' h m := by
      ext φ
      simp }

/-- The evaluation equivalence sends `m` to the functional `φ ↦ φ m`. -/
@[simp]
theorem dualEquiv_leftDualEvalEquiv_apply (m : M) (φ : LeftDual R H M hS) :
    dualEquiv R H (LeftDual R H M hS) (leftDualEvalEquiv R H M hS m) φ =
      leftDualEquiv R H M hS φ m := by
  simp [leftDualEvalEquiv]

end Evaluation

end TauCeti.BialgebraModule
