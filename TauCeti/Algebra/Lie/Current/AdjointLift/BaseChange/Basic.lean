/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.Basic
public import TauCeti.Algebra.Category.CommAlgCat.PowerSeries
public import TauCeti.Algebra.Lie.Current.BaseChange.Basic

/-!
# Loops with coefficients in an algebra acting on the currents

Let `G` be an affine group over a commutative ring `R` with commutative coordinate Hopf algebra `H`
and finite projective cotangent space, let `𝔤` be its Lie algebra, and let `S` be a commutative
`R`-algebra. A loop with coefficients in `S`, a point `g ∈ G(S((t)))`, acts on
`S((t)) ⊗[R] 𝔤` by its adjoint action (`Derivation.adjointLieAut`). Cancelling the base change
identifies this Lie algebra with the formal currents `S((t)) ⊗[S] (S ⊗[R] 𝔤)` over `S`
(`TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange`), and this file reads the action there:

* the adjoint action is a homomorphism from `G(S((t)))` to the `S`-linear Lie automorphisms of the
  currents over `S` (`TauCeti.CurrentAlgebra.baseChangeLoopAdjoint`), and it shifts orders by a
  bounded amount
  (`TauCeti.CurrentAlgebra.exists_forall_baseChangeLoopAdjoint_mem_orderSubmodule`);
* the logarithmic derivative `dlog g = (dg/dt) g⁻¹` is a current over `S`
  (`TauCeti.CurrentAlgebra.baseChangeLoopLogDeriv`), a crossed homomorphism satisfying the
  Maurer–Cartan equation
  (`TauCeti.CurrentAlgebra.vectorFieldDerivation_one_baseChangeLoopAdjoint`);
* the loops preserving a form `Φ` on `𝔤` thus form a Maurer–Cartan action for its extension to
  `S ⊗[R] 𝔤` (`TauCeti.CurrentAlgebra.baseChangeLoopMaurerCartanAction`), so that they act on the
  residue central extension over `S` and on its enveloping algebras. They form a group functor in
  `S` (`TauCeti.CurrentAlgebra.loopStabilizerFunctor`).

Both the adjoint action and the logarithmic derivative are natural in `S`, and for a loop over `R`
they are the coefficient extensions of `TauCeti.CurrentAlgebra.loopAdjoint` and
`TauCeti.CurrentAlgebra.loopLogDeriv`. No finiteness of `S` over `R` is needed.

This is not the theory of `TauCeti.Algebra.Lie.Current.AdjointLift.Basic` over the base ring `S`:
that theory concerns a Hopf algebra over `S` and the dual of its cotangent space, not `S ⊗[R] 𝔤`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped CategoryTheory LaurentSeries TensorProduct
open TauCeti.LieAlgebra.ExtendScalars (cancelBaseChange)
open WithConv

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable (R H S : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [CommRing S] [Algebra R S]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "C" => currentAlgebra S (S ⊗[R] 𝔤)
local notation "κ" => cancelBaseChange R S S⸨X⸩ 𝔤

/-! ### The adjoint action and the logarithmic derivative -/

/-- **The adjoint action of loops with coefficients in `S`**: the adjoint action
`Derivation.adjointLieAut` of `G(S⸨t⸩)` on `S⸨t⸩ ⊗[R] 𝔤`, as an action on the currents
`S⸨t⸩ ⊗[S] (S ⊗[R] 𝔤)` over `S`. -/
def baseChangeLoopAdjoint : WithConv (H →ₐ[R] S⸨X⸩) →* (C ≃ₗ⁅S⁆ C) :=
  (LieEquiv.restrictScalarsHom S S⸨X⸩ C).comp
    ((LieEquiv.conj (κ).symm).toMonoidHom.comp (Derivation.adjointLieAut R H S⸨X⸩))

/-- **The logarithmic derivative** `dlog g = (dg/dt) g⁻¹` of a loop with coefficients in `S`, the
derivative `Derivation.scalarExtensionLogDeriv` along `d/dt`, as a current over `S`. -/
def baseChangeLoopLogDeriv (g : WithConv (H →ₐ[R] S⸨X⸩)) : C :=
  (κ).symm ((relativeLaurentSeriesDerivation R S).scalarExtensionLogDeriv g)

variable {R H S}

/-- The adjoint action of a loop, on the currents seen as elements of `S⸨t⸩ ⊗[R] 𝔤`. -/
@[simp]
theorem cancelBaseChange_baseChangeLoopAdjoint (g : WithConv (H →ₐ[R] S⸨X⸩)) (u : C) :
    κ (baseChangeLoopAdjoint R H S g u) = Derivation.adjointLieAut R H S⸨X⸩ g (κ u) := by
  simp [baseChangeLoopAdjoint]

/-- The logarithmic derivative of a loop, as an element of `S⸨t⸩ ⊗[R] 𝔤`. -/
@[simp]
theorem cancelBaseChange_baseChangeLoopLogDeriv (g : WithConv (H →ₐ[R] S⸨X⸩)) :
    κ (baseChangeLoopLogDeriv R H S g) =
      (relativeLaurentSeriesDerivation R S).scalarExtensionLogDeriv g :=
  LieEquiv.apply_symm_apply _ _

/-- The identity loop has zero logarithmic derivative. -/
@[simp]
theorem baseChangeLoopLogDeriv_one : baseChangeLoopLogDeriv R H S 1 = 0 := by
  rw [baseChangeLoopLogDeriv, Derivation.scalarExtensionLogDeriv_one, map_zero]

/-- The logarithmic derivative is a crossed homomorphism for the adjoint action:
`dlog (g h) = dlog g + Ad g (dlog h)`. -/
theorem baseChangeLoopLogDeriv_mul (g h : WithConv (H →ₐ[R] S⸨X⸩)) :
    baseChangeLoopLogDeriv R H S (g * h) = baseChangeLoopLogDeriv R H S g +
      baseChangeLoopAdjoint R H S g (baseChangeLoopLogDeriv R H S h) :=
  (κ).injective <| by simp [Derivation.scalarExtensionLogDeriv_mul]

/-- The logarithmic derivative of an inverse: `dlog g⁻¹ = -Ad g⁻¹ (dlog g)`. -/
theorem baseChangeLoopLogDeriv_inv (g : WithConv (H →ₐ[R] S⸨X⸩)) :
    baseChangeLoopLogDeriv R H S g⁻¹ =
      -baseChangeLoopAdjoint R H S g⁻¹ (baseChangeLoopLogDeriv R H S g) :=
  (κ).injective <| by
    simp only [LieEquiv.coe_toLieHom, map_neg, cancelBaseChange_baseChangeLoopLogDeriv,
      cancelBaseChange_baseChangeLoopAdjoint, Derivation.scalarExtensionLogDeriv_inv]

/-- **The Maurer–Cartan equation** for the adjoint action of a loop with coefficients in `S`:
`d/dt (Ad g u) = Ad g (d/dt u) + ⁅dlog g, Ad g u⁆`. -/
theorem vectorFieldDerivation_one_baseChangeLoopAdjoint (g : WithConv (H →ₐ[R] S⸨X⸩)) (u : C) :
    vectorFieldDerivation S (S ⊗[R] 𝔤) 1 (baseChangeLoopAdjoint R H S g u) =
      baseChangeLoopAdjoint R H S g (vectorFieldDerivation S (S ⊗[R] 𝔤) 1 u) +
        ⁅baseChangeLoopLogDeriv R H S g, baseChangeLoopAdjoint R H S g u⁆ :=
  (κ).injective <| by
    simp only [LieEquiv.coe_toLieHom, cancelBaseChange_vectorFieldDerivation_one,
      cancelBaseChange_baseChangeLoopAdjoint,
      cancelBaseChange_baseChangeLoopLogDeriv, map_add, LieEquiv.map_lie,
      Derivation.rTensor_derivation_adjointLieAut]

/-- The adjoint action of a loop with coefficients in `S` is linear over `S⸨t⸩`. -/
theorem baseChangeLoopAdjoint_smul (g : WithConv (H →ₐ[R] S⸨X⸩)) (f : S⸨X⸩) (u : C) :
    baseChangeLoopAdjoint R H S g (f • u) = f • baseChangeLoopAdjoint R H S g u :=
  (κ).injective <| by simp

/-- The adjoint action of a loop with coefficients in `S` shifts orders by a bounded amount: for one
integer `M`, it carries the currents of order at least `N` to currents of order at least `M + N`,
for every `N`. -/
theorem exists_forall_baseChangeLoopAdjoint_mem_orderSubmodule (g : WithConv (H →ₐ[R] S⸨X⸩)) :
    ∃ M : ℤ, ∀ N : ℤ, ∀ u ∈ orderSubmodule S (S ⊗[R] 𝔤) N,
      baseChangeLoopAdjoint R H S g u ∈ orderSubmodule S (S ⊗[R] 𝔤) (M + N) :=
  exists_forall_map_mem_orderSubmodule
    { toFun := baseChangeLoopAdjoint R H S g
      map_add' := map_add _
      map_smul' := baseChangeLoopAdjoint_smul g }

/-! ### Loops preserving a form -/

variable (S) in
/-- **Loops with coefficients in `S` form a Maurer–Cartan action.** The loops `g ∈ G(S⸨t⸩)` whose
adjoint action preserves the `S⸨t⸩`-bilinear extension of `Φ` act on the currents over `S` by the
Maurer–Cartan action `(Ad, dlog)`, for the extension of `Φ` to `S ⊗[R] 𝔤`. -/
def baseChangeLoopMaurerCartanAction
    (Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))) :
    MaurerCartanAction (Derivation.adjointFormStabilizer S⸨X⸩ Φ) (Φ.baseChange S) where
  toMonoidHom := (baseChangeLoopAdjoint R H S).comp (Subgroup.subtype _)
  logDeriv g := baseChangeLoopLogDeriv R H S g
  logDeriv_mul g h := baseChangeLoopLogDeriv_mul (g : WithConv (H →ₐ[R] S⸨X⸩)) h
  isMaurerCartanPair g :=
    { residueProductPairing_map_map u v := by
        have hg := Derivation.mem_adjointFormStabilizer_iff.1 g.property (κ u) (κ v)
        simpa [residueProductPairing_baseChange] using congrArg (HahnSeries.coeff · (-1)) hg
      vectorFieldDerivation_one_apply :=
        vectorFieldDerivation_one_baseChangeLoopAdjoint (g : WithConv (H →ₐ[R] S⸨X⸩)) }
  exists_forall_mem_orderSubmodule g :=
    exists_forall_baseChangeLoopAdjoint_mem_orderSubmodule (g : WithConv (H →ₐ[R] S⸨X⸩))

/-- The action of a loop on the currents over `S` is its adjoint action. -/
@[simp]
theorem baseChangeLoopMaurerCartanAction_toMonoidHom_apply {Φ : LinearMap.BilinForm R 𝔤}
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    (baseChangeLoopMaurerCartanAction S Φ).toMonoidHom g = baseChangeLoopAdjoint R H S g :=
  (rfl)

/-- The crossed homomorphism of the action of loops on the currents over `S` is the logarithmic
derivative. -/
@[simp]
theorem baseChangeLoopMaurerCartanAction_logDeriv {Φ : LinearMap.BilinForm R 𝔤}
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    (baseChangeLoopMaurerCartanAction S Φ).logDeriv g = baseChangeLoopLogDeriv R H S g :=
  (rfl)

/-! ### Change of coefficients -/

/-- **A loop over `R` acts on the coefficient extension of a current by its adjoint action over
`R`.** -/
theorem baseChangeLoopAdjoint_mapValue_baseChangeHom_tmul (g : WithConv (H →ₐ[R] R⸨X⸩)) (s : S)
    (u : currentAlgebra R 𝔤) :
    baseChangeLoopAdjoint R H S (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId R S)) g)
        (baseChangeHom R S 𝔤 (s ⊗ₜ u)) =
      baseChangeHom R S 𝔤 (s ⊗ₜ loopAdjoint R H g u) := by
  rw [TensorProduct.tmul_eq_smul_one_tmul s u,
    TensorProduct.tmul_eq_smul_one_tmul s (loopAdjoint _ _ _ _), map_smul, map_smul, map_smul]
  congr 1
  apply (κ).injective
  simp only [LieEquiv.coe_toLieHom, cancelBaseChange_baseChangeLoopAdjoint,
    cancelBaseChange_baseChangeHom_one_tmul, loopAdjoint_apply, Derivation.rTensor_adjointLieAut]

/-- The logarithmic derivative of a loop over `R`, seen over `S`, is the coefficient extension of
its logarithmic derivative over `R`. -/
theorem baseChangeLoopLogDeriv_mapValue (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    baseChangeLoopLogDeriv R H S (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId R S)) g) =
      baseChangeHom R S 𝔤 (1 ⊗ₜ loopLogDeriv R H g) := by
  apply (κ).injective
  simp only [LieEquiv.coe_toLieHom, cancelBaseChange_baseChangeLoopLogDeriv,
    cancelBaseChange_baseChangeHom_one_tmul, loopLogDeriv_def]
  exact (Derivation.rTensor_scalarExtensionLogDeriv _ _ _
    (relativeLaurentSeriesDerivation_mapAlgHom _) g).symm

/-- **Naturality of the adjoint action in the coefficients.** If the adjoint action of a loop `g`
over `S` carries the coefficient extension of `z` to that of `w`, then, for a map `φ : S → T` of
`R`-algebras, the image of `g` over `T` carries the coefficient extension of the image of `z` to
that of the image of `w`. -/
theorem baseChangeLoopAdjoint_mapValue_baseChangeHom_rTensor {T : Type*} [CommRing T] [Algebra R T]
    (φ : S →ₐ[R] T) {g : WithConv (H →ₐ[R] S⸨X⸩)} {z w : S ⊗[R] currentAlgebra R 𝔤}
    (h : baseChangeLoopAdjoint R H S g (baseChangeHom R S 𝔤 z) = baseChangeHom R S 𝔤 w) :
    baseChangeLoopAdjoint R H T (AlgHom.mapValue (HahnSeries.mapAlgHom φ) g)
        (baseChangeHom R T 𝔤 (φ.toLinearMap.rTensor _ z)) =
      baseChangeHom R T 𝔤 (φ.toLinearMap.rTensor _ w) := by
  apply (cancelBaseChange R T T⸨X⸩ 𝔤).injective
  simp only [LieEquiv.coe_toLieHom, cancelBaseChange_baseChangeLoopAdjoint,
    cancelBaseChange_baseChangeHom_rTensor, ← Derivation.rTensor_adjointLieAut, ← h]

/-- Naturality of the logarithmic derivative in the coefficients, on `S⸨t⸩ ⊗[R] 𝔤`. -/
theorem cancelBaseChange_baseChangeLoopLogDeriv_mapValue {T : Type*} [CommRing T] [Algebra R T]
    (φ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] S⸨X⸩)) :
    cancelBaseChange R T T⸨X⸩ 𝔤
        (baseChangeLoopLogDeriv R H T (AlgHom.mapValue (HahnSeries.mapAlgHom φ) g)) =
      (HahnSeries.mapAlgHom φ).toLinearMap.rTensor 𝔤 (κ (baseChangeLoopLogDeriv R H S g)) := by
  rw [cancelBaseChange_baseChangeLoopLogDeriv, cancelBaseChange_baseChangeLoopLogDeriv]
  exact (Derivation.rTensor_scalarExtensionLogDeriv _ _ _
    (relativeLaurentSeriesDerivation_mapAlgHom _) g).symm

/-- **Naturality of the central correction in the coefficients**:
`Res Φ(dlog φ(g), Ad φ(g) φ(z)) = φ(Res Φ(dlog g, Ad g z))` for the extensions of a current `z`. -/
theorem residueProductPairing_baseChangeLoopLogDeriv_mapValue {T : Type*} [CommRing T]
    [Algebra R T] (φ : S →ₐ[R] T) (Φ : LinearMap.BilinForm R 𝔤) (g : WithConv (H →ₐ[R] S⸨X⸩))
    (z : S ⊗[R] currentAlgebra R 𝔤) :
    residueProductPairing T (T ⊗[R] 𝔤) (Φ.baseChange T)
        (baseChangeLoopLogDeriv R H T (AlgHom.mapValue (HahnSeries.mapAlgHom φ) g))
        (baseChangeLoopAdjoint R H T (AlgHom.mapValue (HahnSeries.mapAlgHom φ) g)
          (baseChangeHom R T 𝔤 (φ.toLinearMap.rTensor _ z))) =
      φ (residueProductPairing S (S ⊗[R] 𝔤) (Φ.baseChange S) (baseChangeLoopLogDeriv R H S g)
        (baseChangeLoopAdjoint R H S g (baseChangeHom R S 𝔤 z))) := by
  rw [residueProductPairing_baseChange, residueProductPairing_baseChange,
    cancelBaseChange_baseChangeLoopLogDeriv_mapValue, cancelBaseChange_baseChangeLoopAdjoint,
    cancelBaseChange_baseChangeHom_rTensor, ← Derivation.rTensor_adjointLieAut,
    LinearMap.BilinForm.baseChange_rTensor_rTensor, HahnSeries.coeff_mapAlgHom,
    cancelBaseChange_baseChangeLoopAdjoint]

/-! ### The group functor of the loops preserving a form -/

/-- The group functor `S ↦ G(S((t)))_Φ` of the loops preserving `Φ`, on commutative
`R`-algebras `S`. -/
abbrev loopStabilizerFunctor (Φ : LinearMap.BilinForm R 𝔤) : CommAlgCat R ⥤ GrpCat :=
  CommAlgCat.laurentSeries R ⋙ Derivation.adjointFormStabilizerFunctor Φ

/-- The group functor of the loops preserving `Φ` acts on arrows by change of coefficients. -/
theorem loopStabilizerFunctor_map (Φ : LinearMap.BilinForm R 𝔤) {S T : CommAlgCat R} (f : S ⟶ T) :
    (loopStabilizerFunctor Φ).map f =
      GrpCat.ofHom (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom f.hom)) := by
  rw [CategoryTheory.Functor.comp_map, Derivation.adjointFormStabilizerFunctor_map,
    CommAlgCat.laurentSeries_map_hom]

end TauCeti.CurrentAlgebra
