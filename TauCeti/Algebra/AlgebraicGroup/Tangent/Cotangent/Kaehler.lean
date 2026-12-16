/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Kähler differentials of a commutative Hopf algebra

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of the affine group
`G = Spec H`, and let `ω = I ⧸ I ^ 2` be its cotangent space at the identity, `I = ker ε`. Every
differential form on `G` is determined by its translates to the identity: the module of Kähler
differentials is free on the invariant differentials,
`Ω[H⁄R] ≅ H ⊗[R] ω`, as `H`-modules. In the language of schemes, `Ω¹_{G/S} ≅ f^* e^* Ω¹_{G/S}`
for the structure map `f : G → S` and the identity section `e`.

The comparison sends `d a` to `∑ a₍₁₎ ⊗ [a₍₂₎]`, where `[x]` is the class of `x - ε x` in `ω`.
In the other direction, the invariant differential attached to `x` is `∑ S(x₍₁₎) d x₍₂₎`, for the
antipode `S`; it depends only on the class of `x` in `ω`.

As a consequence, the Fitting ideals of `Ω[H⁄R]` over `H` are the extensions of those of `ω`
over `R`. For a finite locally free group `G = Spec H` this is Fargues's identity
`𝔇_{G/S} = f^* δ_G` between the Kähler different `𝔇_{G/S} = Fitt₀ Ω¹_{G/S}` and the pullback of
`δ_G = Fitt₀ ω_G`, the ideal whose valuation is the degree of `G`
(`AddValuation.groupSchemeDegree`).

## Main declarations

* `TauCeti.Bialgebra.comulCotangentDerivation`: for a commutative bialgebra, the derivation
  `a ↦ ∑ a₍₁₎ ⊗ [a₍₂₎]` with values in `A ⊗[R] ω`.
* `TauCeti.HopfAlgebra.invariantDifferential`: the invariant differential
  `x ↦ ∑ S(x₍₁₎) d x₍₂₎`.
* `TauCeti.HopfAlgebra.kaehlerDifferentialEquiv`: the `H`-linear equivalence
  `Ω[H⁄R] ≃ₗ[H] H ⊗[R] ω`.
* `TauCeti.HopfAlgebra.fittingIdeal_kaehlerDifferential`: `Fitt_k(Ω[H⁄R]) = Fitt_k(ω) H`.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), §2.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 11.
-/

public section

open TensorProduct _root_.Coalgebra

namespace TauCeti

namespace Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A]

/-- Over `A`, the counit of `A ⊗[R] A` sends `Δ a` back to `a`. -/
private theorem counit_comul_baseChange (a : A) :
    counit (R := A) (comul (R := R) a : A ⊗[R] A) = a := by
  have key (x : A ⊗[R] A) :
      counit (R := A) x = TensorProduct.rid R A (counit.lTensor A x) := by
    induction x with
    | tmul a b => simp [TensorProduct.counit_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp [hx, hy]
  simp [key, lTensor_counit_comul]

/-- The derivation `a ↦ ∑ a₍₁₎ ⊗ [a₍₂₎]` of a commutative bialgebra `A` with values in
`A ⊗[R] CotangentSpace R A`, where `[x]` is the class of `x - ε x`
(`TauCeti.Bialgebra.cotangentMap`). Geometrically, it records the differentials at the identity of
the translates of a function. -/
noncomputable def comulCotangentDerivation : Derivation R A (A ⊗[R] CotangentSpace R A) where
  toLinearMap := (cotangentMap R A).lTensor A ∘ₗ comul
  map_one_eq_zero' := by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  leibniz' a b := by
    have h := baseChange_cotangentMap_mul R A A (comul a) (comul b)
    rw [counit_comul_baseChange, counit_comul_baseChange, ← Bialgebra.comul_mul] at h
    exact h

variable {R A}

@[simp]
theorem comulCotangentDerivation_apply (a : A) :
    comulCotangentDerivation R A a = (cotangentMap R A).lTensor A (comul a) :=
  (rfl)

end Bialgebra

namespace HopfAlgebra

open _root_.TauCeti.Bialgebra (AugmentationIdeal CotangentSpace cotangentMap
  comulCotangentDerivation comulCotangentDerivation_apply)

variable (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The **invariant differential** `x ↦ ∑ S(x₍₁₎) d x₍₂₎` attached to a function `x` on the affine
group `Spec H`, where `S` is the antipode. It vanishes on constants and on the square of the
augmentation ideal (`TauCeti.HopfAlgebra.invariantDifferential_mul`), so it depends only on the
class of `x` in the cotangent space at the identity. -/
noncomputable def invariantDifferential : H →ₗ[R] Ω[H⁄R] :=
  TensorProduct.lift (Algebra.lsmul R R Ω[H⁄R]).toLinearMap ∘ₗ
    TensorProduct.map (HopfAlgebraStruct.antipode R) (KaehlerDifferential.D R H).toLinearMap ∘ₗ
      comul

variable {R H}

/-- The invariant differential computed from any representation `Δ x = ∑ xᵢ ⊗ yᵢ` of the
comultiplication: it is `∑ S(xᵢ) d yᵢ`. -/
theorem invariantDifferential_eq_sum {x : H} {ι : Type*} (𝓡 : Coalgebra.Repr R x ι) :
    invariantDifferential R H x =
      ∑ i ∈ 𝓡.index, HopfAlgebraStruct.antipode R (𝓡.left i) •
        KaehlerDifferential.D R H (𝓡.right i) := by
  simp [invariantDifferential, ← 𝓡.eq]

@[simp]
theorem invariantDifferential_one : invariantDifferential R H 1 = 0 := by
  simp [invariantDifferential, Algebra.TensorProduct.one_def]

@[simp]
theorem invariantDifferential_algebraMap (r : R) :
    invariantDifferential R H (algebraMap R H r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, invariantDifferential_one, smul_zero]

/-- The invariant differential satisfies the Leibniz rule with `H` acting through the counit:
`ω(xy) = ε(x) ω(y) + ε(y) ω(x)`. In particular it kills the square of the augmentation ideal. -/
theorem invariantDifferential_mul (x y : H) :
    invariantDifferential R H (x * y) =
      counit (R := R) x • invariantDifferential R H y +
        counit (R := R) y • invariantDifferential R H x := by
  let 𝓡x := Coalgebra.Repr.arbitrary R x
  let 𝓡y := Coalgebra.Repr.arbitrary R y
  have hxy : comul (R := R) (x * y) = ∑ i ∈ 𝓡x.index, ∑ j ∈ 𝓡y.index,
      (𝓡x.left i * 𝓡y.left j) ⊗ₜ[R] (𝓡x.right i * 𝓡y.right j) := by
    rw [Bialgebra.comul_mul, ← 𝓡x.eq, ← 𝓡y.eq, Finset.sum_mul_sum]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  -- Write `ε x = ∑ S(xᵢ) yᵢ` and `ε y` likewise, and compare term by term.
  rw [← algebraMap_smul H (counit (R := R) x), ← algebraMap_smul H (counit (R := R) y),
    ← _root_.HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit 𝓡x,
    ← _root_.HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit 𝓡y,
    invariantDifferential_eq_sum 𝓡x, invariantDifferential_eq_sum 𝓡y]
  simp only [invariantDifferential, LinearMap.comp_apply, hxy, map_sum, map_tmul, lift.tmul,
    AlgHom.toLinearMap_apply, Algebra.lsmul_coe, Derivation.coeFn_coe, Finset.sum_smul,
    Finset.smul_sum]
  conv_rhs => enter [1]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.HopfAlgebra.antipode_mul_distrib, Derivation.leibniz]
  module

variable (R H) in
/-- The invariant differential, descended to the cotangent space at the identity. -/
private noncomputable def cotangentInvariantDifferential : CotangentSpace R H →ₗ[R] Ω[H⁄R] :=
  Ideal.Cotangent.lift
    (invariantDifferential R H ∘ₗ (AugmentationIdeal R H).subtype.restrictScalars R)
    fun x y ↦ by
      have hx : counit (R := R) (x : H) = 0 := x.prop
      have hy : counit (R := R) (y : H) = 0 := y.prop
      simp [invariantDifferential_mul, hx, hy]

private theorem cotangentInvariantDifferential_cotangentMap (x : H) :
    cotangentInvariantDifferential R H (cotangentMap R H x) = invariantDifferential R H x := by
  rw [Bialgebra.cotangentMap_apply, cotangentInvariantDifferential,
    Ideal.Cotangent.lift_toCotangent]
  simp

/-- The invariant differential of `x` has coordinates `1 ⊗ [x]`. -/
private theorem liftKaehlerDifferential_comulCotangentDerivation_invariantDifferential (x : H) :
    (comulCotangentDerivation R H).liftKaehlerDifferential (invariantDifferential R H x) =
      1 ⊗ₜ cotangentMap R H x := by
  let 𝓡 := Coalgebra.Repr.arbitrary R x
  let Θ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] CotangentSpace R H :=
    TensorProduct.lift (Algebra.lsmul R R (H ⊗[R] CotangentSpace R H)).toLinearMap ∘ₗ
      TensorProduct.map (HopfAlgebraStruct.antipode R) ((cotangentMap R H).lTensor H)
  -- Apply `a ⊗ b ⊗ c ↦ S(a) b ⊗ [c]` to both sides of coassociativity.
  have h := congrArg Θ (Coalgebra.sum_tmul_tmul_eq 𝓡
    (fun i ↦ Coalgebra.Repr.arbitrary R (𝓡.left i))
    (fun i ↦ Coalgebra.Repr.arbitrary R (𝓡.right i)))
  simp only [Θ, map_sum, LinearMap.comp_apply, map_tmul, LinearMap.lTensor_tmul, lift.tmul,
    AlgHom.toLinearMap_apply, Algebra.lsmul_coe] at h
  rw [invariantDifferential_eq_sum 𝓡]
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    comulCotangentDerivation_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (h.symm.trans ?_)
  · rw [← (Coalgebra.Repr.arbitrary R (𝓡.right i)).eq, map_sum, Finset.smul_sum]
    simp only [LinearMap.lTensor_tmul]
  · simp only [smul_tmul', smul_eq_mul, ← sum_tmul,
      _root_.HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one,
      smul_tmul, ← tmul_sum, ← map_smul, ← map_sum, Coalgebra.sum_counit_smul]

/-- A differential `d b` is recovered from its coordinates `∑ b₍₁₎ ⊗ [b₍₂₎]` as
`∑ b₍₁₎ • ω(b₍₂₎)`, for the invariant differentials `ω`. -/
private theorem liftBaseChange_cotangentInvariantDifferential_comulCotangentDerivation (b : H) :
    (cotangentInvariantDifferential R H).liftBaseChange H (comulCotangentDerivation R H b) =
      KaehlerDifferential.D R H b := by
  let 𝓡 := Coalgebra.Repr.arbitrary R b
  let m : H ⊗[R] Ω[H⁄R] →ₗ[R] Ω[H⁄R] := TensorProduct.lift (Algebra.lsmul R R Ω[H⁄R]).toLinearMap
  let Θ : H ⊗[R] (H ⊗[R] H) →ₗ[R] Ω[H⁄R] :=
    m ∘ₗ (m ∘ₗ TensorProduct.map (HopfAlgebraStruct.antipode R)
      (KaehlerDifferential.D R H).toLinearMap).lTensor H
  -- Apply `a ⊗ b ⊗ c ↦ a S(b) d c` to both sides of coassociativity.
  have h := congrArg Θ (Coalgebra.sum_tmul_tmul_eq 𝓡
    (fun i ↦ Coalgebra.Repr.arbitrary R (𝓡.left i))
    (fun i ↦ Coalgebra.Repr.arbitrary R (𝓡.right i)))
  simp only [Θ, m, map_sum, LinearMap.comp_apply, map_tmul, LinearMap.lTensor_tmul, lift.tmul,
    AlgHom.toLinearMap_apply, Algebra.lsmul_coe, Derivation.coeFn_coe] at h
  rw [comulCotangentDerivation_apply, ← 𝓡.eq]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul,
    cotangentInvariantDifferential_cotangentMap]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (h.symm.trans ?_)
  · rw [invariantDifferential_eq_sum (Coalgebra.Repr.arbitrary R (𝓡.right i)), Finset.smul_sum]
  · simp only [smul_smul, ← Finset.sum_smul,
      _root_.HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit, algebraMap_smul]
    conv_rhs => rw [← Coalgebra.sum_counit_smul 𝓡]
    simp only [map_sum, Derivation.map_smul]

variable (R H) in
/-- **The Kähler differentials of a commutative Hopf algebra are free on the invariant
differentials.** For a commutative Hopf algebra `H` over `R`, the `H`-module `Ω[H⁄R]` is the base
change `H ⊗[R] ω` of the cotangent space `ω = I ⧸ I ^ 2` at the identity: in the language of
schemes, `Ω¹_{G/S} ≅ f^* e^* Ω¹_{G/S}` for `G = Spec H`. It sends `d b` to `∑ b₍₁₎ ⊗ [b₍₂₎]`
(`TauCeti.HopfAlgebra.kaehlerEquivTensorCotangentSpace_D`), and its inverse sends `1 ⊗ [x]` to the
invariant differential `∑ S(x₍₁₎) d x₍₂₎`
(`TauCeti.HopfAlgebra.kaehlerEquivTensorCotangentSpace_symm_tmul`). No finiteness or flatness is
needed. -/
noncomputable def kaehlerEquivTensorCotangentSpace : Ω[H⁄R] ≃ₗ[H] H ⊗[R] CotangentSpace R H :=
  LinearEquiv.ofLinearMap (comulCotangentDerivation R H).liftKaehlerDifferential
    ((cotangentInvariantDifferential R H).liftBaseChange H)
    (by
      refine TensorProduct.AlgebraTensorModule.ext fun h c ↦ ?_
      obtain ⟨x, rfl⟩ := Bialgebra.cotangentMap_surjective R H c
      simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, LinearMap.id_apply,
        cotangentInvariantDifferential_cotangentMap, map_smul]
      rw [liftKaehlerDifferential_comulCotangentDerivation_invariantDifferential, smul_tmul',
        smul_eq_mul, mul_one])
    (by
      ext b
      simpa using liftBaseChange_cotangentInvariantDifferential_comulCotangentDerivation b)

/-- The comparison sends `d b` to `∑ b₍₁₎ ⊗ [b₍₂₎]`. -/
@[simp]
theorem kaehlerEquivTensorCotangentSpace_D (b : H) :
    kaehlerEquivTensorCotangentSpace R H (KaehlerDifferential.D R H b) =
      (cotangentMap R H).lTensor H (comul b) := by
  simp [kaehlerEquivTensorCotangentSpace]

/-- The inverse comparison sends `h ⊗ [x]` to `h` times the invariant differential of `x`. -/
@[simp]
theorem kaehlerEquivTensorCotangentSpace_symm_tmul (h x : H) :
    (kaehlerEquivTensorCotangentSpace R H).symm (h ⊗ₜ cotangentMap R H x) =
      h • invariantDifferential R H x := by
  simp [kaehlerEquivTensorCotangentSpace, cotangentInvariantDifferential_cotangentMap]

/-- The invariant differential of `x` corresponds to `1 ⊗ [x]`. -/
@[simp]
theorem kaehlerEquivTensorCotangentSpace_invariantDifferential (x : H) :
    kaehlerEquivTensorCotangentSpace R H (invariantDifferential R H x) =
      1 ⊗ₜ cotangentMap R H x := by
  rw [← one_smul H (invariantDifferential R H x), ← kaehlerEquivTensorCotangentSpace_symm_tmul,
    LinearEquiv.apply_symm_apply]

/-- If the cotangent space at the identity is finite over `R`, the Kähler differentials are
finite over `H`. -/
instance [Module.Finite R (CotangentSpace R H)] : Module.Finite H Ω[H⁄R] :=
  Module.Finite.equiv (kaehlerEquivTensorCotangentSpace R H).symm

variable (R H) in
/-- **The Fitting ideals of the Kähler differentials of a Hopf algebra.** If the cotangent space
`ω` at the identity is finite over `R`, then `Fitt_k(Ω[H⁄R]) = Fitt_k(ω) H`. For the coordinate
ring of a finite locally free group `G` and `k = 0` this is Fargues's identity `𝔇_{G/S} = f^* δ_G`
between the zeroth Fitting ideal of `Ω¹_{G/S}` and the pullback of `δ_G = Fitt₀ ω_G`. -/
theorem fittingIdeal_kaehlerDifferential [Module.Finite R (CotangentSpace R H)] (k : ℕ) :
    fittingIdeal H Ω[H⁄R] k = (fittingIdeal R (CotangentSpace R H) k).map (algebraMap R H) := by
  rw [fittingIdeal_congr (kaehlerEquivTensorCotangentSpace R H), fittingIdeal_baseChange]

end HopfAlgebra

end TauCeti
