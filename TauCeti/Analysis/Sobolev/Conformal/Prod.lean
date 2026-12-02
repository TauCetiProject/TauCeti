/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Map
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.MeasureTheory.Function.Lp.ProdLp

/-!
# Direct sums of conformal Sobolev spaces and of first-order operators

Let `U ⊆ ℝ × ℝ` carry a conformal weight `ρ`. This file shows that the Sobolev space
`W^{1,2}_0(U, V)` of `TauCeti.ConformalSobolev.H1` turns a Euclidean direct sum
`WithLp 2 (V₁ × V₂)` of targets into a product of Sobolev spaces. First-order operators with
block-diagonal coefficients then split into their blocks, so that their Fredholm property and
their index are those of the blocks.

* **Direct sums.** The maps induced (`TauCeti.ConformalSobolev.mapH1`) by the projections
  `WithLp.fstL`, `WithLp.sndL` and the inclusions `WithLp.inlL2`, `WithLp.inrL2` of
  `WithLp 2 (V₁ × V₂)` make `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` the product of
  `W^{1,2}_0(U, V₁)` and `W^{1,2}_0(U, V₂)` (`TauCeti.ConformalSobolev.withLpProdEquiv`), just as
  `MeasureTheory.Lp.withLpProdEquiv` splits `L²(U, WithLp 2 (W₁ × W₂))`.
* **Block-diagonal operators.** If a coefficient field `M` on the jets of `WithLp 2 (V₁ × V₂)`
  with values in `WithLp 2 (W₁ × W₂)` acts as `M₁` on the jets of the first factor and as `M₂` on
  those of the second, the realization `TauCeti.jetOperator M` on `W^{1,2}_0` is conjugate to the
  product of the realizations of `M₁` and `M₂`
  (`TauCeti.ConformalSobolev.withLpProdEquiv_comp_jetOperator_comp_subtypeL`). Hence it is
  Fredholm exactly when both blocks are
  (`TauCeti.ConformalSobolev.isFredholm_jetOperator_comp_subtypeL_iff_of_withLpProd`), and then its
  index is the sum of their indices
  (`TauCeti.ConformalSobolev.index_jetOperator_comp_subtypeL_of_withLpProd`).

This is the direct-sum axiom of the index of Cauchy–Riemann type operators: it reduces the
computation of the index of an operator that splits into blocks to that of its blocks.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, Appendix C.1, on the axioms of the index of real Cauchy–Riemann
  operators, among them additivity under direct sums.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-! ### Euclidean direct sums of targets -/

section WithLpProd

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂]

variable (U ρ V₁ V₂) in
/-- **`W^{1,2}_0` of a Euclidean direct sum is the product.** The maps of
`TauCeti.ConformalSobolev.mapH1` induced by the two projections of `WithLp 2 (V₁ × V₂)` form a
continuous linear equivalence of `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` with
`W^{1,2}_0(U, V₁) × W^{1,2}_0(U, V₂)`, whose inverse is induced by the two inclusions. -/
def withLpProdEquiv : H1 (WithLp 2 (V₁ × V₂)) U ρ ≃L[ℝ] H1 V₁ U ρ × H1 V₂ U ρ :=
  .ofContinuousLinearMap ((mapH1 U ρ (WithLp.fstL 2 ℝ V₁ V₂)).prod
      (mapH1 U ρ (WithLp.sndL 2 ℝ V₁ V₂)))
    ((mapH1 U ρ (WithLp.inlL2 ℝ V₁ V₂)).coprod (mapH1 U ρ (WithLp.inrL2 ℝ V₁ V₂)))
    (ContinuousLinearMap.ext fun y ↦ by simp [ContinuousLinearMap.one_def])
    (ContinuousLinearMap.ext fun x ↦ by
      simpa [ContinuousLinearMap.one_def, mapH1_add] using
        congr(mapH1 U ρ $(WithLp.inlL2_comp_fstL_add_inrL2_comp_sndL ℝ V₁ V₂) x))

/-- The splitting of `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` is given by the maps induced by the two
projections. -/
@[simp]
theorem withLpProdEquiv_apply (x : H1 (WithLp 2 (V₁ × V₂)) U ρ) :
    withLpProdEquiv U ρ V₁ V₂ x =
      (mapH1 U ρ (WithLp.fstL 2 ℝ V₁ V₂) x, mapH1 U ρ (WithLp.sndL 2 ℝ V₁ V₂) x) :=
  (rfl)

/-- The inverse of the splitting of `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` adds the images of the two
components under the maps induced by the two inclusions. -/
@[simp]
theorem withLpProdEquiv_symm_apply (y : H1 V₁ U ρ × H1 V₂ U ρ) :
    (withLpProdEquiv U ρ V₁ V₂).symm y =
      mapH1 U ρ (WithLp.inlL2 ℝ V₁ V₂) y.1 + mapH1 U ρ (WithLp.inrL2 ℝ V₁ V₂) y.2 :=
  (rfl)

/-- The first component of the splitting of `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` takes the first
component of each entry of a jet. -/
theorem coeFn_withLpProdEquiv_fst (x : H1 (WithLp 2 (V₁ × V₂)) U ρ) :
    ((withLpProdEquiv U ρ V₁ V₂ x).1 : Lp (V₁ × V₁ × V₁) 2 (volume.restrict U))
      =ᵐ[volume.restrict U]
      fun z ↦ jetMap (WithLp.fstL 2 ℝ V₁ V₂)
        ((x : Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2
          (volume.restrict U)) z) :=
  coeFn_mapH1 _ x

/-- The second component of the splitting of `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` takes the
second component of each entry of a jet. -/
theorem coeFn_withLpProdEquiv_snd (x : H1 (WithLp 2 (V₁ × V₂)) U ρ) :
    ((withLpProdEquiv U ρ V₁ V₂ x).2 : Lp (V₂ × V₂ × V₂) 2 (volume.restrict U))
      =ᵐ[volume.restrict U]
      fun z ↦ jetMap (WithLp.sndL 2 ℝ V₁ V₂)
        ((x : Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2
          (volume.restrict U)) z) :=
  coeFn_mapH1 _ x

/-! ### Block-diagonal first-order operators -/

variable {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂]
  [NormedSpace ℝ W₂]
variable {M : ℝ × ℝ → WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) →L[ℝ]
    WithLp 2 (W₁ × W₂)}
  {M₁ : ℝ × ℝ → V₁ × V₁ × V₁ →L[ℝ] W₁} {M₂ : ℝ × ℝ → V₂ × V₂ × V₂ →L[ℝ] W₂}

/-- A block-diagonal coefficient field with essentially bounded blocks is essentially bounded. -/
private theorem memLp_top_of_withLpProd (hM₁ : MemLp M₁ ∞ (volume.restrict U))
    (hM₂ : MemLp M₂ ∞ (volume.restrict U))
    (hM : ∀ᵐ z ∂(volume.restrict U), ∀ v, M z v = WithLp.toLp 2
      (M₁ z (jetMap (WithLp.fstL 2 ℝ V₁ V₂) v), M₂ z (jetMap (WithLp.sndL 2 ℝ V₁ V₂) v))) :
    MemLp M ∞ (volume.restrict U) := by
  -- The block `Mᵢ z` enters `M z` through the bounded linear map `A ↦ ιᵢ ∘ A ∘ πᵢ`.
  let Φ₁ := (ContinuousLinearMap.compL ℝ _ _ _ (WithLp.inlL2 ℝ W₁ W₂)).comp
    ((ContinuousLinearMap.compL ℝ _ _ W₁).flip (jetMap (WithLp.fstL 2 ℝ V₁ V₂)))
  let Φ₂ := (ContinuousLinearMap.compL ℝ _ _ _ (WithLp.inrL2 ℝ W₁ W₂)).comp
    ((ContinuousLinearMap.compL ℝ _ _ W₂).flip (jetMap (WithLp.sndL 2 ℝ V₁ V₂)))
  refine ((Φ₁.comp_memLp' hM₁).add (Φ₂.comp_memLp' hM₂)).ae_eq ?_
  filter_upwards [hM] with z hz
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [Φ₁, Φ₂, hz, WithLp.ext_iff]

/-- **Block-diagonal first-order operators split.** Let `M` be a coefficient field on the jets of
`WithLp 2 (V₁ × V₂)` that acts, almost everywhere on `U`, as `M₁` on the first components of a jet
and as `M₂` on the second components, with essentially bounded blocks. Then the splittings of
`W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` (`TauCeti.ConformalSobolev.withLpProdEquiv`) and of
`L²(U, WithLp 2 (W₁ × W₂))` (`MeasureTheory.Lp.withLpProdEquiv`) conjugate the realization of `M`
on `W^{1,2}_0` to the product of the realizations of `M₁` and `M₂`. -/
theorem withLpProdEquiv_comp_jetOperator_comp_subtypeL (hM₁ : MemLp M₁ ∞ (volume.restrict U))
    (hM₂ : MemLp M₂ ∞ (volume.restrict U))
    (hM : ∀ᵐ z ∂(volume.restrict U), ∀ v, M z v = WithLp.toLp 2
      (M₁ z (jetMap (WithLp.fstL 2 ℝ V₁ V₂) v), M₂ z (jetMap (WithLp.sndL 2 ℝ V₁ V₂) v))) :
    ((Lp.withLpProdEquiv (E := W₁) (F := W₂) (p := 2) ℝ 2 (volume.restrict U) :
        Lp (WithLp 2 (W₁ × W₂)) 2 (volume.restrict U) ≃L[ℝ]
          Lp W₁ 2 (volume.restrict U) × Lp W₂ 2 (volume.restrict U)) :
        Lp (WithLp 2 (W₁ × W₂)) 2 (volume.restrict U) →L[ℝ]
          Lp W₁ 2 (volume.restrict U) × Lp W₂ 2 (volume.restrict U)).comp
      ((jetOperator 2 (volume.restrict U) M).comp (H1 (WithLp 2 (V₁ × V₂)) U ρ).subtypeL) =
    (((jetOperator 2 (volume.restrict U) M₁).comp (H1 V₁ U ρ).subtypeL).prodMap
        ((jetOperator 2 (volume.restrict U) M₂).comp (H1 V₂ U ρ).subtypeL)).comp
      (withLpProdEquiv U ρ V₁ V₂ : H1 (WithLp 2 (V₁ × V₂)) U ρ →L[ℝ] H1 V₁ U ρ × H1 V₂ U ρ) := by
  have hMb := memLp_top_of_withLpProd hM₁ hM₂ hM
  refine ContinuousLinearMap.ext fun x ↦ Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [Lp.coeFn_withLpProdEquiv_fst (𝕜 := ℝ)
        (jetOperator 2 (volume.restrict U) M (x : Lp _ 2 (volume.restrict U))),
      coeFn_jetOperator hMb (x : Lp _ 2 (volume.restrict U)),
      coeFn_jetOperator hM₁ ((withLpProdEquiv U ρ V₁ V₂ x).1 : Lp _ 2 (volume.restrict U)),
      coeFn_withLpProdEquiv_fst x, hM] with z h₁ h₂ h₃ h₄ h₅
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_fst,
      Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe]
    rw [h₁, h₂, h₃, h₄, h₅, WithLp.toLp_fst]
  · filter_upwards [Lp.coeFn_withLpProdEquiv_snd (𝕜 := ℝ)
        (jetOperator 2 (volume.restrict U) M (x : Lp _ 2 (volume.restrict U))),
      coeFn_jetOperator hMb (x : Lp _ 2 (volume.restrict U)),
      coeFn_jetOperator hM₂ ((withLpProdEquiv U ρ V₁ V₂ x).2 : Lp _ 2 (volume.restrict U)),
      coeFn_withLpProdEquiv_snd x, hM] with z h₁ h₂ h₃ h₄ h₅
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_snd,
      Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe]
    rw [h₁, h₂, h₃, h₄, h₅, WithLp.toLp_snd]

/-- **Fredholm property of a block-diagonal first-order operator.** The realization on
`W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` of a block-diagonal coefficient field with essentially bounded
blocks `M₁`, `M₂` is Fredholm exactly when the realizations of both blocks are. -/
theorem isFredholm_jetOperator_comp_subtypeL_iff_of_withLpProd
    (hM₁ : MemLp M₁ ∞ (volume.restrict U)) (hM₂ : MemLp M₂ ∞ (volume.restrict U))
    (hM : ∀ᵐ z ∂(volume.restrict U), ∀ v, M z v = WithLp.toLp 2
      (M₁ z (jetMap (WithLp.fstL 2 ℝ V₁ V₂) v), M₂ z (jetMap (WithLp.sndL 2 ℝ V₁ V₂) v))) :
    ((jetOperator 2 (volume.restrict U) M).comp
        (H1 (WithLp 2 (V₁ × V₂)) U ρ).subtypeL).IsFredholm ↔
      ((jetOperator 2 (volume.restrict U) M₁).comp (H1 V₁ U ρ).subtypeL).IsFredholm ∧
        ((jetOperator 2 (volume.restrict U) M₂).comp (H1 V₂ U ρ).subtypeL).IsFredholm := by
  rw [ContinuousLinearMap.isFredholm_iff_of_comp_eq (withLpProdEquiv U ρ V₁ V₂)
    (Lp.withLpProdEquiv (E := W₁) (F := W₂) (p := 2) ℝ 2 (volume.restrict U))
    (withLpProdEquiv_comp_jetOperator_comp_subtypeL hM₁ hM₂ hM),
    ContinuousLinearMap.isFredholm_prodMap_iff]

/-- **The index of a block-diagonal first-order operator is the sum of the indices of its
blocks.** If the realizations on `W^{1,2}_0` of the essentially bounded blocks `M₁`, `M₂` of a
block-diagonal coefficient field `M` are Fredholm, the index of the realization of `M` on
`W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` is the sum of their indices. -/
theorem index_jetOperator_comp_subtypeL_of_withLpProd
    (hM₁ : MemLp M₁ ∞ (volume.restrict U)) (hM₂ : MemLp M₂ ∞ (volume.restrict U))
    (hM : ∀ᵐ z ∂(volume.restrict U), ∀ v, M z v = WithLp.toLp 2
      (M₁ z (jetMap (WithLp.fstL 2 ℝ V₁ V₂) v), M₂ z (jetMap (WithLp.sndL 2 ℝ V₁ V₂) v)))
    (h₁ : ((jetOperator 2 (volume.restrict U) M₁).comp (H1 V₁ U ρ).subtypeL).IsFredholm)
    (h₂ : ((jetOperator 2 (volume.restrict U) M₂).comp (H1 V₂ U ρ).subtypeL).IsFredholm) :
    ((jetOperator 2 (volume.restrict U) M).comp (H1 (WithLp 2 (V₁ × V₂)) U ρ).subtypeL).index =
      ((jetOperator 2 (volume.restrict U) M₁).comp (H1 V₁ U ρ).subtypeL).index +
        ((jetOperator 2 (volume.restrict U) M₂).comp (H1 V₂ U ρ).subtypeL).index := by
  rw [← ContinuousLinearMap.index_equiv_comp _
      (Lp.withLpProdEquiv (E := W₁) (F := W₂) (p := 2) ℝ 2 (volume.restrict U)),
    withLpProdEquiv_comp_jetOperator_comp_subtypeL hM₁ hM₂ hM,
    ContinuousLinearMap.index_comp_equiv, h₁.index_prodMap h₂]

end WithLpProd

end TauCeti.ConformalSobolev
