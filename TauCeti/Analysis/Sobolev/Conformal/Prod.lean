/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.MeasureTheory.Function.Lp.ProdLp

/-!
# Direct sums of conformal Sobolev spaces and of first-order operators

Let `U ⊆ ℝ × ℝ` carry a conformal weight `ρ`. This file shows that the Sobolev space
`W^{1,2}_0(U, V)` of `TauCeti.ConformalSobolev.H1` is functorial in the target `V`, and that it
turns a Euclidean direct sum `WithLp 2 (V₁ × V₂)` of targets into a product of Sobolev spaces.
First-order operators with block-diagonal coefficients then split into their blocks, so that
their Fredholm property and their index are those of the blocks.

* **Functoriality.** A continuous linear map `L : V → W` acts on conformal jets
  `(√ρ ξ, ∂s ξ, ∂t ξ)` entrywise (`TauCeti.ConformalSobolev.jetMap`), sends the jet of a test
  section `ξ` to the jet of `L ∘ ξ` (`TauCeti.ConformalSobolev.jet_clm_comp`), and so maps
  `W^{1,2}_0(U, V)` to `W^{1,2}_0(U, W)` (`TauCeti.ConformalSobolev.mapH1`).
* **Direct sums.** The maps induced by the projections and inclusions of `WithLp 2 (V₁ × V₂)`
  make `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` the product of `W^{1,2}_0(U, V₁)` and
  `W^{1,2}_0(U, V₂)` (`TauCeti.ConformalSobolev.withLpProdEquiv`), just as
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

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-! ### Jets along a continuous linear map -/

/-- A continuous linear map `L : V → W` acting on each entry of a conformal jet
`(√ρ ξ, ∂s ξ, ∂t ξ)`. -/
def jetMap (L : V →L[ℝ] W) : V × V × V →L[ℝ] W × W × W :=
  L.prodMap (L.prodMap L)

/-- The action of a continuous linear map on conformal jets is entrywise. -/
@[simp]
theorem jetMap_apply (L : V →L[ℝ] W) (x : V × V × V) :
    jetMap L x = (L x.1, L x.2.1, L x.2.2) :=
  (rfl)

/-- **The jet of a composite with a continuous linear map.** If `ξ` is differentiable at `z`,
the jet of `L ∘ ξ` at `z` is `L` applied to each entry of the jet of `ξ` at `z`. -/
theorem jet_clm_comp (L : V →L[ℝ] W) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) :
    jet ρ (fun w ↦ L (ξ w)) z = jetMap L (jet ρ ξ z) := by
  have h : fderiv ℝ (fun w ↦ L (ξ w)) z = L.comp (fderiv ℝ ξ z) :=
    (L.hasFDerivAt.comp z hξ.hasFDerivAt).fderiv
  simp [jet_apply, h]

/-- The composite of a test section with a continuous linear map is a test section. -/
theorem clm_comp_mem_testSection (L : V →L[ℝ] W) {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) :
    (fun w ↦ L (ξ w)) ∈ testSection W U := by
  obtain ⟨hξd, hξc, hξU⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨L.contDiff.comp hξd, hξc.comp_left L.map_zero,
    (tsupport_comp_subset L.map_zero ξ).trans hξU⟩

/-! ### Functoriality of the Sobolev space -/

/-- Applying a continuous linear map entrywise to `L²` jets maps `H1` into `H1`. -/
theorem jetMap_compLpL_mem_H1 (L : V →L[ℝ] W) {f : Lp (V × V × V) 2 (volume.restrict U)}
    (hf : f ∈ H1 V U ρ) : (jetMap L).compLpL 2 (volume.restrict U) f ∈ H1 W U ρ := by
  have h : (H1 V U ρ : Set (Lp (V × V × V) 2 (volume.restrict U))) ⊆
      (jetMap L).compLpL 2 (volume.restrict U) ⁻¹' H1 W U ρ :=
    H1_subset_of_isClosed ((isClosed_H1 (V := W)).preimage (ContinuousLinearMap.continuous _))
      fun g hg ↦ by
        obtain ⟨ξ, hξ, hg⟩ := mem_jetSubmodule_iff.1 hg
        refine jetSubmodule_le_H1 (mem_jetSubmodule_iff.2 ⟨_, clm_comp_mem_testSection L hξ, ?_⟩)
        filter_upwards [(jetMap L).coeFn_compLpL g, hg] with z h₁ h₂
        rw [h₁, h₂, jet_clm_comp L ((mem_testSection_iff.1 hξ).1.differentiable (by norm_num) z)]
  exact h hf

variable (U ρ) in
/-- **Functoriality of `W^{1,2}_0`.** A continuous linear map `L : V → W` induces the map
`W^{1,2}_0(U, V) → W^{1,2}_0(U, W)` applying `L` to each entry of a jet. On the jet of a test
section `ξ` it is the jet of `L ∘ ξ` (`TauCeti.ConformalSobolev.jet_clm_comp`). -/
def mapH1 (L : V →L[ℝ] W) : H1 V U ρ →L[ℝ] H1 W U ρ :=
  ((jetMap L).compLpL 2 (volume.restrict U) ∘L (H1 V U ρ).subtypeL).codRestrict (H1 W U ρ)
    fun x ↦ jetMap_compLpL_mem_H1 L x.property

/-- The map of `H1` induced by `L` is the entrywise action of `L` on `L²` jets. -/
@[simp]
theorem coe_mapH1 (L : V →L[ℝ] W) (x : H1 V U ρ) :
    (mapH1 U ρ L x : Lp (W × W × W) 2 (volume.restrict U)) =
      (jetMap L).compLpL 2 (volume.restrict U) x :=
  (rfl)

/-- The map of `H1` induced by `L` acts pointwise on representatives of jets. -/
theorem coeFn_mapH1 (L : V →L[ℝ] W) (x : H1 V U ρ) :
    (mapH1 U ρ L x : Lp (W × W × W) 2 (volume.restrict U)) =ᵐ[volume.restrict U]
      fun z ↦ jetMap L ((x : Lp (V × V × V) 2 (volume.restrict U)) z) :=
  (jetMap L).coeFn_compLpL _

/-! ### Euclidean direct sums of targets -/

section WithLpProd

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂]

variable (V₁ V₂) in
/-- The inclusion `v ↦ (v, 0)` of the first factor of `WithLp 2 (V₁ × V₂)`. -/
private def inl₂ : V₁ →L[ℝ] WithLp 2 (V₁ × V₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ V₁ V₂

variable (V₁ V₂) in
/-- The inclusion `v ↦ (0, v)` of the second factor of `WithLp 2 (V₁ × V₂)`. -/
private def inr₂ : V₂ →L[ℝ] WithLp 2 (V₁ × V₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ V₁ V₂

private theorem inl₂_apply (v : V₁) : inl₂ V₁ V₂ v = WithLp.toLp 2 (v, 0) :=
  (rfl)

private theorem inr₂_apply (v : V₂) : inr₂ V₁ V₂ v = WithLp.toLp 2 (0, v) :=
  (rfl)

private theorem mapH1_fstL_add (y₁ : H1 V₁ U ρ) (y₂ : H1 V₂ U ρ) :
    mapH1 U ρ (WithLp.fstL 2 ℝ V₁ V₂)
      (mapH1 U ρ (inl₂ V₁ V₂) y₁ + mapH1 U ρ (inr₂ V₁ V₂) y₂) = y₁ := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_mapH1 (WithLp.fstL 2 ℝ V₁ V₂)
      (mapH1 U ρ (inl₂ V₁ V₂) y₁ + mapH1 U ρ (inr₂ V₁ V₂) y₂),
    Lp.coeFn_add (mapH1 U ρ (inl₂ V₁ V₂) y₁ :
        Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2 (volume.restrict U))
      (mapH1 U ρ (inr₂ V₁ V₂) y₂ :
        Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2 (volume.restrict U)),
    coeFn_mapH1 (inl₂ V₁ V₂) y₁, coeFn_mapH1 (inr₂ V₁ V₂) y₂] with z h₁ h₂ h₃ h₄
  rw [h₁, Submodule.coe_add, h₂, Pi.add_apply, h₃, h₄]
  simp [inl₂_apply, inr₂_apply]

private theorem mapH1_sndL_add (y₁ : H1 V₁ U ρ) (y₂ : H1 V₂ U ρ) :
    mapH1 U ρ (WithLp.sndL 2 ℝ V₁ V₂)
      (mapH1 U ρ (inl₂ V₁ V₂) y₁ + mapH1 U ρ (inr₂ V₁ V₂) y₂) = y₂ := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_mapH1 (WithLp.sndL 2 ℝ V₁ V₂)
      (mapH1 U ρ (inl₂ V₁ V₂) y₁ + mapH1 U ρ (inr₂ V₁ V₂) y₂),
    Lp.coeFn_add (mapH1 U ρ (inl₂ V₁ V₂) y₁ :
        Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2 (volume.restrict U))
      (mapH1 U ρ (inr₂ V₁ V₂) y₂ :
        Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2 (volume.restrict U)),
    coeFn_mapH1 (inl₂ V₁ V₂) y₁, coeFn_mapH1 (inr₂ V₁ V₂) y₂] with z h₁ h₂ h₃ h₄
  rw [h₁, Submodule.coe_add, h₂, Pi.add_apply, h₃, h₄]
  simp [inl₂_apply, inr₂_apply]

private theorem mapH1_inl₂_add_mapH1_inr₂ (x : H1 (WithLp 2 (V₁ × V₂)) U ρ) :
    mapH1 U ρ (inl₂ V₁ V₂) (mapH1 U ρ (WithLp.fstL 2 ℝ V₁ V₂) x) +
      mapH1 U ρ (inr₂ V₁ V₂) (mapH1 U ρ (WithLp.sndL 2 ℝ V₁ V₂) x) = x := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add]
  filter_upwards [Lp.coeFn_add (mapH1 U ρ (inl₂ V₁ V₂) (mapH1 U ρ (WithLp.fstL 2 ℝ V₁ V₂) x) :
        Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2 (volume.restrict U))
      (mapH1 U ρ (inr₂ V₁ V₂) (mapH1 U ρ (WithLp.sndL 2 ℝ V₁ V₂) x) :
        Lp (WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) 2 (volume.restrict U)),
    coeFn_mapH1 (inl₂ V₁ V₂) (mapH1 U ρ (WithLp.fstL 2 ℝ V₁ V₂) x),
    coeFn_mapH1 (inr₂ V₁ V₂) (mapH1 U ρ (WithLp.sndL 2 ℝ V₁ V₂) x),
    coeFn_mapH1 (WithLp.fstL 2 ℝ V₁ V₂) x, coeFn_mapH1 (WithLp.sndL 2 ℝ V₁ V₂) x]
    with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅]
  simp [inl₂_apply, inr₂_apply, Prod.ext_iff, WithLp.ext_iff]

variable (U ρ V₁ V₂) in
/-- **`W^{1,2}_0` of a Euclidean direct sum is the product.** The maps of
`TauCeti.ConformalSobolev.mapH1` induced by the two projections of `WithLp 2 (V₁ × V₂)` form a
continuous linear equivalence of `W^{1,2}_0(U, WithLp 2 (V₁ × V₂))` with
`W^{1,2}_0(U, V₁) × W^{1,2}_0(U, V₂)`, whose inverse is induced by the two inclusions. -/
def withLpProdEquiv : H1 (WithLp 2 (V₁ × V₂)) U ρ ≃L[ℝ] H1 V₁ U ρ × H1 V₂ U ρ :=
  .ofContinuousLinearMap ((mapH1 U ρ (WithLp.fstL 2 ℝ V₁ V₂)).prod
      (mapH1 U ρ (WithLp.sndL 2 ℝ V₁ V₂)))
    ((mapH1 U ρ (inl₂ V₁ V₂)).coprod (mapH1 U ρ (inr₂ V₁ V₂)))
    (ContinuousLinearMap.ext fun y ↦ Prod.ext (mapH1_fstL_add y.1 y.2) (mapH1_sndL_add y.1 y.2))
    (ContinuousLinearMap.ext mapH1_inl₂_add_mapH1_inr₂)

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
  let ι₁ : W₁ →L[ℝ] WithLp 2 (W₁ × W₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ W₁ W₂).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ W₁ W₂
  let ι₂ : W₂ →L[ℝ] WithLp 2 (W₁ × W₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ W₁ W₂).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ W₁ W₂
  -- The block `Mᵢ z` enters `M z` through the bounded linear map `A ↦ ιᵢ ∘ A ∘ πᵢ`.
  let Φ₁ := (ContinuousLinearMap.compL ℝ _ _ _ ι₁).comp
    ((ContinuousLinearMap.compL ℝ _ _ W₁).flip (jetMap (WithLp.fstL 2 ℝ V₁ V₂)))
  let Φ₂ := (ContinuousLinearMap.compL ℝ _ _ _ ι₂).comp
    ((ContinuousLinearMap.compL ℝ _ _ W₂).flip (jetMap (WithLp.sndL 2 ℝ V₁ V₂)))
  refine ((Φ₁.comp_memLp' hM₁).add (Φ₂.comp_memLp' hM₂)).ae_eq ?_
  filter_upwards [hM] with z hz
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [Φ₁, Φ₂, ι₁, ι₂, hz, WithLp.ext_iff]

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
