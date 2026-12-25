/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Isometry
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.CellRank
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp

/-!
# The linked part of `X₀`

Let `J` be the split form of `ϱ` hyperbolic planes and the middle block `diag(1_κ, -N)`, with frame
`f = (e₀, …, e_{ϱ-1}, z)`, and let `γ` be an isometry of `J`. A vector `y` orthogonal to `f` and to
`γ f` (`TauCeti.besselFramePerp`) is orthogonal to `e₀, …, e_{ϱ-1}` and `γ e₀, …, γ e_{ϱ-1}` and
has no `z`-coordinate, nor has `γ⁻¹ y`; so the link isometry `Υ_γ` sends its part `y₀` in `X₀`
to the part of `γ⁻¹ y` in `X₀`. The *linked part* `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀`
(`TauCeti.besselLinkedX₀`) is therefore the image of `besselFramePerp` in `X₀`.

## Main results

* `TauCeti.mem_besselFramePerp_iff_apply_eq_zero`: `y` is orthogonal to `f` and `γ f` exactly when
  `y` and `γ⁻¹ y` have no `e*`- and no `z`-coordinates.
* `TauCeti.besselLinkIsometry_apply_of_mulVec_eq`: if `γ w = y` and neither has `e*`-coordinates,
  `Υ_γ (y₀ + w_z z⁺) = w₀ + y_z z⁺`.
* `TauCeti.besselLinkIsometry_apply_of_mem_besselFramePerp`: `Υ_γ y₀ = (γ⁻¹ y)₀` for `y`
  orthogonal to `f` and `γ f`.
* `TauCeti.besselLinkIsometry_apply_of_frameGram_mulVec_eq_single`: `Υ_γ (y₀ + c_z z⁺) = -(c'/N) z⁺`
  for `y = γ f c` with products `(0, …, 0, c')` with `f`.
* `TauCeti.exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero`: a vector of `γ f`
  orthogonal to `f` lies in the span of `f`.
* `TauCeti.besselLinkedX₀`, `TauCeti.range_besselFramePerpToMiddle`: the linked part of `X₀` is
  the image of `besselFramePerp` in `X₀`.
* `TauCeti.besselLinkIsometry_zero_one_of_mulVec_eq`: a shared vector `f x = γ f x'` with
  `x'_z = 1` gives `Υ_γ z⁺ = x_z z⁺`.
* `TauCeti.BesselHasCellRank.besselLinkedX₀_eq_top`: if `γ` has a cell rank and a vanishing frame
  discriminant, then `X₀^γ = X₀`.

Adapted from `New.Filling.linkedX₀`, `New.Filling.mem_framePerp`,
`New.Filling.linkIsometry_comp_indexX₀`, `New.Filling.exists_mem_isotropicPerp_comp_eq`,
`New.Filling.range_framePerpToX₀`, `New.Filling.inv_mulVec_z_eq_of_pairOccursAt` and
`New.Filling.HasCellRank.linkedX₀_eq_top` (`src/New/Spanning/Unfolding/TermStructure.lean`), and
`New.Filling.linkIsometry_frameImage_mulVec`, `New.Filling.exists_frameImage_eq_iff` and
`New.Filling.exists_frameImage_eq_of_frameProducts_mulVec_eq_zero`
(`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. The source proves `linkedX₀_eq_top` by
pairing a vector orthogonal to both frames with the shared vector; here the shared vector shows
that `Υ_γ` fixes the line of `z⁺`, and `X₀ = (z⁺)^⊥` is preserved because `Υ_γ` is an isometry.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : K}

/-- The product of `w` with the frame vector `f_j` is the entry of `J w` at `f_j`. -/
theorem conjTranspose_besselFrameMatrix_mul_mulVec_apply {n : Type*} [Fintype n]
    (M : Matrix (BesselIndex ϱ κ) n K) (w : n → K) (j : Fin (ϱ + 1)) :
    (((besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * M) *ᵥ w) j =
      (M *ᵥ w) (besselFrame j) := by
  rw [besselFrameMatrix_eq_submatrix, conjTranspose_submatrix_one_besselFrame_mul]
  simp [mulVec, dotProduct]

omit [StarRing K] in
/-- The entry of the split form at `z` is `-N` times the `z`-coordinate. -/
theorem splitGram_middleGram_mulVec_apply_z (w : BesselIndex ϱ κ → K) :
    (splitGram ϱ (middleGram N) *ᵥ w) (BesselIndex.z ϱ κ) = -N * w (BesselIndex.z ϱ κ) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, BesselIndex.z]

/-- For `N ≠ 0`, a vector is orthogonal to the frame `f` exactly when it has no `e*`- and no
`z`-coordinates. -/
theorem conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff (hN : N ≠ 0)
    {w : BesselIndex ϱ κ → K} :
    ((besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ (middleGram N)) *ᵥ w = 0 ↔
      (∀ a : Fin ϱ, w (.inr (.inr a)) = 0) ∧ w (BesselIndex.z ϱ κ) = 0 := by
  rw [funext_iff, Fin.forall_fin_succ']
  simp only [conjTranspose_besselFrameMatrix_mul_mulVec_apply, besselFrame_castSucc,
    besselFrame_last, splitGram_mulVec_apply_inl, splitGram_middleGram_mulVec_apply_z,
    Pi.zero_apply, mul_eq_zero, neg_eq_zero, hN, false_or]

variable (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))

/-- **The vectors orthogonal to both frames.** For `N ≠ 0`, `y` is orthogonal to `f` and to `γ f`
exactly when `y` and `γ⁻¹ y` have no `e*`- and no `z`-coordinates. -/
theorem mem_besselFramePerp_iff_apply_eq_zero (hN : N ≠ 0) {y : BesselIndex ϱ κ → K} :
    y ∈ besselFramePerp N ((γ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      ((∀ a : Fin ϱ, y (.inr (.inr a)) = 0) ∧ y (BesselIndex.z ϱ κ) = 0) ∧
        (∀ a : Fin ϱ, ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y)
            (.inr (.inr a)) = 0) ∧
        ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y)
            (BesselIndex.z ϱ κ) = 0 := by
  -- The products of `y` with `γ f` are those of `γ⁻¹ y` with `f`.
  have h : ((((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *
      besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ (middleGram N)) *ᵥ y =
      ((besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ (middleGram N)) *ᵥ
        ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y) := by
    have hJ := mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf γ.property
    rw [star_eq_conjTranspose] at hJ
    rw [mulVec_mulVec, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hJ]
  rw [mem_besselFramePerp_iff, h,
    conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff hN,
    conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff hN]

variable {γ} (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
include hpos

/-- **The link isometry on a pair of vectors.** If `γ w = y` and neither `y` nor `w` has
`e*`-coordinates, then `Υ_γ` sends `y₀ + w_z z⁺` to `w₀ + y_z z⁺`, where `y₀`, `w₀` are the parts in
`X₀` and `y_z`, `w_z` the `z`-coordinates. -/
theorem besselLinkIsometry_apply_of_mulVec_eq {y w : BesselIndex ϱ κ → K}
    (hwy : ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ w = y)
    (hy : ∀ a : Fin ϱ, y (.inr (.inr a)) = 0) (hw : ∀ a : Fin ϱ, w (.inr (.inr a)) = 0) :
    (besselLinkIsometry N γ).val
        (Sum.elim (fun i ↦ y (.inr (.inl (.inl i)))) fun _ ↦ w (BesselIndex.z ϱ κ)) =
      Sum.elim (fun i ↦ w (.inr (.inl (.inl i)))) fun _ ↦ y (BesselIndex.z ϱ κ) := by
  -- The pair of the middle blocks of `y` and `w` lies in the link.
  set p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K :=
    Sum.elim (fun i ↦ y (.inr (.inl i))) (fun i ↦ w (.inr (.inl i)))
  have hp : p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) := by
    refine mem_splitLink_iff.2 ⟨fun a ↦ w (.inl a), ?_⟩
    have hw' : Sum.elim (fun a ↦ w (.inl a)) (Sum.elim (p ∘ Sum.inr) 0) = w := by
      funext k
      rcases k with a | i | a
      exacts [rfl, rfl, (hw a).symm]
    rw [hw', hwy]
    funext k
    rcases k with i | a
    exacts [rfl, hy a]
  have h := (mem_splitLink_iff_besselLinkIsometry hpos γ).1 hp
  have hs : besselLinkSource K κ p =
      Sum.elim (fun i ↦ y (.inr (.inl (.inl i)))) fun _ ↦ w (BesselIndex.z ϱ κ) := by
    funext k
    rcases k with i | ⟨⟩
    exacts [besselLinkSource_apply_inl p i, besselLinkSource_apply_inr p ()]
  have ht : besselLinkTarget K κ p =
      Sum.elim (fun i ↦ w (.inr (.inl (.inl i)))) fun _ ↦ y (BesselIndex.z ϱ κ) := by
    funext k
    rcases k with i | ⟨⟩
    exacts [besselLinkTarget_apply_inl p i, besselLinkTarget_apply_inr p ()]
  rwa [hs, ht] at h

/-- For `y` orthogonal to the frame `f` and to `γ f`, the link isometry `Υ_γ` sends the part `y₀`
of `y` in `X₀` to the part of `γ⁻¹ y` in `X₀`. -/
theorem besselLinkIsometry_apply_of_mem_besselFramePerp {y : BesselIndex ϱ κ → K}
    (hy : y ∈ besselFramePerp N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) :
    (besselLinkIsometry N γ).val (Sum.elim (fun i ↦ y (.inr (.inl (.inl i)))) fun _ ↦ 0) =
      Sum.elim (fun i ↦ ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y) (.inr (.inl (.inl i)))) fun _ ↦ 0 := by
  obtain ⟨⟨hy₁, hy₂⟩, hw₁, hw₂⟩ := (mem_besselFramePerp_iff_apply_eq_zero γ
    (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero).1 hy
  have h := besselLinkIsometry_apply_of_mulVec_eq hpos
    (by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]) hy₁ hw₁
  rwa [hy₂, hw₂] at h

/-- **The link isometry on the image of the frame.** Let `y = γ f c` have the products
`(0, …, 0, c')` with the frame `f`. Then `Υ_γ` sends `y₀ + c_z z⁺` to `-(c' / N) z⁺`, where `y₀` is
the part of `y` in `X₀` and `c_z` the last coefficient. -/
theorem besselLinkIsometry_apply_of_frameGram_mulVec_eq_single {c : Fin (ϱ + 1) → K} {c' : K}
    (hc : frameGram (middleGram N) ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ c = Pi.single (Fin.last ϱ) c') :
    (besselLinkIsometry N γ).val
        (Sum.elim (fun i ↦ (((γ : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ (besselFrameMatrix *ᵥ c))
            (.inr (.inl (.inl i)))) fun _ ↦ c (Fin.last ϱ)) =
      Sum.elim (0 : κ → K) fun _ ↦ -(c' / N) := by
  have hN₀ : N ≠ 0 := (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero
  -- The `z`-coordinate of `y = γ f c` is read off from the last product `c'`.
  have hz : (((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ
      (besselFrameMatrix *ᵥ c)) (BesselIndex.z ϱ κ) = -(c' / N) := by
    have h := frameGram_mulVec_apply (middleGram N)
      ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) c (Fin.last ϱ)
    rw [hc, Pi.single_eq_same, besselFrame_last, splitGram_middleGram_mulVec_apply_z] at h
    rw [h, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ hN₀]
  have h := besselLinkIsometry_apply_of_mulVec_eq hpos (w := besselFrameMatrix *ᵥ c) rfl
    (apply_eStar_eq_zero_of_frameGram_mulVec_eq_single (middleGram N) hc) fun a ↦ by simp
  have hw : (besselFrameMatrix *ᵥ c) (BesselIndex.z ϱ κ) = c (Fin.last ϱ) := by
    simp [BesselIndex.z]
  rw [hz, hw] at h
  rw [h]
  congr 1
  funext i
  simp

/-- **A vector of `γ f` orthogonal to `f` lies in the span of `f`.** If `y = γ f c` is orthogonal to
the frame `f`, then `y = f x` for some `x`. -/
theorem exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero {c : Fin (ϱ + 1) → K}
    (hc : frameGram (middleGram N) ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ c = 0) :
    ∃ x : Fin (ϱ + 1) → K, besselFrameMatrix *ᵥ x =
      ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ
        (besselFrameMatrix *ᵥ c) := by
  have hc' : frameGram (middleGram N) ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ c = Pi.single (Fin.last ϱ) 0 := by
    rw [hc, Pi.single_zero]
  -- `Υ_γ` sends `y₀ + c_z z⁺` to `0`, so the part `y₀` of `y` in `X₀` vanishes.
  have h := besselLinkIsometry_apply_of_frameGram_mulVec_eq_single hpos hc'
  rw [zero_div, neg_zero,
    show (Sum.elim (0 : κ → K) fun _ ↦ 0 : κ ⊕ Unit → K) = 0 from Sum.elim_zero_zero,
    LinearEquiv.map_eq_zero_iff] at h
  have hX₀ (i : κ) := congrFun h (.inl i)
  have he := apply_eStar_eq_zero_of_frameGram_mulVec_eq_single (middleGram N) hc'
  refine ⟨fun a ↦ (((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ
    (besselFrameMatrix *ᵥ c)) (besselFrame a), ?_⟩
  funext k
  rcases k with a | (i | ⟨⟩) | a
  · simp
  · simpa using (hX₀ i).symm
  · simp [BesselIndex.z]
  · simpa using (he a).symm

omit hpos in
variable (N γ) in
/-- The *linked part* `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` of `X₀`: the vectors `v` of `X₀` whose image under the
link isometry `Υ_γ` has no `z⁺`-coordinate. -/
noncomputable def besselLinkedX₀ : Submodule K (κ → K) :=
  LinearMap.ker ((LinearMap.proj (R := K) (φ := fun _ : κ ⊕ Unit ↦ K) (.inr ())).comp
    ((besselLinkIsometry N γ).val.toLinearMap.comp
      ((LinearEquiv.sumUnitArrowEquivProd K κ K).symm.toLinearMap.comp
        (LinearMap.inl K (κ → K) K))))

omit hpos in
/-- `v` lies in `X₀^γ` exactly when `Υ_γ v` has no `z⁺`-coordinate. -/
theorem mem_besselLinkedX₀_iff {v : κ → K} :
    v ∈ besselLinkedX₀ N γ ↔ (besselLinkIsometry N γ).val (Sum.elim v fun _ ↦ 0) (.inr ()) = 0 := by
  simp only [besselLinkedX₀, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.sumUnitArrowEquivProd_symm_apply, LinearMap.proj_apply]

/-- **The linked part of `X₀`.** The parts in `X₀` of the vectors orthogonal to the frame `f` and
to `γ f` are exactly the vectors of `X₀^γ`. -/
theorem range_besselFramePerpToMiddle :
    LinearMap.range (besselFramePerpToMiddle N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) = besselLinkedX₀ N γ := by
  ext v
  rw [mem_besselLinkedX₀_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    rw [show besselFramePerpToMiddle N _ ⟨y, hy⟩ = fun i ↦ y (.inr (.inl (.inl i))) from
      funext (besselFramePerpToMiddle_apply N _ ⟨y, hy⟩),
      besselLinkIsometry_apply_of_mem_besselFramePerp hpos hy, Sum.elim_inr]
  · intro hv
    set a : κ ⊕ Unit → K := Sum.elim v fun _ ↦ 0
    set b := (besselLinkIsometry N γ).val a
    -- The pair `(v, Υ_γ v)` of the link comes from a vector `t` orthogonal to `A` with
    -- `γ⁻¹ t` orthogonal to `A`.
    obtain ⟨x, y, hxy, hxyp⟩ := (LinearMap.mem_isometryLink_iff _ _ _ _).1
      (mem_splitLink_iff_mem_isometryLink.1 (besselLinkPair_mem_splitLink hpos γ a))
    simp only [Prod.mk.injEq, splitClass_apply, funext_iff, Function.comp_apply] at hxyp
    obtain ⟨hx, hy⟩ := hxyp
    set t : BesselIndex ϱ κ → K := (x : BesselIndex ϱ κ → K)
    have hyt : (y : BesselIndex ϱ κ → K) = ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ :
        GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t) :=
      hxy.symm.trans (matrixGeneralLinearEquiv_apply _ t)
    have ht₁ := mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 x.property
    have ht₂ := hyt ▸ mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 y.property
    have htp (i : κ ⊕ Unit) : t (.inr (.inl i)) = besselLinkPair K κ a b (.inl i) :=
      hx i
    have htp' (i : κ ⊕ Unit) : ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t) (.inr (.inl i)) =
          besselLinkPair K κ a b (.inr i) :=
      hyt ▸ hy i
    -- The entries of the pair, read through its source and target.
    have hs := besselLinkSource_besselLinkPair (R := K) (κ := κ) a b
    have ht := besselLinkTarget_besselLinkPair (R := K) (κ := κ) a b
    have ht₀ (j : κ) : t (.inr (.inl (.inl j))) = v j :=
      (htp (.inl j)).trans ((besselLinkSource_apply_inl _ j).symm.trans (congrFun hs (.inl j)))
    have htz : t (BesselIndex.z ϱ κ) = 0 :=
      (htp (.inr ())).trans
        (((besselLinkTarget_apply_inr _ ()).symm.trans (congrFun ht (.inr ()))).trans hv)
    have hwz : ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t) (BesselIndex.z ϱ κ) = 0 :=
      (htp' (.inr ())).trans
        ((besselLinkSource_apply_inr _ ()).symm.trans (congrFun hs (.inr ())))
    exact ⟨⟨t, (mem_besselFramePerp_iff_apply_eq_zero γ
      (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero).2 ⟨⟨ht₁, htz⟩, ht₂, hwz⟩⟩,
      funext fun i ↦ (besselFramePerpToMiddle_apply N _ _ i).trans (ht₀ i)⟩

/-- **The link isometry at `z⁺`.** If the frame `f` and its image `γ f` share a vector
`f x = γ f x'` with `x'_z = 1`, then `Υ_γ z⁺ = x_z z⁺`. -/
theorem besselLinkIsometry_zero_one_of_mulVec_eq {x x' : Fin (ϱ + 1) → K}
    (hxx' : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      (((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id
        besselFrame) *ᵥ x')
    (hx' : x' (Fin.last ϱ) = 1) :
    (besselLinkIsometry N γ).val (Sum.elim (0 : κ → K) fun _ ↦ 1) =
      Sum.elim (0 : κ → K) fun _ ↦ x (Fin.last ϱ) := by
  -- The shared vector is `γ w = y` with `y = f x` and `w = f x'`.
  have hE : (((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix
      id besselFrame) =
      ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *
        besselFrameMatrix := by
    rw [besselFrameMatrix_eq_submatrix, mul_submatrix_one]
    rfl
  have hF : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame =
      besselFrameMatrix := by
    rw [besselFrameMatrix_eq_submatrix]
    rfl
  rw [hE, hF, ← mulVec_mulVec] at hxx'
  have h := besselLinkIsometry_apply_of_mulVec_eq hpos hxx'.symm (fun a ↦ by simp) fun a ↦ by simp
  have h₀ (c : Fin (ϱ + 1) → K) :
      (fun i ↦ (besselFrameMatrix *ᵥ c) (.inr (.inl (.inl i)) : BesselIndex ϱ κ)) = 0 :=
    funext fun i ↦ by simp
  have hz (c : Fin (ϱ + 1) → K) :
      (besselFrameMatrix *ᵥ c) (BesselIndex.z ϱ κ) = c (Fin.last ϱ) := by
    simp [BesselIndex.z]
  rwa [h₀, h₀, hz, hz, hx'] at h

/-- If the frame `f` and its image `γ f` share a vector `f x = γ f x'` with `x'_z = 1` and
`x_z ≠ 0`, then `Υ_γ` maps `X₀` into itself: `X₀^γ = X₀`. -/
theorem besselLinkedX₀_eq_top_of_mulVec_eq {x x' : Fin (ϱ + 1) → K}
    (hxx' : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      (((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id
        besselFrame) *ᵥ x')
    (hx : x (Fin.last ϱ) ≠ 0) (hx' : x' (Fin.last ϱ) = 1) : besselLinkedX₀ N γ = ⊤ := by
  have hN₀ : N ≠ 0 := (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero
  refine Submodule.eq_top_iff'.2 fun v ↦ mem_besselLinkedX₀_iff.2 ?_
  -- `Υ_γ v` is orthogonal to `Υ_γ z⁺ = x_z z⁺`, as `v` is orthogonal to `z⁺`.
  have h := LinearMap.isometryGroup_map_app _ (besselLinkIsometry N γ) (Sum.elim v fun _ ↦ 0)
    (Sum.elim (0 : κ → K) fun _ ↦ 1)
  rw [besselLinkIsometry_zero_one_of_mulVec_eq hpos hxx' hx', toLinearMapₛₗ₂'_middleGram_apply,
    toLinearMapₛₗ₂'_middleGram_apply] at h
  simpa [hN₀, hx] using h

/-- **`X₀^γ` for a vanishing discriminant.** If `γ` has a cell rank and its frame discriminant
vanishes, then `Υ_γ` maps `X₀` into itself: `X₀^γ = X₀`. -/
theorem BesselHasCellRank.besselLinkedX₀_eq_top {j : Fin (ϱ + 2)}
    (h : BesselHasCellRank N j ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))
    (hdisc : besselFrameDiscriminant N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) = 0) :
    besselLinkedX₀ N γ = ⊤ := by
  have hj : (j : ℕ) ≤ ϱ := not_lt.1 fun hlt ↦ h.lt_iff_besselFrameDiscriminant_ne_zero.1 hlt hdisc
  obtain ⟨x, x', hxx', hx, hx', -⟩ :=
    h.normOnePairOccursFrom.exists_mulVec_eq (b := Fin.last ϱ) (by simpa using hj)
  exact besselLinkedX₀_eq_top_of_mulVec_eq hpos hxx' (left_ne_zero_of_mul_eq_one hx) hx'

end TauCeti
