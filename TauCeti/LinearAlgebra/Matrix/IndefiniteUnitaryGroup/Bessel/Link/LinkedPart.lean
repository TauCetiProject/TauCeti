/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Isometry
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.CellRank
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.IsotropicFlags
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec

/-!
# The linked part of `X₀`

Let `J` be the split form of `ϱ` hyperbolic planes and the middle block `diag(1_κ, -N)`, with frame
`f = (e₀, …, e_{ϱ-1}, z)`, and let `γ` be an isometry of `J`. Assume that the form `diag(1_κ, N)`
of `X₀ ⊥ K z⁺` is anisotropic, so that the link isometry `Υ_γ` of `X₀ ⊥ K z⁺` is defined
(`TauCeti.besselLinkIsometry`; it is the identity by convention otherwise). A vector `y`
orthogonal to `f` and to `γ f` (`TauCeti.besselFramePerp`) has no `e*`- and no `z`-coordinate, nor
has `γ⁻¹ y` (`TauCeti.mem_besselFramePerp_iff_apply_eq_zero`); so `Υ_γ` sends its part `y₀` in
`X₀` to the part of `γ⁻¹ y` in `X₀`. The *linked part* `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀`
(`TauCeti.besselLinkedX₀`) is therefore the image of `besselFramePerp` in `X₀`.

## Main results

The link-isometry and image results assume anisotropy of `diag(1_κ, N)`. The kernel result
needs regular `N` and anisotropy on `X₀`.

* `TauCeti.besselLinkIsometry_apply_of_mem_besselFramePerp`: `Υ_γ y₀ = (γ⁻¹ y)₀` for `y`
  orthogonal to `f` and `γ f`.
* `TauCeti.besselLinkIsometry_apply_of_frameGram_mulVec_eq_single`: `Υ_γ (y₀ + c_z z⁺) = -(c'/N) z⁺`
  for `y = γ f c` with products `(0, …, 0, c')` with `f`.
* `TauCeti.besselLinkedX₀`, `TauCeti.range_besselFramePerpToMiddle`: the linked part of `X₀` is
  the image of `besselFramePerp` in `X₀`.
* `TauCeti.map_ker_besselFramePerpToMiddle`: the kernel, viewed in the ambient module, is the
  common isotropic space `A ∩ γ A` of the two frames.
* `TauCeti.besselLinkedX₀_eq_top_of_not_anisotropic`: if `diag(1_κ, N)` is isotropic, then
  `X₀^γ = X₀`, as `Υ_γ = 1` by convention.
* `TauCeti.finrank_besselLinkedX₀_add_one`,
  `TauCeti.finrank_besselLinkedX₀_add_one_of_besselFrameDiscriminant_ne_zero`: `X₀^γ` has
  codimension one in `X₀` when the joint Gram matrix of `f` and `γ f` is nonsingular, which for
  self-adjoint `N` means that the frame discriminant does not vanish.
* `TauCeti.besselLinkIsometry_apply_sumElim_zero_of_mulVec_eq`: a shared vector `f x = γ f x'`
  gives `Υ_γ (x'_z z⁺) = x_z z⁺`.
* `TauCeti.besselLinkedX₀_eq_top_of_mulVec_eq`, `TauCeti.BesselHasCellRank.besselLinkedX₀_eq_top`:
  if `f` and `γ f` share a vector `f x = γ f x'` with `x_z ≠ 0`, in particular if `γ` has a cell
  rank and a vanishing frame discriminant, then `X₀^γ = X₀`.

Adapted from `New.Filling.linkedX₀`, `New.Filling.linkIsometry_comp_indexX₀`,
`New.Filling.exists_mem_isotropicPerp_comp_eq`, `New.Filling.range_framePerpToX₀`,
`New.Filling.finrank_linkedX₀_add_one`, `New.Filling.inv_mulVec_z_eq_of_pairOccursAt` and
`New.Filling.HasCellRank.linkedX₀_eq_top` (`src/New/Spanning/Unfolding/TermStructure.lean`), and
`New.Filling.exists_frameImage_eq_iff` (`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. The source proves `linkedX₀_eq_top` by
pairing a vector orthogonal to both frames with the shared vector; here the shared vector shows
that `Υ_γ` preserves the line of `z⁺`, and `X₀ = (z⁺)^⊥` is preserved because `Υ_γ` is an
isometry. The kernel result is adapted from `New.Filling.ker_framePerpToX₀` in
[grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix Module

namespace TauCeti

section Kernel

variable {K : Type*} [CommRing K] [StarRing K]
  {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "M" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K

/-- If `N` is regular and the positive middle form is anisotropic, the kernel of
the projection of the common orthogonal complement of `f` and `γ f` is `A ∩ γ A`, where `γ` is a
split-form isometry and `A` spans the isotropic part of the standard Bessel frame `f`. -/
theorem map_ker_besselFramePerpToMiddle {N : K} (hN : IsLeftRegular N)
    {γ : GL (BesselIndex ϱ κ) K} (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram N)))
    (hpos : ∀ t : κ → K, star t ⬝ᵥ t = 0 → t = 0) :
    (LinearMap.ker (besselFramePerpToMiddle N (γ : M))).map (besselFramePerp N (γ : M)).subtype =
      besselCommonIsotropic (γ : M) := by
  let e := (GeneralLinearGroup.toLin γ).toLinearEquiv
  have he' (t : BesselIndex ϱ κ → K) : e.symm t = (↑γ⁻¹ : M) *ᵥ t := by
    simpa only [e, map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv, LinearEquiv.coe_inv]
      using GeneralLinearGroup.toLinearEquiv_toLin_apply γ⁻¹ t
  have htranslate (t : BesselIndex ϱ κ → K) :
      t ∈ besselIsotropicSpan (γ : M) ↔
        ((↑γ⁻¹ : M) *ᵥ t) ∈ besselIsotropicSpan (1 : M) := by
    have hmap : e.toLinearMap = (γ : M).mulVecLin := GeneralLinearGroup.coe_toLin γ
    simpa only [besselFlagSpan_eq_map (γ : M), hmap, he'] using
      (Submodule.mem_map_equiv (p := besselIsotropicSpan (1 : M)) (e := e) (x := t))
  ext t
  simp only [Submodule.mem_map, Submodule.coe_subtype, mem_besselCommonIsotropic, htranslate,
    mem_besselIsotropicSpan_one]
  constructor
  · rintro ⟨⟨y, hy⟩, hyker, rfl⟩
    let z := (↑γ⁻¹ : M) *ᵥ y
    have hback : (γ : M) *ᵥ z = y := by
      simpa only [e, GeneralLinearGroup.toLinearEquiv_toLin_apply, he'] using e.apply_symm_apply y
    have hcoords := (mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular hN hγ).1 hy
    have hz : z ∈ besselFramePerp N (↑γ⁻¹ : M) :=
      (mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular hN (inv_mem hγ)).2
        ⟨hcoords.2, by rw [inv_inv, hback]; exact hcoords.1⟩
    let y' : besselFramePerp N (γ : M) := ⟨y, hy⟩
    let z' : besselFramePerp N (↑γ⁻¹ : M) := ⟨z, hz⟩
    have hyzero : besselFramePerpToMiddle N (γ : M) y' = 0 := LinearMap.mem_ker.mp hyker
    have hzzero : besselFramePerpToMiddle N (↑γ⁻¹ : M) z' = 0 := hpos _ <| calc
      _ = star z ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ z :=
        (star_dotProduct_splitGram_mulVec_of_besselFramePerp z' z').symm
      _ = star y ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ y :=
        (mem_unitaryGroupOf_iff_forall_dotProduct.1 (inv_mem hγ)) y y
      _ = 0 := by
        have hform := star_dotProduct_splitGram_mulVec_of_besselFramePerp y' y'
        rw [hyzero, dotProduct_zero] at hform
        exact hform
    refine ⟨⟨hcoords.1, fun i ↦ ?_⟩, ⟨hcoords.2, fun i ↦ ?_⟩⟩
    · simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using congrFun hyzero i
    · simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using congrFun hzzero i
  · rintro ⟨⟨ht, hm⟩, ⟨ht', -⟩⟩
    refine ⟨⟨t, (mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular hN hγ).2 ⟨ht, ht'⟩⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ ?_), rfl⟩
    simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using hm i

end Kernel

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : K} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}

section Anisotropic

variable (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
include hpos

/-- If the form of `X₀ ⊥ K z⁺` is anisotropic, then for `y` orthogonal to the frame `f` and to
`γ f`, the link isometry `Υ_γ` sends the part `y₀` of `y` in `X₀` to the part of `γ⁻¹ y` in `X₀`. -/
theorem besselLinkIsometry_apply_of_mem_besselFramePerp {y : BesselIndex ϱ κ → K}
    (hy : y ∈ besselFramePerp N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) :
    (besselLinkIsometry N γ).val (Sum.elim (fun i ↦ y (.inr (.inl (.inl i)))) fun _ ↦ 0) =
      Sum.elim (fun i ↦ ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y) (.inr (.inl (.inl i)))) fun _ ↦ 0 := by
  obtain ⟨⟨hy₁, hy₂⟩, hw₁, hw₂⟩ := (mem_besselFramePerp_iff_apply_eq_zero
    (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero γ.property).1 hy
  have h := besselLinkIsometry_apply_of_mulVec_eq hpos
    (by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]) hy₁ hw₁
  rwa [hy₂, hw₂] at h

/-- **The link isometry on the image of the frame.** Let the form of `X₀ ⊥ K z⁺` be anisotropic
and let `y = γ f c` have the products `(0, …, 0, c')` with the frame `f`. Then `Υ_γ` sends
`y₀ + c_z z⁺` to `-(c' / N) z⁺`, where `y₀` is the part of `y` in `X₀` and `c_z` the last
coefficient. -/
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
  rw [hz, ← besselFrame_last, besselFrameMatrix_mulVec_apply_besselFrame] at h
  rw [h]
  congr 1
  funext i
  simp

end Anisotropic

variable (N γ) in
/-- The *linked part* `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` of `X₀`: the vectors `v` of `X₀` whose image under the
link isometry `Υ_γ` has no `z⁺`-coordinate. If the form of `X₀ ⊥ K z⁺` is isotropic, `Υ_γ` is the
identity by convention and `X₀^γ = X₀`. -/
noncomputable def besselLinkedX₀ : Submodule K (κ → K) :=
  LinearMap.ker ((LinearMap.proj (R := K) (φ := fun _ : κ ⊕ Unit ↦ K) (.inr ())).comp
    ((besselLinkIsometry N γ).val.toLinearMap.comp
      ((LinearEquiv.sumUnitArrowEquivProd K κ K).symm.toLinearMap.comp
        (LinearMap.inl K (κ → K) K))))

/-- `v` lies in `X₀^γ` exactly when `Υ_γ v` has no `z⁺`-coordinate. -/
@[simp]
theorem mem_besselLinkedX₀_iff {v : κ → K} :
    v ∈ besselLinkedX₀ N γ ↔ (besselLinkIsometry N γ).val (Sum.elim v fun _ ↦ 0) (.inr ()) = 0 := by
  simp only [besselLinkedX₀, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.sumUnitArrowEquivProd_symm_apply, LinearMap.proj_apply]

/-- If the form of `X₀ ⊥ K z⁺` is isotropic, then `Υ_γ = 1` by convention, so `X₀^γ = X₀`. -/
theorem besselLinkedX₀_eq_top_of_not_anisotropic
    (hpos : ¬ ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0) :
    besselLinkedX₀ N γ = ⊤ :=
  Submodule.eq_top_iff'.2 fun v ↦ mem_besselLinkedX₀_iff.2 <| by
    simp [besselLinkIsometry_of_not_anisotropic hpos]

section Anisotropic

variable (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
include hpos

/-- **The linked part of `X₀`.** If the form of `X₀ ⊥ K z⁺` is anisotropic, the parts in `X₀` of the
vectors orthogonal to the frame `f` and to `γ f` are exactly the vectors of `X₀^γ`. -/
theorem range_besselFramePerpToMiddle :
    LinearMap.range (besselFramePerpToMiddle N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) = besselLinkedX₀ N γ := by
  have hN₀ : N ≠ 0 := (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero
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
    -- The pair `(v, Υ_γ v)` of the link is `(t, γ⁻¹ t)` read in the middle block, for `t = γ w`.
    obtain ⟨x, hx⟩ := mem_splitLink_iff.1 (besselLinkPair_mem_splitLink hpos γ a)
    set w : BesselIndex ϱ κ → K := Sum.elim x (Sum.elim (besselLinkPair K κ a b ∘ Sum.inr) 0)
    set t := ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ w
    have hwt : ((((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t) = w := by
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have htm (i : κ ⊕ Unit) : t (.inr (.inl i)) = besselLinkPair K κ a b (.inl i) :=
      congrFun hx (.inl i)
    have hte (j : Fin ϱ) : t (.inr (.inr j)) = 0 := congrFun hx (.inr j)
    refine ⟨⟨t, (mem_besselFramePerp_iff_apply_eq_zero hN₀ γ.property).2
      ⟨⟨hte, ?_⟩, fun j ↦ ?_, ?_⟩⟩, funext fun i ↦ ?_⟩
    · rw [htm, besselLinkPair_apply_inl_inr]
      exact hv
    · rw [hwt]
      simp [w]
    · rw [hwt]
      simp [w, a, BesselIndex.z]
    · rw [besselFramePerpToMiddle_apply]
      exact (htm (.inl i)).trans (by simp [a])

/-- **The dimension of `X₀^γ`.** If the form of `X₀ ⊥ K z⁺` is anisotropic and the joint Gram
matrix of the frames `f` and `γ f` is nonsingular, `X₀^γ` has codimension one in `X₀`. -/
theorem finrank_besselLinkedX₀_add_one
    (hdet : (besselFramePairGram N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)).det ≠ 0) :
    finrank K (besselLinkedX₀ N γ) + 1 = Fintype.card κ := by
  rw [← range_besselFramePerpToMiddle hpos]
  exact finrank_range_besselFramePerpToMiddle_add_one _ hdet

/-- If the form of `X₀ ⊥ K z⁺` is anisotropic, `N` is self-adjoint and the frame discriminant of `γ`
does not vanish, `X₀^γ` has codimension one in `X₀`. -/
theorem finrank_besselLinkedX₀_add_one_of_besselFrameDiscriminant_ne_zero (hN : star N = N)
    (hdisc : besselFrameDiscriminant N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ≠ 0) :
    finrank K (besselLinkedX₀ N γ) + 1 = Fintype.card κ := by
  have hγ := mem_unitaryGroupOf_iff.1 γ.property
  rw [star_eq_conjTranspose] at hγ
  exact finrank_besselLinkedX₀_add_one hpos ((det_besselFramePairGram_ne_zero_iff hN hγ).2 hdisc)

/-- **The link isometry at `z⁺`.** Let the form of `X₀ ⊥ K z⁺` be anisotropic. If the frame `f` and
its image `γ f` share a vector `f x = γ f x'`, then `Υ_γ (x'_z z⁺) = x_z z⁺`. -/
theorem besselLinkIsometry_apply_sumElim_zero_of_mulVec_eq {x x' : Fin (ϱ + 1) → K}
    (hxx' : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      (((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id
        besselFrame) *ᵥ x') :
    (besselLinkIsometry N γ).val (Sum.elim (0 : κ → K) fun _ ↦ x' (Fin.last ϱ)) =
      Sum.elim (0 : κ → K) fun _ ↦ x (Fin.last ϱ) := by
  -- The shared vector is `γ w = y` with `y = f x` and `w = f x'`.
  rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hxx'
  have h := besselLinkIsometry_apply_of_mulVec_eq hpos hxx'.symm (fun a ↦ by simp) fun a ↦ by simp
  have h₀ (c : Fin (ϱ + 1) → K) :
      (fun i ↦ (besselFrameMatrix *ᵥ c) (.inr (.inl (.inl i)) : BesselIndex ϱ κ)) = 0 :=
    funext fun i ↦ by simp
  have hz (c : Fin (ϱ + 1) → K) :
      (besselFrameMatrix *ᵥ c) (BesselIndex.z ϱ κ) = c (Fin.last ϱ) := by
    rw [← besselFrame_last, besselFrameMatrix_mulVec_apply_besselFrame]
  rwa [h₀, h₀, hz, hz] at h

end Anisotropic

/-- If the frame `f` and its image `γ f` share a vector `f x = γ f x'` with `x_z ≠ 0`, then `Υ_γ`
maps `X₀` into itself: `X₀^γ = X₀`. If the form of `X₀ ⊥ K z⁺` is isotropic, this holds because
`Υ_γ = 1`. -/
theorem besselLinkedX₀_eq_top_of_mulVec_eq {x x' : Fin (ϱ + 1) → K}
    (hxx' : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      (((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id
        besselFrame) *ᵥ x')
    (hx : x (Fin.last ϱ) ≠ 0) : besselLinkedX₀ N γ = ⊤ := by
  by_cases hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0
  swap
  · exact besselLinkedX₀_eq_top_of_not_anisotropic hpos
  have hN₀ : N ≠ 0 := (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero
  refine Submodule.eq_top_iff'.2 fun v ↦ mem_besselLinkedX₀_iff.2 ?_
  -- `Υ_γ v` is orthogonal to `Υ_γ (x'_z z⁺) = x_z z⁺`, as `v` is orthogonal to `z⁺`.
  have h := LinearMap.isometryGroup_map_app _ (besselLinkIsometry N γ) (Sum.elim v fun _ ↦ 0)
    (Sum.elim (0 : κ → K) fun _ ↦ x' (Fin.last ϱ))
  rw [besselLinkIsometry_apply_sumElim_zero_of_mulVec_eq hpos hxx',
    toLinearMapₛₗ₂'_middleGram_apply, toLinearMapₛₗ₂'_middleGram_apply] at h
  simpa [hN₀, hx] using h

/-- **`X₀^γ` for a vanishing discriminant.** If `γ` has a cell rank and its frame discriminant
vanishes, then `Υ_γ` maps `X₀` into itself: `X₀^γ = X₀`. -/
theorem BesselHasCellRank.besselLinkedX₀_eq_top {j : Fin (ϱ + 2)}
    (h : BesselHasCellRank N j ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))
    (hdisc : besselFrameDiscriminant N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) = 0) :
    besselLinkedX₀ N γ = ⊤ := by
  have hj := h.le_of_besselFrameDiscriminant_eq_zero hdisc
  obtain ⟨x, x', hxx', hx, -, -⟩ :=
    h.normOnePairOccursFrom.exists_mulVec_eq (b := Fin.last ϱ) (by simpa using hj)
  exact besselLinkedX₀_eq_top_of_mulVec_eq hxx' (left_ne_zero_of_mul_eq_one hx)

end TauCeti
