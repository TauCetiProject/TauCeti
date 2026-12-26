/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.LinkedPart
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Metric

/-!
# The common link of two isometries

Let `γ`, `γ'` be isometries of the split form of `diag(1_κ, -N)`. The *common link*
(`TauCeti.besselCommonLink`) consists of the `X₀`-parts of the first vectors of the pairs that lie
in both links and have no `z`-coordinates (`TauCeti.mem_besselCommonLink_iff_exists`). Assume that
the form `diag(1_κ, N)` of `X₀ ⊥ K z⁺` is anisotropic, so that `γ` and `γ'` have link isometries
`Υ_γ`, `Υ_γ'` of `X₀ ⊥ K z⁺`. Then the common link is the part of `X₀^γ` on which `Υ_γ` and `Υ_γ'`
agree, and its corank in `X₀^γ` is at most the corank of `link γ ∩ link γ'` in `link γ`.

## Main results

The results from `TauCeti.mem_besselCommonLink_iff` on, except `TauCeti.besselCommonLink_le_inf`,
assume that `diag(1_κ, N)` is anisotropic.

* `TauCeti.ker_zRowBlockDiagonal_middleGram`: for `N ≠ 0`, the pairs without `z`-coordinates are
  the kernel of two copies of the `z`-row of `diag(1_κ, -N)`.
* `TauCeti.besselCommonLink_comm`: the common link is symmetric in `γ` and `γ'`.
* `TauCeti.mem_besselCommonLink_iff`: `v` is in the common link exactly when `v ∈ X₀^γ` and
  `Υ_γ v = Υ_γ' v`.
* `TauCeti.besselCommonLink_self`, `TauCeti.besselCommonLink_le_inf`: the common link of `γ` with
  itself is `X₀^γ`, and the common link lies in `X₀^γ ∩ X₀^γ'`.
* `TauCeti.finrank_besselCommonLink`: the common link has the dimension of the space of pairs in
  both links without `z`-coordinates.
* `TauCeti.finrank_besselLinkedX₀_add_finrank_inf_le`:
  `dim X₀^γ + dim (link γ ∩ link γ') ≤ dim (common link) + |κ| + 1`.

Adapted from `New.commonLink` (`src/New/Spanning/Unfolding/Terms.lean`) and from
`New.Filling.mem_ker_zRowBlockDiagonal`, `New.Filling.mem_commonLink`,
`New.Filling.commonLink_self`, `New.Filling.commonLink_le_linkedX₀_inf`,
`New.Filling.finrank_commonLink` and `New.Filling.finrank_linkedX₀_add_finrank_inf_le`
(`src/New/Spanning/Unfolding/TermStructure.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. The source states the condition on the
`z`-coordinates as the kernel of two copies of the `z`-row of `diag(1_κ, -N)`; for `N ≠ 0` this is
the space `besselPairZKer` (`TauCeti.ker_zRowBlockDiagonal_middleGram`).
-/

public section

open Matrix Module

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : K}

variable (K κ) in
/-- The pairs of middle vectors whose two `z`-coordinates vanish. -/
def besselPairZKer : Submodule K ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :=
  LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ ↦ K) (.inl (.inr ()))) ⊓
    LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ ↦ K) (.inr (.inr ())))

omit [StarRing K] [Fintype κ] [DecidableEq κ] in
/-- A pair lies in `besselPairZKer` exactly when both of its `z`-coordinates vanish. -/
@[simp]
theorem mem_besselPairZKer_iff {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselPairZKer K κ ↔ p (.inl (.inr ())) = 0 ∧ p (.inr (.inr ())) = 0 := by
  simp only [besselPairZKer, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply]

omit [StarRing K] in
/-- For `N ≠ 0`, the pairs without `z`-coordinates are the kernel of the block diagonal matrix with
the `z`-row of `diag(1_κ, -N)` in each copy. -/
theorem ker_zRowBlockDiagonal_middleGram (hN : N ≠ 0) :
    LinearMap.ker (zRowBlockDiagonal (middleGram (κ := κ) N)).mulVecLin = besselPairZKer K κ := by
  ext p
  simp [mem_besselPairZKer_iff, funext_iff, mulVec, dotProduct, Fintype.sum_sum_type, hN]

variable (N) in
/-- The *common link* of `γ` and `γ'`: the `X₀`-parts of the first vectors of the pairs that lie in
the links of both `γ` and `γ'` and have no `z`-coordinates. -/
noncomputable def besselCommonLink (γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    Submodule K (κ → K) :=
  (splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ⊓
      splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K) ⊓ besselPairZKer K κ).map
    (LinearMap.funLeft K K (Sum.inl ∘ Sum.inl))

/-- A vector `v` of `X₀` lies in the common link of `γ` and `γ'` exactly when it is the `X₀`-part
of the first vector of a pair that lies in both links and has no `z`-coordinates. -/
theorem mem_besselCommonLink_iff_exists
    {γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))} {v : κ → K} :
    v ∈ besselCommonLink N γ γ' ↔ ∃ p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K),
      p ∈ splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K) ∧ p ∈ besselPairZKer K κ ∧
        ∀ i, p (.inl (.inl i)) = v i := by
  constructor
  · rintro ⟨p, ⟨⟨hp, hp'⟩, hz⟩, rfl⟩
    exact ⟨p, hp, hp', hz, fun i ↦ by simp only [LinearMap.funLeft_apply, Function.comp_apply]⟩
  · rintro ⟨p, hp, hp', hz, hv⟩
    refine ⟨p, ⟨⟨hp, hp'⟩, hz⟩, funext fun i ↦ ?_⟩
    simp only [LinearMap.funLeft_apply, Function.comp_apply, hv]

/-- The common link is symmetric in `γ` and `γ'`. -/
theorem besselCommonLink_comm (γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    besselCommonLink N γ γ' = besselCommonLink N γ' γ := by
  rw [besselCommonLink, besselCommonLink, inf_comm (splitLink _ _)]

section Anisotropic

variable (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
  (γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
include hpos

/-- **The common link.** If the form of `X₀ ⊥ K z⁺` is anisotropic, a vector `v` of `X₀` lies in
the common link of `γ` and `γ'` exactly when `v ∈ X₀^γ` and the link isometries `Υ_γ` and `Υ_γ'`
agree at `v`. -/
theorem mem_besselCommonLink_iff {v : κ → K} :
    v ∈ besselCommonLink N γ γ' ↔ v ∈ besselLinkedX₀ N γ ∧
      (besselLinkIsometry N γ).val (Sum.elim v fun _ ↦ 0) =
        (besselLinkIsometry N γ').val (Sum.elim v fun _ ↦ 0) := by
  rw [mem_besselCommonLink_iff_exists]
  constructor
  · rintro ⟨p, hp, hp', hz, hpv⟩
    obtain ⟨hz₁, hz₂⟩ := mem_besselPairZKer_iff.1 hz
    -- A pair without `z`-coordinates has source `v` and a target in `X₀`.
    have hs : besselLinkSource K κ p = Sum.elim v fun _ ↦ 0 := by
      funext k
      rcases k with i | ⟨⟩
      exacts [(besselLinkSource_apply_inl p i).trans (hpv i),
        (besselLinkSource_apply_inr p ()).trans hz₂]
    have h := (mem_splitLink_iff_besselLinkIsometry hpos γ).1 hp
    have h' := (mem_splitLink_iff_besselLinkIsometry hpos γ').1 hp'
    rw [hs] at h h'
    refine ⟨?_, h.trans h'.symm⟩
    rw [mem_besselLinkedX₀_iff, h, besselLinkTarget_apply_inr]
    exact hz₁
  · rintro ⟨hv, heq⟩
    -- The pair `(v, Υ_γ v)` lies in both links.
    refine ⟨besselLinkPair K κ (Sum.elim v fun _ ↦ 0)
        ((besselLinkIsometry N γ).val (Sum.elim v fun _ ↦ 0)),
      besselLinkPair_mem_splitLink hpos γ _, ?_, mem_besselPairZKer_iff.2 ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · rw [mem_splitLink_iff_besselLinkIsometry hpos γ', besselLinkSource_besselLinkPair,
        besselLinkTarget_besselLinkPair]
      exact heq.symm
    · rw [besselLinkPair_apply_inl_inr]
      exact mem_besselLinkedX₀_iff.1 hv
    · simp
    · simp

/-- If the form of `X₀ ⊥ K z⁺` is anisotropic, the common link of `γ` with itself is `X₀^γ`. -/
theorem besselCommonLink_self : besselCommonLink N γ γ = besselLinkedX₀ N γ :=
  Submodule.ext fun _ ↦ (mem_besselCommonLink_iff hpos γ γ).trans (and_iff_left rfl)

/-- If the form of `X₀ ⊥ K z⁺` is anisotropic, the common link has the dimension of the space of
pairs that lie in both links and have no `z`-coordinates. -/
theorem finrank_besselCommonLink :
    finrank K (besselCommonLink N γ γ') =
      finrank K ↥(splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ⊓
        splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K) ⊓ besselPairZKer K κ) := by
  rw [besselCommonLink, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  -- A pair of the link is determined by its source, here `v`.
  refine (injective_iff_map_eq_zero _).2 fun ⟨p, hpz⟩ h ↦ Subtype.ext ?_
  obtain ⟨hpp, hz⟩ := Submodule.mem_inf.1 hpz
  obtain ⟨-, hz₂⟩ := mem_besselPairZKer_iff.1 hz
  have h₀ (j : κ) : p (.inl (.inl j)) = 0 := by
    simpa [LinearMap.funLeft_apply] using congrFun h j
  refine eq_zero_of_mem_splitLink_of_besselLinkSource_eq_zero hpos γ (Submodule.mem_inf.1 hpp).1 ?_
  funext k
  rcases k with i | ⟨⟩
  exacts [(besselLinkSource_apply_inl p i).trans (h₀ i),
    (besselLinkSource_apply_inr p ()).trans hz₂]

/-- **The corank of the common link.** If the form of `X₀ ⊥ K z⁺` is anisotropic, the corank of
the common link in `X₀^γ` is at most the corank of `link γ ∩ link γ'` in `link γ`, which has
dimension `|κ| + 1`. -/
theorem finrank_besselLinkedX₀_add_finrank_inf_le :
    finrank K (besselLinkedX₀ N γ) +
        finrank K ↥(splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ⊓
          splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K)) ≤
      finrank K (besselCommonLink N γ γ') + (Fintype.card κ + 1) := by
  rw [← besselCommonLink_self hpos γ, finrank_besselCommonLink hpos, finrank_besselCommonLink hpos,
    inf_idem]
  set L := splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K)
  set L' := splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K)
  have h_sup : finrank K ↥(L ⊓ besselPairZKer K κ ⊔ L ⊓ L') ≤ Fintype.card κ + 1 :=
    (Submodule.finrank_mono (sup_le inf_le_left inf_le_left)).trans
      (finrank_splitLink_middleGram (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero
        γ.property).le
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,
    show L ⊓ besselPairZKer K κ ⊓ (L ⊓ L') = L ⊓ L' ⊓ besselPairZKer K κ by order]
  omega

end Anisotropic

/-- The common link of `γ` and `γ'` lies in `X₀^γ ∩ X₀^γ'`. If the form of `X₀ ⊥ K z⁺` is
isotropic, both linked parts are `X₀`. -/
theorem besselCommonLink_le_inf (γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    besselCommonLink N γ γ' ≤ besselLinkedX₀ N γ ⊓ besselLinkedX₀ N γ' := by
  by_cases hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0
  swap
  · simp [besselLinkedX₀_eq_top_of_not_anisotropic hpos]
  intro v hv
  obtain ⟨h, heq⟩ := (mem_besselCommonLink_iff hpos γ γ').1 hv
  refine ⟨h, mem_besselLinkedX₀_iff.2 ?_⟩
  rw [← heq]
  exact mem_besselLinkedX₀_iff.1 h

end TauCeti
