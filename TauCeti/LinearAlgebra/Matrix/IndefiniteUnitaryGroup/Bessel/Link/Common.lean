/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.LinkedPart

/-!
# The common link of two isometries

Let `γ`, `γ'` be isometries of the split form of `diag(1_κ, -N)`, with link isometries `Υ_γ`, `Υ_γ'`
of `X₀ ⊥ K z⁺`. The *common link* (`TauCeti.besselCommonLink`) consists of the `X₀`-parts of the
first vectors of the pairs that lie in both links and have no `z`-coordinates. It is the part of
`X₀^γ` on which `Υ_γ` and `Υ_γ'` agree, and its corank in `X₀^γ` is at most the corank of
`link γ ∩ link γ'` in `link γ`.

## Main results

* `TauCeti.mem_besselCommonLink_iff`: `v` is in the common link exactly when `v ∈ X₀^γ` and
  `Υ_γ v = Υ_γ' v`.
* `TauCeti.besselCommonLink_self`, `TauCeti.besselCommonLink_le_inf`: the common link of `γ` with
  itself is `X₀^γ`, and the common link lies in `X₀^γ ∩ X₀^γ'`.
* `TauCeti.finrank_besselCommonLink`: the common link has the dimension of the space of pairs in
  both links without `z`-coordinates.
* `TauCeti.finrank_besselLinkedX₀_add_finrank_inf_le`:
  `dim X₀^γ + dim (link γ ∩ link γ') ≤ dim (common link) + |κ| + 1`.
* `TauCeti.finrank_besselLinkedX₀_add_one`: `X₀^γ` has codimension one in `X₀` when the frame
  discriminant does not vanish.

Adapted from `New.commonLink` (`src/New/Spanning/Unfolding/Terms.lean`) and from
`New.Filling.mem_ker_zRowBlockDiagonal`, `New.Filling.mem_commonLink`,
`New.Filling.commonLink_self`, `New.Filling.commonLink_le_linkedX₀_inf`,
`New.Filling.finrank_commonLink`, `New.Filling.finrank_linkedX₀_add_finrank_inf_le` and
`New.Filling.finrank_linkedX₀_add_one` (`src/New/Spanning/Unfolding/TermStructure.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. The source states the condition on the
`z`-coordinates as the kernel of two copies of the `z`-row of `diag(1_κ, -N)`; for `N ≠ 0` this is
the space `besselPairZKer`.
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
theorem mem_besselPairZKer_iff {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselPairZKer K κ ↔ p (.inl (.inr ())) = 0 ∧ p (.inr (.inr ())) = 0 :=
  Iff.rfl

variable (N) in
/-- The *common link* of `γ` and `γ'`: the `X₀`-parts of the first vectors of the pairs that lie in
the links of both `γ` and `γ'` and have no `z`-coordinates. -/
noncomputable def besselCommonLink (γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    Submodule K (κ → K) :=
  (splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ⊓
      splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K) ⊓ besselPairZKer K κ).map
    (LinearMap.funLeft K K (Sum.inl ∘ Sum.inl))

variable (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
  (γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
include hpos

/-- **The common link.** A vector `v` of `X₀` lies in the common link of `γ` and `γ'` exactly when
`v ∈ X₀^γ` and the link isometries `Υ_γ` and `Υ_γ'` agree at `v`. -/
theorem mem_besselCommonLink_iff {v : κ → K} :
    v ∈ besselCommonLink N γ γ' ↔ v ∈ besselLinkedX₀ N γ ∧
      (besselLinkIsometry N γ).val (Sum.elim v fun _ ↦ 0) =
        (besselLinkIsometry N γ').val (Sum.elim v fun _ ↦ 0) := by
  constructor
  · rintro ⟨p, ⟨⟨hp, hp'⟩, hz⟩, rfl⟩
    -- A pair without `z`-coordinates has source `v` and a target in `X₀`.
    have hs : besselLinkSource K κ p =
        Sum.elim (LinearMap.funLeft K K (Sum.inl ∘ Sum.inl) p) fun _ ↦ 0 := by
      funext k
      rcases k with i | ⟨⟩
      exacts [besselLinkSource_apply_inl p i, (besselLinkSource_apply_inr p ()).trans hz.2]
    have h := (mem_splitLink_iff_besselLinkIsometry hpos γ).1 hp
    have h' := (mem_splitLink_iff_besselLinkIsometry hpos γ').1 hp'
    rw [hs] at h h'
    refine ⟨?_, h.trans h'.symm⟩
    rw [mem_besselLinkedX₀_iff, h, besselLinkTarget_apply_inr]
    exact hz.1
  · rintro ⟨hv, heq⟩
    -- The pair `(v, Υ_γ v)` lies in both links.
    set a : κ ⊕ Unit → K := Sum.elim v fun _ ↦ 0
    set b := (besselLinkIsometry N γ).val a
    have hs := besselLinkSource_besselLinkPair (R := K) (κ := κ) a b
    have ht := besselLinkTarget_besselLinkPair (R := K) (κ := κ) a b
    refine ⟨besselLinkPair K κ a b, ⟨⟨besselLinkPair_mem_splitLink hpos γ a, ?_⟩,
      ⟨?_, ?_⟩⟩, ?_⟩
    · exact (mem_splitLink_iff_besselLinkIsometry hpos γ').2 (by rw [hs, ht, heq])
    · exact (besselLinkTarget_apply_inr _ ()).symm.trans ((congrFun ht (.inr ())).trans
        (mem_besselLinkedX₀_iff.1 hv))
    · exact (besselLinkSource_apply_inr _ ()).symm.trans (congrFun hs (.inr ()))
    · funext i
      rw [LinearMap.funLeft_apply]
      exact (besselLinkSource_apply_inl _ i).symm.trans (congrFun hs (.inl i))

/-- The common link of `γ` with itself is `X₀^γ`. -/
theorem besselCommonLink_self : besselCommonLink N γ γ = besselLinkedX₀ N γ :=
  Submodule.ext fun _ ↦ (mem_besselCommonLink_iff hpos γ γ).trans (and_iff_left rfl)

/-- The common link of `γ` and `γ'` lies in `X₀^γ ∩ X₀^γ'`. -/
theorem besselCommonLink_le_inf :
    besselCommonLink N γ γ' ≤ besselLinkedX₀ N γ ⊓ besselLinkedX₀ N γ' := fun v hv ↦ by
  obtain ⟨h, heq⟩ := (mem_besselCommonLink_iff hpos γ γ').1 hv
  refine ⟨h, mem_besselLinkedX₀_iff.2 ?_⟩
  rw [← heq]
  exact mem_besselLinkedX₀_iff.1 h

/-- The common link has the dimension of the space of pairs that lie in both links and have no
`z`-coordinates. -/
theorem finrank_besselCommonLink :
    finrank K (besselCommonLink N γ γ') =
      finrank K ↥(splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ⊓
        splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K) ⊓ besselPairZKer K κ) := by
  rw [besselCommonLink, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  -- A pair of the link is determined by its source, here `v`.
  refine (injective_iff_map_eq_zero _).2 fun ⟨p, hpz⟩ h ↦ Subtype.ext ?_
  obtain ⟨hpp, hz⟩ := Submodule.mem_inf.1 hpz
  have h₀ (j : κ) : p (.inl (.inl j)) = 0 := by
    simpa [LinearMap.funLeft_apply] using congrFun h j
  refine eq_zero_of_mem_splitLink_of_besselLinkSource_eq_zero hpos γ (Submodule.mem_inf.1 hpp).1 ?_
  funext k
  rcases k with i | ⟨⟩
  exacts [(besselLinkSource_apply_inl p i).trans (h₀ i),
    (besselLinkSource_apply_inr p ()).trans hz.2]

/-- **The corank of the common link.** The corank of the common link in `X₀^γ` is at most the
corank of `link γ ∩ link γ'` in `link γ`, which has dimension `|κ| + 1`. -/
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

omit γ' in
/-- **The dimension of `X₀^γ`.** If the frame discriminant of `γ` does not vanish, `X₀^γ` has
codimension one in `X₀`. -/
theorem finrank_besselLinkedX₀_add_one
    (hdet : (besselFramePairGram N ((γ : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)).det ≠ 0) :
    finrank K (besselLinkedX₀ N γ) + 1 = Fintype.card κ := by
  rw [← range_besselFramePerpToMiddle hpos]
  exact finrank_range_besselFramePerpToMiddle_add_one _ hdet

end TauCeti
