/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Initial

/-!
# Initial matroids of flags and the Bergman fan

For a chain `𝓕` of subsets of the ground set of a matroid `M` (for instance a flag of flats) and
positive coefficients `c`, the weight `w = ∑_{F ∈ 𝓕} c_F 1_F` lies in the relative interior of
the cone spanned by the indicators of the members of `𝓕`. Its maximum-weight bases are exactly the
bases `B` of `M` such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`
(`Matroid.isMaxWeightBase_sum_indicator_iff`). So the initial matroid `M_w` depends only on the
chain and not on the coefficients (`Matroid.initial_sum_indicator`), and we call it
`Matroid.flagInitial`. As for every initial matroid, its ground set is that of `M`, loops
included. The Bergman fan of `M` is the set of weights whose initial matroid is loopless
(`Matroid.bergmanFan`).

## Main definitions

* `Matroid.flagInitial M 𝓕`: the initial matroid of the weight `∑_{F ∈ 𝓕} 1_F`.
* `Matroid.bergmanFan M R`: the weights `w : α → R` such that `M.initial w` is loopless.

## Main results

* `Matroid.isMaxWeightBase_sum_indicator_iff`: the maximum-weight bases of `∑_{F ∈ 𝓕} c_F 1_F`
  are the bases adapted to the chain `𝓕`.
* `Matroid.initial_sum_indicator`: `M_w = M.flagInitial 𝓕` for every such weight with positive
  coefficients.
* `Matroid.mem_bergmanFan_iff`: a weight lies in the Bergman fan when every element of the ground
  set lies in some maximum-weight base.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definitions 2.5–2.8 and Proposition 2.9.
-/

public section

open Set

namespace Matroid

variable {α R : Type*} {M : Matroid α} {B : Set α} {𝓕 : Finset (Set α)}

section Weight

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] {c : Set α → R}

/-- **Maximum-weight bases of a flag weight.** For a chain `𝓕` of subsets of the ground set and
positive coefficients `c`, the bases of maximum weight `∑_{F ∈ 𝓕} c_F 1_F` are the bases `B` of
`M` such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`. -/
theorem isMaxWeightBase_sum_indicator_iff [M.RankFinite] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (hc : ∀ F ∈ 𝓕, 0 < c F) :
    M.IsMaxWeightBase (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) B ↔
      M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis (B ∩ F) F := by
  refine ⟨fun hB ↦ ⟨hB.isBase, fun F hF ↦ ?_⟩, fun ⟨hB, hBF⟩ ↦ ?_⟩
  · -- Otherwise some `e ∈ F \ B` extends `B ∩ F`; exchanging it for an element `f` of its
    -- fundamental circuit outside `F` gives a heavier base.
    by_contra hBF
    obtain ⟨J, hJ⟩ := M.exists_isBasis F (hE F hF)
    obtain ⟨e, ⟨heJ, heBF⟩, hei⟩ :=
      (hB.isBase.indep.subset inter_subset_left).exists_insert_of_not_isBasis inter_subset_right
        hBF hJ
    have heF : e ∈ F := hJ.subset heJ
    have heB : e ∉ B := fun h ↦ heBF ⟨h, heF⟩
    obtain ⟨f, hfC, hfBF⟩ : ∃ f ∈ M.fundCircuit e B, f ∉ insert e (B ∩ F) := by
      by_contra! h
      exact (hB.isBase.fundCircuit_isCircuit (hE F hF heF) heB).dep.not_indep (hei.subset h)
    have hfB : f ∈ B := by
      rcases M.fundCircuit_subset_insert e B hfC with rfl | h
      · exact (hfBF (mem_insert _ _)).elim
      · exact h
    have hfF : f ∉ F := fun h ↦ hfBF (mem_insert_of_mem _ ⟨hfB, h⟩)
    have hfe : f ≠ e := fun h ↦ hfBF (h ▸ mem_insert _ _)
    have hB' : M.IsBase (insert e (B \ {f})) := by
      rw [insert_sdiff_singleton_comm hfe.symm]
      refine hB.isBase.exchange_isBase_of_indep' hfB heB ?_
      exact (hB.isBase.indep.mem_fundCircuit_iff (hB.isBase.closure_eq ▸ hE F hF heF) heB).1 hfC
    refine (hB.le_of_isBase_exchange heB hfB hB').not_gt ?_
    simp only [Finset.sum_apply]
    refine Finset.sum_lt_sum (fun G hG ↦ ?_) ⟨F, hF, by simp [heF, hfF, hc F hF]⟩
    by_cases hfG : f ∈ G
    · -- A member of the chain containing `f ∉ F` contains `F`, hence `e`.
      have heG : e ∈ G := by
        rcases h𝓕.total hG hF with h | h
        · exact (hfF (h hfG)).elim
        · exact h heF
      simp [hfG, heG]
    · by_cases heG : e ∈ G <;> simp [hfG, heG, (hc G hG).le]
  · refine (hB.isMaxWeightBase_iff_forall_exchange).2 fun e f he _ hB' ↦ ?_
    simp only [Finset.sum_apply]
    refine Finset.sum_le_sum fun G hG ↦ ?_
    by_cases heG : e ∈ G
    · -- Every `G ∈ 𝓕` containing `e` contains `f`, as `insert e (B ∩ G)` is dependent.
      have hfG : f ∈ G := by
        by_contra hfG
        refine ((hBF G hG).insert_dep ⟨heG, fun h ↦ he h.1⟩).not_indep (hB'.indep.subset ?_)
        exact insert_subset_insert fun x hx ↦ ⟨hx.1, fun h ↦ hfG (h ▸ hx.2)⟩
      simp [heG, hfG]
    · by_cases hfG : f ∈ G <;> simp [hfG, heG, (hc G hG).le]

/-- The flag initial matroid `M_𝓕`: the initial matroid of the weight `∑_{F ∈ 𝓕} 1_F`. For a chain
`𝓕` of subsets of the ground set, it is the initial matroid of every weight `∑_{F ∈ 𝓕} c_F 1_F`
with positive coefficients (`Matroid.initial_sum_indicator`). It retains every element of the
ground set, loops included. -/
noncomputable def flagInitial (M : Matroid α) [M.Finite] (𝓕 : Finset (Set α)) : Matroid α :=
  M.initial (∑ F ∈ 𝓕, F.indicator 1 : α → ℕ)

theorem flagInitial_def (M : Matroid α) [M.Finite] (𝓕 : Finset (Set α)) :
    M.flagInitial 𝓕 = M.initial (∑ F ∈ 𝓕, F.indicator 1 : α → ℕ) := (rfl)

variable [M.Finite]

/-- The flag initial matroid has the ground set of `M`. -/
@[simp] theorem flagInitial_ground (𝓕 : Finset (Set α)) : (M.flagInitial 𝓕).E = M.E :=
  initial_ground M _

/-- The bases of the flag initial matroid are the bases of `M` adapted to the chain `𝓕`. -/
theorem flagInitial_isBase_iff (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) :
    (M.flagInitial 𝓕).IsBase B ↔ M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis (B ∩ F) F := by
  rw [flagInitial_def, initial_isBase_iff]
  exact isMaxWeightBase_sum_indicator_iff h𝓕 hE fun _ _ ↦ Nat.one_pos

/-- **The initial matroid of a flag weight depends only on the flag.** For a chain `𝓕` of
subsets of the ground set, every weight `∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients, that is,
every weight in the relative interior of the cone of `𝓕`, has the initial matroid
`M.flagInitial 𝓕`. -/
theorem initial_sum_indicator (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (hc : ∀ F ∈ 𝓕, 0 < c F) :
    M.initial (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = M.flagInitial 𝓕 := by
  refine ext_isBase (by simp) fun B _ ↦ ?_
  rw [initial_isBase_iff, isMaxWeightBase_sum_indicator_iff h𝓕 hE hc,
    flagInitial_isBase_iff h𝓕 hE]

/-- The flag initial matroid of the empty flag is `M`. -/
@[simp] theorem flagInitial_empty : M.flagInitial ∅ = M := by
  rw [flagInitial_def, Finset.sum_empty]
  exact initial_const M 0

end Weight

section BergmanFan

variable (R) [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- The Bergman fan of a matroid `M`: the weights `w : α → R` whose initial matroid `M_w` is
loopless. -/
def bergmanFan (M : Matroid α) [M.Finite] : Set (α → R) :=
  {w | (M.initial w).Loopless}

theorem bergmanFan_def (M : Matroid α) [M.Finite] :
    M.bergmanFan R = {w | (M.initial w).Loopless} := (rfl)

variable {R} [M.Finite]

/-- A weight lies in the Bergman fan exactly when every element of the ground set lies in some
base of maximum weight. -/
theorem mem_bergmanFan_iff {w : α → R} :
    w ∈ M.bergmanFan R ↔ ∀ e ∈ M.E, ∃ B, M.IsMaxWeightBase w B ∧ e ∈ B := by
  simp only [bergmanFan_def, mem_ofPred_eq, loopless_iff_forall_not_isLoop, initial_ground,
    initial_isLoop_iff, not_and, not_forall, not_not]
  exact forall₂_congr fun e he ↦ by simp [he]

end BergmanFan

end Matroid
