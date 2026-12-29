/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Operations

/-!
# Multidegree Lie filtrations

For a filtration indexed by `σ → ℕ`, the strict upper layer at `a` collects the layers
strictly above `a`. It can be computed using only the immediate coordinate increments.
It absorbs brackets with positive multidegrees, so maximal layers are central when
the positive layers span the Lie algebra.

For finite `σ`, `weightedDegree` collects layers by weighted degree and `ofWeightedDegree`
pulls a degree filtration back to multidegrees. Taking all weights equal to one gives
the total-degree constructions of Green, Tao and Ziegler, *An inverse theorem for the
Gowers U^{s+1}[N]-norm*, Example 6.11, here for Lie algebras.
-/

public section

namespace TauCeti.LieFiltration

variable {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (F : LieFiltration (σ → ℕ) R L)

/-- The sum of the layers strictly above `a` in the product order. -/
def strictUpperLayer (a : σ → ℕ) : Submodule R L :=
  ⨆ b > a, F.layer b

/-- The strict upper layer as a supremum over all larger indices. -/
theorem strictUpperLayer_eq_iSup (a : σ → ℕ) :
    F.strictUpperLayer a = ⨆ b > a, F.layer b := (rfl)

/-- To compute the strict upper layer it suffices to increment one coordinate by one. -/
theorem strictUpperLayer_eq_iSup_single [DecidableEq σ] (a : σ → ℕ) :
    F.strictUpperLayer a = ⨆ i, F.layer (a + Pi.single i 1) := by
  rw [strictUpperLayer_eq_iSup]
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (iSup_le fun i ↦ ?_)
  · obtain ⟨hab, i, hi⟩ := Pi.lt_def.mp hb
    refine le_iSup_of_le i (F.antitone fun j ↦ ?_)
    by_cases h : j = i
    · subst j
      simpa using Nat.succ_le_of_lt hi
    · simpa [Pi.single_apply, h] using hab j
  · have h : a < a + Pi.single i 1 :=
      Pi.lt_def.mpr ⟨fun j ↦ Nat.le_add_right _ _, i, by simp⟩
    exact le_iSup₂_of_le _ h le_rfl

/-- The strict upper layer is contained in the original layer. -/
theorem strictUpperLayer_le (a : σ → ℕ) : F.strictUpperLayer a ≤ F.layer a := by
  rw [strictUpperLayer_eq_iSup]
  exact iSup₂_le fun _ h ↦ F.antitone h.le

/-- The strict upper layer vanishes precisely when all strictly larger layers vanish. -/
@[simp] theorem strictUpperLayer_eq_bot_iff {a : σ → ℕ} :
    F.strictUpperLayer a = ⊥ ↔ ∀ b > a, F.layer b = ⊥ := by
  simp only [strictUpperLayer_eq_iSup, iSup_eq_bot]

/-- At a maximal index of any set supporting the filtration the strict upper layer vanishes. -/
theorem strictUpperLayer_eq_bot_of_maximal {J : Set (σ → ℕ)}
    (hJ : ∀ b ∉ J, F.layer b = ⊥) {a : σ → ℕ} (ha : Maximal (· ∈ J) a) :
    F.strictUpperLayer a = ⊥ :=
  F.strictUpperLayer_eq_bot_iff.mpr fun b hb ↦ hJ b fun h ↦ hb.not_ge (ha.2 h hb.le)

variable {a b : σ → ℕ} {x y : L}

/-- A bracket with an element of nonzero multidegree raises the layer strictly. -/
theorem lie_mem_strictUpperLayer (hb : b ≠ 0) (hx : x ∈ F.layer b) (hy : y ∈ F.layer a) :
    ⁅x, y⁆ ∈ F.strictUpperLayer a := by
  have h : 0 < b := pos_iff_ne_zero.mpr hb
  rw [strictUpperLayer_eq_iSup]
  exact Submodule.mem_iSup_of_mem (b + a)
    (Submodule.mem_iSup_of_mem (lt_add_of_pos_left a h) (F.lie_mem hx hy))

/-- Bracketing with a layer translates the index of the strict upper layer. -/
theorem lie_mem_strictUpperLayer_add (hx : x ∈ F.layer b) (hy : y ∈ F.strictUpperLayer a) :
    ⁅x, y⁆ ∈ F.strictUpperLayer (b + a) := by
  have h : F.strictUpperLayer a ≤
      (F.strictUpperLayer (b + a)).comap (LieAlgebra.ad R L x) := by
    rw [strictUpperLayer_eq_iSup, strictUpperLayer_eq_iSup]
    refine iSup₂_le fun c hc z hz ↦ ?_
    rw [Submodule.mem_comap, LieAlgebra.ad_apply]
    exact Submodule.mem_iSup_of_mem (b + c)
      (Submodule.mem_iSup_of_mem (add_lt_add_right hc b) (F.lie_mem hx hz))
  simpa only [Submodule.mem_comap, LieAlgebra.ad_apply] using h hy

/-- The strict upper layer at zero is the sum of all nonzero multidegree layers. -/
theorem strictUpperLayer_zero :
    F.strictUpperLayer 0 = ⨆ b : σ → ℕ, ⨆ _ : b ≠ 0, F.layer b := by
  simp only [strictUpperLayer_eq_iSup, pos_iff_ne_zero]

/-- A maximal layer is central if the positive layers span the whole algebra. -/
theorem layer_le_center_of_strictUpperLayer_eq_bot
    (hpos : (⨆ b : σ → ℕ, ⨆ _ : b ≠ 0, F.layer b) = ⊤)
    (ha : F.strictUpperLayer a = ⊥) :
    F.layer a ≤ (LieAlgebra.center R L).toSubmodule := by
  intro y hy
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro x
  have hx : x ∈ F.strictUpperLayer 0 := by
    rw [strictUpperLayer_zero, hpos]
    exact Submodule.mem_top
  have hyx := F.lie_mem_strictUpperLayer_add hy hx
  rw [add_zero, ha, Submodule.mem_bot] at hyx
  rw [← lie_skew, hyx, neg_zero]

variable [Fintype σ]

/-- Collect all layers whose weighted degree reaches the given threshold.
The constant weight `1` gives the total-degree filtration. -/
def weightedDegree (c : σ → ℕ) : LieFiltration ℕ R L :=
  F.mapIndex ⟨fun a ↦ ∑ i, c i * a i, by intros; simp [mul_add, Finset.sum_add_distrib]⟩

/-- Layer formula for the weighted-degree filtration. -/
@[simp] theorem weightedDegree_layer (c : σ → ℕ) (n : ℕ) :
    (F.weightedDegree c).layer n = ⨆ a : σ → ℕ, ⨆ _ : n ≤ ∑ i, c i * a i, F.layer a := by
  rw [weightedDegree, mapIndex_layer]
  rfl

/-- Degree zero is unchanged, even if some weights vanish. -/
@[simp high] theorem weightedDegree_layer_zero (c : σ → ℕ) :
    (F.weightedDegree c).layer 0 = F.layer 0 := by
  rw [weightedDegree_layer]
  exact le_antisymm (iSup₂_le fun a _ ↦ F.antitone fun i ↦ Nat.zero_le _)
    (le_iSup₂_of_le 0 (Nat.zero_le _) le_rfl)

/-- The first total-degree layer is the sum of the nonzero multidegree layers. -/
theorem weightedDegree_one_layer_one :
    (F.weightedDegree 1).layer 1 = ⨆ b : σ → ℕ, ⨆ _ : b ≠ 0, F.layer b := by
  have h (a : σ → ℕ) : (∑ i, a i) = 0 ↔ a = 0 := by
    simp [funext_iff]
  simp only [weightedDegree_layer, Pi.one_apply, one_mul, Nat.one_le_iff_ne_zero, ne_eq, h]

/-- The maximum weight on a finite supporting set bounds the degree. -/
theorem weightedDegree_layer_eq_bot (c : σ → ℕ) {J : Finset (σ → ℕ)}
    (hJ : ∀ a ∉ J, F.layer a = ⊥) {n : ℕ} (hn : J.sup (fun a ↦ ∑ i, c i * a i) < n) :
    (F.weightedDegree c).layer n = ⊥ := by
  rw [weightedDegree, mapIndex_layer_eq_bot_iff]
  intro a ha
  exact hJ a fun h ↦ hn.not_ge (ha.trans (Finset.le_sup h))

variable (G : LieFiltration ℕ R L)

/-- Pull back a degree filtration along the weighted sum of coordinates. -/
def ofWeightedDegree (c : σ → ℕ) : LieFiltration (σ → ℕ) R L where
  layer a := G.layer (∑ i, c i * a i)
  antitone _ _ h := G.antitone (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (h i))
  lie_mem hx hy := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact G.lie_mem hx hy

/-- Layer formula for the pullback along a weighted sum. -/
@[simp] theorem ofWeightedDegree_layer (c a : σ → ℕ) :
    (G.ofWeightedDegree c).layer a = G.layer (∑ i, c i * a i) := (rfl)

/-- The pullback is supported on the downset of weighted degrees at most `s` if
the original filtration vanishes at `s + 1`. -/
theorem ofWeightedDegree_layer_eq_bot (c a : σ → ℕ) {s : ℕ} (hs : G.layer (s + 1) = ⊥)
    (ha : s < ∑ i, c i * a i) : (G.ofWeightedDegree c).layer a = ⊥ := by
  rw [ofWeightedDegree_layer]
  exact eq_bot_iff.mpr ((G.antitone ha).trans_eq hs)

/-- Collecting layers by weight is left adjoint to pulling a filtration back by weight,
with both filtrations compared layer by layer. -/
theorem weightedDegree_le_iff (c : σ → ℕ) :
    (∀ n, (F.weightedDegree c).layer n ≤ G.layer n) ↔
      ∀ a, F.layer a ≤ (G.ofWeightedDegree c).layer a := by
  simp only [weightedDegree_layer, ofWeightedDegree_layer, iSup_le_iff]
  exact ⟨fun h a ↦ h _ a le_rfl, fun h _ a ha ↦ (h a).trans (G.antitone ha)⟩

end TauCeti.LieFiltration
