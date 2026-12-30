/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Operations
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Order.Pi
import TauCeti.Data.Matrix.DotProduct

/-!
# Multidegree Lie filtrations

The strict upper layer at `a` collects the layers strictly above `a` in any index preorder.
For indices in `σ → ℕ`, it can be computed using only the immediate coordinate increments.
It absorbs brackets with positive multidegrees, so maximal layers are central when
the positive layers span the Lie algebra.

The layerwise adjunction for `mapIndex` and pullback along a monotone additive map
(`comapIndex`) specializes to weighted degrees.
For finite `σ`, `weightedDegree` collects layers by weighted degree and `ofWeightedDegree`
pulls a degree filtration back to multidegrees. Taking all weights equal to one gives
the total-degree constructions of Green, Tao and Ziegler, *An inverse theorem for the
Gowers U^{s+1}[N]-norm*, Example 6.11, here for Lie algebras.
-/

public section

namespace TauCeti.LieFiltration

variable {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section StrictUpperLayer

variable {I : Type*} [Preorder I] [Add I] (F : LieFiltration I R L)

/-- The sum of the layers strictly above `a`. -/
def strictUpperLayer (a : I) : Submodule R L :=
  ⨆ b > a, F.layer b

/-- The strict upper layer as a supremum over all larger indices. -/
theorem strictUpperLayer_eq_iSup (a : I) :
    F.strictUpperLayer a = ⨆ b > a, F.layer b := (rfl)

/-- Each layer strictly above the index contributes to its strict upper layer. -/
theorem layer_le_strictUpperLayer {a b : I} (h : a < b) :
    F.layer b ≤ F.strictUpperLayer a :=
  le_iSup₂_of_le b h le_rfl

/-- Membership amounts to belonging to every submodule containing all higher layers. -/
theorem mem_strictUpperLayer_iff {a : I} {x : L} :
    x ∈ F.strictUpperLayer a ↔ ∀ N : Submodule R L, (∀ b > a, F.layer b ≤ N) → x ∈ N := by
  simp only [strictUpperLayer_eq_iSup, Submodule.mem_iSup, iSup_le_iff]

/-- The strict upper layer is contained in the original layer. -/
theorem strictUpperLayer_le (a : I) : F.strictUpperLayer a ≤ F.layer a := by
  rw [strictUpperLayer_eq_iSup]
  exact iSup₂_le fun _ h ↦ F.antitone h.le

/-- The strict upper layer vanishes precisely when all strictly larger layers vanish. -/
@[simp] theorem strictUpperLayer_eq_bot_iff {a : I} :
    F.strictUpperLayer a = ⊥ ↔ ∀ b > a, F.layer b = ⊥ := by
  simp only [strictUpperLayer_eq_iSup, iSup_eq_bot]

/-- At a maximal index of any set supporting the filtration the strict upper layer vanishes. -/
theorem strictUpperLayer_eq_bot_of_maximal {J : Set I}
    (hJ : ∀ b ∉ J, F.layer b = ⊥) {a : I} (ha : Maximal (· ∈ J) a) :
    F.strictUpperLayer a = ⊥ :=
  F.strictUpperLayer_eq_bot_iff.mpr fun b hb ↦ hJ b fun h ↦ hb.not_ge (ha.2 h hb.le)

variable {a b : I} {x y : L}

/-- Bracketing with a layer translates the index of the strict upper layer. -/
theorem lie_mem_strictUpperLayer_add [AddLeftStrictMono I]
    (hx : x ∈ F.layer b) (hy : y ∈ F.strictUpperLayer a) :
    ⁅x, y⁆ ∈ F.strictUpperLayer (b + a) := by
  have h : F.strictUpperLayer a ≤
      (F.strictUpperLayer (b + a)).comap (LieAlgebra.ad R L x) := by
    rw [strictUpperLayer_eq_iSup]
    refine iSup₂_le fun c hc z hz ↦ ?_
    rw [Submodule.mem_comap, LieAlgebra.ad_apply]
    exact F.layer_le_strictUpperLayer (add_lt_add_right hc b) (F.lie_mem hx hz)
  simpa only [Submodule.mem_comap, LieAlgebra.ad_apply] using h hy

end StrictUpperLayer

section Positive

variable {I : Type*} [Preorder I] [AddZeroClass I] (F : LieFiltration I R L)
  {a b : I} {x y : L}

/-- A bracket with an element of positive degree raises the layer strictly. -/
theorem lie_mem_strictUpperLayer [AddRightStrictMono I] (hb : 0 < b)
    (hx : x ∈ F.layer b) (hy : y ∈ F.layer a) : ⁅x, y⁆ ∈ F.strictUpperLayer a :=
  F.layer_le_strictUpperLayer (lt_add_of_pos_left a hb) (F.lie_mem hx hy)

/-- A maximal layer is central if the positive layers span the whole algebra. -/
theorem layer_le_center_of_strictUpperLayer_eq_bot [AddLeftStrictMono I]
    (hpos : F.strictUpperLayer 0 = ⊤)
    (ha : F.strictUpperLayer a = ⊥) :
    F.layer a ≤ (LieAlgebra.center R L).toSubmodule := by
  intro y hy
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro x
  have hx : x ∈ F.strictUpperLayer 0 := by
    rw [hpos]
    exact Submodule.mem_top
  have hyx := F.lie_mem_strictUpperLayer_add hy hx
  rw [add_zero, ha, Submodule.mem_bot] at hyx
  rw [← lie_skew, hyx, neg_zero]

end Positive

/-- When zero is least, the strict upper layer at zero sums all nonzero layers. -/
theorem strictUpperLayer_zero {I : Type*} [PartialOrder I] [Add I] [Zero I] [IsBotZeroClass I]
    (F : LieFiltration I R L) :
    F.strictUpperLayer 0 = ⨆ b : I, ⨆ _ : b ≠ 0, F.layer b := by
  simp only [strictUpperLayer_eq_iSup, pos_iff_ne_zero]

section Reindex

variable {I J : Type*} [Preorder I] [Add I] [Preorder J] [Add J]

/-- Pull a filtration back along a monotone additive map of indices. -/
def comapIndex (ν : I →ₙ+ J) (hν : Monotone ν) (G : LieFiltration J R L) :
    LieFiltration I R L where
  layer i := G.layer (ν i)
  antitone _ _ h := G.antitone (hν h)
  lie_mem hx hy := by
    rw [map_add]
    exact G.lie_mem hx hy

variable (ν : I →ₙ+ J) (hν : Monotone ν) (F : LieFiltration I R L) (G : LieFiltration J R L)

/-- A pulled-back layer is the original layer at the image index. -/
@[simp] theorem comapIndex_layer (i : I) :
    (G.comapIndex ν hν).layer i = G.layer (ν i) := (rfl)

/-- Layerwise comparison with a mapped filtration reduces to the image indices,
even when the index map is not monotone. -/
theorem mapIndex_le_iff [AddLeftMono J] [AddRightMono J] :
    (∀ j, (F.mapIndex ν).layer j ≤ G.layer j) ↔ ∀ i, F.layer i ≤ G.layer (ν i) := by
  simp only [mapIndex_layer, iSup_le_iff]
  exact ⟨fun h i ↦ h _ i le_rfl, fun h _ i hi ↦ (h i).trans (G.antitone hi)⟩

end Reindex

variable (F : LieFiltration (σ → ℕ) R L)

/-- To compute the strict upper layer it suffices to increment one coordinate by one. -/
theorem strictUpperLayer_eq_iSup_single [DecidableEq σ] (a : σ → ℕ) :
    F.strictUpperLayer a = ⨆ i, F.layer (a + Pi.single i 1) := by
  rw [strictUpperLayer_eq_iSup]
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (iSup_le fun i ↦ ?_)
  · obtain ⟨hab, i, hi⟩ := Pi.lt_def.mp hb
    exact le_iSup_of_le i (F.antitone
      (add_le_of_le_tsub_left_of_le hab (Pi.single_le_iff.2 (Nat.sub_pos_of_lt hi))))
  · exact F.layer_le_strictUpperLayer (lt_add_of_pos_right a (Pi.single_pos.2 Nat.one_pos))

variable [Fintype σ]

/-- Collect all layers whose weighted degree reaches the given threshold.
The constant weight `1` gives the total-degree filtration. -/
def weightedDegree (c : σ → ℕ) : LieFiltration ℕ R L :=
  F.mapIndex (dotProductBilin ℕ ℕ c).toAddHom

/-- Layer formula for the weighted-degree filtration. -/
@[simp] theorem weightedDegree_layer (c : σ → ℕ) (n : ℕ) :
    (F.weightedDegree c).layer n = ⨆ a : σ → ℕ, ⨆ _ : n ≤ ∑ i, c i * a i, F.layer a := by
  rw [weightedDegree, mapIndex_layer]
  rfl

/-- A multidegree layer contributes whenever its weight reaches the threshold. -/
theorem layer_le_weightedDegree_layer {c a : σ → ℕ} {n : ℕ} (h : n ≤ ∑ i, c i * a i) :
    F.layer a ≤ (F.weightedDegree c).layer n :=
  F.layer_le_mapIndex_layer (dotProductBilin ℕ ℕ c).toAddHom h

/-- A weighted layer consists of the elements in every common upper bound of
the multidegree layers reaching the threshold. -/
theorem mem_weightedDegree_layer_iff {c : σ → ℕ} {n : ℕ} {x : L} :
    x ∈ (F.weightedDegree c).layer n ↔
      ∀ N : Submodule R L, (∀ a : σ → ℕ, n ≤ ∑ i, c i * a i → F.layer a ≤ N) → x ∈ N := by
  simp only [weightedDegree_layer, Submodule.mem_iSup, iSup_le_iff]

/-- Degree zero is unchanged, even if some weights vanish. -/
@[simp high] theorem weightedDegree_layer_zero (c : σ → ℕ) :
    (F.weightedDegree c).layer 0 = F.layer 0 := by
  rw [weightedDegree_layer]
  exact le_antisymm (iSup₂_le fun a _ ↦ F.antitone zero_le)
    (le_iSup₂_of_le 0 (Nat.zero_le _) le_rfl)

/-- Positive weights select exactly the nonzero multidegrees at threshold one. -/
theorem weightedDegree_layer_one {c : σ → ℕ} (hc : ∀ i, 0 < c i) :
    (F.weightedDegree c).layer 1 = ⨆ b : σ → ℕ, ⨆ _ : b ≠ 0, F.layer b := by
  have h (a : σ → ℕ) : (∑ i, c i * a i) = 0 ↔ a = 0 :=
    dotProduct_eq_zero_iff_of_pos hc zero_le
  simp only [weightedDegree_layer, Nat.one_le_iff_ne_zero, ne_eq, h]

/-- The first total-degree layer is the sum of the nonzero multidegree layers. -/
theorem weightedDegree_one_layer_one :
    (F.weightedDegree 1).layer 1 = ⨆ b : σ → ℕ, ⨆ _ : b ≠ 0, F.layer b :=
  F.weightedDegree_layer_one fun _ ↦ Nat.one_pos

/-- The maximum weight on a finite supporting set bounds the degree. -/
theorem weightedDegree_layer_eq_bot (c : σ → ℕ) {J : Finset (σ → ℕ)}
    (hJ : ∀ a ∉ J, F.layer a = ⊥) {n : ℕ} (hn : J.sup (fun a ↦ ∑ i, c i * a i) < n) :
    (F.weightedDegree c).layer n = ⊥ := by
  rw [weightedDegree, mapIndex_layer_eq_bot_iff]
  intro a ha
  exact hJ a fun h ↦ hn.not_ge (ha.trans (Finset.le_sup h))

variable (G : LieFiltration ℕ R L)

/-- Pull back a degree filtration along the weighted sum of coordinates. -/
def ofWeightedDegree (c : σ → ℕ) : LieFiltration (σ → ℕ) R L :=
  G.comapIndex (dotProductBilin ℕ ℕ c).toAddHom
    (fun _ _ h ↦ dotProduct_le_dotProduct_of_nonneg_left h zero_le)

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
  exact F.mapIndex_le_iff (dotProductBilin ℕ ℕ c).toAddHom G

end TauCeti.LieFiltration
