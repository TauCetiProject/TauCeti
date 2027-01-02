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

variable (F : LieFiltration (σ → ℕ) R L)

/-- To compute the strict upper layer it suffices to increment one coordinate by one. -/
theorem strictUpperLayer_eq_iSup_single [DecidableEq σ] (a : σ → ℕ) :
    F.strictUpperLayer a = ⨆ i, F.layer (a + Pi.single i 1) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rw [strictUpperLayer_eq_iSup]
    refine iSup₂_le fun b hb ↦ ?_
    obtain ⟨hab, i, hi⟩ := Pi.lt_def.mp hb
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
  simpa only [weightedDegree_layer, ge_iff_le, zero_le, iSup_true] using
    biSup_ge_eq_of_antitone F.antitone 0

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
    (G.ofWeightedDegree c).layer a = G.layer (∑ i, c i * a i) :=
  G.comapIndex_layer (dotProductBilin ℕ ℕ c).toAddHom
    (fun _ _ h ↦ dotProduct_le_dotProduct_of_nonneg_left h zero_le) a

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
  simp only [ofWeightedDegree_layer]
  exact F.mapIndex_le_iff (dotProductBilin ℕ ℕ c).toAddHom G

end TauCeti.LieFiltration
