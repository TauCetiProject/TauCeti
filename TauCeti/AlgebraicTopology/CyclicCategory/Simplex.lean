/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.AlgebraicTopology.CyclicCategory.Duality
public import TauCeti.AlgebraicTopology.CyclicCategory.Factorization
public import TauCeti.Geometry.Convex.ConvexSpace.PrefixSum
import TauCeti.Algebra.AddConstMap
import TauCeti.Data.Int.DivMod
import Mathlib.Tactic.LinearCombination

/-!
# The topological paracyclic simplices

The topological `n`-simplex is the space of ways to cut the interval `[0, 1]` into `n + 1`
consecutive intervals of length at least `0`. The paracyclic `n`-simplex `ParacyclicSimplex n` is
the space of ways to cut the real line into intervals indexed by `ℤ`, periodically: translation by
`n + 1` on the indices is translation by `1` on the line. A point is recorded by the left end points
`F x` of the intervals `[F x, F (x + 1)]`, that is, by a monotone map `F : ℤ → ℝ` with
`F (x + (n + 1)) = F x + 1`.

The group `ℝ` acts by translating the line. The spaces are functorial in the paracyclic category
`Λ_∞`: a morphism `f : [m] ⟶ [n]`, a monotone map `ℤ → ℤ`, merges the intervals with the same
image. The left end point of the interval with index `y` is then `F (min {x | y ≤ f x})`, so `F` is
sent to its composite with the left adjoint of `f`. The action of `ℝ` commutes with these maps, and
the points with `F 0 = 0` form the topological `n`-simplex, compatibly with the inclusion
`Δ ⥤ Λ_∞`. Every point `F` is the translate by `F 0` of a point of the topological `n`-simplex.
These spaces give rise to the circle action on the realization of a cyclic set.

## Main definitions

* `TauCeti.ParacyclicSimplex n`: the topological paracyclic `n`-simplex, with its topology and its
  action of `ℝ`.
* `TauCeti.ParacyclicSimplex.map`: the map given by a morphism of `Λ_∞`.
* `TauCeti.ParacyclicSimplex.ofStdSimplex`: the inclusion of the topological `n`-simplex.

## Main results

* `TauCeti.ParacyclicSimplex.map_vadd`: the action of `ℝ` commutes with the morphisms of `Λ_∞`.
* `TauCeti.ParacyclicSimplex.one_vadd`: translation by `1` is the action of `τ_n ^ (n + 1)`.
* `TauCeti.ParacyclicSimplex.map_ofSimplex_ofStdSimplex`: the inclusion of the topological
  simplices is natural in `Δ`.
* `TauCeti.ParacyclicSimplex.exists_ofStdSimplex_eq`,
  `TauCeti.ParacyclicSimplex.exists_vadd_ofStdSimplex_eq`: its image, and its translates.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B, Construction B.9.
-/

public section

open CategoryTheory Convexity Simplicial
open scoped AddConstMap

namespace TauCeti

open ParacyclicCategory

/-- A point of the topological paracyclic `n`-simplex: a monotone map `F : ℤ → ℝ` with
`F (x + (n + 1)) = F x + 1`. It cuts the real line into the intervals `[F x, F (x + 1)]`. -/
@[ext]
structure ParacyclicSimplex (n : ℕ) where
  /-- The point given by a monotone `AddConstMap`. -/
  ofAddConstMap ::
  /-- The underlying map `ℤ →+c[n + 1, 1] ℝ`. -/
  toAddConstMap : ℤ →+c[(n : ℤ) + 1, (1 : ℝ)] ℝ
  /-- The underlying map is monotone. -/
  monotone : Monotone toAddConstMap

namespace ParacyclicSimplex

variable {l m n : ℕ}

instance : FunLike (ParacyclicSimplex n) ℤ ℝ where
  coe F := F.toAddConstMap
  coe_injective _ _ h := ParacyclicSimplex.ext (DFunLike.coe_injective h)

instance : AddConstMapClass (ParacyclicSimplex n) ℤ ℝ ((n : ℤ) + 1) 1 where
  map_add_const F := F.toAddConstMap.map_add_const'

lemma monotone_coe (F : ParacyclicSimplex n) : Monotone F :=
  F.monotone

lemma map_add_len (F : ParacyclicSimplex n) (x : ℤ) : F (x + ((n : ℤ) + 1)) = F x + 1 :=
  AddConstMapClass.map_add_const F x

lemma map_add_mul (F : ParacyclicSimplex n) (x k : ℤ) : F (x + k * ((n : ℤ) + 1)) = F x + k := by
  rw [← smul_eq_mul k, AddConstMapClass.map_add_zsmul, zsmul_one]

/-- A point of the paracyclic `n`-simplex is determined by its values at `j, …, j + n`. -/
lemma ext_of_le (j : ℤ) {F G : ParacyclicSimplex n}
    (h : ∀ k : ℕ, k ≤ n → F (j + k) = G (j + k)) : F = G := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  obtain ⟨r, hr, q, hq⟩ := Int.exists_lt_eq_add_mul n.succ_pos (x - j)
  obtain rfl : x = j + r + q * ((n : ℤ) + 1) := by push_cast at hq; linear_combination hq
  rw [map_add_mul, map_add_mul, h r (Nat.le_of_lt_succ hr)]

/-! ### Functoriality in the paracyclic category -/

/-- The map of paracyclic simplices given by a morphism `f : [m] ⟶ [n]` of `Λ_∞`. It merges the
intervals with the same image under `f`. -/
def map (f : mk m ⟶ mk n) (F : ParacyclicSimplex m) : ParacyclicSimplex n where
  toAddConstMap := F.toAddConstMap.comp (leftAdjoint f).toAddConstMap
  monotone := F.monotone.comp (leftAdjoint f).monotone

@[simp]
lemma map_apply (f : mk m ⟶ mk n) (F : ParacyclicSimplex m) (y : ℤ) :
    map f F y = F (leftAdjoint f y) :=
  (rfl)

@[simp]
lemma map_id (F : ParacyclicSimplex n) : map (𝟙 (mk n)) F = F :=
  DFunLike.ext _ _ fun y ↦ by rw [map_apply, leftAdjoint_id, id_apply]

lemma map_comp (f : mk l ⟶ mk m) (g : mk m ⟶ mk n) (F : ParacyclicSimplex l) :
    map (f ≫ g) F = map g (map f F) :=
  DFunLike.ext _ _ fun y ↦ by simp only [map_apply, leftAdjoint_comp, comp_apply]

/-- The power `τ_n ^ j` of the cyclic operator shifts the indices of the intervals by `j`. -/
lemma map_τZPow_apply (j : ℤ) (F : ParacyclicSimplex n) (y : ℤ) :
    map (τZPow n j) F y = F (y + j) := by
  rw [map_apply, leftAdjoint_eq_inv, inv_τZPow, τZPow_apply, sub_neg_eq_add]

/-! ### The action of the real line -/

/-- The real line acts on the paracyclic simplices by translation. -/
instance : AddAction ℝ (ParacyclicSimplex n) where
  vadd θ F :=
    { toAddConstMap := ⟨fun x ↦ θ + F x, fun x ↦ by
        rw [AddConstMapClass.map_add_const, add_assoc]⟩
      monotone := fun _ _ h ↦ add_le_add_right (F.monotone_coe h) θ }
  zero_vadd F := DFunLike.ext _ _ fun x ↦ zero_add (F x)
  add_vadd θ η F := DFunLike.ext _ _ fun x ↦ add_assoc θ η (F x)

@[simp]
lemma vadd_apply (θ : ℝ) (F : ParacyclicSimplex n) (x : ℤ) : (θ +ᵥ F) x = θ + F x :=
  (rfl)

/-- The action of the real line commutes with the morphisms of `Λ_∞`. -/
lemma map_vadd (f : mk m ⟶ mk n) (θ : ℝ) (F : ParacyclicSimplex m) :
    map f (θ +ᵥ F) = θ +ᵥ map f F :=
  DFunLike.ext _ _ fun y ↦ by simp only [map_apply, vadd_apply]

/-- Translation by `1` is the action of the automorphism `τ_n ^ (n + 1)` of `[n]` in `Λ_∞`. -/
lemma one_vadd (F : ParacyclicSimplex n) :
    (1 : ℝ) +ᵥ F = map (τZPow n ((n : ℤ) + 1)) F :=
  DFunLike.ext _ _ fun y ↦ by
    rw [vadd_apply, map_τZPow_apply, map_add_len, add_comm]

/-! ### The topology -/

/-- The topology of pointwise convergence. -/
instance : TopologicalSpace (ParacyclicSimplex n) :=
  .induced (fun F ↦ (F : ℤ → ℝ)) inferInstance

lemma continuous_iff {Z : Type*} [TopologicalSpace Z] {F : Z → ParacyclicSimplex n} :
    Continuous F ↔ ∀ x, Continuous fun z ↦ F z x :=
  continuous_induced_rng.trans continuous_pi_iff

@[fun_prop]
lemma continuous_apply (x : ℤ) : Continuous fun F : ParacyclicSimplex n ↦ F x :=
  continuous_iff.1 continuous_id x

instance : ContinuousVAdd ℝ (ParacyclicSimplex n) where
  continuous_vadd := continuous_iff.2 fun x ↦
    continuous_fst.add ((continuous_apply x).comp continuous_snd)

lemma continuous_map (f : mk m ⟶ mk n) : Continuous (map f) :=
  continuous_iff.2 fun x ↦ by simp only [map_apply]; fun_prop

/-! ### The topological simplex -/

/-- The point of the paracyclic simplex given by a point `w` of the topological simplex: the
intervals with indices `0, …, n` are consecutive, of lengths `w 0, …, w n`, and start at `0`. -/
def ofStdSimplex (w : StdSimplex ℝ (Fin (n + 1))) : ParacyclicSimplex n where
  toAddConstMap := (AddConstMap.extendFin 1 fun i : Fin (n + 1) ↦
    w.prefixSum i.castSucc).replaceConsts _ _ (Nat.cast_succ n) rfl
  monotone := by
    rw [AddConstMap.coe_replaceConsts]
    refine AddConstMap.monotone_extendFin
      (w.monotone_prefixSum.comp Fin.strictMono_castSucc.monotone) fun i ↦ ?_
    simpa using w.monotone_prefixSum i.castSucc.le_last

/-- The values of `ofStdSimplex w` at `0, …, n + 1` are the prefix sums of `w`. -/
@[simp]
lemma ofStdSimplex_natCast (w : StdSimplex ℝ (Fin (n + 1))) (k : Fin (n + 2)) :
    ofStdSimplex w (k : ℕ) = w.prefixSum k := by
  have h (i : Fin (n + 1)) : ofStdSimplex w (i : ℕ) = w.prefixSum i.castSucc :=
    AddConstMap.extendFin_natCast 1 (fun i : Fin (n + 1) ↦ w.prefixSum i.castSucc) i
  induction k using Fin.lastCases with
  | cast i => exact h i
  | last =>
    have h₀ := map_add_len (ofStdSimplex w) 0
    have h₁ := h 0
    simp only [Fin.val_zero, Nat.cast_zero, Fin.castSucc_zero, StdSimplex.prefixSum_zero] at h₁
    rw [StdSimplex.prefixSum_last, Fin.val_last, Nat.cast_succ, ← zero_add ((n : ℤ) + 1), h₀, h₁,
      zero_add]

@[simp]
lemma ofStdSimplex_zero (w : StdSimplex ℝ (Fin (n + 1))) : ofStdSimplex w 0 = 0 := by
  simpa using ofStdSimplex_natCast w 0

lemma continuous_ofStdSimplex : Continuous (ofStdSimplex (n := n)) := by
  refine continuous_iff.2 fun x ↦ ?_
  obtain ⟨r, hr, q, rfl⟩ := Int.exists_lt_eq_add_mul n.succ_pos x
  have h (w : StdSimplex ℝ (Fin (n + 1))) : ofStdSimplex w ((r : ℤ) + (n.succ : ℤ) * q) =
      ∑ i : Fin (n + 1) with i.val < r, w.weights i + q := by
    rw [mul_comm, Nat.cast_succ, map_add_mul, ← TauCeti.prefixSum_def]
    exact congrArg (· + (q : ℝ)) ((ofStdSimplex_natCast w ⟨r, by omega⟩).trans
      (w.prefixSum_def _))
  simp only [h]
  fun_prop

/-- The inclusion of the topological simplices into the paracyclic simplices is natural in `Δ`. -/
lemma map_ofSimplex_ofStdSimplex (α : ⦋m⦌ ⟶ ⦋n⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    map (ofSimplex α) (ofStdSimplex w) = ofStdSimplex (w.map α) := by
  refine ext_of_le 0 fun k hk ↦ ?_
  have gc := gc_leftAdjoint (ofSimplex α)
  -- The left adjoint of `α` sends `k` to some `k'` with `0 ≤ k' ≤ m + 1`, and `α` sends exactly
  -- the vertices below `k'` to vertices below `k`.
  have h₀ : 0 ≤ leftAdjoint (ofSimplex α) k := by
    by_contra! h
    have h₁ := (gc k (-1)).1 (by omega)
    have h₂ := map_add_mul_mk (ofSimplex α) (-1) 1
    rw [show (-1 + 1 * ((m : ℤ) + 1)) = m by ring, ofSimplex_apply_of_le α le_rfl] at h₂
    have := (α.toOrderHom ⟨m, m.lt_succ_self⟩).isLt
    simp only [SimplexCategory.len_mk] at this
    omega
  have h₁ : leftAdjoint (ofSimplex α) k ≤ m + 1 := by
    have h₂ := map_add_mul_mk (ofSimplex α) 0 1
    rw [ofSimplex_apply_zero, zero_add, one_mul] at h₂
    exact (gc _ _).2 (by omega)
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le h₀
  have hk₂ : k < n + 2 := by omega
  have hk₂' : k' < m + 2 := by omega
  have key := StdSimplex.prefixSum_map_of_lt_iff (m := m + 1) (n := n + 1) (g := α) w ⟨k, hk₂⟩
      ⟨k', hk₂'⟩ fun j ↦ by
    have := gc k j
    rw [hk', ofSimplex_apply] at this
    -- `α j` is `α.toOrderHom j` by definition of the coercion of `α` to a function.
    change ((α.toOrderHom j : ℕ) < k) ↔ (j : ℕ) < k'
    omega
  rw [zero_add, map_apply, hk']
  exact (ofStdSimplex_natCast w ⟨k', hk₂'⟩).trans
    (key.symm.trans (ofStdSimplex_natCast (n := n) (w.map α) ⟨k, hk₂⟩).symm)

/-- The points of the paracyclic simplex with `F 0 = 0` form the topological simplex. -/
lemma exists_ofStdSimplex_eq {F : ParacyclicSimplex n} (h : F 0 = 0) :
    ∃ w, ofStdSimplex w = F := by
  refine ⟨(StdSimplex.equivPrefixSum ℝ (n + 1)).symm ⟨fun k ↦ F (k : ℕ), by simpa using h, ?_,
    fun i j hij ↦ F.monotone_coe (by exact_mod_cast hij)⟩, ext_of_le 0 fun k hk ↦ ?_⟩
  · simpa [h] using map_add_len F 0
  · simpa using ofStdSimplex_natCast ((StdSimplex.equivPrefixSum ℝ (n + 1)).symm _) ⟨k, by omega⟩

/-- Every point of the paracyclic simplex is a translate of a point of the topological simplex. -/
lemma exists_vadd_ofStdSimplex_eq (F : ParacyclicSimplex n) :
    ∃ w, F 0 +ᵥ ofStdSimplex w = F := by
  obtain ⟨w, hw⟩ := exists_ofStdSimplex_eq (F := -F 0 +ᵥ F) (by simp)
  exact ⟨w, by rw [hw, vadd_vadd, add_neg_cancel, zero_vadd]⟩

end ParacyclicSimplex

end TauCeti
