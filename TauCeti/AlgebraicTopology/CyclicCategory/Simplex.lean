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
import TauCeti.Geometry.Convex.ConvexSpace.Topology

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
the topological `n`-simplex maps injectively onto the set of points with `F 0 = 0`, compatibly with
the inclusion `Δ ⥤ Λ_∞`. Every point `F` is the translate by `F 0` of a point of the topological
`n`-simplex. These spaces give rise to the circle action on the realization of a cyclic set.

A point `F` can also be cut at the origin. If the interval with index `j` contains the origin
(`ParacyclicSimplex.CutsAt`), then splitting it there gives `n + 2` intervals which subdivide
`[0, 1]`, that is, a point `F.cut j` of the topological `(n + 1)`-simplex. The morphism
`cutHom n j : [n + 1] ⟶ [n]` of `Λ_∞` glues the two parts back together.

## Main definitions

* `TauCeti.ParacyclicSimplex n`: the topological paracyclic `n`-simplex, with its topology and its
  action of `ℝ`.
* `TauCeti.ParacyclicSimplex.map`: the map given by a morphism of `Λ_∞`.
* `TauCeti.ParacyclicSimplex.ofStdSimplex`: the inclusion of the topological `n`-simplex.
* `TauCeti.ParacyclicSimplex.cut`, `TauCeti.ParacyclicSimplex.cutHom`: cutting at the origin.

## Main results

* `TauCeti.ParacyclicSimplex.map_vadd`: the action of `ℝ` commutes with the morphisms of `Λ_∞`.
* `TauCeti.ParacyclicSimplex.one_vadd`: translation by `1` is the action of `τ_n ^ (n + 1)`.
* `TauCeti.ParacyclicSimplex.map_ofSimplex_ofStdSimplex`: the inclusion of the topological
  simplices is natural in `Δ`.
* `TauCeti.ParacyclicSimplex.ofStdSimplex_injective`,
  `TauCeti.ParacyclicSimplex.range_ofStdSimplex`,
  `TauCeti.ParacyclicSimplex.exists_vadd_ofStdSimplex_eq`: it is injective, its image, and its
  translates.
* `TauCeti.ParacyclicSimplex.map_cutHom_ofStdSimplex_cut`: gluing `F.cut j` recovers `F`.
* `TauCeti.ParacyclicSimplex.exists_cut_map`: cutting at the origin is natural in `Λ_∞`.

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
  coe_injective := by
    rintro ⟨F, _⟩ ⟨G, _⟩ h
    obtain rfl : F = G := DFunLike.coe_injective h
    rfl

@[ext]
protected lemma ext {F G : ParacyclicSimplex n} (h : ∀ x, F x = G x) : F = G :=
  DFunLike.ext _ _ h

@[simp]
lemma coe_toAddConstMap (F : ParacyclicSimplex n) : ⇑F.toAddConstMap = F :=
  (rfl)

@[simp]
lemma coe_ofAddConstMap (f : ℤ →+c[(n : ℤ) + 1, (1 : ℝ)] ℝ) (hf : Monotone f) :
    ⇑(ofAddConstMap f hf) = f :=
  (rfl)

instance : AddConstMapClass (ParacyclicSimplex n) ℤ ℝ ((n : ℤ) + 1) 1 where
  map_add_const F := F.toAddConstMap.map_add_const'

lemma monotone_coe (F : ParacyclicSimplex n) : Monotone F :=
  F.monotone

lemma map_add_len (F : ParacyclicSimplex n) (x : ℤ) : F (x + ((n : ℤ) + 1)) = F x + 1 :=
  AddConstMapClass.map_add_const F x

lemma map_add_mul_len (F : ParacyclicSimplex n) (x k : ℤ) :
    F (x + k * ((n : ℤ) + 1)) = F x + k := by
  rw [← smul_eq_mul k, AddConstMapClass.map_add_zsmul, zsmul_one]

/-- A point of the paracyclic `n`-simplex is determined by its values at `j, …, j + n`. -/
lemma ext_of_le (j : ℤ) {F G : ParacyclicSimplex n}
    (h : ∀ k : ℕ, k ≤ n → F (j + k) = G (j + k)) : F = G := by
  refine AddConstMapClass.eq_of_eqOn_Ico (a := (n : ℤ) + 1) (by omega) j fun x ⟨h₀, h₁⟩ ↦ ?_
  obtain ⟨k, rfl⟩ := Int.le.dest h₀
  exact h k (by omega)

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
instance : VAdd ℝ (ParacyclicSimplex n) where
  vadd θ F := ⟨θ +ᵥ F.toAddConstMap, F.monotone.const_add θ⟩

instance : IsVAddApply ℝ (ParacyclicSimplex n) where

instance : AddAction ℝ (ParacyclicSimplex n) := fast_instance% FunLike.addAction

/-- The action of the real line commutes with the morphisms of `Λ_∞`. -/
@[simp]
lemma map_vadd (f : mk m ⟶ mk n) (θ : ℝ) (F : ParacyclicSimplex m) :
    map f (θ +ᵥ F) = θ +ᵥ map f F :=
  DFunLike.ext _ _ fun y ↦ by simp only [map_apply, vadd_apply]

/-- Translation by `1` is the action of the automorphism `τ_n ^ (n + 1)` of `[n]` in `Λ_∞`. -/
lemma one_vadd (F : ParacyclicSimplex n) :
    (1 : ℝ) +ᵥ F = map (τZPow n ((n : ℤ) + 1)) F :=
  DFunLike.ext _ _ fun y ↦ by
    rw [vadd_apply, vadd_eq_add, map_τZPow_apply, map_add_len, add_comm]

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
  continuous_vadd := continuous_iff.2 fun x ↦ by
    simp only [vadd_apply, vadd_eq_add]
    exact continuous_fst.add ((continuous_apply x).comp continuous_snd)

@[fun_prop]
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
  have h (i : Fin (n + 1)) : ofStdSimplex w (i : ℕ) = w.prefixSum i.castSucc := by
    rw [ofStdSimplex, coe_ofAddConstMap, AddConstMap.coe_replaceConsts]
    exact AddConstMap.extendFin_natCast 1 (fun i : Fin (n + 1) ↦ w.prefixSum i.castSucc) i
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

@[fun_prop]
lemma continuous_ofStdSimplex : Continuous (ofStdSimplex (n := n)) := by
  refine continuous_iff.2 fun x ↦ ?_
  obtain ⟨r, hr, q, rfl⟩ := Int.exists_lt_eq_add_mul n.succ_pos x
  have h (w : StdSimplex ℝ (Fin (n + 1))) : ofStdSimplex w ((r : ℤ) + (n.succ : ℤ) * q) =
      TauCeti.prefixSum r w.weights + q := by
    rw [mul_comm, Nat.cast_succ, map_add_mul_len]
    exact congrArg (· + (q : ℝ)) ((ofStdSimplex_natCast w ⟨r, by omega⟩).trans
      (w.prefixSum_def _))
  simp only [h]
  fun_prop

/-- A point of the topological simplex is determined by its image in the paracyclic simplex. -/
lemma ofStdSimplex_injective : Function.Injective (ofStdSimplex (n := n)) := fun w w' h ↦
  StdSimplex.prefixSum_injective <| funext fun k ↦ by
    rw [← ofStdSimplex_natCast, h, ofStdSimplex_natCast]

@[simp]
lemma ofStdSimplex_inj {w w' : StdSimplex ℝ (Fin (n + 1))} :
    ofStdSimplex w = ofStdSimplex w' ↔ w = w' :=
  ofStdSimplex_injective.eq_iff

/-- Let `φ` be the map `i ↦ f (j + i) - c` for a morphism `f` of `Λ_∞`. Then the prefix sum of the
image of `w` under `φ` at `k` is the prefix sum of `w` at the index to which the left adjoint of `f`
sends `k`, up to the shifts by `c` and `j`. -/
private lemma exists_prefixSum_map_eq (f : mk m ⟶ mk n) {p q : ℕ} {φ : ⦋p⦌ ⟶ ⦋q⦌} {j c : ℤ}
    (hφ : ∀ i : Fin (p + 1), ((φ.toOrderHom i : ℕ) : ℤ) = f (j + i) - c)
    (w : StdSimplex ℝ (Fin (p + 1))) (k : Fin (q + 2)) (h₀ : f (j - 1) < c + k)
    (h₁ : c + k ≤ f (j + p + 1)) :
    ∃ k' : Fin (p + 2), leftAdjoint f (c + k) = j + k' ∧
      (w.map φ).prefixSum k = w.prefixSum k' := by
  have gc := gc_leftAdjoint f (c + k)
  have hlo : j ≤ leftAdjoint f (c + k) := by
    by_contra! h
    have := (gc (j - 1)).1 (by omega)
    omega
  have hhi := (gc _).2 h₁
  obtain ⟨k', hk'⟩ := Int.le.dest hlo
  refine ⟨⟨k', by omega⟩, hk'.symm,
    StdSimplex.prefixSum_map_of_lt_iff (m := p + 1) (n := q + 1) (g := φ) w k _ fun i ↦ ?_⟩
  have h₂ := gc (j + i)
  have h₃ := hφ i
  -- `φ i` is `φ.toOrderHom i` by definition of the coercion of `φ` to a function.
  change (φ.toOrderHom i : ℕ) < k ↔ (i : ℕ) < k'
  omega

/-- The inclusion of the topological simplices into the paracyclic simplices is natural in `Δ`. -/
@[simp]
lemma map_ofSimplex_ofStdSimplex (α : ⦋m⦌ ⟶ ⦋n⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    map (ofSimplex α) (ofStdSimplex w) = ofStdSimplex (w.map α) := by
  refine ext_of_le 0 fun k hk ↦ ?_
  have hlo : ofSimplex α (0 - 1) < 0 + k := by
    have h₁ := map_add_mul_mk (ofSimplex α) (0 - 1) 1
    rw [show (0 - 1 + 1 * ((m : ℤ) + 1)) = m by ring, ofSimplex_apply_of_le α le_rfl] at h₁
    have := (α.toOrderHom ⟨m, m.lt_succ_self⟩).isLt
    simp only [SimplexCategory.len_mk] at this
    omega
  have hhi : 0 + (k : ℤ) ≤ ofSimplex α (0 + m + 1) := by
    have h₁ := map_add_mul_mk (ofSimplex α) 0 1
    rw [one_mul, ← add_assoc, ofSimplex_apply_zero] at h₁
    omega
  obtain ⟨k', hk', hw⟩ := exists_prefixSum_map_eq (ofSimplex α) (φ := α) (j := 0) (c := 0)
    (fun i ↦ by rw [zero_add, sub_zero, ofSimplex_apply]) w ⟨k, by omega⟩ hlo hhi
  rw [map_apply, hk', zero_add, zero_add, ofStdSimplex_natCast, ← hw]
  exact (ofStdSimplex_natCast (n := n) (w.map α) ⟨k, by omega⟩).symm

/-- Every point of the paracyclic simplex with `F 0 = 0` is `ofStdSimplex w` for some `w`. -/
lemma exists_ofStdSimplex_eq {F : ParacyclicSimplex n} (h : F 0 = 0) :
    ∃ w, ofStdSimplex w = F := by
  refine ⟨(StdSimplex.equivPrefixSum ℝ (n + 1)).symm ⟨fun k ↦ F (k : ℕ), by simpa using h, ?_,
    fun i j hij ↦ F.monotone_coe (by exact_mod_cast hij)⟩, ext_of_le 0 fun k hk ↦ ?_⟩
  · simpa [h] using map_add_len F 0
  · simpa using ofStdSimplex_natCast ((StdSimplex.equivPrefixSum ℝ (n + 1)).symm _) ⟨k, by omega⟩

/-- The image of the topological simplex in the paracyclic simplex consists of the points with
`F 0 = 0`. -/
lemma range_ofStdSimplex : Set.range (ofStdSimplex (n := n)) = {F | F 0 = 0} :=
  Set.Subset.antisymm (Set.range_subset_iff.2 ofStdSimplex_zero) fun _ ↦ exists_ofStdSimplex_eq

/-- Every point of the paracyclic simplex is a translate of a point of the topological simplex. -/
lemma exists_vadd_ofStdSimplex_eq (F : ParacyclicSimplex n) :
    ∃ w, F 0 +ᵥ ofStdSimplex w = F := by
  obtain ⟨w, hw⟩ := exists_ofStdSimplex_eq (F := -F 0 +ᵥ F) (by simp)
  exact ⟨w, by rw [hw, vadd_vadd, add_neg_cancel, zero_vadd]⟩

/-! ### Cutting at the origin -/

/-- The morphism `[n + 1] ⟶ [n]` of `Λ_∞` with values `j, j + 1, …, j + n + 1` at `0, …, n + 1`. It
sends both `-1` and `0` to `j`, so `map (cutHom n j)` glues the intervals with indices `-1` and `0`
to the interval with index `j`. -/
def cutHom (n : ℕ) (j : ℤ) : mk (n + 1) ⟶ mk n :=
  ofFin (n + 1) n (fun k ↦ j + k) (fun _ _ h ↦ by simpa using h) (by simp)

lemma cutHom_apply {j : ℤ} {k : ℕ} (hk : k ≤ n + 1) : cutHom n j k = j + k :=
  ofFin_apply_of_le _ _ _ _ _ k hk

/-- The condition that the interval with index `j` contains the origin. -/
@[mk_iff]
structure CutsAt (F : ParacyclicSimplex n) (j : ℤ) : Prop where
  /-- The interval with index `j` contains the origin if it starts at or before the origin and ends
  at or after it. -/
  intro ::
  /-- The interval starts at or before the origin. -/
  nonpos : F j ≤ 0
  /-- The interval ends at or after the origin. -/
  nonneg : 0 ≤ F (j + 1)

lemma exists_cutsAt (F : ParacyclicSimplex n) : ∃ j, F.CutsAt j := by
  have hub (z : ℤ) (hz : F z ≤ 0) : z ≤ 0 + (⌈-F 0⌉ + 1) * ((n : ℤ) + 1) := by
    by_contra! h
    have h₁ := F.monotone_coe h.le
    rw [map_add_mul_len] at h₁
    have := Int.le_ceil (-F 0)
    push_cast at h₁
    linarith
  have hne : ∃ z, F z ≤ 0 := ⟨0 + ⌊-F 0⌋ * ((n : ℤ) + 1), by
    rw [map_add_mul_len]
    linarith [Int.floor_le (-F 0)]⟩
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd ⟨_, hub⟩ hne
  exact ⟨j, hj, le_of_not_ge fun h ↦ by linarith [hmax (j + 1) h]⟩

/-- The subdivision of `[0, 1]` cut out by `F`, when the interval with index `j` contains the
origin: its `n + 2` intervals are the right part of this interval, the intervals with indices
`j + 1, …, j + n`, and the left part of the interval with index `j + n + 1`. -/
noncomputable def cut (F : ParacyclicSimplex n) (j : ℤ) (h : F.CutsAt j) :
    StdSimplex ℝ (Fin (n + 2)) :=
  (StdSimplex.equivPrefixSum ℝ (n + 2)).symm ⟨fun k ↦ max 0 (min 1 (F (j + (k : ℕ)))), by
      simpa using (min_le_right _ _).trans h.nonpos, by
      have h₂ : j + ((n + 2 : ℕ) : ℤ) = j + 1 + ((n : ℤ) + 1) := by push_cast; ring
      simp only [Fin.val_last, h₂, map_add_len]
      rw [min_eq_left (by linarith [h.nonneg]), max_eq_right zero_le_one],
    fun i k hik ↦ max_le_max_left _ (min_le_min_left _ (F.monotone_coe (by gcongr; exact hik)))⟩

/-- The prefix sums of `F.cut j` are the values of `F`, cut off at `0` and at `1`. -/
lemma prefixSum_cut {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) (k : Fin (n + 3)) :
    (F.cut j h).prefixSum k = max 0 (min 1 (F (j + (k : ℕ)))) := by
  rw [cut, StdSimplex.prefixSum_equivPrefixSum_symm]

/-- At `j + 1, …, j + n + 1` the values of `F` lie in `[0, 1]`, and need not be cut off. -/
lemma prefixSum_cut_of_le {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) {k : ℕ}
    (hk₀ : 0 < k) (hk : k ≤ n + 1) : (F.cut j h).prefixSum ⟨k, by omega⟩ = F (j + k) := by
  have h₁ : F (j + 1) ≤ F (j + k) := F.monotone_coe (by omega)
  have h₂ : F (j + k) ≤ F (j + ((n : ℤ) + 1)) := F.monotone_coe (by omega)
  rw [map_add_len] at h₂
  rw [prefixSum_cut, min_eq_right (by linarith [h.nonpos]), max_eq_right (h.nonneg.trans h₁)]

/-- Gluing the two parts of the interval with index `j` recovers `F` from `F.cut j`. -/
@[simp]
lemma map_cutHom_ofStdSimplex_cut {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) :
    map (cutHom n j) (ofStdSimplex (F.cut j h)) = F := by
  refine ext_of_le (j + 1) fun k hk ↦ ?_
  have hadj : leftAdjoint (cutHom n j) (j + 1 + k) = (k + 1 : ℕ) := by
    refine le_antisymm ((gc_leftAdjoint _ _ _).2 ?_) ?_
    · rw [cutHom_apply (by omega)]
      push_cast
      omega
    · by_contra! hlt
      have h₁ := (gc_leftAdjoint (cutHom n j) (j + 1 + k) k).1 (by push_cast at hlt; omega)
      rw [cutHom_apply (by omega)] at h₁
      omega
  rw [map_apply, hadj]
  refine (ofStdSimplex_natCast _ ⟨k + 1, by omega⟩).trans ?_
  rw [prefixSum_cut_of_le h k.succ_pos (by omega)]
  congr 1
  push_cast
  ring

/-- A value of `F` at `j, …, j + n + 2` which is a prefix sum of a point of a simplex need not be
cut off. -/
private lemma prefixSum_cut_of_eq {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j)
    {w : StdSimplex ℝ (Fin (n + 1))} {k : Fin (n + 3)} {i : Fin (n + 2)}
    (hi : F (j + (k : ℕ)) = w.prefixSum i) : (F.cut j h).prefixSum k = w.prefixSum i := by
  have h₀ : 0 ≤ w.prefixSum i := by simpa using w.monotone_prefixSum i.zero_le
  have h₁ : w.prefixSum i ≤ 1 := by simpa using w.monotone_prefixSum i.le_last
  rw [prefixSum_cut, hi, min_eq_right h₁, max_eq_right h₀]

/-- If the interval with index `j` starts at the origin, then `F.cut j` is the subdivision of
`[0, 1]` into the intervals with indices `j, …, j + n`, with an interval of length `0` added at the
end. -/
lemma cut_eq_map_succAbove_last {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j)
    {w : StdSimplex ℝ (Fin (n + 1))} (hw : ofStdSimplex w = map (τZPow n j) F) :
    F.cut j h = w.map (Fin.last (n + 1)).succAbove := by
  refine StdSimplex.prefixSum_injective (funext fun k ↦ ?_)
  rw [StdSimplex.prefixSum_map_succAbove]
  induction k using Fin.lastCases with
  | last => simp
  | cast i =>
    rw [Fin.predAbove_last_castSucc]
    refine prefixSum_cut_of_eq h ?_
    rw [← ofStdSimplex_natCast, hw, map_τZPow_apply, add_comm, Fin.val_castSucc]

/-- If the interval with index `j` ends at the origin, then `F.cut j` is the subdivision of
`[0, 1]` into the intervals with indices `j + 1, …, j + n + 1`, with an interval of length `0` added
at the beginning. -/
lemma cut_eq_map_succAbove_zero {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j)
    {w : StdSimplex ℝ (Fin (n + 1))} (hw : ofStdSimplex w = map (τZPow n (j + 1)) F) :
    F.cut j h = w.map (0 : Fin (n + 2)).succAbove := by
  refine StdSimplex.prefixSum_injective (funext fun k ↦ ?_)
  rw [StdSimplex.prefixSum_map_succAbove]
  induction k using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Fin.predAbove_zero_succ]
    refine prefixSum_cut_of_eq h ?_
    rw [← ofStdSimplex_natCast, hw, map_τZPow_apply, Fin.val_succ]
    push_cast
    congr 1
    ring

/-- If the interval of `F` with index `j` contains the origin, then so does the interval of
`F.map f` with index `f j`. -/
lemma CutsAt.map {F : ParacyclicSimplex m} {j : ℤ} (h : F.CutsAt j) (f : mk m ⟶ mk n) :
    (F.map f).CutsAt (f j) := by
  have gc := gc_leftAdjoint f
  rw [cutsAt_iff, map_apply, map_apply]
  refine ⟨(F.monotone_coe (gc.l_u_le j)).trans h.nonpos, h.nonneg.trans (F.monotone_coe ?_)⟩
  by_contra! hlt
  have := (gc _ _).1 (Int.le_of_lt_add_one hlt)
  omega

/-- If `φ` is the map `k ↦ f (j + k) - f j`, then the subdivision cut out by `F.map f` is the image
of the subdivision cut out by `F` under `φ`. -/
private lemma cut_map {F : ParacyclicSimplex m} {j : ℤ} (h : F.CutsAt j) (f : mk m ⟶ mk n)
    {φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌}
    (hφ : ∀ k : Fin (m + 2), ((φ.toOrderHom k : ℕ) : ℤ) = f (j + k) - f j) :
    (F.map f).cut (f j) (h.map f) = (F.cut j h).map φ := by
  have gc := gc_leftAdjoint f
  have hlast : f (j + ((m : ℤ) + 1)) = f j + ((n : ℤ) + 1) := AddConstMapClass.map_add_const f j
  refine StdSimplex.prefixSum_injective (funext fun k ↦ ?_)
  rcases Nat.eq_zero_or_pos k with hk₀ | hk₀
  · obtain rfl : k = 0 := Fin.ext hk₀
    simp
  rcases (Nat.le_of_lt_succ k.isLt).eq_or_lt with hk | hk
  · obtain rfl : k = Fin.last _ := Fin.ext hk
    exact (StdSimplex.prefixSum_last _).trans (StdSimplex.prefixSum_last _).symm
  obtain ⟨k', hk', hw⟩ := exists_prefixSum_map_eq f hφ (F.cut j h) k
    ((f.monotone_coe (by omega)).trans_lt (by omega : f j < f j + (k : ℕ)))
    ((by omega : f j + (k : ℕ) ≤ f (j + ((m : ℤ) + 1))).trans (f.monotone_coe (by omega)))
  have h₁ := gc (f j + (k : ℕ)) j
  have h₂ := (gc (f j + (k : ℕ)) (j + ((m : ℤ) + 1))).2 (by omega)
  rw [hw]
  refine (prefixSum_cut_of_le (h.map f) hk₀ (by omega)).trans ?_
  rw [map_apply, hk']
  exact (prefixSum_cut_of_le h (by omega) (by omega)).symm

/-- Cutting at the origin is natural in `Λ_∞`: a morphism `f` of `Λ_∞` acts on the subdivisions
`F.cut j` by a morphism `φ` of `Δ`, which corresponds to `f` under the morphisms `cutHom` that glue
the two parts of the interval containing the origin. -/
lemma exists_cut_map {F : ParacyclicSimplex m} {j : ℤ} (h : F.CutsAt j) (f : mk m ⟶ mk n) :
    ∃ φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌, ofSimplex φ ≫ cutHom n (f j) = cutHom m j ≫ f ∧
      (F.map f).cut (f j) (h.map f) = (F.cut j h).map φ := by
  have hlast : f (j + ((m : ℤ) + 1)) = f j + ((n : ℤ) + 1) := AddConstMapClass.map_add_const f j
  have hle (k : Fin (m + 2)) : f j ≤ f (j + k) ∧ f (j + k) ≤ f j + ((n : ℤ) + 1) :=
    ⟨f.monotone_coe (by omega), hlast ▸ f.monotone_coe (by omega)⟩
  let φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkHom
    { toFun k := ⟨(f (j + (k : ℕ)) - f j).toNat, by have := hle k; omega⟩
      monotone' i k hik := by
        have : f (j + (i : ℕ)) ≤ f (j + (k : ℕ)) := f.monotone_coe (by gcongr; exact hik)
        rw [Fin.le_def]
        dsimp only
        omega }
  have hφ (k : Fin (m + 2)) : ((φ.toOrderHom k : ℕ) : ℤ) = f (j + k) - f j :=
    -- The value of `φ` at `k` is the `toNat` of the right-hand side by definition.
    Int.toNat_of_nonneg (sub_nonneg.2 (hle k).1)
  refine ⟨φ, hom_ext_of_le fun r hr ↦ ?_, cut_map h f hφ⟩
  have hr' : r ≤ m + 1 := hr
  rw [ParacyclicCategory.comp_apply, ParacyclicCategory.comp_apply, cutHom_apply hr',
    ofSimplex_apply_of_le φ hr', cutHom_apply (Nat.le_of_lt_succ (φ.toOrderHom _).isLt),
    hφ ⟨r, by omega⟩]
  exact add_sub_cancel _ _

/-- The weights of `F.cut j` depend continuously on `F`. -/
@[fun_prop]
lemma continuous_cut (j : ℤ) :
    Continuous fun F : {F | CutsAt (n := n) F j} ↦ F.val.cut j F.property := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff]
  refine continuous_pi fun k ↦ ?_
  simp only [Function.comp_def, cut, StdSimplex.weights_equivPrefixSum_symm_apply]
  have hc (x : ℤ) : Continuous fun F : {F | CutsAt (n := n) F j} ↦ F.val x :=
    (continuous_apply x).comp continuous_subtypeVal
  exact (continuous_const.max (continuous_const.min (hc _))).sub
    (continuous_const.max (continuous_const.min (hc _)))

lemma isClosed_cutsAt (j : ℤ) : IsClosed {F | CutsAt (n := n) F j} := by
  simp only [cutsAt_iff]
  exact (isClosed_le (continuous_apply j) continuous_const).and
    (isClosed_le continuous_const (continuous_apply (j + 1)))

/-- Near a given point, only finitely many intervals contain the origin. -/
lemma locallyFinite_cutsAt :
    LocallyFinite fun j ↦ {F | CutsAt (n := n) F j} := fun F₀ ↦ by
  obtain ⟨N, hN⟩ := exists_nat_gt (abs (F₀ 0))
  refine ⟨{F | abs (F 0) < N}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds hN,
    (Set.finite_Icc (-(N * ((n : ℤ) + 1)) - 1) (N * ((n : ℤ) + 1))).subset ?_⟩
  rintro j ⟨F, ⟨h₁, h₂⟩, hF⟩
  have hlo := map_add_mul_len F 0 (-N)
  have hhi := map_add_mul_len F 0 N
  rw [Set.mem_ofPred_eq, abs_lt] at hF
  rw [zero_add] at hlo hhi
  push_cast at hlo hhi
  constructor
  · by_contra! hlt
    linarith [F.monotone_coe (show j + 1 ≤ -N * ((n : ℤ) + 1) by linarith)]
  · by_contra! hlt
    linarith [F.monotone_coe hlt.le]

end ParacyclicSimplex

end TauCeti
