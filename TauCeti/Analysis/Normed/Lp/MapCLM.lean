/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Direct sums of uniformly bounded operator families on `lp`

A family of bounded operators `T i : E i →L[𝕜] F i` with `‖T i‖ ≤ K` for every `i` acts
coordinatewise on `lp E p`, giving the direct sum `⊕ T i : lp E p →L[𝕜] lp F p`. Mathlib constructs
this operator as `lp.mapCLM p T hK hTK`, together with the bound `‖⊕ T i‖ ≤ K`. This file supplies
its characterizing API, at every exponent `1 ≤ p ≤ ∞` and over every nontrivially normed field:

* the direct sum is characterized by its coordinates: an operator `A` equals `⊕ T i` exactly when
  `evalCLM i ∘ A = T i ∘ evalCLM i` for every `i` (`lp.eq_mapCLM_iff`), and it sends the
  coordinate vector `single i x` to `single i (T i x)`;
* it depends only on the family, not on the chosen bound, and determines the family;
* it is additive, homogeneous and multiplicative in the family: identities give the identity, and
  composing coordinatewise composes the direct sums;
* its operator norm is exactly the supremum `⨆ i, ‖T i‖` (`lp.norm_mapCLM`).

Taking the same operator `T : X →L[𝕜] Y` in every coordinate gives its ampliation
`lp.ampliation ι p T = ⊕_{i : ι} T : ℓ^p(ι, X) →L[𝕜] ℓ^p(ι, Y)`, bundled as a bounded linear map
of `T`. It has the same norm as `T` for nonempty `ι`, so it is injective, and it is compatible
with composition. For `p ≠ ∞`, coordinate vectors span a dense subspace, so an operator on
`ℓ^p(ι, X)` commutes with the ampliation of a set `s` of endomorphisms of `X` precisely when each
of its `(i, j)` coordinate blocks lies in `s.centralizer`, and the ampliation maps `s''` into
`(⊕ s)''` (`lp.ampliation_mem_centralizer_centralizer`). On `ℓ²(ℕ, H)` it is the device that
defines the ultrastrong and ultraweak operator topologies from the strong and weak ones.

On Hilbert spaces and `p = 2` the direct sum is moreover compatible with adjoints, so these laws
let representations of an algebra on the summands be assembled into one on the direct sum; the
adjoint law is in `TauCeti.Analysis.InnerProductSpace.HilbertSum`.

Retaining the coordinates satisfying a predicate gives a projection of norm at most one
(`lp.filterCLM`, `lp.filterCLM_apply`, `lp.norm_filterCLM_le`).

## Main results

* `lp.eq_mapCLM_iff`: the coordinatewise characterization of the direct sum.
* `lp.mapCLM_single`: the direct sum on coordinate vectors.
* `lp.mapCLM_inj`: the direct sum determines the family.
* `lp.mapCLM_add`, `lp.mapCLM_smul`, `lp.mapCLM_id`, `lp.mapCLM_comp`: the algebraic laws.
* `lp.norm_mapCLM`: `‖⊕ T i‖ = ⨆ i, ‖T i‖`.
* `lp.ampliation`, `lp.norm_ampliation`, `lp.ampliation_comp`: the ampliation of one operator.
* `lp.mem_centralizer_image_ampliation_iff`, `lp.ampliation_mem_centralizer_centralizer`: the
  commutant and double commutant under ampliation for `p ≠ ∞`.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer GTM 96, 1990, §II.1.
* J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Chapter 2, §1.
-/

public section

open scoped ENNReal lp

namespace lp

variable {ι 𝕜 : Type*} {E F G : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Coordinatewise characterization.** An operator equals the direct sum `⊕ T i` exactly when
its `i`-th coordinate is `T i` applied to the `i`-th coordinate, for every `i`. -/
theorem eq_mapCLM_iff (A : lp E p →L[𝕜] lp F p) (T : ∀ i, E i →L[𝕜] F i) {K : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    A = mapCLM p T hK hTK ↔ ∀ i, evalCLM 𝕜 F p i ∘L A = T i ∘L evalCLM 𝕜 E p i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · subst h
    ext x
    simp
  · ext x i
    simpa using congr($(h i) x)

/-- Coordinate evaluation intertwines the direct sum with its `i`-th summand. -/
@[simp]
theorem evalCLM_comp_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) :
    evalCLM 𝕜 F p i ∘L mapCLM p T hK hTK = T i ∘L evalCLM 𝕜 E p i :=
  (eq_mapCLM_iff _ T hK hTK).1 rfl i

/-- The direct sum `⊕ T i` maps the `i`-th coordinate vector `single i x` to `single i (T i x)`. -/
@[simp]
theorem mapCLM_single [DecidableEq ι] (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) (x : E i) :
    mapCLM p T hK hTK (lp.single p i x) = lp.single p i (T i x) := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

/-- The direct sum does not depend on the chosen uniform bound. -/
theorem mapCLM_congr {T S : ∀ i, E i →L[𝕜] F i} (h : T = S) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hSL : ∀ i, ‖S i‖ ≤ L) :
    mapCLM p T hK hTK = mapCLM p S hL hSL := by
  subst h
  ext x i
  simp

/-- The direct sum determines the family of summands. -/
theorem mapCLM_inj {T S : ∀ i, E i →L[𝕜] F i} {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hSL : ∀ i, ‖S i‖ ≤ L) :
    mapCLM p T hK hTK = mapCLM p S hL hSL ↔ T = S := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ mapCLM_congr h hK hTK hL hSL⟩
  ext x
  simpa using congr($h (lp.single p i x) i)

/-- The direct sum of zero operators is zero. -/
@[simp]
theorem mapCLM_zero {K : ℝ} (hK : 0 ≤ K) (h0K : ∀ i, ‖(0 : E i →L[𝕜] F i)‖ ≤ K) :
    mapCLM p (fun i ↦ (0 : E i →L[𝕜] F i)) hK h0K = 0 := by
  ext x i
  simp

/-- The direct sum is additive in the family of summands. -/
theorem mapCLM_add (T S : ∀ i, E i →L[𝕜] F i) {K L M : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hSL : ∀ i, ‖S i‖ ≤ L) (hM : 0 ≤ M)
    (hTSM : ∀ i, ‖T i + S i‖ ≤ M) :
    mapCLM p (fun i ↦ T i + S i) hM hTSM = mapCLM p T hK hTK + mapCLM p S hL hSL := by
  ext x i
  simp

/-- The direct sum commutes with negation of the family of summands. -/
theorem mapCLM_neg (T : ∀ i, E i →L[𝕜] F i) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hTL : ∀ i, ‖-T i‖ ≤ L) :
    mapCLM p (fun i ↦ -T i) hL hTL = -mapCLM p T hK hTK := by
  ext x i
  simp

/-- The direct sum is subtractive in the family of summands. -/
theorem mapCLM_sub (T S : ∀ i, E i →L[𝕜] F i) {K L M : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hSL : ∀ i, ‖S i‖ ≤ L) (hM : 0 ≤ M)
    (hTSM : ∀ i, ‖T i - S i‖ ≤ M) :
    mapCLM p (fun i ↦ T i - S i) hM hTSM = mapCLM p T hK hTK - mapCLM p S hL hSL := by
  ext x i
  simp

/-- The direct sum is homogeneous in the family of summands. -/
theorem mapCLM_smul (c : 𝕜) (T : ∀ i, E i →L[𝕜] F i) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hTL : ∀ i, ‖c • T i‖ ≤ L) :
    mapCLM p (fun i ↦ c • T i) hL hTL = c • mapCLM p T hK hTK := by
  ext x i
  simp

/-- The direct sum of identity operators is the identity. -/
@[simp]
theorem mapCLM_id {K : ℝ} (hK : 0 ≤ K) (hidK : ∀ i, ‖ContinuousLinearMap.id 𝕜 (E i)‖ ≤ K) :
    mapCLM p (fun i ↦ ContinuousLinearMap.id 𝕜 (E i)) hK hidK = ContinuousLinearMap.id 𝕜 _ := by
  ext x i
  simp

/-- Composing the summands composes the direct sums. -/
theorem mapCLM_comp (T : ∀ i, F i →L[𝕜] G i) (S : ∀ i, E i →L[𝕜] F i) {K L M : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hSL : ∀ i, ‖S i‖ ≤ L) (hM : 0 ≤ M)
    (hTSM : ∀ i, ‖T i ∘L S i‖ ≤ M) :
    mapCLM p (fun i ↦ T i ∘L S i) hM hTSM = mapCLM p T hK hTK ∘L mapCLM p S hL hSL := by
  ext x i
  simp

/-- Each summand is bounded by the direct sum: `‖T i‖ ≤ ‖⊕ T j‖`. -/
theorem norm_le_norm_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) :
    ‖T i‖ ≤ ‖mapCLM p T hK hTK‖ := by
  classical
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  refine (T i).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  simpa [lp.norm_single hp] using (mapCLM p T hK hTK).le_opNorm (lp.single p i x)

/-- **Norm of a direct sum.** The operator norm of `⊕ T i` is the supremum of the operator norms
of its summands, `0` for an empty family. -/
theorem norm_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    ‖mapCLM p T hK hTK‖ = ⨆ i, ‖T i‖ := by
  have hbdd : BddAbove (Set.range fun i ↦ ‖T i‖) := ⟨K, by simpa [upperBounds] using hTK⟩
  refine le_antisymm ?_ (Real.iSup_le (norm_le_norm_mapCLM T hK hTK) (norm_nonneg _))
  rw [mapCLM_congr rfl hK hTK (Real.iSup_nonneg fun i ↦ norm_nonneg (T i))
    fun i ↦ le_ciSup hbdd i]
  exact norm_mapCLM_le _ _ _ _

section FilterCoordinates

variable {α 𝕜 : Type*} {F : α → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {q : ℝ≥0∞} [Fact (1 ≤ q)] (s : α → Prop) [DecidablePred s]

/-- Retain precisely the coordinates satisfying `s`. -/
noncomputable def filterCLM : lp F q →L[𝕜] lp F q :=
  lp.mapCLM q (fun k ↦ if s k then ContinuousLinearMap.id 𝕜 (F k) else 0)
    zero_le_one fun k ↦ by
      split
      · exact ContinuousLinearMap.norm_id_le
      · simp

/-- The summands of a coordinate filter are identity maps or zero maps. -/
theorem filterCLM_eq_mapCLM :
    filterCLM (𝕜 := 𝕜) (F := F) (q := q) s =
      mapCLM q (fun k ↦ if s k then ContinuousLinearMap.id 𝕜 (F k) else 0)
        zero_le_one (fun k ↦ by
          split
          · exact ContinuousLinearMap.norm_id_le
          · simp) := by
  rw [filterCLM]

/-- A filter is the identity on the selected coordinates and zero elsewhere. -/
@[simp] theorem filterCLM_apply (x : lp F q) (i : α) :
    filterCLM (𝕜 := 𝕜) s x i = if s i then x i else 0 := by
  simp only [filterCLM, lp.coe_mapCLM_apply]
  split <;> simp

/-- A filter keeps a coordinate vector exactly when its coordinate is selected. -/
@[simp] theorem filterCLM_single [DecidableEq α] (i : α) (x : F i) :
    filterCLM (𝕜 := 𝕜) s (lp.single q i x) = if s i then lp.single q i x else 0 := by
  rw [filterCLM_eq_mapCLM, mapCLM_single]
  by_cases hi : s i <;> simp [hi]

/-- A filter selecting no coordinates is zero. -/
@[simp] theorem filterCLM_false :
    filterCLM (𝕜 := 𝕜) (F := F) (q := q) (fun _ ↦ False) = 0 := by
  ext x i
  simp

/-- A filter selecting every coordinate is the identity. -/
@[simp] theorem filterCLM_true :
    filterCLM (𝕜 := 𝕜) (F := F) (q := q) (fun _ ↦ True) = 1 := by
  ext x i
  simp

/-- Filtering coordinates has operator norm at most one. -/
theorem norm_filterCLM_le : ‖(filterCLM s : lp F q →L[𝕜] lp F q)‖ ≤ 1 :=
  lp.norm_mapCLM_le _ _ _ _

/-- The composite of two filters keeps the coordinates satisfying both predicates. -/
@[simp] theorem filterCLM_comp_filterCLM (t : α → Prop) [DecidablePred t] :
    (filterCLM (𝕜 := 𝕜) (F := F) (q := q) s).comp (filterCLM t) =
      filterCLM (fun i ↦ s i ∧ t i) := by
  unfold filterCLM
  rw [← mapCLM_comp _ _ _ _ _ _ zero_le_one]
  · apply mapCLM_congr
    funext i
    by_cases hs : s i <;> by_cases ht : t i <;> simp [hs, ht]
  · intro i
    by_cases hs : s i <;> by_cases ht : t i <;>
      simp [hs, ht, ContinuousLinearMap.norm_id_le]

/-- Successive filtering keeps the coordinates satisfying both predicates. -/
@[simp] theorem filterCLM_filterCLM_apply (t : α → Prop) [DecidablePred t] (x : lp F q) :
    filterCLM (𝕜 := 𝕜) s (filterCLM (𝕜 := 𝕜) t x) =
      filterCLM (𝕜 := 𝕜) (fun i ↦ s i ∧ t i) x :=
  DFunLike.congr_fun (filterCLM_comp_filterCLM s t) x

/-- Keeping the same coordinates twice has the same effect as doing so once. -/
theorem filterCLM_idem_apply (x : lp F q) :
    filterCLM (𝕜 := 𝕜) s (filterCLM (𝕜 := 𝕜) s x) = filterCLM (𝕜 := 𝕜) s x := by
  simp

/-- Composition of filters for disjoint predicates vanishes. -/
theorem filterCLM_comp_filterCLM_eq_zero (t : α → Prop) [DecidablePred t] (hst : ∀ i, s i → ¬ t i) :
    (filterCLM (𝕜 := 𝕜) (F := F) (q := q) s).comp (filterCLM t) = 0 := by
  rw [filterCLM_comp_filterCLM]
  refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun i ↦ ?_)
  simp [show ¬ (s i ∧ t i) from fun h ↦ hst i h.1 h.2]

/-- Filtering an already filtered vector by a disjoint predicate yields zero. -/
theorem filterCLM_filterCLM_apply_eq_zero_of_disjoint (t : α → Prop) [DecidablePred t]
    (hst : ∀ i, s i → ¬ t i) (x : lp F q) :
    filterCLM (𝕜 := 𝕜) s (filterCLM (𝕜 := 𝕜) t x) = 0 :=
  DFunLike.congr_fun (filterCLM_comp_filterCLM_eq_zero s t hst) x

/-- Pointwise equivalent predicates select the same coordinates. -/
theorem filterCLM_congr (t : α → Prop) [DecidablePred t] (hst : ∀ i, s i ↔ t i) :
    filterCLM (𝕜 := 𝕜) (F := F) (q := q) s = filterCLM t := by
  ext x i
  rw [filterCLM_apply, filterCLM_apply]
  by_cases hs : s i
  · rw [ite_eq_left hs, ite_eq_left ((hst i).mp hs)]
  · rw [ite_eq_right hs, ite_eq_right (mt (hst i).mpr hs)]

/-- A filter and its complement sum to the identity. -/
theorem filterCLM_add_filterCLM_not :
    filterCLM (𝕜 := 𝕜) (F := F) (q := q) s + filterCLM (fun i ↦ ¬ s i) = 1 := by
  ext x i
  by_cases hi : s i <;> simp [hi]

end FilterCoordinates

section Ampliation

variable (ι p) {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The **ampliation** `T ↦ ⊕_{i : ι} T` of an operator to `ℓ^p(ι, X) →L[𝕜] ℓ^p(ι, Y)`, acting by
`T` in every coordinate, as a bounded linear map of `T`. -/
noncomputable def ampliation : (X →L[𝕜] Y) →L[𝕜] (ℓ^p(ι, X) →L[𝕜] ℓ^p(ι, Y)) :=
  LinearMap.mkContinuous
    { toFun T := mapCLM p (fun _ ↦ T) (norm_nonneg T) fun _ ↦ le_rfl
      map_add' T S := by ext x i; simp
      map_smul' c T := by ext x i; simp }
    1 fun T ↦ by simpa using norm_mapCLM_le p (fun _ : ι ↦ T) (norm_nonneg T) fun _ ↦ le_rfl

variable {ι p}

theorem ampliation_eq_mapCLM (T : X →L[𝕜] Y) :
    ampliation ι p T = mapCLM p (fun _ ↦ T) (norm_nonneg T) fun _ ↦ le_rfl :=
  (rfl)

@[simp]
theorem ampliation_apply_apply (T : X →L[𝕜] Y) (x : ℓ^p(ι, X)) (i : ι) :
    ampliation ι p T x i = T (x i) := by
  simp [ampliation_eq_mapCLM]

/-- The ampliation maps the coordinate vector `single i x` to `single i (T x)`. -/
@[simp]
theorem ampliation_single [DecidableEq ι] (T : X →L[𝕜] Y) (i : ι) (x : X) :
    ampliation ι p T (lp.single p i x) = lp.single p i (T x) := by
  simp [ampliation_eq_mapCLM]

theorem norm_ampliation_le (T : X →L[𝕜] Y) : ‖ampliation ι p T‖ ≤ ‖T‖ :=
  norm_mapCLM_le p _ (norm_nonneg T) fun _ ↦ le_rfl

/-- Over a nonempty index type the ampliation preserves the operator norm. -/
@[simp]
theorem norm_ampliation [Nonempty ι] (T : X →L[𝕜] Y) : ‖ampliation ι p T‖ = ‖T‖ := by
  rw [ampliation_eq_mapCLM, norm_mapCLM, ciSup_const]

theorem ampliation_injective [Nonempty ι] :
    Function.Injective (ampliation ι p : (X →L[𝕜] Y) → ℓ^p(ι, X) →L[𝕜] ℓ^p(ι, Y)) := by
  classical
  intro T S h
  obtain ⟨i⟩ := ‹Nonempty ι›
  ext x
  simpa using congr($h (lp.single p i x) i)

@[simp]
theorem ampliation_id :
    ampliation ι p (ContinuousLinearMap.id 𝕜 X) = ContinuousLinearMap.id 𝕜 ℓ^p(ι, X) := by
  ext x i
  simp

@[simp]
theorem ampliation_comp (T : Y →L[𝕜] Z) (S : X →L[𝕜] Y) :
    ampliation ι p (T ∘L S) = ampliation ι p T ∘L ampliation ι p S := by
  ext x i
  simp

@[simp]
theorem ampliation_one : ampliation ι p (1 : X →L[𝕜] X) = 1 :=
  ampliation_id

@[simp]
theorem ampliation_mul (T S : X →L[𝕜] X) :
    ampliation ι p (T * S) = ampliation ι p T * ampliation ι p S :=
  ampliation_comp T S

/-- The ampliation of an operator in the commutant of `s` commutes with the ampliation of `s`. -/
theorem ampliation_mem_centralizer_image {s : Set (X →L[𝕜] X)} {y : X →L[𝕜] X}
    (hy : y ∈ s.centralizer) :
    ampliation ι p y ∈ (ampliation ι p '' s).centralizer := by
  rintro _ ⟨a, ha, rfl⟩
  simp [← ampliation_mul, hy a ha]

/-- Over a nonempty index type, the ampliation of `y` commutes with the ampliation of `s` if and
only if `y` commutes with `s`. -/
theorem ampliation_mem_centralizer_image_iff [Nonempty ι] {s : Set (X →L[𝕜] X)} {y : X →L[𝕜] X} :
    ampliation ι p y ∈ (ampliation ι p '' s).centralizer ↔ y ∈ s.centralizer := by
  refine ⟨fun h a ha ↦ ampliation_injective (ι := ι) (p := p) ?_, ampliation_mem_centralizer_image⟩
  simpa only [ampliation_mul] using h (ampliation ι p a) ⟨a, ha, rfl⟩

/-- **Coordinate blocks of the commutant of an ampliation.** For `p ≠ ∞`, an operator `T` on
`ℓ^p(ι, X)` commutes with the ampliation of a set `s` of endomorphisms of `X` if and only if each
of its `(i, j)` coordinate blocks commutes with `s`. -/
theorem mem_centralizer_image_ampliation_iff [DecidableEq ι] (hp : p ≠ ∞) {s : Set (X →L[𝕜] X)}
    {T : ℓ^p(ι, X) →L[𝕜] ℓ^p(ι, X)} :
    T ∈ (ampliation ι p '' s).centralizer ↔ ∀ i j : ι,
      evalCLM 𝕜 (fun _ : ι ↦ X) p i ∘L T ∘L
        singleContinuousLinearMap 𝕜 (fun _ : ι ↦ X) p j ∈ s.centralizer := by
  simp only [Set.mem_centralizer_iff, Set.forall_mem_image]
  refine ⟨fun hT i j a ha ↦ ?_, fun hblock {a} ha ↦ ?_⟩
  · ext x
    simpa [ContinuousLinearMap.mul_def] using congr($(hT ha) (lp.single p j x) i)
  · -- Coordinate vectors span a dense subspace of `ℓ^p` for `p ≠ ∞`.
    refine lp.ext_continuousLinearMap hp fun j ↦ ?_
    ext x i
    simpa [ContinuousLinearMap.mul_def] using congr($(hblock i j a ha) x)

/-- **Double commutant under ampliation.** For `p ≠ ∞`, the ampliation maps the double commutant
`s''` into the double commutant of the ampliation of `s`. -/
theorem ampliation_mem_centralizer_centralizer (hp : p ≠ ∞) {s : Set (X →L[𝕜] X)} {x : X →L[𝕜] X}
    (hx : x ∈ s.centralizer.centralizer) :
    ampliation ι p x ∈ (ampliation ι p '' s).centralizer.centralizer := by
  classical
  intro T hT
  rw [mem_centralizer_image_ampliation_iff hp] at hT
  -- Commuting with `⊕ x` is membership in `(⊕ {x})'`, checked blockwise via `hx`.
  have hxT : T ∈ (ampliation ι p '' ({x} : Set (X →L[𝕜] X))).centralizer :=
    (mem_centralizer_image_ampliation_iff hp).2 fun i j a ha ↦ by
      obtain rfl : a = x := ha
      exact (hx _ (hT i j)).symm
  exact (hxT (ampliation ι p x) ⟨x, rfl, rfl⟩).symm

/-- Over a nonempty index type and for `p ≠ ∞`, an operator lies in the double commutant `s''` if
and only if its ampliation lies in the double commutant of the ampliation of `s`. -/
theorem ampliation_mem_centralizer_centralizer_iff [Nonempty ι] (hp : p ≠ ∞) {s : Set (X →L[𝕜] X)}
    {x : X →L[𝕜] X} :
    ampliation ι p x ∈ (ampliation ι p '' s).centralizer.centralizer ↔
      x ∈ s.centralizer.centralizer := by
  refine ⟨fun h y hy ↦ ampliation_injective (ι := ι) (p := p) ?_,
    ampliation_mem_centralizer_centralizer hp⟩
  simpa only [ampliation_mul] using h (ampliation ι p y) (ampliation_mem_centralizer_image hy)

end Ampliation

end lp
