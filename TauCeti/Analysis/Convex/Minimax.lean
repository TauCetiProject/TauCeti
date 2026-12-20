/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# A minimax theorem for concave–convex functions with values in `[-∞, ∞]`

Let `D` be a convex subset of a real vector space and `K` a nonempty compact convex subset of a
real module `W` with a topology; no compatibility between the topology and the linear structure
of `W` is needed. Let `f : V → W → EReal` be concave in its first variable on `D`,
and convex and lower semicontinuous in its second variable on `K`, never taking the value `⊥`
on `D × K`. Then the supremum over `D` and the minimum over `K` may be interchanged, and the
minimum is attained:
`∃ y ∈ K, ⨆ x ∈ D, f x y = ⨆ x ∈ D, ⨅ z ∈ K, f x z`.

No topology on `D` and no semicontinuity in the first variable is required, in contrast with
Sion's theorem `Sion.exists_isSaddlePointOn`, and `f` may take the value `⊤`. Concavity and
convexity are only required along segments with positive coefficients. Such minimax theorems
select weights that work simultaneously for a whole family of operators, as in the factorization
theorems of Maurey and Rubio de Francia.

## Main results

* `TauCeti.Kneser.exists_iSup₂_eq_iSup₂_iInf₂`: a point of `K` at which the supremum over `D`
  equals the supremum over `D` of the infima over `K`.
* `TauCeti.Kneser.iInf₂_iSup₂_eq_iSup₂_iInf₂`: the minimax equality.
* `TauCeti.sum_coe_mul_le_apply_sum_smul`: Jensen's inequality for an `EReal`-valued function
  that is concave along segments of a convex set, for positive weights.

## Proof

By compactness of `K` and lower semicontinuity it suffices to find, for finitely many points
`x₁, …, xₙ ∈ D`, a common `y ∈ K` with `f xᵢ y ≤ α`, where `α` is the supremum of the infima,
which we may assume to be finite. The real vectors lying above `(f xᵢ y)ᵢ` for some `y ∈ K` form
a closed convex upper set `U ⊆ ℝⁿ`; closedness uses compactness of `K`. If the constant vector
`α` were not in `U`, a separating functional with nonnegative coefficients, perturbed to have
positive coefficients using lower bounds on `U`, would give a convex combination `x'` of the
`xᵢ` with `⨅ z ∈ K, f x' z > α` by concavity, a contradiction.

## References

* H. Kneser, *Sur un théorème fondamental de la théorie des jeux*, C. R. Acad. Sci. Paris **234**
  (1952), 2418–2420.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II.
  Probabilistic Methods and Operator Theory*, Springer, 2017, 8.2.9, pp. 187–188.
-/

public section

open Set Finset

namespace TauCeti

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]

/-- **Jensen's inequality** for an `EReal`-valued function `g` that is concave along the segments
of a convex set `D`: for positive weights `p i` summing to one and points `x i ∈ D`, the weighted
sum of the values is at most the value at the weighted sum of the points. -/
theorem sum_coe_mul_le_apply_sum_smul {D : Set V} (hD : Convex ℝ D) {g : V → EReal}
    (hg : ∀ x ∈ D, ∀ z ∈ D, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * g x + b * g z ≤ g (a • x + b • z))
    {ι : Type*} (s : Finset ι) {p : ι → ℝ} {x : ι → V} (hp : ∀ i ∈ s, 0 < p i)
    (hs : ∑ i ∈ s, p i = 1) (hx : ∀ i ∈ s, x i ∈ D) :
    ∑ i ∈ s, (p i : EReal) * g (x i) ≤ g (∑ i ∈ s, p i • x i) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [Finset.sum_insert hj] at hs
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, add_zero] at hs ⊢
      simp [hs]
    have hps (i : ι) (hi : i ∈ s) : 0 < p i := hp i (Finset.mem_insert_of_mem hi)
    have hxs (i : ι) (hi : i ∈ s) : x i ∈ D := hx i (Finset.mem_insert_of_mem hi)
    set t := ∑ i ∈ s, p i
    have ht : 0 < t := Finset.sum_pos hps hne
    have hq : ∑ i ∈ s, p i / t = 1 := by rw [← Finset.sum_div, div_self ht.ne']
    have hq₀ (i : ι) (hi : i ∈ s) : 0 < p i / t := div_pos (hps i hi) ht
    have hx' : ∑ i ∈ s, (p i / t) • x i ∈ D :=
      hD.sum_mem (fun i hi ↦ (hq₀ i hi).le) hq hxs
    have hsmul : ∑ i ∈ s, p i • x i = t • ∑ i ∈ s, (p i / t) • x i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ ht.ne']
    have hmul : ∑ i ∈ s, (p i : EReal) * g (x i) =
        (t : EReal) * ∑ i ∈ s, ((p i / t : ℝ) : EReal) * g (x i) := by
      rw [EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht.le) (EReal.coe_ne_top t)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← EReal.coe_mul, mul_div_cancel₀ _ ht.ne']
    calc (p j : EReal) * g (x j) + ∑ i ∈ s, (p i : EReal) * g (x i)
        ≤ (p j : EReal) * g (x j) + (t : EReal) * g (∑ i ∈ s, (p i / t) • x i) := by
          rw [hmul]
          gcongr
          exact ih hq₀ hq hxs
      _ ≤ g (p j • x j + t • ∑ i ∈ s, (p i / t) • x i) :=
          hg _ (hx j (Finset.mem_insert_self j s)) _ hx' _ _
            (hp j (Finset.mem_insert_self j s)) ht (by linarith)
      _ = g (p j • x j + ∑ i ∈ s, p i • x i) := by rw [hsmul]

namespace Kneser

/-- A closed convex upper set `U ⊆ ℝⁿ`, bounded below coordinatewise and missing the constant
vector `r`, is strictly separated from it by a functional with positive coefficients. -/
private theorem exists_pos_weights {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
    (hconv : Convex ℝ U) (hclosed : IsClosed U) (hup : ∀ v ∈ U, ∀ v', v ≤ v' → v' ∈ U)
    {m : ι → ℝ} (hm : ∀ v ∈ U, m ≤ v) {r : ℝ} (hr : (fun _ ↦ r) ∉ U) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      ∃ c : ℝ, (∑ i, w i) * r < c ∧ ∀ v ∈ U, c ≤ ∑ i, w i * v i := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, _, lt_add_one _, by simp⟩
  obtain ⟨φ, u, hφr, hφU⟩ := geometric_hahn_banach_point_closed hconv hclosed hr
  set l : ι → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ (v : ι → ℝ) : φ v = ∑ i, l i * v i := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : Pi.single i (v i) = v i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      rcases eq_or_ne j i with rfl | h <;> simp [*]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  -- The coefficients are nonnegative since `U` is an upper set.
  have hl (i : ι) : 0 ≤ l i := by
    by_contra! hneg
    set t := (φ v₀ - u) / -l i
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 (hφU v₀ hv₀).le) (neg_nonneg.2 hneg.le)
    have hmem : v₀ + t • Pi.single i 1 ∈ U :=
      hup v₀ hv₀ _ (le_add_of_nonneg_right (smul_nonneg ht (Pi.single_nonneg.2 zero_le_one)))
    have hlt := hφU _ hmem
    have htl : t * l i = u - φ v₀ := by
      simp only [t]
      field_simp [hneg.ne]
      ring
    rw [map_add, map_smul, smul_eq_mul] at hlt
    linarith
  -- Perturb the coefficients to make them positive, using the lower bounds on `U`.
  set M := ∑ i, m i
  set η := (u - φ (fun _ ↦ r)) / (|Fintype.card ι * r - M| + 1)
  have hη : 0 < η := div_pos (sub_pos.2 hφr) (by positivity)
  refine ⟨fun i ↦ l i + η, fun i ↦ add_pos_of_nonneg_of_pos (hl i) hη, u + η * M, ?_,
    fun v hv ↦ ?_⟩
  · have h₁ : (∑ i, (l i + η)) * r = φ (fun _ ↦ r) + η * (Fintype.card ι * r) := by
      rw [hφ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul,
        Finset.sum_mul]
      ring
    have h₂ : η * (Fintype.card ι * r - M) < u - φ (fun _ ↦ r) := by
      calc η * (Fintype.card ι * r - M) ≤ η * |Fintype.card ι * r - M| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
        _ < η * (|Fintype.card ι * r - M| + 1) := by gcongr; exact lt_add_one _
        _ = u - φ (fun _ ↦ r) := div_mul_cancel₀ _ (by positivity)
    linarith
  · have h₁ : ∑ i, (l i + η) * v i = φ v + η * ∑ i, v i := by
      rw [hφ, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h₂ : η * M ≤ η * ∑ i, v i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm v hv i) hη.le
    linarith [hφU v hv]

/-- The real vectors lying above the values of finitely many convex functions at a common point
of a convex set form a convex set. -/
private theorem convex_setOf_exists_le {ι : Type*} {K : Set W} (hK : Convex ℝ K)
    {g : ι → W → EReal}
    (hg : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      g i (a • y + b • z) ≤ a * g i y + b * g i z) :
    Convex ℝ {v : ι → ℝ | ∃ y ∈ K, ∀ i, g i y ≤ v i} := by
  refine convex_iff_forall_pos.2 ?_
  rintro v ⟨y, hy, hv⟩ v' ⟨z, hz, hv'⟩ a b ha hb hab
  refine ⟨a • y + b • z, hK hy hz ha.le hb.le hab, fun i ↦ ?_⟩
  calc g i (a • y + b • z) ≤ a * g i y + b * g i z := hg i y hy z hz a b ha hb hab
    _ ≤ a * (v i : EReal) + b * (v' i : EReal) := by
        gcongr
        exacts [hv i, hv' i]
    _ = ((a • v + b • v') i : ℝ) := by simp

/-- A lower bound `c ≤ ∑ i, w i * a i` for finite values `a i` gives the lower bound
`c / ∑ i, w i` for the normalized weighted sum in `EReal`, where some `a i` may be `⊤`. -/
private theorem coe_div_le_sum {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {c : ℝ}
    {a : ι → EReal} (ha : ∀ i, a i ≠ ⊥)
    (hc : ∀ v : ι → ℝ, (∀ i, a i = v i) → c ≤ ∑ i, w i * v i) :
    ((c / ∑ i, w i : ℝ) : EReal) ≤ ∑ i, ((w i / ∑ j, w j : ℝ) : EReal) * a i := by
  classical
  set s := ∑ i, w i
  by_cases htop : ∀ i, a i ≠ ⊤
  · set v : ι → ℝ := fun i ↦ (a i).toReal
    have hav (i : ι) : a i = v i := (EReal.coe_toReal (htop i) (ha i)).symm
    have hsum : ∑ i, ((w i / s : ℝ) : EReal) * a i = ((∑ i, w i * v i / s : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hav i, ← EReal.coe_mul, div_mul_eq_mul_div, mul_comm (w i)]
    rw [hsum, EReal.coe_le_coe_iff, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hc v hav) (Finset.sum_nonneg fun i _ ↦ (hw i).le)
  · obtain ⟨j, hj⟩ : ∃ j, a j = ⊤ := by simpa using htop
    have hp (i : ι) : 0 < w i / s :=
      div_pos (hw i) (Finset.sum_pos (fun i _ ↦ hw i) ⟨j, mem_univ j⟩)
    have hrest : ∑ i ∈ Finset.univ.erase j, ((w i / s : ℝ) : EReal) * a i ≠ ⊥ :=
      Finset.sum_induction _ (· ≠ ⊥) (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩)
        EReal.zero_ne_bot fun i _ ↦ (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
          .inr (ha i), .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (hp i).le)⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, EReal.coe_mul_top_of_pos (hp j),
      EReal.top_add_of_ne_bot hrest]
    exact le_top

variable [TopologicalSpace W]

omit [AddCommMonoid W] [Module ℝ W] in
/-- The real vectors lying above the values of finitely many lower semicontinuous functions at a
common point of a compact set form a closed set. -/
private theorem isClosed_setOf_exists_le {ι : Type*} {K : Set W} (hK : IsCompact K)
    {g : ι → W → EReal} (hg : ∀ i, LowerSemicontinuousOn (g i) K) :
    IsClosed {v : ι → ℝ | ∃ y ∈ K, ∀ i, g i y ≤ v i} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hS : IsClosed {q : (ι → ℝ) × K | ∀ i, g i q.2 ≤ q.1 i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    exact (lowerSemicontinuous_restrict_iff.2 (hg i)).isClosed_epigraph.preimage
      (continuous_snd.prodMk
        (continuous_coe_real_ereal.comp ((continuous_apply i).comp continuous_fst)))
  convert isClosedMap_fst_of_compactSpace _ hS using 1
  ext v
  simp

variable {D : Set V} {K : Set W} {f : V → W → EReal}

/-- The finite step: finitely many points of `D` have a common point of `K` at which all their
values are at most any real upper bound `r` of the infima over `K`. -/
private theorem exists_forall_le_of_finite {ι : Type*} [Finite ι] (hk : K.Nonempty)
    (hdc : Convex ℝ D) (hkc : Convex ℝ K) (hc : IsCompact K)
    (hb : ∀ x ∈ D, ∀ y ∈ K, f x y ≠ ⊥) (hl : ∀ x ∈ D, LowerSemicontinuousOn (f x) K)
    (hx : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * f x y + b * f z y ≤ f (a • x + b • z) y)
    (hy : ∀ x ∈ D, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x (a • y + b • z) ≤ a * f x y + b * f x z)
    (x : ι → V) (hxD : ∀ i, x i ∈ D) {r : ℝ} (hr : ∀ x ∈ D, ⨅ z ∈ K, f x z ≤ r) :
    ∃ y ∈ K, ∀ i, f (x i) y ≤ r := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨y, hyK⟩ := hk
    exact ⟨y, hyK, isEmptyElim⟩
  by_contra hcon
  let U := {v : ι → ℝ | ∃ y ∈ K, ∀ i, f (x i) y ≤ v i}
  have hrU : (fun _ ↦ r) ∉ U := by
    rintro ⟨y, hyK, h⟩
    exact hcon ⟨y, hyK, h⟩
  have hup : ∀ v ∈ U, ∀ v', v ≤ v' → v' ∈ U := by
    rintro v ⟨y, hyK, h⟩ v' hvv'
    exact ⟨y, hyK, fun i ↦ (h i).trans (EReal.coe_le_coe_iff.2 (hvv' i))⟩
  -- Lower bounds on `U` from the minima of the lower semicontinuous functions on `K`.
  have hmin (i : ι) : ∃ m : ℝ, ∀ y ∈ K, (m : EReal) ≤ f (x i) y := by
    obtain ⟨y₀, hy₀, h₀⟩ := (hl _ (hxD i)).exists_isMinOn hk hc
    obtain ⟨m, -, hm⟩ :=
      EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (hb _ (hxD i) y₀ hy₀))
    exact ⟨m, fun y hyK ↦ hm.le.trans (h₀ hyK)⟩
  choose m hm using hmin
  have hmU : ∀ v ∈ U, m ≤ v := by
    rintro v ⟨y, hyK, h⟩ i
    exact EReal.coe_le_coe_iff.1 ((hm i y hyK).trans (h i))
  obtain ⟨w, hw, c, hcr, hcU⟩ := exists_pos_weights
    (convex_setOf_exists_le hkc fun i ↦ hy _ (hxD i))
    (isClosed_setOf_exists_le hc fun i ↦ hl _ (hxD i)) hup hmU hrU
  set s := ∑ i, w i
  have hs : 0 < s := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hp₀ (i : ι) : 0 < w i / s := div_pos (hw i) hs
  have hp : ∑ i, w i / s = 1 := by rw [← Finset.sum_div, div_self hs.ne']
  set x' := ∑ i, (w i / s) • x i
  have hx' : x' ∈ D := hdc.sum_mem (fun i _ ↦ (hp₀ i).le) hp fun i _ ↦ hxD i
  -- At every point of `K`, concavity bounds the value at `x'` below by `c / s`.
  have hbound (y : W) (hyK : y ∈ K) : ((c / s : ℝ) : EReal) ≤ f x' y := by
    refine le_trans ?_ (sum_coe_mul_le_apply_sum_smul hdc
      (fun x₁ h₁ x₂ h₂ a b ↦ hx x₁ h₁ x₂ h₂ y hyK a b) Finset.univ (fun i _ ↦ hp₀ i) hp
      fun i _ ↦ hxD i)
    exact coe_div_le_sum hw (fun i ↦ hb _ (hxD i) y hyK) fun v hv ↦
      hcU v ⟨y, hyK, fun i ↦ (hv i).le⟩
  have h₁ : ((c / s : ℝ) : EReal) ≤ r := (le_iInf₂ hbound).trans (hr x' hx')
  have h₂ : r < c / s := by
    rw [lt_div_iff₀ hs, mul_comm]
    exact hcr
  exact absurd (EReal.coe_le_coe_iff.1 h₁) (not_le.2 h₂)

/-- **Kneser's minimax theorem** for functions with values in `[-∞, ∞]`. Let `D` be a convex set,
`K` a nonempty compact convex set and `f` concave along segments of `D` in its first variable,
convex along segments of `K` and lower semicontinuous on `K` in its second variable, and never
`⊥` on `D × K`. Then some `y ∈ K` attains `⨆ x ∈ D, f x y = ⨆ x ∈ D, ⨅ z ∈ K, f x z`. -/
theorem exists_iSup₂_eq_iSup₂_iInf₂ (hk : K.Nonempty) (hdc : Convex ℝ D) (hkc : Convex ℝ K)
    (hc : IsCompact K) (hb : ∀ x ∈ D, ∀ y ∈ K, f x y ≠ ⊥)
    (hl : ∀ x ∈ D, LowerSemicontinuousOn (f x) K)
    (hx : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * f x y + b * f z y ≤ f (a • x + b • z) y)
    (hy : ∀ x ∈ D, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x (a • y + b • z) ≤ a * f x y + b * f x z) :
    ∃ y ∈ K, (⨆ x ∈ D, f x y) = ⨆ x ∈ D, ⨅ z ∈ K, f x z := by
  set α := ⨆ x ∈ D, ⨅ z ∈ K, f x z with hα_def
  suffices h : ∃ y ∈ K, ∀ x ∈ D, f x y ≤ α by
    obtain ⟨y, hyK, h⟩ := h
    exact ⟨y, hyK, le_antisymm (iSup₂_le h) (iSup₂_mono fun x _ ↦ iInf₂_le y hyK)⟩
  obtain ⟨y₀, hy₀⟩ := hk
  rcases eq_or_ne α ⊤ with hα | hα
  · exact ⟨y₀, hy₀, fun x _ ↦ hα ▸ le_top⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨y₀, hy₀, by simp⟩
  have hαbot : α ≠ ⊥ := by
    obtain ⟨z₀, hz₀, hmin⟩ := (hl x₀ hx₀).exists_isMinOn ⟨y₀, hy₀⟩ hc
    refine ne_bot_of_le_ne_bot (hb x₀ hx₀ z₀ hz₀)
      ((le_iInf₂ (f := fun z (_ : z ∈ K) ↦ f x₀ z) fun z hz ↦ hmin hz).trans ?_)
    exact le_iSup₂ (f := fun x _ ↦ ⨅ z ∈ K, f x z) x₀ hx₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) = α := ⟨α.toReal, EReal.coe_toReal hα hαbot⟩
  rw [← hr]
  -- By compactness, it suffices to treat finitely many points of `D` at a time.
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  obtain ⟨y, -, hy⟩ := isCompact_univ.inter_iInter_nonempty
    (fun x : D ↦ K.domRestrict (f x) ⁻¹' Iic (r : EReal))
    (fun x ↦ (lowerSemicontinuous_restrict_iff.2 (hl x x.prop)).isClosed_preimage _) fun u ↦ by
      obtain ⟨y, hyK, hy⟩ := exists_forall_le_of_finite ⟨y₀, hy₀⟩ hdc hkc hc hb hl hx hy
        (fun i : u ↦ (i : D).val) (fun i ↦ (i : D).prop)
        fun x hx ↦ (le_iSup₂ (f := fun x _ ↦ ⨅ z ∈ K, f x z) x hx).trans_eq hr.symm
      exact ⟨⟨y, hyK⟩, mem_univ _, mem_iInter₂.2 fun i hi ↦ hy ⟨i, hi⟩⟩
  exact ⟨y, y.prop, fun x hx ↦ mem_iInter.1 hy ⟨x, hx⟩⟩

/-- **Kneser's minimax equality** for functions with values in `[-∞, ∞]`, under the hypotheses of
`TauCeti.Kneser.exists_iSup₂_eq_iSup₂_iInf₂`. -/
theorem iInf₂_iSup₂_eq_iSup₂_iInf₂ (hk : K.Nonempty) (hdc : Convex ℝ D) (hkc : Convex ℝ K)
    (hc : IsCompact K) (hb : ∀ x ∈ D, ∀ y ∈ K, f x y ≠ ⊥)
    (hl : ∀ x ∈ D, LowerSemicontinuousOn (f x) K)
    (hx : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * f x y + b * f z y ≤ f (a • x + b • z) y)
    (hy : ∀ x ∈ D, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x (a • y + b • z) ≤ a * f x y + b * f x z) :
    (⨅ y ∈ K, ⨆ x ∈ D, f x y) = ⨆ x ∈ D, ⨅ y ∈ K, f x y := by
  obtain ⟨y, hyK, h⟩ := exists_iSup₂_eq_iSup₂_iInf₂ hk hdc hkc hc hb hl hx hy
  exact le_antisymm (h ▸ iInf₂_le y hyK)
    (le_iInf₂ fun y hyK ↦ iSup₂_mono fun x _ ↦ iInf₂_le y hyK)

end Kneser

end TauCeti
