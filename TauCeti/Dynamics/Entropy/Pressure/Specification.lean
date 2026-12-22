/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.Specification.Basic
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.Entropy.Pressure.Cover
import TauCeti.Dynamics.Entropy.Pressure.LowerGrowth
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Expansive.Entropy
import TauCeti.Dynamics.Expansive.Pressure

/-!
# Uniform bounds for pressure sums under specification

Let `T` be a map of a compact metric space, `φ` a continuous potential with the Bowen property and
finite pressure `P`. Let `Z_n(ε)` be the pressure sum `TauCeti.pressureNetSum`, the supremum of
`∑_{x ∈ s} exp (S_n φ x)` over the `(n, ε)`-nets `s`, the finite sets of points whose closed Bowen
balls of radius `ε` and length `n` are disjoint. Nets are `ε`-separated, and `2 ε`-separated sets
are nets. Up to a constant factor the growth of `Z_n(ε)` is exactly exponential:

* if `T` has weak specification, then `Z_n(ε) ≤ C exp (n P)` for all `n`
  (`TauCeti.HasWeakSpecification.exists_pressureNetSum_le`). Every tuple of `k` points of a
  net is shadowed by one orbit of length at most `k (n + τ)`, and for fixed gaps the shadowing
  points form a net, so `Z_n(ε) ^ k ≤ C ^ k Z_{k (n + τ)}(η)` for a smaller scale `η`;
* if `T` is expansive, then `C⁻¹ exp (n P) ≤ Z_n(ε)` for small `ε`
  (`TauCeti.IsExpansive.exists_le_pressureNetSum`,
  `TauCeti.IsPositivelyExpansive.exists_le_pressureNetSum`); this needs no specification. Covering
  the space by the Bowen balls of radius `2 ε` and length `n` around a spanning set, the
  submultiplicativity of the mesh sums (`TauCeti.pressureMeshSum_add_le_mul`) gives
  `Z_{k n}(4 ε) ≤ (C Z_n(ε)) ^ k`, and an expansive map has the pressure `P` at the scale `4 ε`.

The two-sided bounds are `TauCeti.IsExpansive.exists_forall_pressureNetSum_mem_Icc` for
homeomorphisms and `TauCeti.IsPositivelyExpansive.exists_forall_pressureNetSum_mem_Icc` for maps.
For `φ = 0` they bound the largest cardinality of a net (`TauCeti.IsExpansive.exists_le_netMaxcard`
and `TauCeti.IsExpansive.exists_forall_netMaxcard_mem_Icc`, and their positively expansive
versions). They are the counting estimates in Bowen's proof that `φ` has a unique equilibrium
state.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
-/

public section

open Dynamics ExpGrowth Function Set
open scoped ENNReal SetRel Uniformity

namespace TauCeti

section Blocks

variable {X : Type*} {T : X → X} {φ : X → ℝ}

/-- The sum of the lengths and gaps before the segment `i`. -/
private def segmentStart {k : ℕ} (n : ℕ) (g : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ l ∈ Finset.Iio i, (n + g l)

private theorem segmentStart_add_le_sum {k : ℕ} (n : ℕ) (g : Fin k → ℕ) (i : Fin k)
    {s : Finset (Fin k)} (hs : Finset.Iic i ⊆ s) : segmentStart n g i + n ≤ ∑ l ∈ s, (n + g l) := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hs)
  rw [← Finset.insert_Iio, Finset.sum_insert (by simp), segmentStart]
  omega

private theorem segmentStart_add_le_total {k : ℕ} (n : ℕ) {g : Fin k → ℕ} {τ : ℕ}
    (hg : ∀ i, g i ≤ τ) (i : Fin k) : segmentStart n g i + n ≤ (n + τ) * k := by
  refine (segmentStart_add_le_sum n g i (Finset.subset_univ _)).trans ?_
  refine (Finset.sum_le_sum fun l _ ↦ Nat.add_le_add_left (hg l) n).trans_eq ?_
  simp [mul_comm]

/-- The Birkhoff sums of `φ` over `k` disjoint segments of length `n` with gaps at most `τ` add up
to at most the whole Birkhoff sum plus `k τ M`, if `φ` is bounded below by `-M`. -/
private theorem sum_birkhoffSum_segmentStart_le {M : ℝ} (hφ : ∀ x, 0 ≤ φ x + M) {k n τ : ℕ}
    {g : Fin k → ℕ} (hg : ∀ i, g i ≤ τ) (y : X) :
    ∑ i, birkhoffSum T φ n (T^[segmentStart n g i] y) ≤
      birkhoffSum T φ ((n + τ) * k) y + k * (τ * M) := by
  have hinj : ((Finset.univ ×ˢ Finset.range n : Finset (Fin k × ℕ)) : Set (Fin k × ℕ)).InjOn
      fun p ↦ segmentStart n g p.1 + p.2 := by
    have hlt {i j : Fin k} (hij : i < j) : segmentStart n g i + n ≤ segmentStart n g j :=
      segmentStart_add_le_sum n g i fun l hl ↦
        Finset.mem_Iio.2 ((Finset.mem_Iic.1 hl).trans_lt hij)
    rintro ⟨i, a⟩ ha ⟨j, b⟩ hb hab
    simp only [Finset.coe_product, Finset.coe_range, mem_prod, mem_Iio] at ha hb
    dsimp only at hab
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := hlt hij; omega
    · exact Prod.ext rfl (by simpa using hab)
    · have := hlt hij; omega
  have hsum : ∑ p ∈ (Finset.univ ×ˢ Finset.range n : Finset (Fin k × ℕ)),
      (φ (T^[segmentStart n g p.1 + p.2] y) + M) ≤
        ∑ l ∈ Finset.range ((n + τ) * k), (φ (T^[l] y) + M) := by
    refine Finset.sum_le_sum_of_injOn _ hinj ?_ (fun _ _ ↦ le_rfl) fun _ _ _ ↦ hφ _
    intro l hl
    obtain ⟨⟨i, a⟩, ha, rfl⟩ := Finset.mem_image.1 hl
    have h₁ := segmentStart_add_le_total n hg i
    have h₂ := Finset.mem_range.1 (Finset.mem_product.1 ha).2
    exact Finset.mem_range.2 (by dsimp only at h₂ ⊢; omega)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, Finset.card_range, nsmul_eq_mul, Finset.sum_product] at hsum
  have hseg (i : Fin k) : birkhoffSum T φ n (T^[segmentStart n g i] y) =
      ∑ a ∈ Finset.range n, φ (T^[segmentStart n g i + a] y) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [← iterate_add_apply, add_comm]
  simp only [hseg]
  rw [birkhoffSum]
  push_cast at hsum
  linarith

end Blocks

section Upper

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {φ : X → ℝ}

/-- Two tuples of points of an `(n, ε)`-net are equal if the orbits of `y` and `y'` `δ`-shadow them
with the same gaps and some `z` is `η`-close to both `y` and `y'` up to the time `(n + τ) k`, where
`δ + η ≤ ε`. -/
private theorem eq_of_shadow_of_mem_ball {δ η ε : ℝ} {n k τ : ℕ} (hε : δ + η ≤ ε) {s : Set X}
    (hs : IsDynNetIn T univ {p | dist p.1 p.2 ≤ ε} n s) {g : Fin k → ℕ} (hg : ∀ i, g i ≤ τ)
    {x x' : Fin k → X} (hx : ∀ i, x i ∈ s) (hx' : ∀ i, x' i ∈ s) {y y' z : X}
    (hy : ∀ i, ∀ j < n, dist (T^[segmentStart n g i + j] y) (T^[j] (x i)) < δ)
    (hy' : ∀ i, ∀ j < n, dist (T^[segmentStart n g i + j] y') (T^[j] (x' i)) < δ)
    (hz : z ∈ (dynEntourage T {p | dist p.1 p.2 ≤ η} ((n + τ) * k)).inv.ball y)
    (hz' : z ∈ (dynEntourage T {p | dist p.1 p.2 ≤ η} ((n + τ) * k)).inv.ball y') : x = x' := by
  funext i
  have key {x : Fin k → X} {y : X}
      (hy : ∀ i, ∀ j < n, dist (T^[segmentStart n g i + j] y) (T^[j] (x i)) < δ)
      (hz : z ∈ (dynEntourage T {p | dist p.1 p.2 ≤ η} ((n + τ) * k)).inv.ball y) :
      T^[segmentStart n g i] z ∈ (dynEntourage T {p | dist p.1 p.2 ≤ ε} n).inv.ball (x i) := by
    simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq] at hz ⊢
    intro j hj
    have h₁ := hz (segmentStart n g i + j)
      (by have := segmentStart_add_le_total n hg i; omega)
    have h₂ := hy i j hj
    rw [← iterate_add_apply, add_comm j]
    rw [dist_comm] at h₂
    linarith [dist_triangle (T^[j] (x i)) (T^[segmentStart n g i + j] y)
      (T^[segmentStart n g i + j] z)]
  by_contra hne
  exact Set.disjoint_left.1 (hs.2 (hx i) (hx' i) hne) (key hy hz) (key hy' hz')

/-- The weights of the shadowed segments are bounded by the weight of the shadowing orbit. -/
private theorem prod_ofReal_exp_le_of_shadow {M K δ : ℝ} {n k τ : ℕ} (hφ : ∀ x, 0 ≤ φ x + M)
    (hK : ∀ x y, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ δ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    {g : Fin k → ℕ} (hg : ∀ i, g i ≤ τ) {x : Fin k → X} {y : X}
    (hy : ∀ i, ∀ j < n, dist (T^[segmentStart n g i + j] y) (T^[j] (x i)) < δ) :
    ∏ i, ENNReal.ofReal (Real.exp (birkhoffSum T φ n (x i))) ≤
      ENNReal.ofReal (Real.exp (K + τ * M)) ^ k *
        ENNReal.ofReal (Real.exp (birkhoffSum T φ ((n + τ) * k) y)) := by
  have hle := sum_birkhoffSum_segmentStart_le (T := T) hφ (n := n) hg y
  have hle' : ∑ i, birkhoffSum T φ n (x i) ≤
      ∑ i, (birkhoffSum T φ n (T^[segmentStart n g i] y) + K) :=
    Finset.sum_le_sum fun i _ ↦ hK _ _ fun j hj ↦ by
      rw [← iterate_add_apply, add_comm j, dist_comm]
      exact (hy i j hj).le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hle'
  calc ∏ i, ENNReal.ofReal (Real.exp (birkhoffSum T φ n (x i)))
      = ENNReal.ofReal (Real.exp (∑ i, birkhoffSum T φ n (x i))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp (k * (K + τ * M) + birkhoffSum T φ ((n + τ) * k) y)) := by
        gcongr
        linarith
    _ = _ := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_natCast_mul,
          ENNReal.ofReal_pow (Real.exp_pos _).le]

/-- For fixed gaps, points `y x` that `δ`-shadow the tuples `x` of points of an `(n, ε)`-net form an
`((n + τ) k, η)`-net, so their weights add up to at most the pressure sum. -/
private theorem sum_ofReal_exp_le_of_shadow {δ η ε : ℝ} {n k τ : ℕ} (hη : 0 ≤ η) (hε : δ + η ≤ ε)
    {s : Set X} (hs : IsDynNetIn T univ {p | dist p.1 p.2 ≤ ε} n s) {g : Fin k → ℕ}
    (hg : ∀ i, g i ≤ τ) {Q : Finset (Fin k → X)} (hQ : ∀ x ∈ Q, ∀ i, x i ∈ s) {y : (Fin k → X) → X}
    (hy : ∀ x ∈ Q, ∀ i, ∀ j < n, dist (T^[segmentStart n g i + j] (y x)) (T^[j] (x i)) < δ) :
    ∑ x ∈ Q, ENNReal.ofReal (Real.exp (birkhoffSum T φ ((n + τ) * k) (y x))) ≤
      pressureNetSum T φ {p | dist p.1 p.2 ≤ η} ((n + τ) * k) := by
  classical
  have hsep {x x' : Fin k → X} (hx : x ∈ Q) (hx' : x' ∈ Q) {z : X} :=
    eq_of_shadow_of_mem_ball (z := z) hε hs hg (hQ x hx) (hQ x' hx') (hy x hx) (hy x' hx')
  have hinj : (Q : Set (Fin k → X)).InjOn y := by
    intro x hx x' hx' he
    have hmem (p : X) : p ∈ (dynEntourage T {p | dist p.1 p.2 ≤ η} ((n + τ) * k)).inv.ball p := by
      simp [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, hη]
    exact hsep hx hx' (hmem _) (he ▸ hmem _)
  rw [← Finset.sum_image
    (f := fun p ↦ ENNReal.ofReal (Real.exp (birkhoffSum T φ ((n + τ) * k) p))) hinj]
  refine IsDynNetIn.sum_le_pressureNetSum ⟨subset_univ _, ?_⟩
  rw [Finset.coe_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
  exact Set.disjoint_left.2 fun z hz hz' ↦ hne (congrArg y (hsep hx hx' hz hz'))

/-- **Gluing nets.** Suppose that every `k` orbit segments of length `n` are `δ`-shadowed
by one orbit with gaps at most `τ`. Let `K` bound the distortion of the Birkhoff sums of `φ` along
`δ`-close segments, and let `φ ≥ -M`. Then the `k`-th power of the sum
of the weights `exp (S_n φ)` over
an `(n, ε)`-net is at most `((τ + 1) exp (K + τ M)) ^ k` times the pressure sum at time
`(n + τ) k` and a scale `η` with `δ + η ≤ ε`. -/
private theorem sum_pow_le_mul_pressureNetSum {M K δ η ε : ℝ} {n k τ : ℕ}
    (hφ : ∀ x, 0 ≤ φ x + M)
    (hspec : ∀ x : Fin k → X, ∃ (y : X) (g : Fin k → ℕ), (∀ i, g i ≤ τ) ∧
      ∀ i, ∀ j < n, dist (T^[segmentStart n g i + j] y) (T^[j] (x i)) < δ)
    (hK : ∀ x y, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ δ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hη : 0 ≤ η) (hε : δ + η ≤ ε) {s : Finset X}
    (hs : IsDynNetIn T univ {p | dist p.1 p.2 ≤ ε} n s) :
    (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))) ^ k ≤
      (((τ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (K + τ * M))) ^ k *
        pressureNetSum T φ {p | dist p.1 p.2 ≤ η} ((n + τ) * k) := by
  classical
  choose y g hg hsh using hspec
  let w (m : ℕ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (birkhoffSum T φ m x))
  let P : Finset (Fin k → X) := Fintype.piFinset fun _ ↦ s
  have hfiber (h : Fin k → ℕ) (hh : h ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range (τ + 1)) :
      ∑ x ∈ P with g x = h, w ((n + τ) * k) (y x) ≤
        pressureNetSum T φ {p | dist p.1 p.2 ≤ η} ((n + τ) * k) :=
    sum_ofReal_exp_le_of_shadow (g := h) hη hε hs
      (fun i ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hh i)))
      (fun _ hx ↦ Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx).1)
      fun x hx ↦ (Finset.mem_filter.1 hx).2 ▸ hsh x
  have hmaps : ∀ x ∈ P, g x ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range (τ + 1) :=
    fun x _ ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (hg x i))
  calc (∑ x ∈ s, w n x) ^ k = ∑ x ∈ P, ∏ i, w n (x i) := Finset.sum_pow' s _ k
    _ ≤ ∑ x ∈ P, ENNReal.ofReal (Real.exp (K + τ * M)) ^ k * w ((n + τ) * k) (y x) :=
        Finset.sum_le_sum fun x _ ↦ prod_ofReal_exp_le_of_shadow hφ hK (hg x) (hsh x)
    _ = ENNReal.ofReal (Real.exp (K + τ * M)) ^ k *
          ∑ h ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range (τ + 1),
            ∑ x ∈ P with g x = h, w ((n + τ) * k) (y x) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ENNReal.ofReal (Real.exp (K + τ * M)) ^ k *
          ∑ _h ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range (τ + 1),
            pressureNetSum T φ {p | dist p.1 p.2 ≤ η} ((n + τ) * k) := by
        gcongr with h hh
        exact hfiber h hh
    _ = _ := by
        rw [Finset.sum_const, Fintype.card_piFinset_const, Finset.card_range, nsmul_eq_mul,
          mul_pow, ← mul_assoc]
        push_cast
        ring

/-- **Upper bound for pressure sums under specification.** Let `T` have weak specification, and let
`φ` be a potential with the Bowen property, bounded below and of pressure `P < ∞`. At every scale
`ε > 0` the pressure sums over the `(n, ε)`-nets are at most `C exp (n P)`, with `C`
independent of `n`. -/
theorem HasWeakSpecification.exists_pressureNetSum_le (h : HasWeakSpecification T)
    (hφ : HasBowenProperty T φ) {M : ℝ} (hM : ∀ x, 0 ≤ φ x + M) (hP : topologicalPressure T φ ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n ≤
      ENNReal.ofReal (C * Real.exp (n * (topologicalPressure T φ).toReal)) := by
  obtain ⟨ε₀, hε₀, K, -, hK⟩ := hasBowenProperty_iff.1 hφ
  obtain ⟨τ₀, hτ₀⟩ := hasWeakSpecification_iff.1 h (min (ε / 2) ε₀) (by positivity)
  let τ := τ₀ + 1
  let P := (topologicalPressure T φ).toReal
  let c : ℝ := ((τ + 1 : ℕ) : ℝ) * Real.exp (K + τ * M)
  have hc : 0 < c := by positivity
  refine ⟨c * Real.exp (τ * P), by positivity, fun n ↦ pressureNetSum_le_iff.2 fun s hs ↦ ?_⟩
  have hc' : ((τ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (K + τ * M)) = ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hpow (k : ℕ) := sum_pow_le_mul_pressureNetSum (k := k) (τ := τ) (η := ε / 2)
    (K := K) hM
    (fun x ↦ let ⟨y, g, hg, hsh⟩ := hτ₀ k x fun _ ↦ n
      ⟨y, g, fun i ↦ (hg i).trans τ₀.le_succ, hsh⟩)
    (fun x y hxy ↦ by
      linarith [le_of_abs_le (hK n fun j hj ↦ (hxy j hj).trans (min_le_right _ _))])
    (half_pos hε).le (by linarith [min_le_left (ε / 2) ε₀]) hs
  simp only [hc'] at hpow
  refine (le_mul_exp_expGrowthSup (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
    (by omega) hpow).trans ?_
  have hgrowth : expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ ε / 2}) ≤ (P : EReal) := by
    rw [← netPressureEntourage_def]
    exact (netPressureEntourage_le_topologicalPressure
      (Metric.uniformity_basis_dist_le.mem_of_mem (half_pos hε))).trans (EReal.le_coe_toReal hP)
  calc ENNReal.ofReal c * EReal.exp ((n + τ : ℕ) *
        expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ ε / 2}))
      ≤ ENNReal.ofReal c * EReal.exp ((n + τ : ℕ) * (P : EReal)) := by
        gcongr
    _ = ENNReal.ofReal (c * Real.exp (τ * P) * Real.exp (n * P)) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le]
        rw [mul_assoc c, ← Real.exp_add]
        congr 3
        push_cast
        ring

end Upper

section Lower

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {φ : X → ℝ}

/-- **Coding nets by blocks.** Let `T` be a continuous map of a compact space and `φ` a potential
bounded above. Let `s` be an `(n, ρ)`-spanning set, and let `K` bound the distortion of the Birkhoff
sums of `φ` along `ρ`-close segments of length `n`. Then for `k ≠ 0` the pressure sum over the
`(n k, ε)`-nets, for `2 ρ ≤ ε`, is at most the `k`-th power of `exp K` times the sum of
`exp (S_n φ)` over `s`. -/
private theorem pressureNetSum_mul_le_pow [CompactSpace X] (hT : Continuous T) {C K ρ ε : ℝ}
    (hC : ∀ x, φ x ≤ C) {n : ℕ} (hε : 2 * ρ ≤ ε) (hρ : 0 < ρ)
    (hK : ∀ x y, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    {s : Finset X} (hs : IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} n s) {k : ℕ} (hk : k ≠ 0) :
    pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} (n * k) ≤
      (ENNReal.ofReal (Real.exp K) *
        ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))) ^ k := by
  classical
  let V : SetRel X X := {p | dist p.1 p.2 ≤ ρ}
  have : V.IsSymm := ⟨fun x y h ↦ by simpa [V, dist_comm] using h⟩
  have hVU : V ○ V ⊆ {p : X × X | dist p.1 p.2 ≤ ε} := by
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    simp only [V, mem_ofPred_eq] at hxy hyz ⊢
    linarith [dist_triangle x y z]
  have hcover (m : ℕ) := exists_isPressureMeshCover (T := T)
    (CompactSpace.uniformContinuous_of_continuous hT)
    (Metric.uniformity_basis_dist_le.mem_of_mem (by linarith : (0 : ℝ) < ε)) m
  have hmesh : pressureMeshSum T φ {p | dist p.1 p.2 ≤ ε} n ≤
      ENNReal.ofReal (Real.exp K) * ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := by
    refine (IsPressureMeshCover.of_isDynCoverOf hVU hs).pressureMeshSum_le.trans ?_
    refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ pressureMeshWeight_le_iff.2 fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := hK x y fun j hj ↦ mem_dynEntourage.1 hx j hj
    linarith
  refine pressureNetSum_le_pressureMeshSum.trans ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  induction k with
  | zero => simpa using hmesh
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (pressureMeshSum_add_le_mul hC hcover).trans (mul_le_mul' (ih k.succ_ne_zero) hmesh)

/-- **Lower bound for pressure sums at a generating scale.** Let `T` be a continuous map of a
compact space and `φ` a bounded potential, whose Birkhoff sums of length `n` vary by at
most `K` along `2 ε`-close segments. If `p` is the growth rate of the pressure sums at the scale
`4 ε`, then the pressure sum at the scale `ε` and time `n` is at least `exp (-K) exp (n p)`. -/
private theorem exp_le_mul_pressureNetSum [CompactSpace X] (hT : Continuous T) {M C K ε : ℝ}
    (hM : ∀ x, 0 ≤ φ x + M) (hC : ∀ x, φ x ≤ C) (hε : 0 < ε) {n : ℕ} (hn : n ≠ 0)
    (hK : ∀ x y, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * ε) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K) :
    EReal.exp (n * netPressureEntourage T φ {p | dist p.1 p.2 ≤ 4 * ε}) ≤
      ENNReal.ofReal (Real.exp K) * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n := by
  let U : SetRel X X := {p | dist p.1 p.2 ≤ ε}
  have hU : U ∈ 𝓤 X := Metric.uniformity_basis_dist_le.mem_of_mem hε
  have : U.IsSymm := ⟨fun x y h ↦ by simpa [U, dist_comm] using h⟩
  have : U.IsRefl := ⟨fun x ↦ by simp [U, hε.le]⟩
  have hK₀ : ENNReal.ofReal (Real.exp K) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos K)).ne'
  have hfin : netMaxcard T univ U n < ⊤ := (netMaxcard_le_coverMincard T univ n).trans_lt
    (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
      (CompactSpace.uniformContinuous_of_continuous hT) hU n)
  have hcomp : U ○ U ⊆ {p : X × X | dist p.1 p.2 ≤ 2 * ε} := by
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    simp only [U, mem_ofPred_eq] at hxy hyz ⊢
    linarith [dist_triangle x y z]
  refine le_trans ?_ (mul_le_mul_right ((pressureCoverSum_antitone T φ n hcomp).trans
    (pressureCoverSum_comp_le_pressureNetSum hfin)) _)
  rw [← ENNReal.inv_mul_le_iff hK₀ ENNReal.ofReal_ne_top, le_pressureCoverSum_iff]
  intro s hs
  rw [ENNReal.inv_mul_le_iff hK₀ ENNReal.ofReal_ne_top]
  rw [← ENNReal.exp_log (ENNReal.ofReal (Real.exp K) * _)]
  refine EReal.exp_monotone ?_
  rw [netPressureEntourage_def, ← expGrowthSup_comp_mul_of_monotone_exp_mul (c := M) hn, ←
    expGrowthSup_pow]
  · exact expGrowthSup_eventually_monotone <| (Filter.eventually_ne_atTop 0).mono fun _ hk ↦
      pressureNetSum_mul_le_pow hT hC (by linarith) (by positivity) hK hs hk
  · rw [← funext (pressureNetSum_add_const_eq_exp_mul T φ M _)]
    exact pressureNetSum_monotone_time (φ := fun x ↦ φ x + M) hM T _

/-- **Lower bound for pressure sums at small scales.** Let `T` be a continuous map of a compact
space with finite entropy and `φ` a continuous potential with the Bowen property. If the pressure
`P` is the growth rate of the pressure sums at every small scale, as for expansive maps, then at
small scales the pressure sums over the `(n, ε)`-nets are at least `C⁻¹ exp (n P)`. -/
private theorem exists_le_pressureNetSum [CompactSpace X] [Nonempty X] (hT : Continuous T)
    (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) (hfin : coverEntropy T univ < ⊤) {δ : ℝ}
    (hδ : 0 < δ)
    (hsingle : ∀ ε, 0 < ε → ε ≤ δ →
      topologicalPressure T φ = netPressureEntourage T φ {p | dist p.1 p.2 ≤ ε}) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n := by
  have hP : topologicalPressure T φ ≠ ⊤ := fun h ↦
    hfin.ne ((topologicalPressure_continuousMap_eq_top_iff T φ).1 h)
  obtain ⟨ε₁, hε₁, K, hK₀, hK⟩ := hasBowenProperty_iff.1 hφ
  refine ⟨min (δ / 4) (ε₁ / 2), by positivity, Real.exp K, Real.exp_pos K, fun ε hε hle n ↦ ?_⟩
  have h₁ := hle.trans (min_le_left _ _)
  have h₂ := hle.trans (min_le_right _ _)
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hnet : IsDynNetIn T univ {p | dist p.1 p.2 ≤ ε} 0 (({x} : Finset X) : Set X) := by
      rw [Finset.coe_singleton]
      exact ⟨subset_univ _, pairwiseDisjoint_singleton _ _⟩
    have hsum := hnet.sum_le_pressureNetSum (φ := φ)
    have hzero : birkhoffSum T φ 0 x = 0 := by simp [birkhoffSum]
    rw [Finset.sum_singleton, hzero, Real.exp_zero, ENNReal.ofReal_one] at hsum
    simpa using mul_le_mul' (ENNReal.one_le_ofReal.2 (Real.one_le_exp hK₀)) hsum
  · have h := exp_le_mul_pressureNetSum hT (M := ‖φ‖) (C := ‖φ‖) (K := K) (φ := φ)
      (fun x ↦ by linarith [neg_le_of_abs_le (φ.norm_coe_le_norm x)])
      (fun x ↦ (le_abs_self _).trans (φ.norm_coe_le_norm x)) hε hn
      fun x y hxy ↦ by
        linarith [le_of_abs_le (hK n fun j hj ↦ (hxy j hj).trans (by linarith : 2 * ε ≤ ε₁))]
    rw [← hsingle (4 * ε) (by positivity) (by linarith),
      ← EReal.coe_toReal hP (topologicalPressure_ne_bot_of_nonempty T φ), ← EReal.coe_natCast,
      ← EReal.coe_mul, EReal.exp_coe] at h
    exact h

/-- **Lower bound for pressure sums of expansive homeomorphisms.** Let `T` be an expansive
homeomorphism of a nonempty compact metric space, and `φ` a continuous potential with the Bowen
property and pressure `P`. At every small scale `ε`, the pressure sums over the `(n, ε)`-nets are at
least `C⁻¹ exp (n P)`, with `C` independent of `n` and `ε`. -/
theorem IsExpansive.exists_le_pressureNetSum [CompactSpace X] [Nonempty X] {T : Equiv.Perm X}
    {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n :=
  TauCeti.exists_le_pressureNetSum hT φ hφ (h.coverEntropy_lt_top hT hT' hδ) hδ
    fun _ hε hle ↦ h.topologicalPressure_eq_netPressureEntourage hT hT' φ hε hle

/-- **Lower bound for pressure sums of positively expansive maps.** Let `T` be a positively
expansive continuous map of a nonempty compact metric space, and `φ` a continuous potential with the
Bowen property and pressure `P`. At every small scale `ε`, the pressure sums over the
`(n, ε)`-nets are at least `C⁻¹ exp (n P)`, with `C` independent of `n` and `ε`. -/
theorem IsPositivelyExpansive.exists_le_pressureNetSum [CompactSpace X] [Nonempty X] {δ : ℝ}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (φ : C(X, ℝ))
    (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n :=
  TauCeti.exists_le_pressureNetSum hT φ hφ (h.coverEntropy_lt_top hT hδ) hδ
    fun _ hε hle ↦ h.topologicalPressure_eq_netPressureEntourage hT φ hε hle

/-- **Lower bound for the cardinality of nets.** For an expansive homeomorphism of a nonempty
compact metric space with topological entropy `h`, at every small scale `ε` the largest cardinality
of an `(n, ε)`-net is at least `C⁻¹ exp (n h)`, with `C` independent of `n` and `ε`. -/
theorem IsExpansive.exists_le_netMaxcard [CompactSpace X] [Nonempty X] {T : Equiv.Perm X}
    {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (coverEntropy T univ).toReal)) ≤
        ENNReal.ofReal C * (netMaxcard T univ {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_le_pressureNetSum hδ hT hT' 0 (hasBowenProperty_const T 0)

/-- **Lower bound for the cardinality of nets, one-sided form.** The bound of
`TauCeti.IsExpansive.exists_le_netMaxcard` holds for positively expansive maps. -/
theorem IsPositivelyExpansive.exists_le_netMaxcard [CompactSpace X] [Nonempty X] {δ : ℝ}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (coverEntropy T univ).toReal)) ≤
        ENNReal.ofReal C * (netMaxcard T univ {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_le_pressureNetSum hδ hT 0 (hasBowenProperty_const T 0)

/-- The upper bound under weak specification and a lower bound at small scales give a two-sided
bound. -/
private theorem exists_forall_pressureNetSum_mem_Icc [CompactSpace X]
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ)
    (hP : topologicalPressure T φ ≠ ⊤)
    (hlow : ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ n : ℕ,
      pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (n * (topologicalPressure T φ).toReal)))
          (ENNReal.ofReal (C * Real.exp (n * (topologicalPressure T φ).toReal))) := by
  obtain ⟨ε₀, hε₀, C₁, -, hlow⟩ := hlow
  refine ⟨ε₀, hε₀, fun ε hε hle ↦ ?_⟩
  obtain ⟨C₂, -, hup⟩ := hspec.exists_pressureNetSum_le hφ (M := ‖φ‖)
    (fun x ↦ by linarith [neg_le_of_abs_le (φ.norm_coe_le_norm x)]) hP hε
  let C := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := one_pos.trans_le hC
  refine ⟨C, hC, fun n ↦ ⟨?_, (hup n).trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  · rw [ENNReal.ofReal_mul (inv_pos.2 hC₀).le, ENNReal.ofReal_inv_of_pos hC₀,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hC₀).ne' ENNReal.ofReal_ne_top]
    refine (hlow ε hε hle n).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact (le_max_left _ _).trans (le_max_right _ _)
  · gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Uniform bounds for pressure sums of expansive homeomorphisms.** Let `T` be an expansive
homeomorphism of a compact metric space with weak specification, and `φ` a continuous potential with
the Bowen property and pressure `P`. At every small scale `ε`, the pressure sums over the
`(n, ε)`-nets lie between `C⁻¹ exp (n P)` and `C exp (n P)`, with `C` independent
of `n`. -/
theorem IsExpansive.exists_forall_pressureNetSum_mem_Icc [CompactSpace X] {T : Equiv.Perm X}
    {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ n : ℕ,
      pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (n * (topologicalPressure T φ).toReal)))
          (ENNReal.ofReal (C * Real.exp (n * (topologicalPressure T φ).toReal))) :=
  have : Nonempty X := hspec.nonempty
  TauCeti.exists_forall_pressureNetSum_mem_Icc hspec φ hφ
    (fun hP ↦ (h.coverEntropy_lt_top hT hT' hδ).ne
      ((topologicalPressure_continuousMap_eq_top_iff T φ).1 hP))
    (h.exists_le_pressureNetSum hδ hT hT' φ hφ)

/-- **Uniform bounds for pressure sums of positively expansive maps.** Let `T` be a positively
expansive continuous map of a compact metric space with weak specification, and `φ` a continuous
potential with the Bowen property and pressure `P`. At every small scale `ε`, the pressure sums over
the `(n, ε)`-nets lie between `C⁻¹ exp (n P)` and `C exp (n P)`, with `C` independent
of `n`. -/
theorem IsPositivelyExpansive.exists_forall_pressureNetSum_mem_Icc [CompactSpace X] {δ : ℝ}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ n : ℕ,
      pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (n * (topologicalPressure T φ).toReal)))
          (ENNReal.ofReal (C * Real.exp (n * (topologicalPressure T φ).toReal))) :=
  have : Nonempty X := hspec.nonempty
  TauCeti.exists_forall_pressureNetSum_mem_Icc hspec φ hφ
    (fun hP ↦ (h.coverEntropy_lt_top hT hδ).ne
      ((topologicalPressure_continuousMap_eq_top_iff T φ).1 hP))
    (h.exists_le_pressureNetSum hδ hT φ hφ)

/-- **Uniform bounds for the cardinality of nets.** For an expansive homeomorphism of a
compact metric space with weak specification and topological entropy `h`, at every small scale `ε`
the largest cardinality of an `(n, ε)`-net lies between `C⁻¹ exp (n h)` and `C exp (n h)`,
with `C` independent of `n`. -/
theorem IsExpansive.exists_forall_netMaxcard_mem_Icc [CompactSpace X] {T : Equiv.Perm X}
    {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (hspec : HasWeakSpecification T) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ n : ℕ,
      (netMaxcard T univ {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞) ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (n * (coverEntropy T univ).toReal)))
          (ENNReal.ofReal (C * Real.exp (n * (coverEntropy T univ).toReal))) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_forall_pressureNetSum_mem_Icc hδ hT hT' hspec 0 (hasBowenProperty_const T 0)

/-- **Uniform bounds for the cardinality of nets, one-sided form.** The bounds of
`TauCeti.IsExpansive.exists_forall_netMaxcard_mem_Icc` hold for positively expansive maps. -/
theorem IsPositivelyExpansive.exists_forall_netMaxcard_mem_Icc [CompactSpace X] {δ : ℝ}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ n : ℕ,
      (netMaxcard T univ {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞) ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (n * (coverEntropy T univ).toReal)))
          (ENNReal.ofReal (C * Real.exp (n * (coverEntropy T univ).toReal))) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_forall_pressureNetSum_mem_Icc hδ hT hspec 0 (hasBowenProperty_const T 0)

end Lower

end TauCeti
