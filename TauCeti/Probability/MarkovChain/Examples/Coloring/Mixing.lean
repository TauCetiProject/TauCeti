/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Coloring.Basic
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming.MeasurableSpace
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.PathCoupling

/-!
# Rapid mixing of the Glauber dynamics for colorings

Let `G` be a simple graph on `n` vertices with maximum degree `Δ`, and let `q > 2Δ`. The Glauber
dynamics for `q`-colorings (`SimpleGraph.coloringGlauber`) mixes in time of order `n log n`: for
every stationary law `π`,

```text
d(t) ≤ n * exp (-(q - 2Δ) / ((q - Δ) n) * t),
```

and hence `t_mix(ε) ≤ ⌈(q - Δ) / (q - 2Δ) * n * (log n - log ε)⌉` for `ε > 0`. The distance
`d(t)` is taken over all `q ^ n` starting colorings, proper or not.

The proof is path coupling for the Hamming distance between colorings. Take two colorings that
differ only at a vertex `v`, and update both at the same uniformly chosen vertex `w`. If `w = v`,
both chains draw from the same allowed colors and can be made to agree. If `w ≠ v`, the two sets
of allowed colors at `w` differ in at most one color each, and only when `w` is a neighbor of `v`;
coupling the two uniform choices optimally, they then differ with probability at most
`1 / (q - Δ)`. Hence the expected Hamming distance after one step is at most
`1 - (q - 2Δ) / ((q - Δ) n)`. Every pair of colorings is joined in Hamming space by a path of
single-vertex changes, so path coupling (`ProbabilityTheory.Kernel.tvToStationary_le_pow_mul_diam`)
turns this contraction into the bound on `d(t)`, the diameter of Hamming space being at most `n`.

## Main statements

* `SimpleGraph.tvToStationary_coloringGlauber_le`: for `q > 2Δ`, the bound on `d(t)`.
* `SimpleGraph.mixingTime_coloringGlauber_le`: for `q > 2Δ` and `ε > 0`, the bound on
  `t_mix(ε)`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Theorem 14.10.
* M. Jerrum, *A very simple algorithm for estimating the number of k-colorings of a low-degree
  graph*, Random Structures & Algorithms 7 (1995), 157–165.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti Hamming
open scoped ENNReal NNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- If two colorings agree off `v` and `w` is a neighbor of `v`, the uniform laws on their allowed
colors at `w` are at total variation distance at most `1 / (q - Δ)`; if `w` is not a neighbor of
`v`, the two laws coincide. -/
private theorem tvDist_uniformOn_allowedColors_div_two_le (hq : G.maxDegree < q)
    {x y : V → Fin q} {v : V} (h : ∀ u, u ≠ v → x u = y u) (w : V) :
    tvDist (uniformOn (G.allowedColors x w : Set (Fin q)))
        (uniformOn (G.allowedColors y w : Set (Fin q))) / 2 ≤
      if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0 := by
  split_ifs with hadj
  · have hdeg : G.degree w < q := (G.degree_le_maxDegree w).trans_lt hq
    rw [tvDist_uniformOn_coe_finset (allowedColors_nonempty x hdeg)
      (allowedColors_nonempty y hdeg)]
    set a := #(G.allowedColors x w)
    set b := #(G.allowedColors y w)
    set i := #(G.allowedColors x w ∩ G.allowedColors y w)
    -- At most one allowed color of each coloring is not allowed for the other.
    have ha : a ≤ i + 1 := card_allowedColors_le_card_inter_add_one h w
    have hb : b ≤ i + 1 := by
      have := card_allowedColors_le_card_inter_add_one (G := G) (fun u hu ↦ (h u hu).symm) w
      rwa [inter_comm] at this
    have hqa : q - G.maxDegree ≤ a :=
      (Nat.sub_le_sub_left (G.degree_le_maxDegree w) q).trans
        (sub_degree_le_card_allowedColors x w)
    have hm : ((q : ℝ) - G.maxDegree) ≤ (max a b : ℕ) := by
      rw [← Nat.cast_sub hq.le]
      exact Nat.cast_le.2 (hqa.trans (le_max_left a b))
    have hpos : (0 : ℝ) < (q : ℝ) - G.maxDegree := sub_pos.2 (Nat.cast_lt.2 hq)
    have hi : ((max a b : ℕ) : ℝ) ≤ i + 1 := by exact_mod_cast max_le ha hb
    have hm0 : (0 : ℝ) < (max a b : ℕ) := hpos.trans_le hm
    rw [mul_div_cancel_left₀ _ two_ne_zero, one_sub_div hm0.ne', div_le_iff₀ hm0]
    calc ((max a b : ℕ) : ℝ) - i ≤ 1 := by linarith
      _ ≤ ((q : ℝ) - G.maxDegree)⁻¹ * (max a b : ℕ) := by
        rw [inv_mul_eq_div, one_le_div hpos]
        exact hm
  · -- No neighbor of `w` is `v`, so the two colorings agree on the neighbors of `w`.
    rw [allowedColors_congr fun u hu ↦ h u fun huv ↦ hadj (huv ▸ hu), tvDist_self, zero_div]

/-- The averaged one-step bound of path coupling: the vertex `v` contributes `0`, each other
vertex `1`, and each neighbor of `v` a further `1 / (q - Δ)`, so the average is at most
`1 - (q - 2Δ) / ((q - Δ) n)`. -/
private theorem inv_card_mul_sum_le [DecidableEq V] (hq : G.maxDegree < q) (v : V) :
    (Fintype.card V : ℝ)⁻¹ * ∑ w, ((if w = v then (0 : ℝ) else 1) +
      if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) ≤
      1 - (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V) := by
  have : Nonempty V := ⟨v⟩
  have hpos : (0 : ℝ) < (q : ℝ) - G.maxDegree := sub_pos.2 (Nat.cast_lt.2 hq)
  have hoff : ∑ w, (if w = v then (0 : ℝ) else 1) = Fintype.card V - 1 := by
    simp [sum_ite, filter_ne', Nat.cast_sub Fintype.card_pos]
  have hnbr : ∑ w, (if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) =
      G.degree v * ((q : ℝ) - G.maxDegree)⁻¹ := by
    simp [sum_ite, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter, G.adj_comm]
  rw [sum_add_distrib, hoff, hnbr]
  calc (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V - 1) + G.degree v * ((q : ℝ) - G.maxDegree)⁻¹)
      ≤ (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V - 1) +
          G.maxDegree * ((q : ℝ) - G.maxDegree)⁻¹) := by
        gcongr
        exact_mod_cast G.degree_le_maxDegree v
    _ = _ := by
        field_simp
        ring

variable [MeasurableSpace (V → Fin q)] [MeasurableSingletonClass (V → Fin q)] [DecidableEq V]

/-- Without vertices the dynamics is the zero kernel, which has no stationary probability law. -/
private theorem nonempty_of_invariant {π : Measure (V → Fin q)} [IsProbabilityMeasure π]
    (hπ : (G.coloringGlauber q).Invariant π) : Nonempty V := by
  by_contra hV
  have : IsEmpty V := not_nonempty_iff.1 hV
  have h0 : G.coloringGlauber q = 0 := by
    ext1 x
    simp [coloringGlauber_apply]
  rw [h0, Kernel.Invariant, FunLike.coe_zero, Measure.bind_zero_right] at hπ
  exact IsProbabilityMeasure.ne_zero π hπ.symm

/-- On a nonempty vertex set, the dynamics transported to Hamming space is a Markov kernel. -/
private theorem exists_map_coloringGlauber_eq [Nonempty V] :
    ∃ η : Kernel (Hamming fun _ : V ↦ Fin q) (Hamming fun _ : V ↦ Fin q), IsMarkovKernel η ∧
      ∀ x, (G.coloringGlauber q x).map MeasurableEquiv.toHamming =
        η (MeasurableEquiv.toHamming x) := by
  let e : (V → Fin q) ≃ᵐ Hamming fun _ : V ↦ Fin q := MeasurableEquiv.toHamming
  have := Kernel.IsMarkovKernel.comap (G.coloringGlauber q) e.symm.measurable
  refine ⟨((G.coloringGlauber q).comap e.symm e.symm.measurable).map e,
    Kernel.IsMarkovKernel.map _ e.measurable, fun x ↦ ?_⟩
  rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply, e.symm_apply_apply]

/-- The law of one step of the dynamics from `z`, in Hamming space, is the uniform mixture over
the vertices `w` of the laws of `z` recolored at `w` with a uniform allowed color. -/
private theorem map_coloringGlauber_eq_sum (hq : G.maxDegree < q) (z : V → Fin q) :
    (G.coloringGlauber q z).map MeasurableEquiv.toHamming =
      ∑ w, (Fintype.card V : ℝ≥0∞)⁻¹ • (uniformOn (G.allowedColors z w : Set (Fin q))).map
        (MeasurableEquiv.toHamming ∘ Function.update z w) := by
  rw [coloringGlauber_apply_of_maxDegree_lt hq, Measure.map_smul _ .of_discrete,
    Measure.map_finset_sum' .of_discrete, smul_sum]
  simp_rw [Measure.map_map (MeasurableEquiv.measurable _) (measurable_of_countable _)]

/-- If two colorings `x` and `y` agree off `v`, the laws of `x` and `y` recolored at `w` with
uniform allowed colors are at `W₁`-distance at most `1 + 1 / (q - Δ)` in Hamming space when `w`
is a neighbor of `v`, and at most `1` otherwise. -/
private theorem wassersteinEDist_map_update_le (hq : G.maxDegree < q) {x y : V → Fin q} {v : V}
    (h : ∀ u, u ≠ v → x u = y u) (w : V) :
    wassersteinEDist 1
        ((uniformOn (G.allowedColors x w : Set (Fin q))).map
          (MeasurableEquiv.toHamming ∘ Function.update x w))
        ((uniformOn (G.allowedColors y w : Set (Fin q))).map
          (MeasurableEquiv.toHamming ∘ Function.update y w)) ≤
      1 + ENNReal.ofReal (if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) := by
  have hdeg : G.degree w < q := (G.degree_le_maxDegree w).trans_lt hq
  have := isProbabilityMeasure_uniformOn (G.allowedColors x w).finite_toSet
    (coe_nonempty.2 (allowedColors_nonempty x hdeg))
  have := isProbabilityMeasure_uniformOn (G.allowedColors y w).finite_toSet
    (coe_nonempty.2 (allowedColors_nonempty y hdeg))
  -- Couple the two uniform choices of color optimally, and recolor `w` in both colorings.
  obtain ⟨γ, hγ, hγne⟩ := (isLeast_measureReal_ne_of_isCoupling
    (μ := uniformOn (G.allowedColors x w : Set (Fin q)))
    (ν := uniformOn (G.allowedColors y w : Set (Fin q))) (by simp)).1
  have := hγ.isProbabilityMeasure
  refine (wassersteinEDist_le (hγ.map (measurable_of_countable _) (measurable_of_countable _))
    1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  -- The recolored colorings differ at `v`, and at `w` exactly when the two colors differ.
  have hcost (z : Fin q × Fin q) :
      ‖edist (MeasurableEquiv.toHamming (Function.update x w z.1))
        (MeasurableEquiv.toHamming (Function.update y w z.2))‖ₑ ≤
        1 + {z : Fin q × Fin q | z.1 ≠ z.2}.indicator 1 z := by
    have hd := hammingDist_update_update_le x y w z.1 z.2
    have h1 := hammingDist_le_one_of_forall_ne_eq h
    rw [eNorm_eq_self, edist_dist, dist_eq_hammingDist]
    simp only [MeasurableEquiv.toHamming_apply, ofHamming_toHamming, ENNReal.ofReal_natCast]
    by_cases hz : z.1 = z.2
    · rw [ite_eq_left hz] at hd
      rw [Set.indicator_of_notMem (by simpa using hz), add_zero]
      exact_mod_cast (by omega : hammingDist (Function.update x w z.1)
        (Function.update y w z.2) ≤ 1)
    · rw [ite_eq_right hz] at hd
      rw [Set.indicator_of_mem (by exact hz), Pi.one_apply]
      exact_mod_cast (by omega : hammingDist (Function.update x w z.1)
        (Function.update y w z.2) ≤ 1 + 1)
  calc ∫⁻ z, ‖edist (MeasurableEquiv.toHamming (Function.update x w z.1))
        (MeasurableEquiv.toHamming (Function.update y w z.2))‖ₑ ∂γ
      ≤ ∫⁻ z, (1 + {z : Fin q × Fin q | z.1 ≠ z.2}.indicator 1 z) ∂γ := lintegral_mono hcost
    _ = 1 + γ {z : Fin q × Fin q | z.1 ≠ z.2} := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_indicator_one (Set.to_countable _).measurableSet]
    _ ≤ _ := by
      gcongr
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal
        (hγne.trans_le (tvDist_uniformOn_allowedColors_div_two_le hq h w))

/-- If two colorings `x` and `y` agree off `v`, the laws of `x` and `y` recolored at `w` with
uniform allowed colors are at `W₁`-distance at most `[w ≠ v] + [w ∼ v] / (q - Δ)` in Hamming
space: at `w = v` the two laws coincide. -/
private theorem wassersteinEDist_map_update_le_ite (hq : G.maxDegree < q) {x y : V → Fin q}
    {v : V} (h : ∀ u, u ≠ v → x u = y u) (w : V) :
    wassersteinEDist 1
        ((uniformOn (G.allowedColors x w : Set (Fin q))).map
          (MeasurableEquiv.toHamming ∘ Function.update x w))
        ((uniformOn (G.allowedColors y w : Set (Fin q))).map
          (MeasurableEquiv.toHamming ∘ Function.update y w)) ≤
      ENNReal.ofReal ((if w = v then 0 else 1) +
        if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) := by
  rcases eq_or_ne w v with rfl | hwv
  · have hupd : Function.update x w = Function.update y w := by
      ext c u
      by_cases huw : u = w <;> simp [huw, h]
    rw [allowedColors_congr fun u hu ↦ h u hu.ne', hupd, wassersteinEDist_self]
    exact zero_le
  · have hpos : (0 : ℝ) < (q : ℝ) - G.maxDegree := sub_pos.2 (Nat.cast_lt.2 hq)
    refine (wassersteinEDist_map_update_le hq h w).trans ?_
    rw [ite_eq_right hwv, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]

/-- **One step of path coupling for colorings.** If `q > Δ` and two colorings agree off one
vertex, their laws after one step of the dynamics are at `W₁`-distance at most
`1 - (q - 2Δ) / ((q - Δ) n)` in Hamming space. -/
private theorem wassersteinEDist_map_coloringGlauber_le (hq : G.maxDegree < q)
    {x y : V → Fin q} {v : V} (h : ∀ u, u ≠ v → x u = y u) :
    wassersteinEDist 1 ((G.coloringGlauber q x).map MeasurableEquiv.toHamming)
        ((G.coloringGlauber q y).map MeasurableEquiv.toHamming) ≤
      ENNReal.ofReal (1 - (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V)) := by
  have : Nonempty V := ⟨v⟩
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hpos : (0 : ℝ) < (q : ℝ) - G.maxDegree := sub_pos.2 (Nat.cast_lt.2 hq)
  have hb (w : V) : 0 ≤ (if w = v then (0 : ℝ) else 1) +
      if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0 := by
    split_ifs <;> positivity
  -- Both laws are uniform mixtures over the recolored vertex `w`; average the bounds over `w`.
  rw [map_coloringGlauber_eq_sum hq, map_coloringGlauber_eq_sum hq]
  have h1 := wassersteinEDist_finset_sum_smul_rpow_le (p := 1) (measurable_of_countable _)
    one_ne_zero ENNReal.one_ne_top univ (a := fun _ ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
    (fun _ _ ↦ ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (fun w ↦ (uniformOn (G.allowedColors x w : Set (Fin q))).map
      (MeasurableEquiv.toHamming ∘ Function.update x w))
    (fun w ↦ (uniformOn (G.allowedColors y w : Set (Fin q))).map
      (MeasurableEquiv.toHamming ∘ Function.update y w))
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
  refine h1.trans ?_
  calc ∑ w, (Fintype.card V : ℝ≥0∞)⁻¹ * wassersteinEDist 1
        ((uniformOn (G.allowedColors x w : Set (Fin q))).map
          (MeasurableEquiv.toHamming ∘ Function.update x w))
        ((uniformOn (G.allowedColors y w : Set (Fin q))).map
          (MeasurableEquiv.toHamming ∘ Function.update y w))
      ≤ ∑ w, (Fintype.card V : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((if w = v then 0 else 1) +
          if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) :=
        sum_le_sum fun w _ ↦ by gcongr; exact wassersteinEDist_map_update_le_ite hq h w
    _ = ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹ * ∑ w, ((if w = v then (0 : ℝ) else 1) +
          if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun w _ ↦ hb w,
          mul_sum, ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (inv_card_mul_sum_le hq v)

/-- **Path coupling for colorings.** If `q > Δ`, a kernel `η` on Hamming space whose rows are the
rows of the dynamics contracts `W₁` by the factor `1 - (q - 2Δ) / ((q - Δ) n)`. -/
private theorem wassersteinEDist_le_mul_edist (hq : G.maxDegree < q)
    {η : Kernel (Hamming fun _ : V ↦ Fin q) (Hamming fun _ : V ↦ Fin q)} [IsFiniteKernel η]
    (hη : ∀ x, (G.coloringGlauber q x).map MeasurableEquiv.toHamming =
      η (MeasurableEquiv.toHamming x))
    (a b : Hamming fun _ : V ↦ Fin q) :
    wassersteinEDist 1 (η a) (η b) ≤
      ((1 : ℝ) - (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V)).toNNReal *
        edist a b := by
  refine Kernel.wassersteinEDist_apply_le_mul_edist η le_rfl (E := fun a b ↦ dist a b = 1)
    (fun a b hab ↦ (em _).imp id (exists_dist_add_dist_eq_of_dist_ne_one hab))
    (fun a b hab ↦ ?_) a b
  -- Two words at Hamming distance one differ at a single vertex `v`.
  obtain ⟨v, hv⟩ := exists_forall_ne_eq_of_hammingDist_eq_one
    (by exact_mod_cast (dist_eq_hammingDist a b).symm.trans hab)
  rw [← MeasurableEquiv.toHamming.apply_symm_apply a,
    ← MeasurableEquiv.toHamming.apply_symm_apply b, ← hη, ← hη, MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.toHamming_symm_apply,
    MeasurableEquiv.toHamming_symm_apply, edist_dist, hab, ENNReal.ofReal_one, mul_one]
  exact wassersteinEDist_map_coloringGlauber_le hq hv

/-- **Rapid mixing of the Glauber dynamics for colorings.** If `q > 2Δ`, every stationary
probability measure `π` of the Glauber dynamics for `q`-colorings satisfies
`d(t) ≤ n * exp (-(q - 2Δ) / ((q - Δ) n) * t)`, where `n` is the number of vertices. -/
theorem tvToStationary_coloringGlauber_le (hq : 2 * G.maxDegree < q) {π : Measure (V → Fin q)}
    [IsProbabilityMeasure π] (hπ : (G.coloringGlauber q).Invariant π) (t : ℕ) :
    (G.coloringGlauber q).tvToStationary π t ≤ Fintype.card V *
      Real.exp (-((q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V)) * t) := by
  have := nonempty_of_invariant hπ
  -- Transport the dynamics to Hamming space, where path coupling applies.
  obtain ⟨η, _, hη⟩ := exists_map_coloringGlauber_eq (G := G) (q := q)
  rw [Kernel.tvToStationary_eq_of_map_apply _ hη]
  refine (Kernel.tvToStationary_le_pow_mul_diam η
    (hπ.map_of_map_apply (MeasurableEquiv.measurable _) hη) (fun _ _ ↦ one_le_dist_of_ne)
    (wassersteinEDist_le_mul_edist (by omega) hη) t).trans ?_
  set α : ℝ := (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V)
  calc ((1 - α).toNNReal : ℝ) ^ t * Metric.diam (Set.univ : Set (Hamming fun _ : V ↦ Fin q))
      ≤ Real.exp (-α) ^ t * Fintype.card V := by
        rw [Real.coe_toNNReal']
        gcongr
        · exact max_le (Real.one_sub_le_exp_neg α) (Real.exp_pos _).le
        · exact diam_univ_le_card
    _ = Fintype.card V * Real.exp (-α * t) := by
        rw [← Real.exp_natCast_mul]
        ring_nf

/-- **Mixing time of the Glauber dynamics for colorings.** If `q > 2Δ` and `ε > 0`, every
stationary probability measure `π` of the Glauber dynamics for `q`-colorings satisfies
`t_mix(ε) ≤ ⌈(q - Δ) / (q - 2Δ) * n * (log n - log ε)⌉`, where `n` is the number of vertices. -/
theorem mixingTime_coloringGlauber_le (hq : 2 * G.maxDegree < q) {π : Measure (V → Fin q)}
    [IsProbabilityMeasure π] (hπ : (G.coloringGlauber q).Invariant π) {ε : ℝ} (hε : 0 < ε) :
    (G.coloringGlauber q).mixingTime π ε ≤
      ⌈(q - G.maxDegree) / (q - 2 * G.maxDegree) * Fintype.card V *
        (Real.log (Fintype.card V) - Real.log ε)⌉₊ := by
  have := nonempty_of_invariant hπ
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h2 : (0 : ℝ) < q - 2 * G.maxDegree := sub_pos.2 (by exact_mod_cast hq)
  have h1 : (0 : ℝ) < q - G.maxDegree := by linarith [(Nat.cast_nonneg G.maxDegree : (0 : ℝ) ≤ _)]
  set α : ℝ := (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V) with hα
  -- Transport the dynamics to Hamming space and apply path coupling there.
  obtain ⟨η, _, hη⟩ := exists_map_coloringGlauber_eq (G := G) (q := q)
  have hmix : (G.coloringGlauber q).mixingTime π ε =
      η.mixingTime (π.map MeasurableEquiv.toHamming) ε := by
    simp only [Kernel.mixingTime_def, Kernel.tvToStationary_eq_of_map_apply _ hη]
  rw [hmix]
  refine (Kernel.mixingTime_le_ceil_log_diam_sub_log_div η
    (hπ.map_of_map_apply (MeasurableEquiv.measurable _) hη) (fun _ _ ↦ one_le_dist_of_ne)
    (wassersteinEDist_le_mul_edist (by omega) hη) (α := α) (by positivity) ?_ hε).trans ?_
  · rw [Real.coe_toNNReal']
    exact max_le (Real.one_sub_le_exp_neg α) (Real.exp_pos _).le
  -- The diameter of Hamming space is at most `n`.
  have hlog : Real.log (Metric.diam (Set.univ : Set (Hamming fun _ : V ↦ Fin q))) ≤
      Real.log (Fintype.card V) := by
    rcases (Metric.diam_nonneg (s := (Set.univ : Set (Hamming fun _ : V ↦ Fin q)))).eq_or_lt
      with h0 | h0
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · exact Real.log_le_log h0 diam_univ_le_card
  refine Nat.cast_le.2 (Nat.ceil_mono ?_)
  calc (Real.log (Metric.diam (Set.univ : Set (Hamming fun _ : V ↦ Fin q))) - Real.log ε) / α
      ≤ (Real.log (Fintype.card V) - Real.log ε) / α := by gcongr
    _ = _ := by
        rw [hα]
        field_simp

end SimpleGraph
