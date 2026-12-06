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

/-- In Hamming space, two words that are neither equal nor at distance `1` have a third word
between them, distinct from both. -/
private theorem exists_dist_add_dist_eq {a b : Hamming fun _ : V ↦ Fin q} (hab : a ≠ b)
    (hd : dist a b ≠ 1) : ∃ z, z ≠ a ∧ z ≠ b ∧ dist a z + dist z b = dist a b := by
  classical
  simp only [dist_eq_hammingDist] at hd ⊢
  have hd1 : 1 ≤ hammingDist (ofHamming a) (ofHamming b) :=
    hammingDist_pos.2 (ofHamming.injective.ne hab)
  have hd2 : hammingDist (ofHamming a) (ofHamming b) ≠ 1 := by exact_mod_cast hd
  obtain ⟨z, hz1, hz2⟩ := exists_hammingDist_le_one_and_hammingDist_le
    (x := ofHamming a) (y := ofHamming b)
    (k := hammingDist (ofHamming a) (ofHamming b) - 1) (by omega)
  have htri := hammingDist_triangle (ofHamming a) z (ofHamming b)
  refine ⟨toHamming z, fun hza ↦ ?_, fun hzb ↦ ?_, ?_⟩
  · rw [← hza] at hz2
    simp only [ofHamming_toHamming] at hz2
    omega
  · rw [← hzb] at hd1 hd2
    simp only [ofHamming_toHamming] at hd1 hd2
    omega
  · simp only [ofHamming_toHamming]
    exact_mod_cast (by omega : hammingDist (ofHamming a) z + hammingDist z (ofHamming b) =
      hammingDist (ofHamming a) (ofHamming b))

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

/-- If two colorings agree off `v`, recoloring the same vertex `w` of them with the colors `c` and
`c'` gives colorings at Hamming distance at most `1`, plus `1` if `c ≠ c'`. -/
private theorem hammingDist_update_update_le [DecidableEq V] {x y : V → Fin q} {v : V}
    (h : ∀ u, u ≠ v → x u = y u) (w : V) (c c' : Fin q) :
    hammingDist (Function.update x w c) (Function.update y w c') ≤
      1 + if c = c' then 0 else 1 := by
  have hxy : hammingDist (Function.update x w c) (Function.update y w c) ≤ 1 :=
    calc hammingDist (Function.update x w c) (Function.update y w c)
        ≤ hammingDist x y := by
          refine card_le_card fun u hu ↦ ?_
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          rcases eq_or_ne u w with rfl | huw
          · simp at hu
          · simpa [Function.update_of_ne huw] using hu
      _ ≤ 1 := by
          refine card_le_one.2 fun u hu u' hu' ↦ ?_
          simp only [mem_filter, mem_univ, true_and] at hu hu'
          exact (not_imp_comm.1 (h u) hu).trans (not_imp_comm.1 (h u') hu').symm
  have hyy : hammingDist (Function.update y w c) (Function.update y w c') ≤
      if c = c' then 0 else 1 := by
    split_ifs with hc
    · simp [hc]
    · simpa [Function.update_idem] using hammingDist_update_le_one (Function.update y w c) w c'
  exact (hammingDist_triangle _ (Function.update y w c) _).trans (add_le_add hxy hyy)

variable [MeasurableSpace (V → Fin q)] [MeasurableSingletonClass (V → Fin q)]

/-- Colorings as words of Hamming space, as a measurable equivalence. -/
private noncomputable def toHammingEquiv : (V → Fin q) ≃ᵐ Hamming fun _ : V ↦ Fin q where
  toEquiv := toHamming
  measurable_toFun := measurable_of_countable _
  measurable_invFun := .of_discrete

private theorem ofHamming_toHammingEquiv (x : V → Fin q) :
    ofHamming (toHammingEquiv x) = x := (rfl)

variable [DecidableEq V]

/-- If two colorings `x` and `y` agree off `v`, the laws of `x` and `y` recolored at `w` with
uniform allowed colors are at `W₁`-distance at most `1 + 1 / (q - Δ)` in Hamming space when `w`
is a neighbor of `v`, and at most `1` otherwise. -/
private theorem wassersteinEDist_map_update_le (hq : G.maxDegree < q) {x y : V → Fin q} {v : V}
    (h : ∀ u, u ≠ v → x u = y u) (w : V) :
    wassersteinEDist 1
        ((uniformOn (G.allowedColors x w : Set (Fin q))).map
          (toHammingEquiv ∘ Function.update x w))
        ((uniformOn (G.allowedColors y w : Set (Fin q))).map
          (toHammingEquiv ∘ Function.update y w)) ≤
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
      ‖edist (toHammingEquiv (Function.update x w z.1))
        (toHammingEquiv (Function.update y w z.2))‖ₑ ≤
        1 + {z : Fin q × Fin q | z.1 ≠ z.2}.indicator 1 z := by
    have hd := hammingDist_update_update_le h w z.1 z.2
    rw [eNorm_eq_self, edist_dist, dist_eq_hammingDist, ofHamming_toHammingEquiv,
      ofHamming_toHammingEquiv, ENNReal.ofReal_natCast]
    by_cases hz : z.1 = z.2
    · rw [ite_eq_left hz, add_zero] at hd
      rw [Set.indicator_of_notMem (by simpa using hz), add_zero]
      exact_mod_cast hd
    · rw [ite_eq_right hz] at hd
      rw [Set.indicator_of_mem (by exact hz), Pi.one_apply]
      exact_mod_cast hd
  calc ∫⁻ z, ‖edist (toHammingEquiv (Function.update x w z.1))
        (toHammingEquiv (Function.update y w z.2))‖ₑ ∂γ
      ≤ ∫⁻ z, (1 + {z : Fin q × Fin q | z.1 ≠ z.2}.indicator 1 z) ∂γ := lintegral_mono hcost
    _ = 1 + γ {z : Fin q × Fin q | z.1 ≠ z.2} := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_indicator_one (Set.to_countable _).measurableSet]
    _ ≤ _ := by
      gcongr
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal
        (hγne.trans_le (tvDist_uniformOn_allowedColors_div_two_le hq h w))

/-- **One step of path coupling for colorings.** If `q > Δ` and two colorings agree off one
vertex, their laws after one step of the dynamics are at `W₁`-distance at most
`1 - (q - 2Δ) / ((q - Δ) n)` in Hamming space. -/
private theorem wassersteinEDist_map_coloringGlauber_le (hq : G.maxDegree < q)
    {x y : V → Fin q} {v : V} (h : ∀ u, u ≠ v → x u = y u) :
    wassersteinEDist 1 ((G.coloringGlauber q x).map toHammingEquiv)
        ((G.coloringGlauber q y).map toHammingEquiv) ≤
      ENNReal.ofReal (1 - (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V)) := by
  have : Nonempty V := ⟨v⟩
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hpos : (0 : ℝ) < (q : ℝ) - G.maxDegree := sub_pos.2 (Nat.cast_lt.2 hq)
  -- Both laws are uniform mixtures over the recolored vertex `w`.
  have hmix (z : V → Fin q) : (G.coloringGlauber q z).map toHammingEquiv =
      ∑ w, (Fintype.card V : ℝ≥0∞)⁻¹ • (uniformOn (G.allowedColors z w : Set (Fin q))).map
        (toHammingEquiv ∘ Function.update z w) := by
    rw [coloringGlauber_apply_of_maxDegree_lt hq, Measure.map_smul _ .of_discrete,
      Measure.map_finset_sum' .of_discrete, smul_sum]
    simp_rw [Measure.map_map toHammingEquiv.measurable (measurable_of_countable _)]
  have h1 := wassersteinEDist_finset_sum_smul_rpow_le (p := 1) (measurable_of_countable _)
    one_ne_zero ENNReal.one_ne_top univ (a := fun _ ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
    (fun _ _ ↦ ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (fun w ↦ (uniformOn (G.allowedColors x w : Set (Fin q))).map
      (toHammingEquiv ∘ Function.update x w))
    (fun w ↦ (uniformOn (G.allowedColors y w : Set (Fin q))).map
      (toHammingEquiv ∘ Function.update y w))
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
  rw [hmix, hmix]
  refine h1.trans ?_
  -- At `w = v` the two laws coincide; at every other vertex the previous bound applies.
  have hw (w : V) : wassersteinEDist 1
      ((uniformOn (G.allowedColors x w : Set (Fin q))).map (toHammingEquiv ∘ Function.update x w))
      ((uniformOn (G.allowedColors y w : Set (Fin q))).map (toHammingEquiv ∘ Function.update y w))
      ≤ ENNReal.ofReal ((if w = v then 0 else 1) +
          if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) := by
    rcases eq_or_ne w v with rfl | hwv
    · have hA : G.allowedColors x w = G.allowedColors y w :=
        allowedColors_congr fun u hu ↦ h u hu.ne'
      have hupd : Function.update x w = Function.update y w := by
        ext c u
        rcases eq_or_ne u w with rfl | huw
        · simp
        · simp [Function.update_of_ne huw, h u huw]
      rw [hA, hupd, wassersteinEDist_self]
      exact zero_le
    · refine (wassersteinEDist_map_update_le hq h w).trans ?_
      rw [ite_eq_right hwv, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have hb (w : V) : 0 ≤ (if w = v then (0 : ℝ) else 1) +
      if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0 := by
    split_ifs <;> positivity
  -- Averaging over `w`: the vertex `v` contributes `0`, each other vertex `1`, and each neighbor
  -- of `v` a further `1 / (q - Δ)`.
  have hsum : ∑ w, ((if w = v then (0 : ℝ) else 1) +
      if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) =
      (Fintype.card V - 1) + G.degree v * ((q : ℝ) - G.maxDegree)⁻¹ := by
    rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, zero_add, add_zero,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, filter_ne',
      card_erase_of_mem (mem_univ v), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
      ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp_rw [G.adj_comm v]
  calc ∑ w, (Fintype.card V : ℝ≥0∞)⁻¹ * wassersteinEDist 1
        ((uniformOn (G.allowedColors x w : Set (Fin q))).map
          (toHammingEquiv ∘ Function.update x w))
        ((uniformOn (G.allowedColors y w : Set (Fin q))).map
          (toHammingEquiv ∘ Function.update y w))
      ≤ ∑ w, (Fintype.card V : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((if w = v then 0 else 1) +
          if G.Adj w v then ((q : ℝ) - G.maxDegree)⁻¹ else 0) :=
        sum_le_sum fun w _ ↦ by gcongr; exact hw w
    _ = ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹ * ((Fintype.card V - 1) +
          G.degree v * ((q : ℝ) - G.maxDegree)⁻¹)) := by
        rw [← hsum, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun w _ ↦ hb w, mul_sum, ENNReal.ofReal_inv_of_pos hn,
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V - 1) +
              G.degree v * ((q : ℝ) - G.maxDegree)⁻¹)
            ≤ (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V - 1) +
              G.maxDegree * ((q : ℝ) - G.maxDegree)⁻¹) := by
              gcongr
              exact_mod_cast G.degree_le_maxDegree v
          _ = _ := by
              field_simp
              ring

/-- **Rapid mixing of the Glauber dynamics for colorings.** If `q > 2Δ`, every stationary
probability measure `π` of the Glauber dynamics for `q`-colorings satisfies
`d(t) ≤ n * exp (-(q - 2Δ) / ((q - Δ) n) * t)`, where `n` is the number of vertices. -/
theorem tvToStationary_coloringGlauber_le (hq : 2 * G.maxDegree < q) {π : Measure (V → Fin q)}
    [IsProbabilityMeasure π] (hπ : (G.coloringGlauber q).Invariant π) (t : ℕ) :
    (G.coloringGlauber q).tvToStationary π t ≤ Fintype.card V *
      Real.exp (-((q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V)) * t) := by
  -- Without vertices the dynamics is the zero kernel, which has no stationary probability law.
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : G.coloringGlauber q = 0 := by
      ext1 x
      simp [coloringGlauber_apply]
    rw [h0, Kernel.Invariant, FunLike.coe_zero, Measure.bind_zero_right] at hπ
    exact absurd hπ.symm (IsProbabilityMeasure.ne_zero π)
  have hq' : G.maxDegree < q := by omega
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hpos : (0 : ℝ) < (q : ℝ) - G.maxDegree := sub_pos.2 (Nat.cast_lt.2 hq')
  set α : ℝ := (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V) with hα
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    nlinarith
  -- Transport the dynamics to Hamming space, where path coupling applies.
  let e : (V → Fin q) ≃ᵐ Hamming fun _ : V ↦ Fin q := toHammingEquiv
  let η := ((G.coloringGlauber q).comap e.symm e.symm.measurable).map e
  have hη (x : V → Fin q) : (G.coloringGlauber q x).map e = η (e x) := by
    rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply, e.symm_apply_apply]
  have := Kernel.IsMarkovKernel.comap (G.coloringGlauber q) e.symm.measurable
  have := Kernel.IsMarkovKernel.map ((G.coloringGlauber q).comap e.symm e.symm.measurable)
    e.measurable
  -- One step contracts `W₁` by `1 - α` for colorings at Hamming distance one, hence for all.
  have hcontr (a b : Hamming fun _ : V ↦ Fin q) :
      wassersteinEDist 1 (η a) (η b) ≤ (1 - α).toNNReal * edist a b := by
    refine Kernel.wassersteinEDist_apply_le_mul_edist η le_rfl (E := fun a b ↦ dist a b = 1)
      (fun a b hab ↦ ?_) (fun a b hab ↦ ?_) a b
    · by_cases hd : dist a b = 1
      · exact Or.inl hd
      · exact Or.inr (exists_dist_add_dist_eq hab hd)
    · -- Two words at Hamming distance one differ at a single vertex `v`.
      obtain ⟨v, hv⟩ := card_eq_one.1 (by exact_mod_cast (dist_eq_hammingDist a b).symm.trans hab :
        hammingDist (ofHamming a) (ofHamming b) = 1)
      have hxy (u : V) (hu : u ≠ v) : e.symm a u = e.symm b u := by
        by_contra hne
        have : u ∈ ({v} : Finset V) := hv ▸ mem_filter.2 ⟨mem_univ u, hne⟩
        exact hu (mem_singleton.1 this)
      rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← hη, ← hη, edist_dist,
        e.apply_symm_apply, e.apply_symm_apply, hab, ENNReal.ofReal_one, mul_one]
      exact wassersteinEDist_map_coloringGlauber_le hq' hxy
  have hone (a b : Hamming fun _ : V ↦ Fin q) (hab : a ≠ b) : 1 ≤ dist a b := by
    rw [dist_eq_hammingDist]
    exact_mod_cast hammingDist_pos.2 (ofHamming.injective.ne hab)
  have hdiam : Metric.diam (Set.univ : Set (Hamming fun _ : V ↦ Fin q)) ≤ Fintype.card V :=
    Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg _) fun a _ b _ ↦ by
      rw [dist_eq_hammingDist]
      exact_mod_cast hammingDist_le_card_fintype
  rw [Kernel.tvToStationary_eq_of_map_apply e hη]
  refine (Kernel.tvToStationary_le_pow_mul_diam η (hπ.map_of_map_apply e.measurable hη) hone
    hcontr t).trans ?_
  rw [Real.coe_toNNReal _ (by linarith)]
  calc (1 - α) ^ t * Metric.diam (Set.univ : Set (Hamming fun _ : V ↦ Fin q))
      ≤ Real.exp (-α) ^ t * Fintype.card V := by
        gcongr
        exact Real.one_sub_le_exp_neg α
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
  refine Kernel.mixingTime_le_of_tvToStationary_le
    ((tvToStationary_coloringGlauber_le hq hπ _).trans ?_)
  rcases (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V).eq_or_lt with hn | hn
  · rw [← hn, zero_mul]
    exact hε.le
  have h2 : (0 : ℝ) < q - 2 * G.maxDegree := by
    have : (2 * G.maxDegree : ℝ) < q := by exact_mod_cast hq
    linarith
  have h1 : (0 : ℝ) < q - G.maxDegree := by linarith [(Nat.cast_nonneg G.maxDegree : (0 : ℝ) ≤ _)]
  set T := (q - G.maxDegree) / (q - 2 * G.maxDegree) * Fintype.card V *
    (Real.log (Fintype.card V) - Real.log ε)
  -- After `⌈T⌉` steps the exponent is at least `log n - log ε`.
  have hT : (q - 2 * G.maxDegree) / ((q - G.maxDegree) * Fintype.card V) * T =
      Real.log (Fintype.card V) - Real.log ε := by
    simp only [T]
    field_simp
  calc (Fintype.card V : ℝ) * Real.exp (-((q - 2 * G.maxDegree) /
        ((q - G.maxDegree) * Fintype.card V)) * ⌈T⌉₊)
      ≤ Fintype.card V * Real.exp (-(Real.log (Fintype.card V) - Real.log ε)) := by
        rw [← hT, neg_mul]
        gcongr
        exact Nat.le_ceil T
    _ = ε := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hε, Real.exp_log hn]
        field_simp

end SimpleGraph
