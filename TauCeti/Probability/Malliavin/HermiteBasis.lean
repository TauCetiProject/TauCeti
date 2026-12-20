/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Probability.Malliavin.Chaos
public import TauCeti.Probability.Malliavin.HermiteProduct
import TauCeti.Probability.Malliavin.Decomposition

/-!
# The Hermite basis of the Wiener chaoses

Let `W` be an isonormal Gaussian process on `H` and `e` an orthonormal family in `H`. The Hermite
product `Φₐ` of a multi-index `a` (`TauCeti.hermiteProduct`) lies in the Wiener chaos of order
`|a| = ∑ᵢ aᵢ`. If the span of `e` is dense, the Hermite products with `|a| = n` form an
orthonormal basis of the chaos of order `n`, and all of them together span a dense subspace of the
square-integrable functionals of `W`. The last statement holds for every family with dense span.

## Main definitions

* `TauCeti.IsIsonormal.wienerChaosHermiteBasis`: the Hilbert basis of the chaos of order `n` by
  the Hermite products of degree `n`.

## Main results

* `TauCeti.IsIsonormal.continuous_toL2_wickPower`: the Wick power `:W(h)ⁿ:` depends continuously
  on `h` in `L²(P)`.
* `TauCeti.IsIsonormal.toL2_hermiteProduct_mem_wienerChaos`: `Φₐ` lies in the chaos of order `|a|`.
* `TauCeti.IsIsonormal.wienerChaos_eq_topologicalClosure_span_hermiteProduct`: the chaos of order
  `n` is the closed span of the Hermite products of degree `n`.
* `TauCeti.IsIsonormal.topologicalClosure_span_hermiteProduct`: the Hermite products span a dense
  subspace of `TauCeti.gaussianL2 W P`.
* `TauCeti.IsIsonormal.hermiteProduct_spec`: the three properties together, along a Hilbert basis.

## Implementation notes

By the binomial formula for Wick powers of orthogonal sums, the Wick power of order `n` at a finite
linear combination of the `eᵢ` is almost surely a linear combination of Hermite products of degree
`n`. By continuity the Wick power at every `h` in the closed span of `e` lies in the closed span of
these products. If the span of `e` is dense, the chaos of every order `m` is therefore contained in
the closed span of the Hermite products of degree `m`, so `Φₐ` is orthogonal to every chaos of order
`m ≠ |a|`, and the chaos decomposition puts it in the chaos of order `|a|`. For a general
orthonormal family this is applied to the restriction of `W` to the span of `e`.

The linear combinations of the Hermite products along any family `e` are the polynomials in the
coordinates `W (e i)`, because they are stable under multiplication by each coordinate. So they
contain the Wick powers at all finite linear combinations of the `eᵢ`, up to null sets, and
completeness follows by continuity and from the chaos decomposition.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Proposition 1.1.1, p. 7.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 2.2.4 and its proof, p. 27.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti

variable {Ω H ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : H → Ω → ℝ} {e : ι → H}

/-- Multiplying a combination of Hermite products of degree `n` along the indices `s` by a Hermite
polynomial of degree `j` in a further coordinate gives a combination of Hermite products of degree
`n + j`. -/
private theorem mul_hermite_mem_span [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    {n j : ℕ} {f : Ω → ℝ}
    (hf : f ∈ Submodule.span ℝ (hermiteProduct W e '' {a | a.degree = n ∧ a.support ⊆ s})) :
    (fun ω ↦ f ω * aeval (W (e i) ω) (hermite j)) ∈ Submodule.span ℝ
      (hermiteProduct W e '' {a | a.degree = n + j ∧ a.support ⊆ insert i s}) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ⟨ha, has⟩, rfl⟩ := hf
    have hdisj : Disjoint a.support (Finsupp.single i j).support :=
      (Finset.disjoint_singleton_right.2 fun h ↦ hi (has h)).mono_right
        Finsupp.support_single_subset
    have heq : (fun ω ↦ hermiteProduct W e a ω * aeval (W (e i) ω) (hermite j)) =
        √(j.factorial : ℝ) • hermiteProduct W e (a + Finsupp.single i j) := by
      ext ω
      have hj : √(j.factorial : ℝ) ≠ 0 := by positivity
      rw [Pi.smul_apply, hermiteProduct_add_of_disjoint W e hdisj, hermiteProduct_single,
        smul_eq_mul]
      field_simp
    rw [heq]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · rw [map_add, ha, Finsupp.degree_single]
    · exact Finsupp.support_add.trans (Finset.union_subset (has.trans (Finset.subset_insert _ _))
        (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2
          (Finset.mem_insert_self i s))))
  | zero => simp [← Pi.zero_def]
  | add f g _ _ hf hg => simpa only [Pi.add_apply, add_mul, Pi.add_def] using add_mem hf hg
  | smul c f _ hf =>
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, Pi.smul_def] using
      Submodule.smul_mem _ c hf

/-- The linear combinations of Hermite products are stable under multiplication by a coordinate:
`x Heₖ(x) = Heₖ₊₁(x) + k Heₖ₋₁(x)`. -/
private theorem coord_mul_mem_span (i : ι) {f : Ω → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range (hermiteProduct W e))) :
    (fun ω ↦ W (e i) ω * f ω) ∈ Submodule.span ℝ (Set.range (hermiteProduct W e)) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    have hi : i ∉ (a.erase i).support := by simp
    have hmem (n : ℕ) : (fun ω ↦ hermiteProduct W e (a.erase i) ω *
        aeval (W (e i) ω) (hermite n)) ∈ Submodule.span ℝ (Set.range (hermiteProduct W e)) :=
      Submodule.span_mono (Set.image_subset_range _ _) (mul_hermite_mem_span hi
        (Submodule.subset_span ⟨a.erase i, ⟨rfl, subset_rfl⟩, rfl⟩))
    have hdisj : Disjoint (a.erase i).support (Finsupp.single i (a i)).support :=
      (Finset.disjoint_singleton_right.2 hi).mono_right Finsupp.support_single_subset
    convert Submodule.smul_mem _ (√((a i).factorial : ℝ))⁻¹
      (add_mem (hmem (a i + 1)) (Submodule.smul_mem _ (a i : ℝ) (hmem (a i - 1)))) using 1
    ext ω
    conv_lhs => rw [← Finsupp.erase_add_single i a]
    rw [hermiteProduct_add_of_disjoint W e hdisj, hermiteProduct_single, hermite_succ,
      derivative_hermite]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_sub, map_mul, aeval_X, map_natCast]
    ring
  | zero => simp [← Pi.zero_def]
  | add f g _ _ hf hg => simpa only [Pi.add_apply, mul_add, Pi.add_def] using add_mem hf hg
  | smul c f _ hf =>
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Pi.smul_def] using
      Submodule.smul_mem _ c hf

/-- A polynomial in a finite linear combination of coordinates is a linear combination of Hermite
products. -/
private theorem eval_sum_mem_span (s : Finset ι) (c : ι → ℝ) (p : ℝ[X]) :
    (fun ω ↦ p.eval (∑ i ∈ s, c i * W (e i) ω)) ∈
      Submodule.span ℝ (Set.range (hermiteProduct W e)) := by
  have hone : (1 : Ω → ℝ) ∈ Submodule.span ℝ (Set.range (hermiteProduct W e)) :=
    Submodule.subset_span ⟨0, hermiteProduct_zero W e⟩
  induction p using Polynomial.induction_on with
  | C a => simpa [Pi.smul_def] using Submodule.smul_mem _ a hone
  | add p q hp hq => simpa only [eval_add, Pi.add_def] using add_mem hp hq
  | monomial n a ih =>
    convert Submodule.sum_mem _ fun i (_ : i ∈ s) ↦
      Submodule.smul_mem _ (c i) (coord_mul_mem_span i ih) using 1
    ext ω
    simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, ← Finset.sum_mul]
    ring

/-- The Wiener chaos of order `n` is complete, being a closed subspace of `L²(P)`. -/
private theorem completeSpace_wienerChaos [Norm H] (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    CompleteSpace (wienerChaos W P n) :=
  (isClosed_wienerChaos W P n).completeSpace_coe

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace IsIsonormal

/-- The Wick power of order `n` at a finite linear combination of orthonormal vectors is almost
surely a linear combination of Hermite products of degree `n`. -/
private theorem exists_mem_span_wickPower_sum_ae_eq (hW : IsIsonormal W P)
    (he : Orthonormal ℝ e) (t : ι → ℝ) (s : Finset ι) (n : ℕ) :
    ∃ f ∈ Submodule.span ℝ (hermiteProduct W e '' {a | a.degree = n ∧ a.support ⊆ s}),
      wickPower W n (∑ i ∈ s, t i • e i) =ᵐ[P] f := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.sum_empty, wickPower_of_norm_eq_zero W n norm_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨1, Submodule.subset_span ⟨0, by simp, hermiteProduct_zero W e⟩, ?_⟩
      exact .of_forall fun ω ↦ by simp
    · exact ⟨0, Submodule.zero_mem _, .of_forall fun ω ↦ by simp [hn]⟩
  | insert i s hi ih =>
    choose f hf hfe using ih
    have horth : ⟪∑ k ∈ s, t k • e k, t i • e i⟫ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, he.2 (ne_of_mem_of_not_mem hk hi), mul_zero,
        mul_zero]
    refine ⟨∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * t i ^ j) •
      fun ω ↦ f (n - j) ω * aeval (W (e i) ω) (hermite j), ?_, ?_⟩
    · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      have := mul_hermite_mem_span (j := j) hi (hf (n - j))
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))] at this
    · rw [Finset.sum_insert hi, add_comm]
      filter_upwards [hW.wickPower_add_ae_eq n horth, ae_all_iff.2 hfe,
        ae_all_iff.2 fun j ↦ hW.wickPower_smul_ae_eq j (t i) (e i)] with ω h₁ h₂ h₃
      rw [h₁, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h₂, h₃, wickPower_eq_mul_hermite, he.1 i, Pi.smul_apply, smul_eq_mul, one_pow, one_mul,
        div_one]
      ring

/-- **Continuity of Wick powers.** For an isonormal process, the `L²` class of the Wick power
`:W(h)ⁿ:` depends continuously on `h`. -/
theorem continuous_toL2_wickPower (hW : IsIsonormal W P) (n : ℕ) :
    Continuous fun h ↦ toL2 P (wickPower W n h) := by
  refine continuous_iff_continuousAt.2 fun g ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hsq (h : H) : ‖toL2 P (wickPower W n h) - toL2 P (wickPower W n g)‖ =
      √(n.factorial * ⟪h, h⟫ ^ n - 2 * (n.factorial * ⟪h, g⟫ ^ n) + n.factorial * ⟪g, g⟫ ^ n) := by
    rw [← Real.sqrt_sq (norm_nonneg (toL2 P (wickPower W n h) - _)), norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [hW.inner_toL2_wickPower, ↓reduceIte]
  simp_rw [hsq]
  have hcont : Continuous fun h : H ↦ √(n.factorial * ⟪h, h⟫ ^ n -
      2 * (n.factorial * ⟪h, g⟫ ^ n) + n.factorial * ⟪g, g⟫ ^ n) := by fun_prop
  simpa [two_mul] using hcont.tendsto g

/-- Every Hermite product of an isonormal process is square integrable. -/
private theorem memLp_two_hermiteProduct (hW : IsIsonormal W P) (e : ι → H) (a : ι →₀ ℕ) :
    MemLp (hermiteProduct W e a) 2 P :=
  hW.memLp_hermiteProduct e a ENNReal.ofNat_ne_top

/-- The `L²` classes of the Hermite products along an orthonormal family are orthonormal. -/
private theorem orthonormal_toL2_hermiteProduct (hW : IsIsonormal W P) (he : Orthonormal ℝ e) :
    Orthonormal ℝ fun a ↦ toL2 P (hermiteProduct W e a) := by
  simpa only [(hW.memLp_two_hermiteProduct e _).toL2_eq_toLp] using hW.orthonormal_hermiteProduct he

/-- The class of a linear combination of Hermite products is the same combination of the
classes. -/
private theorem toL2_mem_span_of_mem_span (hW : IsIsonormal W P) {A : Set (ι →₀ ℕ)} {f : Ω → ℝ}
    (hf : f ∈ Submodule.span ℝ (hermiteProduct W e '' A)) :
    toL2 P f ∈ Submodule.span ℝ ((fun a ↦ toL2 P (hermiteProduct W e a)) '' A) := by
  refine (Submodule.span_induction (p := fun f _ ↦ MemLp f 2 P ∧
    toL2 P f ∈ Submodule.span ℝ ((fun a ↦ toL2 P (hermiteProduct W e a)) '' A))
    ?_ ?_ ?_ ?_ hf).2
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨hW.memLp_two_hermiteProduct e a, Submodule.subset_span ⟨a, ha, rfl⟩⟩
  · exact ⟨MemLp.zero, by simp⟩
  · rintro f g _ _ ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨hf.add hg, hf.toL2_add hg ▸ add_mem hf' hg'⟩
  · rintro c f _ ⟨hf, hf'⟩
    exact ⟨hf.const_smul c, toL2_smul c f ▸ Submodule.smul_mem _ c hf'⟩

/-- A closed subspace that contains the Wick powers of order `n` at all vectors of a subspace `S`
contains those at all vectors of the closure of `S`. -/
private theorem toL2_wickPower_mem_of_mem_topologicalClosure (hW : IsIsonormal W P) {n : ℕ}
    {S : Submodule ℝ H} {K : Submodule ℝ (Lp ℝ 2 P)} (hK : IsClosed (K : Set (Lp ℝ 2 P)))
    (hS : ∀ h ∈ S, toL2 P (wickPower W n h) ∈ K) {h : H} (hh : h ∈ S.topologicalClosure) :
    toL2 P (wickPower W n h) ∈ K :=
  closure_minimal (s := (S : Set H)) (t := {h | toL2 P (wickPower W n h) ∈ K}) hS
    (hK.preimage (hW.continuous_toL2_wickPower n)) hh

/-- For `h` in the closed span of an orthonormal family, the Wick power of order `n` at `h` lies in
the closed span of the Hermite products of degree `n`. -/
theorem toL2_wickPower_mem_topologicalClosure_span_hermiteProduct (hW : IsIsonormal W P)
    (he : Orthonormal ℝ e) (n : ℕ) {h : H}
    (hh : h ∈ (Submodule.span ℝ (Set.range e)).topologicalClosure) :
    toL2 P (wickPower W n h) ∈ (Submodule.span ℝ
      ((fun a ↦ toL2 P (hermiteProduct W e a)) '' {a | a.degree = n})).topologicalClosure := by
  refine hW.toL2_wickPower_mem_of_mem_topologicalClosure
    (Submodule.isClosed_topologicalClosure _) (fun _ hc ↦ ?_) hh
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hc
  obtain ⟨f, hf, hfe⟩ := hW.exists_mem_span_wickPower_sum_ae_eq he c c.support n
  rw [Finsupp.sum, toL2_congr_ae hfe]
  have hsub : {a : ι →₀ ℕ | a.degree = n ∧ a.support ⊆ c.support} ⊆ {a | a.degree = n} :=
    fun _ ha ↦ ha.1
  exact Submodule.le_topologicalClosure _ (Submodule.span_mono (Set.image_mono hsub)
    (hW.toL2_mem_span_of_mem_span hf))

/-- If the orthonormal family spans a dense subspace, the chaos of order `n` is contained in the
closed span of the Hermite products of degree `n`. -/
private theorem wienerChaos_le_topologicalClosure (hW : IsIsonormal W P) (he : Orthonormal ℝ e)
    (hd : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure) (n : ℕ) :
    wienerChaos W P n ≤ (Submodule.span ℝ
      ((fun a ↦ toL2 P (hermiteProduct W e a)) '' {a | a.degree = n})).topologicalClosure :=
  wienerChaos_le (Submodule.isClosed_topologicalClosure _) fun _ ↦
    hW.toL2_wickPower_mem_topologicalClosure_span_hermiteProduct he n (hd Submodule.mem_top)

/-- The `L²` class of a Hermite product is a functional of `W`. -/
private theorem toL2_hermiteProduct_mem_gaussianL2 (hW : IsIsonormal W P) (e : ι → H)
    (a : ι →₀ ℕ) : toL2 P (hermiteProduct W e a) ∈ gaussianL2 W P := by
  rw [(hW.memLp_two_hermiteProduct e a).toL2_eq_toLp]
  exact hW.toLp_hermiteProduct_mem_gaussianL2 e a

/-- The case of `toL2_hermiteProduct_mem_wienerChaos` in which the family spans a dense subspace:
`Φₐ` is orthogonal to the chaos of every order other than `|a|`. -/
private theorem toL2_hermiteProduct_mem_wienerChaos_of_dense (hW : IsIsonormal W P)
    (he : Orthonormal ℝ e) (hd : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure)
    (a : ι →₀ ℕ) : toL2 P (hermiteProduct W e a) ∈ wienerChaos W P a.degree := by
  have hzero (m : ℕ) (hm : m ≠ a.degree) :
      chaosProj W P m (toL2 P (hermiteProduct W e a)) = 0 := by
    refine chaosProj_apply_eq_zero_iff.2 (Submodule.orthogonal_le
      (hW.wienerChaos_le_topologicalClosure he hd m) ?_)
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    refine fun u hu ↦ (Submodule.mem_orthogonal_singleton_iff_inner_left (𝕜 := ℝ)).1
      (Submodule.span_le.2 ?_ hu)
    rintro _ ⟨b, rfl, rfl⟩
    refine (Submodule.mem_orthogonal_singleton_iff_inner_left (𝕜 := ℝ)).2 ?_
    exact (hW.orthonormal_toL2_hermiteProduct he).2 fun hab ↦ hm (hab ▸ rfl)
  rw [← chaosProj_eq_self_iff]
  exact (hasSum_single _ hzero).unique
    (hW.hasSum_chaosProj (hW.toL2_hermiteProduct_mem_gaussianL2 e a))

/-- **Hermite products and chaos.** Along an orthonormal family, the Hermite product `Φₐ` lies in
the Wiener chaos of order `|a| = ∑ᵢ aᵢ`. -/
theorem toL2_hermiteProduct_mem_wienerChaos (hW : IsIsonormal W P) (he : Orthonormal ℝ e)
    (a : ι →₀ ℕ) : toL2 P (hermiteProduct W e a) ∈ wienerChaos W P a.degree := by
  -- Restrict `W` to the span `K` of the family, in which the family spans everything.
  set K := Submodule.span ℝ (Set.range e)
  let f : ι → K := fun i ↦ ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hWK : IsIsonormal (fun k : K ↦ W k) P := hW.comp_linearIsometry K.subtypeₗᵢ
  have hf : Orthonormal ℝ f := (K.subtypeₗᵢ.orthonormal_comp_iff).1 he
  have hfd : ⊤ ≤ (Submodule.span ℝ (Set.range f)).topologicalClosure := by
    refine le_trans (le_of_eq ?_) (Submodule.le_topologicalClosure _)
    exact (Submodule.span_range_subtype_eq_top_iff K _).2 rfl |>.symm
  have hprod : hermiteProduct W e a = hermiteProduct (fun k : K ↦ W k) f a := by
    ext ω
    simp only [hermiteProduct_def, f]
  have hwick (k : K) : wickPower (fun k : K ↦ W k) a.degree k = wickPower W a.degree k := by
    ext ω
    simp only [wickPower_eq_mul_hermite, Submodule.norm_coe]
  rw [hprod]
  refine wienerChaos_le (isClosed_wienerChaos W P _) (fun k ↦ ?_)
    (hWK.toL2_hermiteProduct_mem_wienerChaos_of_dense hf hfd a)
  rw [hwick]
  exact toL2_wickPower_mem_wienerChaos W P a.degree k

/-- **The chaos of order `n` through Hermite products.** If the orthonormal family `e` spans a dense
subspace of `H`, the Wiener chaos of order `n` is the closed span of the Hermite products of
degree `n`. -/
theorem wienerChaos_eq_topologicalClosure_span_hermiteProduct (hW : IsIsonormal W P)
    (he : Orthonormal ℝ e) (hd : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure) (n : ℕ) :
    wienerChaos W P n = (Submodule.span ℝ
      ((fun a ↦ toL2 P (hermiteProduct W e a)) '' {a | a.degree = n})).topologicalClosure := by
  refine le_antisymm (hW.wienerChaos_le_topologicalClosure he hd n)
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (isClosed_wienerChaos W P n))
  rintro _ ⟨a, rfl, rfl⟩
  exact hW.toL2_hermiteProduct_mem_wienerChaos he a

/-- **Completeness of the Hermite products.** If the family `e` spans a dense subspace of `H`, the
Hermite products along `e` span a dense subspace of the square-integrable functionals of `W`; `e`
need not be orthonormal. -/
theorem topologicalClosure_span_hermiteProduct (hW : IsIsonormal W P)
    (hd : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure) :
    (Submodule.span ℝ (Set.range fun a ↦ toL2 P (hermiteProduct W e a))).topologicalClosure =
      gaussianL2 W P := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (isClosed_gaussianL2 hW.isonormalSigma_le)) ?_
  · rintro _ ⟨a, rfl⟩
    exact hW.toL2_hermiteProduct_mem_gaussianL2 e a
  rw [← hW.closure_iSup_wienerChaos]
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun n ↦ ?_)
    (Submodule.isClosed_topologicalClosure _)
  refine wienerChaos_le (Submodule.isClosed_topologicalClosure _) fun h ↦
    hW.toL2_wickPower_mem_of_mem_topologicalClosure (Submodule.isClosed_topologicalClosure _)
      (fun _ hc ↦ ?_) (hd Submodule.mem_top)
  -- At a finite combination of the `eᵢ` the Wick power is a polynomial in the coordinates.
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hc
  have hae : wickPower W n (c.sum fun i t ↦ t • e i) =ᵐ[P] fun ω ↦
      (hermiteHeat n (‖c.sum fun i t ↦ t • e i‖ ^ 2)).eval (∑ i ∈ c.support, c i * W (e i) ω) := by
    filter_upwards [hW.wickPower_ae_eq_eval_hermiteHeat n (c.sum fun i t ↦ t • e i),
      hW.ae_eq_sum c.support c e] with ω h₁ h₂
    rw [h₁, Finsupp.sum, h₂]
  rw [toL2_congr_ae hae, ← Set.image_univ]
  refine Submodule.le_topologicalClosure _ (hW.toL2_mem_span_of_mem_span ?_)
  rw [Set.image_univ]
  exact eval_sum_mem_span c.support c _

/-- **The Hermite basis** (Nualart, Proposition 1.1.1). Along a Hilbert basis of `H`, the Hermite
products `Φₐ` are orthonormal, span a dense subspace of the square-integrable functionals of `W`,
and `Φₐ` lies in the Wiener chaos of order `|a| = ∑ᵢ aᵢ`. -/
theorem hermiteProduct_spec (hW : IsIsonormal W P) (e : HilbertBasis ι ℝ H) :
    Orthonormal ℝ (fun a ↦ toL2 P (hermiteProduct W e a)) ∧
      (Submodule.span ℝ (Set.range fun a ↦ toL2 P (hermiteProduct W e a))).topologicalClosure =
        gaussianL2 W P ∧
      ∀ a, toL2 P (hermiteProduct W e a) ∈ wienerChaos W P a.degree :=
  ⟨hW.orthonormal_toL2_hermiteProduct e.orthonormal,
    hW.topologicalClosure_span_hermiteProduct e.dense_span.ge,
    hW.toL2_hermiteProduct_mem_wienerChaos e.orthonormal⟩

/-- The Hermite product `Φₐ` as an element of the chaos of order `n = |a|`. -/
private noncomputable def hermiteVec (hW : IsIsonormal W P) (he : Orthonormal ℝ e) (n : ℕ)
    (a : {a : ι →₀ ℕ // a.degree = n}) : wienerChaos W P n :=
  ⟨toL2 P (hermiteProduct W e a), by
    simpa only [a.property] using hW.toL2_hermiteProduct_mem_wienerChaos he a⟩

private theorem orthonormal_hermiteVec (hW : IsIsonormal W P) (he : Orthonormal ℝ e) (n : ℕ) :
    Orthonormal ℝ (hW.hermiteVec he n) :=
  ((wienerChaos W P n).subtypeₗᵢ.orthonormal_comp_iff).1
    ((hW.orthonormal_toL2_hermiteProduct he).comp _ Subtype.val_injective)

/-- An element of the chaos of order `n` orthogonal to the Hermite products of degree `n`
vanishes. -/
private theorem orthogonal_span_hermiteVec (hW : IsIsonormal W P) (he : Orthonormal ℝ e)
    (hd : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure) (n : ℕ) :
    (Submodule.span ℝ (Set.range (hW.hermiteVec he n)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  have hle : (Submodule.span ℝ ((fun a ↦ toL2 P (hermiteProduct W e a)) ''
      {a | a.degree = n})).topologicalClosure ≤ (Submodule.span ℝ {(x : Lp ℝ 2 P)})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2
      (hx _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩))
  exact Subtype.ext (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.1
    (hle (hW.wienerChaos_le_topologicalClosure he hd n x.property))))

/-- **The Hermite basis of a chaos** (Nualart, Proposition 1.1.1). If the orthonormal family `e`
spans a dense subspace of `H`, the Hermite products `Φₐ` with `|a| = n` form a Hilbert basis of
the Wiener chaos of order `n`. -/
noncomputable def wienerChaosHermiteBasis (hW : IsIsonormal W P) (he : Orthonormal ℝ e)
    (hd : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure) (n : ℕ) :
    HilbertBasis {a : ι →₀ ℕ // a.degree = n} ℝ (wienerChaos W P n) :=
  have := completeSpace_wienerChaos W P n
  HilbertBasis.mkOfOrthogonalEqBot (hW.orthonormal_hermiteVec he n)
    (hW.orthogonal_span_hermiteVec he hd n)

/-- The vectors of the Hermite basis of a chaos are the classes of the Hermite products. -/
@[simp]
theorem coe_wienerChaosHermiteBasis_apply (hW : IsIsonormal W P) (he : Orthonormal ℝ e)
    (hd : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure) (n : ℕ)
    (a : {a : ι →₀ ℕ // a.degree = n}) :
    (hW.wienerChaosHermiteBasis he hd n a : Lp ℝ 2 P) = toL2 P (hermiteProduct W e a) := by
  have := completeSpace_wienerChaos W P n
  rw [wienerChaosHermiteBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

end IsIsonormal

end TauCeti
