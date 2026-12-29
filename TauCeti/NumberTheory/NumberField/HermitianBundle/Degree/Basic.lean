/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Arakelov.SectionDegree
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm

import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.FractionalIdeal.Basic
import TauCeti.RingTheory.FractionalIdeal.Norm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult

/-!
# The Arakelov degree of a hermitian line

For a hermitian metric `h` on an `𝓞 K`-module `E` and a section `s : E`, the expression
`deg(s) = log #(E / 𝓞 K • s) - Σ_σ log ‖s‖_σ`, summed over the complex embeddings `σ`, is the
Arakelov degree of the hermitian line `(E, h)` when `E` has rank one and `s ≠ 0`. Summed over the
infinite places it is `log #(E / 𝓞 K • s) - Σ_v mult(v) log ‖s‖_v`, the multiplicity `mult(v)`
counting the embeddings inducing `v`. It is `TauCeti.sectionDegreeOfNorms` for the norms
`x ↦ ‖1 ⊗ x‖_σ`.

## Main definitions

* `TauCeti.HermitianMetric.sectionDegree`: the degree computed with a section.

## Main statements

* `TauCeti.HermitianMetric.sectionDegree_eq_sum_infinitePlace`: the sum over infinite places.
* `TauCeti.HermitianMetric.sectionDegree_trivial_one`: `deg(Ō_K) = 0`.
* `TauCeti.HermitianMetric.sectionDegree_rescale`: `deg(Ē(c)) = deg(Ē) + [K : ℚ] c`.
* `TauCeti.HermitianMetric.IsometryEquiv.sectionDegree_map`: isometric lines have equal degree.
* `TauCeti.HermitianMetric.sectionDegree_fractionalIdeal`:
  `deg(𝔞, e^{-λ_v} |·|_v) = -log N(𝔞) + Σ_v mult(v) λ_v`.
* `TauCeti.HermitianMetric.sectionDegree_eq_sectionDegree`,
  `TauCeti.HermitianBundle.sectionDegree_eq_sectionDegree`: on a line, any two nonzero sections
  compute the same degree (the product formula).
* `TauCeti.HermitianMetric.sectionDegree_map_eq_add_log_cardQuot_range`: the lattice index term
  `deg(L') = deg(L) + log #(L' / L)`, for a map from a flat module that preserves the norms of
  the section, when the section generates a sublattice of finite index and the cokernel of the map
  is finite; `TauCeti.HermitianMetric.sectionDegree_map_eq_add_log_cardQuot_range_of_injective` is
  the version for an injective map from any module, under the same finiteness hypotheses.
* `TauCeti.HermitianMetric.sectionDegree_le_sectionDegree_map_add`: the comparison of the section
  degrees of `s` and `f s` for an injective map `f` with a bound of the norms.
* `TauCeti.HermitianBundle.sectionDegree_trivial`: every nonzero section of `Ō_K` has degree `0`.

## References

* P. Deligne, *Preuves des conjectures de Tate et de Shafarevitch*, Séminaire Bourbaki 616,
  §1.1, pp. 25–26, and §2.1, p. 36.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127, §1.1–1.2, Corollaire, p. 14.
* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.3, p. 147.
-/

public noncomputable section

open scoped TensorProduct nonZeroDivisors
open NumberField NumberField.ComplexEmbedding

namespace TauCeti.HermitianMetric

variable {K : Type*} [Field K] [NumberField K] {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E]
  [AddCommGroup F] [Module (𝓞 K) F] (h : HermitianMetric K E)

/-- The expression `log #(E / 𝓞 K • s) - Σ_σ log ‖s‖_σ` attached to a section `s`, the sum
running over all field embeddings `σ : K →+* ℂ`. For a nonzero section of a hermitian line
bundle this is its Arakelov degree. -/
def sectionDegree (s : E) : ℝ :=
  sectionDegreeOfNorms (fun σ x => h.norm σ (1 ⊗ₜ x)) s

/-- The degree computed with `s` is `log #(E / 𝓞 K • s) - Σ_σ log ‖s‖_σ`. -/
theorem sectionDegree_def (s : E) : h.sectionDegree s =
    Real.log (Submodule.span (𝓞 K) {s}).cardQuot - ∑ σ : K →+* ℂ, Real.log (h.norm σ (1 ⊗ₜ s)) :=
  sectionDegreeOfNorms_def _ _

/-- The degree computed with `s`, summed over the infinite places with their multiplicities:
`log #(E / 𝓞 K • s) - Σ_v mult(v) log ‖s‖_v`. -/
theorem sectionDegree_eq_sum_infinitePlace (s : E) : h.sectionDegree s =
    Real.log (Submodule.span (𝓞 K) {s}).cardQuot -
      ∑ v : InfinitePlace K, v.mult * Real.log (h.placeNorm v s) := by
  rw [sectionDegree_def]
  congr 1
  simp_rw [← h.placeNorm_mk]
  simpa only [nsmul_eq_mul] using
    InfinitePlace.sum_comp_mk (fun v ↦ Real.log (h.placeNorm v s))

/-- Rescaling the metric by `e^{-c}` adds `[K : ℚ] c` to the degree computed with a nonzero
section of a flat module. -/
theorem sectionDegree_rescale [Module.Flat (𝓞 K) E] (c : ℝ) {s : E} (hs : s ≠ 0) :
    (h.rescale c).sectionDegree s = h.sectionDegree s + Module.finrank ℚ K * c := by
  simp only [sectionDegree, norm_rescale]
  exact sectionDegreeOfNorms_exp_neg_mul _ c fun σ =>
    (h.norm_pos (Codomain.one_tmul_ne_zero σ hs)).ne'

/-- Isometric bundles have the same degree: the degree computed with `e s` is the degree computed
with `s`. -/
@[simp]
theorem _root_.TauCeti.HermitianMetric.IsometryEquiv.sectionDegree_map {h' : HermitianMetric K F}
    (e : IsometryEquiv h h') (s : E) : h'.sectionDegree (e s) = h.sectionDegree s := by
  have hcard : (Submodule.span (𝓞 K) {e s}).cardQuot = (Submodule.span (𝓞 K) {s}).cardQuot :=
    Submodule.cardQuot_span_singleton_map_equiv e.toLinearEquiv s
  simp only [sectionDegree_def, hcard, e.norm_tmul_map]

/-- The degree of `Ō_K` computed with the section `1` is zero. -/
@[simp]
theorem sectionDegree_trivial_one : (trivial K).sectionDegree 1 = 0 :=
  sectionDegreeOfNorms_eq_zero Ideal.span_singleton_one fun σ => by simp

/-- The degree of the hermitian line `(𝔞, e^{-λ_v} |·|_v)` of a nonzero fractional ideal, computed
with any nonzero section, is `-log N(𝔞) + Σ_v mult(v) λ_v`. -/
theorem sectionDegree_fractionalIdeal {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    (w : InfinitePlace K → ℝ) {s : (I : Submodule (𝓞 K) K)} (hs : s ≠ 0) :
    (fractionalIdeal I hI w).sectionDegree s =
      -Real.log (FractionalIdeal.absNorm I) + ∑ v : InfinitePlace K, v.mult * w v := by
  have hs' : (s : K) ≠ 0 := fun h => hs (Subtype.ext h)
  have hN : (0 : ℝ) < |(Algebra.norm ℚ (s : K) : ℝ)| := by
    exact_mod_cast abs_pos.2 ((Algebra.norm_ne_zero_iff).2 hs')
  have hA : (0 : ℝ) < FractionalIdeal.absNorm I := by
    exact_mod_cast FractionalIdeal.absNorm_pos hI
  have hcard : ((Submodule.span (𝓞 K) {s}).cardQuot : ℝ) =
      |(Algebra.norm ℚ (s : K) : ℝ)| / FractionalIdeal.absNorm I := by
    have := congrArg (fun q : ℚ => (q : ℝ)) (cardQuot_span_singleton_fractionalIdeal hs)
    push_cast at this
    exact this
  have hprod : ∑ v : InfinitePlace K, v.mult * Real.log (v (s : K)) =
      Real.log |(Algebra.norm ℚ (s : K) : ℝ)| := by
    have h := InfinitePlace.prod_eq_abs_norm (s : K)
    push_cast at h
    rw [← h, Real.log_prod fun v _ => pow_ne_zero _ (v.pos_iff.2 hs').ne']
    simp only [Real.log_pow]
  have hlog v :
      Real.log ((fractionalIdeal I hI w).placeNorm v s) = -w v + Real.log (v (s : K)) := by
    rw [placeNorm_fractionalIdeal, Real.log_mul (Real.exp_pos _).ne' (v.pos_iff.2 hs').ne',
      Real.log_exp]
  rw [sectionDegree_eq_sum_infinitePlace, hcard, Real.log_div hN.ne' hA.ne', ← hprod]
  simp only [hlog, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

omit [NumberField K] in
/-- An integer `a` of `K` scales the norm at `σ` by `|σ(a)|`: `‖a • x‖_σ = |σ(a)| ‖x‖_σ`. -/
theorem norm_one_tmul_smul (σ : K →+* ℂ) (a : 𝓞 K) (x : E) :
    h.norm σ (1 ⊗ₜ (a • x)) = ‖σ (algebraMap (𝓞 K) K a)‖ * h.norm σ (1 ⊗ₜ x) := by
  rw [Codomain.tmul_smul, norm_smul]

/-- **Independence of the multiple.** On a line, the degree computed with `a • s` equals the one
computed with `s`, for every nonzero integer `a` of `K`. -/
theorem sectionDegree_smul [Module.Finite (𝓞 K) E] [Module.Flat (𝓞 K) E]
    (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {a : 𝓞 K} (ha : a ≠ 0) (s : E) :
    h.sectionDegree (a • s) = h.sectionDegree s := by
  obtain rfl | hs := eq_or_ne s 0
  · rw [smul_zero]
  unfold sectionDegree
  exact sectionDegreeOfNorms_smul hE (h.norm_one_tmul_smul) hs
    (fun σ ↦ (h.norm_pos (Codomain.one_tmul_ne_zero σ hs)).ne') ha

/-- **Independence of the section.** On a line, any two nonzero sections compute the same degree
`log #(E / 𝓞 K • s) - Σ_σ log ‖s‖_σ`. This is the product formula; it makes the expression an
invariant of the hermitian line, its Arakelov degree. -/
theorem sectionDegree_eq_sectionDegree [Module.Finite (𝓞 K) E] [Module.Flat (𝓞 K) E]
    (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s t : E} (hs : s ≠ 0) (ht : t ≠ 0) :
    h.sectionDegree s = h.sectionDegree t := by
  unfold sectionDegree
  exact sectionDegreeOfNorms_eq_of_finrank_eq_one hE (h.norm_one_tmul_smul)
    (fun σ _ hx ↦ (h.norm_pos (Codomain.one_tmul_ne_zero σ hx)).ne') hs ht

/-- **Lattice index term**, for an injective map. Let `f : E → F` be an injective `𝓞 K`-linear map
preserving the norms of a section `s` of `E`. If `s` generates a sublattice of finite index and
`F / f E` is finite, the degree of `F` computed with `f s` is the degree of `E` computed with `s`
plus `log #(F / f E)`. For flat `E` the hypothesis that `f` is injective is not needed, see
`TauCeti.HermitianMetric.sectionDegree_map_eq_add_log_cardQuot_range`. -/
theorem sectionDegree_map_eq_add_log_cardQuot_range_of_injective {g : HermitianMetric K F}
    (f : E →ₗ[𝓞 K] F) (hf : Function.Injective f) (s : E)
    (hnorm : ∀ σ, g.norm σ (1 ⊗ₜ f s) = h.norm σ (1 ⊗ₜ s))
    [Finite (E ⧸ Submodule.span (𝓞 K) {s})] [Finite (F ⧸ LinearMap.range f)] :
    g.sectionDegree (f s) = h.sectionDegree s + Real.log (LinearMap.range f).cardQuot := by
  unfold sectionDegree
  exact sectionDegreeOfNorms_map_eq_add_log_cardQuot_range f hf s hnorm

/-- **Lattice index term.** Let `E` be flat and `f : E → F` an `𝓞 K`-linear map preserving the
norms of a section `s` of `E` which generates a sublattice of finite index. If `F / f E` is finite,
the degree of `F` computed with `f s` is the degree of `E` computed with `s` plus `log #(F / f E)`;
injectivity of `f` need not be assumed. -/
theorem sectionDegree_map_eq_add_log_cardQuot_range [Module.Flat (𝓞 K) E]
    {g : HermitianMetric K F} (f : E →ₗ[𝓞 K] F) (s : E)
    (hnorm : ∀ σ, g.norm σ (1 ⊗ₜ f s) = h.norm σ (1 ⊗ₜ s))
    [Finite (E ⧸ Submodule.span (𝓞 K) {s})] [Finite (F ⧸ LinearMap.range f)] :
    g.sectionDegree (f s) = h.sectionDegree s + Real.log (LinearMap.range f).cardQuot := by
  refine h.sectionDegree_map_eq_add_log_cardQuot_range_of_injective f ?_ s hnorm
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  refine (injective_iff_map_eq_zero f).2 fun x hx ↦ ?_
  have hn := Submodule.cardQuot_ne_zero (Submodule.span (𝓞 K) {s})
  have hmem : (Submodule.span (𝓞 K) {s}).cardQuot • x ∈ Submodule.span (𝓞 K) {s} := by
    rw [Submodule.cardQuot_eq_index]
    exact (Submodule.span (𝓞 K) {s}).toAddSubgroup.nsmul_index_mem x
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have hfs : a • f s = 0 := by rw [← map_smul, ha, map_nsmul, hx, smul_zero]
  have has : a • s = 0 := by
    obtain rfl | hs := eq_or_ne s 0
    · exact smul_zero a
    have h0 := g.norm_one_tmul_smul σ a (f s)
    rw [hfs, hnorm, TensorProduct.tmul_zero, norm_zero, zero_eq_mul, norm_eq_zero,
      or_iff_left (h.norm_pos (Codomain.one_tmul_ne_zero σ hs)).ne', map_eq_zero,
      RingOfIntegers.coe_eq_zero_iff] at h0
    rw [h0, zero_smul]
  rw [has, eq_comm, ← Nat.cast_smul_eq_nsmul (𝓞 K)] at ha
  exact (smul_eq_zero.1 ha).resolve_left (Nat.cast_ne_zero.2 hn)

/-- Let `f : E → F` be an injective `𝓞 K`-linear map with `F / f E` finite and `E` flat, and let
`s ≠ 0` be a section of `E` with `‖f s‖_σ ≤ C σ * ‖s‖_σ` at every `σ`. Then the section degree of
`s` is at most the section degree of `f s` plus `Σ_σ log C σ`. For hermitian lines the section
degrees of nonzero sections are the Arakelov degrees of the lines. -/
theorem sectionDegree_le_sectionDegree_map_add [Module.Flat (𝓞 K) E] {g : HermitianMetric K F}
    (f : E →ₗ[𝓞 K] F) (hf : Function.Injective f) [Finite (F ⧸ LinearMap.range f)] {s : E}
    (hs : s ≠ 0) {C : (K →+* ℂ) → ℝ}
    (hC : ∀ σ, g.norm σ (1 ⊗ₜ f s) ≤ C σ * h.norm σ (1 ⊗ₜ s)) :
    h.sectionDegree s ≤ g.sectionDegree (f s) + ∑ σ, Real.log (C σ) := by
  have hpos σ : 0 < h.norm σ (1 ⊗ₜ s) := h.norm_pos (Codomain.one_tmul_ne_zero σ hs)
  have hpos' σ : 0 < g.norm σ (1 ⊗ₜ f s) := g.norm_pos <| by
    simpa using (map_ne_zero_iff _ (Codomain.baseChange_injective σ hf)).2
      (Codomain.one_tmul_ne_zero σ hs)
  have hlog σ : Real.log (g.norm σ (1 ⊗ₜ f s)) ≤
      Real.log (C σ) + Real.log (h.norm σ (1 ⊗ₜ s)) := by
    rw [← Real.log_mul (pos_of_mul_pos_left ((hpos' σ).trans_le (hC σ)) (hpos σ).le).ne'
      (hpos σ).ne']
    exact Real.log_le_log (hpos' σ) (hC σ)
  have hcard : Real.log (Submodule.span (𝓞 K) {s}).cardQuot ≤
      Real.log (Submodule.span (𝓞 K) {f s}).cardQuot := by
    rw [← Set.image_singleton, ← Submodule.map_span, Submodule.cardQuot_map_of_injective hf]
    obtain h0 | h0 := Nat.eq_zero_or_pos (Submodule.span (𝓞 K) {s}).cardQuot
    · simp [h0]
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Submodule.cardQuot_ne_zero _))))
  have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hlog σ
  rw [Finset.sum_add_distrib] at hsum
  rw [sectionDegree_def, sectionDegree_def]
  linarith

end TauCeti.HermitianMetric

namespace TauCeti.HermitianBundle

variable {K : Type*} [Field K] [NumberField K]

/-- **Independence of the section** for a hermitian line bundle: if `Ē` has rank one, any two
nonzero sections compute the same degree. -/
theorem sectionDegree_eq_sectionDegree (Ē : HermitianBundle K) (hĒ : Ē.rank = 1) {s t : Ē}
    (hs : s ≠ 0) (ht : t ≠ 0) : Ē.metric.sectionDegree s = Ē.metric.sectionDegree t :=
  Ē.metric.sectionDegree_eq_sectionDegree (Ē.rank_eq_finrank_tensorProduct ▸ hĒ) hs ht

/-- Every nonzero section of `Ō_K` has degree `0`. -/
theorem sectionDegree_trivial {s : 𝓞 K} (hs : s ≠ 0) : (trivial K).metric.sectionDegree s = 0 :=
  ((trivial K).sectionDegree_eq_sectionDegree (rank_trivial K) (t := (1 : 𝓞 K)) hs
    (one_ne_zero (α := 𝓞 K))).trans
    (HermitianMetric.sectionDegree_trivial_one)

end TauCeti.HermitianBundle
