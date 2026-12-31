/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Stone–Weierstrass approximation by smooth functions

Let `M` and `N` be Hausdorff manifolds, modelled on finite-dimensional real normed spaces. This file
shows:

* **Smooth functions separate points**: for `x ≠ y` in `M` there is a smooth complex-valued
  function `f` with `f x ≠ f y` (`TauCeti.exists_contMDiffMap_apply_ne`), by a smooth bump
  function at `x`.
* **Smooth functions are uniformly dense on a compact subset** `K` of `M`: their restrictions
  approximate every continuous `b : K → ℂ` (`TauCeti.exists_contMDiffMap_forall_norm_sub_lt`).
* **Smooth separable functions are uniformly dense** on `M × N` when `M` and `N` are compact:
  every continuous `k : M × N → ℂ` is, within any `ε > 0` at every point, a finite sum
  `∑ᵢ fᵢ(x) gᵢ(y)` of products of smooth functions `fᵢ` on `M` and `gᵢ` on `N`
  (`TauCeti.exists_forall_norm_sub_sum_mul_lt`). The linear span of these products is a star
  subalgebra of `C(M × N, ℂ)` separating points, so the Stone–Weierstrass theorem
  (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`) makes it dense.

For integral kernels `k` on `M × M`, the second statement splits the integral operator of `k`
into an operator of finite rank, with smooth range and smooth coefficient functionals, and the
integral operator of a uniformly small kernel.

## References

* M. H. Stone, *The generalized Weierstrass approximation theorem*, Math. Mag. 21 (1948),
  167–184, 237–254.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Smooth functions separate points.** On a Hausdorff manifold modelled on a
finite-dimensional space, two distinct points `x` and `y` are separated by a smooth
complex-valued function. -/
theorem exists_contMDiffMap_apply_ne [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {x y : M} (h : x ≠ y) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, f x ≠ f y := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
    (isOpen_compl_singleton.mem_nhds h)).mem_iff.1 (isOpen_compl_singleton.mem_nhds h)
  let g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, f.contMDiff⟩
  have hx : g x = 1 := f.eq_one
  have hy : g y = 0 := Function.notMem_support.1 fun hy ↦ hf hy rfl
  exact ⟨ContMDiffMap.ofReal g, by simp [hx, hy]⟩

/-- **Smooth functions are dense on a compact subset.** On a Hausdorff manifold modelled on a
finite-dimensional space, every continuous complex-valued function `b` on a compact subset `K` is
uniformly approximated by the restrictions of smooth functions. -/
theorem exists_contMDiffMap_forall_norm_sub_lt [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] {K : Set M} [CompactSpace K] (b : C(K, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, ∀ x : K, ‖b x - f x‖ < ε := by
  -- The restrictions of smooth functions are a star subalgebra of `C(K, ℂ)`.
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := {b | ∃ f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, ∀ x : K, b x = f x}
      add_mem' := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f + g, fun x ↦ by simp [hf, hg]⟩
      mul_mem' := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f * g, fun x ↦ by simp [hf, hg]⟩
      algebraMap_mem' := fun c ↦ ⟨c • 1, fun x ↦ by simp⟩
      star_mem' := fun ⟨f, hf⟩ ↦ ⟨ContMDiffMap.conj f, fun x ↦ by simp [hf]⟩ }
  have hA : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨f, hf⟩ := exists_contMDiffMap_apply_ne (I := I) (Subtype.coe_ne_coe.2 hxy)
    exact ⟨_, ⟨⟨fun x ↦ f x, f.contMDiff.continuous.comp continuous_subtypeVal⟩,
      ⟨f, fun _ ↦ rfl⟩, rfl⟩, hf⟩
  have hb : b ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA]
    exact StarSubalgebra.mem_top
  obtain ⟨a, ⟨f, hf⟩, hba⟩ := Metric.mem_closure_iff.1 hb ε hε
  refine ⟨f, fun x ↦ ?_⟩
  rw [← hf, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hba

variable (I J M N) in
/-- The continuous functions `(x, y) ↦ f x * g y` on `M × N`, for smooth complex-valued `f` on
`M` and `g` on `N`. -/
private def smoothProducts : Set C(M × N, ℂ) :=
  {k | ∃ (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (g : C^∞⟮J, N; 𝓘(ℝ, ℂ), ℂ⟯), ∀ p, k p = f p.1 * g p.2}

private theorem one_mem_smoothProducts : (1 : C(M × N, ℂ)) ∈ smoothProducts I M J N :=
  ⟨1, 1, fun _ ↦ by simp⟩

private theorem mul_mem_smoothProducts {k k' : C(M × N, ℂ)} (hk : k ∈ smoothProducts I M J N)
    (hk' : k' ∈ smoothProducts I M J N) : k * k' ∈ smoothProducts I M J N := by
  obtain ⟨f, g, hfg⟩ := hk
  obtain ⟨f', g', hfg'⟩ := hk'
  exact ⟨f * f', g * g', fun p ↦ by simp [hfg, hfg']; ring⟩

private theorem star_mem_smoothProducts {k : C(M × N, ℂ)} (hk : k ∈ smoothProducts I M J N) :
    star k ∈ smoothProducts I M J N := by
  obtain ⟨f, g, hfg⟩ := hk
  refine ⟨ContMDiffMap.conj f, ContMDiffMap.conj g, fun p ↦ ?_⟩
  simp [hfg]

variable (I J M N) in
/-- The linear span of the smooth products `(x, y) ↦ f x * g y`, as a star subalgebra of
`C(M × N, ℂ)`. -/
private def smoothProductsSpan : StarSubalgebra ℂ C(M × N, ℂ) where
  carrier := Submodule.span ℂ (smoothProducts I M J N)
  add_mem' := add_mem
  zero_mem' := zero_mem _
  mul_mem' {a b} ha hb := by
    have hab : a * b ∈ Submodule.span ℂ (smoothProducts I M J N) *
        Submodule.span ℂ (smoothProducts I M J N) := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨k, hk, k', hk', rfl⟩
    exact mul_mem_smoothProducts hk hk'
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span one_mem_smoothProducts)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem k hk => exact Submodule.subset_span (star_mem_smoothProducts hk)
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul c a _ ha => simpa using Submodule.smul_mem _ (star c) ha

private theorem smoothProductsSpan_separatesPoints [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N] :
    (smoothProductsSpan I M J N).SeparatesPoints := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ hne
  have hmem (k : C(M × N, ℂ)) (hk : k ∈ smoothProducts I M J N) :
      ⇑k ∈ (fun k : C(M × N, ℂ) ↦ ⇑k) '' (smoothProductsSpan I M J N : Set C(M × N, ℂ)) :=
    ⟨k, Submodule.subset_span hk, rfl⟩
  by_cases hx : x = x'
  · -- The points differ in the second factor.
    have hy : y ≠ y' := fun hy ↦ hne (by rw [hx, hy])
    obtain ⟨g, hg⟩ := exists_contMDiffMap_apply_ne (I := J) hy
    let k : C(M × N, ℂ) := ⟨fun p ↦ g p.2, g.contMDiff.continuous.comp continuous_snd⟩
    exact ⟨k, hmem k ⟨1, g, fun p ↦ by simp [k]⟩, hg⟩
  · obtain ⟨f, hf⟩ := exists_contMDiffMap_apply_ne (I := I) hx
    let k : C(M × N, ℂ) := ⟨fun p ↦ f p.1, f.contMDiff.continuous.comp continuous_fst⟩
    exact ⟨k, hmem k ⟨f, 1, fun p ↦ by simp [k]⟩, hf⟩

/-- **Stone–Weierstrass for smooth separable functions.** On the product of two compact Hausdorff
manifolds modelled on finite-dimensional spaces, every continuous function `k : M × N → ℂ` is
uniformly approximated by finite sums `∑ᵢ fᵢ(x) gᵢ(y)` of products of smooth complex-valued
functions: for every `ε > 0` there are such `fᵢ` and `gᵢ` with
`‖k (x, y) - ∑ᵢ fᵢ(x) gᵢ(y)‖ < ε` at every point. -/
theorem exists_forall_norm_sub_sum_mul_lt [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    {k : M × N → ℂ} (hk : Continuous k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (f : Fin r → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (g : Fin r → C^∞⟮J, N; 𝓘(ℝ, ℂ), ℂ⟯),
      ∀ p, ‖k p - ∑ i, f i p.1 * g i p.2‖ < ε := by
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (smoothProductsSpan_separatesPoints (I := I) (J := J) (M := M) (N := N))
  have hkc : (⟨k, hk⟩ : C(M × N, ℂ)) ∈ closure (smoothProductsSpan I M J N : Set C(M × N, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hdense]
    exact StarSubalgebra.mem_top
  obtain ⟨a, ha, hka⟩ := Metric.mem_closure_iff.1 hkc ε hε
  -- An element of the span is a finite linear combination of smooth products.
  obtain ⟨r, c, s, hs⟩ := Submodule.mem_span_set'.1 ha
  choose f g hfg using fun i ↦ (s i).property
  refine ⟨r, fun i ↦ c i • f i, g, fun p ↦ ?_⟩
  calc ‖k p - ∑ i, (c i • f i) p.1 * g i p.2‖ = dist ((⟨k, hk⟩ : C(M × N, ℂ)) p) (a p) := by
        rw [dist_eq_norm, ← hs]
        simp [hfg, mul_assoc]
    _ ≤ dist (⟨k, hk⟩ : C(M × N, ℂ)) a := ContinuousMap.dist_apply_le_dist p
    _ < ε := hka

end TauCeti
