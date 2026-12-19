/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components

/-!
# The multiplicity of the eigenvalue `2` of the normalized Laplacian

For a weighted graph `W` without loops, the eigenvalue `2` of the normalized Laplacian
`𝓛 = normalizedLaplacian W` has multiplicity equal to the number of bipartite connected
components of the graph of positive weights with at least two vertices. No degree hypothesis is
needed: a vertex of degree `0` is an isolated vertex of the graph of positive weights, where `𝓛`
has a zero row and column, so every eigenvector for `2` vanishes there, and it counts on neither
side.

Away from the vertices of degree `0`, `2 - 𝓛 = D^{-1/2} (D + W) D^{-1/2}`, and the kernel of
`D + W` consists of the functions whose values add to zero along every edge. Such a function is
determined by its values at one vertex of every bipartite component, and these can be prescribed
freely.

## Main results

* `TauCeti.WeightedGraph.mem_eigenspace_two_normalizedLaplacian_iff`: `g` is an eigenvector of
  `𝓛` for `2` (or zero) exactly when it vanishes at the vertices of degree `0` and `g / √d`
  changes sign along every edge of the graph of positive weights.
* `TauCeti.WeightedGraph.finrank_eigenspace_two_normalizedLaplacian`: the dimension of the
  eigenspace of `𝓛` for `2` is the number of nontrivial bipartite components.

The statement with positive degrees is proved in B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file `ASGT/StandIns/KernelsAndSpectralMethods.lean`
(`finrank_eigenspace_two_normalizedLaplacian`); the dimension count here follows the proof of
`SimpleGraph.finrank_ker_signlessLapMatrix`.

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, Lemma 1.7(v)–(vi), pp. 6–7.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010, Corollary 7.7.4,
  pp. 214–215.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}

/-- **The eigenvectors of `𝓛` for `2`.** For a weighted graph without loops, `𝓛 g = 2 g` exactly
when `g` vanishes at the vertices of degree `0` and `g / √d` changes sign along every edge of the
graph of positive weights. -/
theorem mem_eigenspace_two_normalizedLaplacian_iff (hW : IsWeightedGraph W)
    (hloop : ∀ i, W i i = 0) (g : V → ℝ) :
    g ∈ Module.End.eigenspace (toLin' (normalizedLaplacian W)) 2 ↔
      (∀ i, degree W i = 0 → g i = 0) ∧
        ∀ ⦃i j⦄, (positiveGraph W).Adj i j →
          (√(degree W i))⁻¹ * g i + (√(degree W j))⁻¹ * g j = 0 := by
  set s : V → ℝ := fun i ↦ (√(degree W i))⁻¹
  have hs (i : V) (hi : degree W i ≠ 0) : s i ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 ((degree_nonneg (hW.nonneg i)).lt_of_ne' hi)).ne'
  have hs0 (i : V) (hi : degree W i = 0) : s i = 0 := by simp [s, hi]
  -- Rows of `D + W` at the vertices of degree `0` vanish.
  have hrow (u : V → ℝ) (i : V) (hi : degree W i = 0) : ((diagonal (degree W) + W) *ᵥ u) i = 0 := by
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal, hi, zero_mul, zero_add]
    simp [mulVec, dotProduct, apply_eq_zero_of_degree_eq_zero (hW.nonneg i) hi]
  have h2 (i : V) : ((2 : ℝ) • g - normalizedLaplacian W *ᵥ g) i =
      s i * ((diagonal (degree W) + W) *ᵥ (diagonal s *ᵥ g)) i +
        (if 0 < degree W i then 0 else 2) * g i := by
    rw [← ofNat_mulVec, ← sub_mulVec, two_sub_normalizedLaplacian, add_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal, mulVec_diagonal]
  have hdw : (diagonal (degree W) + W) *ᵥ (diagonal s *ᵥ g) = 0 ↔
      ∀ ⦃i j⦄, (positiveGraph W).Adj i j → s i * g i + s j * g j = 0 := by
    rw [diagonal_degree_add_mulVec_eq_zero_iff hW hloop]
    simp only [mulVec_diagonal]
  have hpos (i : V) (hi : degree W i ≠ 0) : 0 < degree W i :=
    (degree_nonneg (hW.nonneg i)).lt_of_ne' hi
  rw [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply, eq_comm, ← sub_eq_zero,
    ← hdw]
  constructor
  · intro h
    have hz (i : V) (hi : degree W i = 0) : g i = 0 := by
      have := h2 i
      rw [h, hs0 i hi, hi, ite_eq_right (lt_irrefl 0)] at this
      simpa using this
    refine ⟨hz, funext fun i ↦ ?_⟩
    by_cases hi : degree W i = 0
    · exact hrow _ i hi
    · have := h2 i
      rw [h, ite_eq_left (hpos i hi)] at this
      simpa [hs i hi] using this.symm
  · rintro ⟨hz, h⟩
    funext i
    rw [h2 i, h]
    by_cases hi : degree W i = 0
    · simp [hz i hi]
    · simp [hpos i hi]

/-- **The multiplicity of the eigenvalue `2`.** For a weighted graph without loops, the eigenspace
of the normalized Laplacian for `2` has dimension the number of bipartite connected components of
the graph of positive weights with at least two vertices. Vertices of degree `0` are allowed;
they are isolated and count on neither side. -/
theorem finrank_eigenspace_two_normalizedLaplacian (hW : IsWeightedGraph W)
    (hloop : ∀ i, W i i = 0) :
    Module.finrank ℝ (Module.End.eigenspace (toLin' (normalizedLaplacian W)) 2) =
      Nat.card {c : (positiveGraph W).ConnectedComponent //
        c.supp.Nontrivial ∧ ((positiveGraph W).induce c.supp).IsBipartite} := by
  classical
  set G := positiveGraph W
  set s : V → ℝ := fun i ↦ (√(degree W i))⁻¹
  have hpos (i : V) (hi : degree W i ≠ 0) : 0 < √(degree W i) :=
    Real.sqrt_pos.2 ((degree_nonneg (hW.nonneg i)).lt_of_ne' hi)
  set r : G.ConnectedComponent → V := fun c ↦ c.nonempty_supp.some
  have hr (c : G.ConnectedComponent) : r c ∈ c.supp := c.nonempty_supp.some_mem
  have hmem := mem_eigenspace_two_normalizedLaplacian_iff hW hloop
  -- Evaluation of `g / √d` at one vertex of every nontrivial bipartite component.
  let F : Module.End.eigenspace (toLin' (normalizedLaplacian W)) 2 →ₗ[ℝ]
      ({c : G.ConnectedComponent // c.supp.Nontrivial ∧ (G.induce c.supp).IsBipartite} → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun c ↦ r c.val) ∘ₗ (diagonal s).mulVecLin ∘ₗ Submodule.subtype _
  have hF (g) (c) : F g c = s (r c.val) * g.val (r c.val) := by
    simp only [F, LinearMap.comp_apply, LinearMap.funLeft_apply, Submodule.subtype_apply,
      mulVecLin_apply, mulVec_diagonal]
  have hFi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg0
    obtain ⟨hz, hadj⟩ := (hmem g).1 g.property
    have hu : (fun i ↦ s i * g.val i) = 0 := by
      refine SimpleGraph.eq_zero_of_forall_adj_add_eq_zero_of_forall_isBipartite hadj
        (fun c _ ↦ hr c) fun c hc ↦ ?_
      by_cases hn : c.supp.Nontrivial
      · have := congrFun hg0 ⟨c, hn, hc⟩
        rwa [hF] at this
      · simp [hz _ (not_not.1 (mt (supp_nontrivial_iff_degree_ne_zero hW hloop (hr c)).2 hn))]
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : degree W i = 0
    · exact hz i hi
    · simpa [s, (hpos i hi).ne'] using congrFun hu i
  have hFs : Function.Surjective F := by
    intro a
    obtain ⟨u, hu, hua⟩ := G.exists_forall_adj_add_eq_zero_and_forall_apply_eq
      (fun c _ ↦ hr c) fun c ↦
        if h : c.supp.Nontrivial ∧ (G.induce c.supp).IsBipartite then a ⟨c, h⟩ else 0
    have hsu (i : V) (hi : degree W i ≠ 0) : s i * (√(degree W i) * u i) = u i := by
      rw [← mul_assoc, inv_mul_cancel₀ (hpos i hi).ne', one_mul]
    have hdeg {i j : V} (h : G.Adj i j) : degree W i ≠ 0 := fun hi ↦
      not_positiveGraph_adj_of_degree_eq_zero hW hi h
    refine ⟨⟨fun i ↦ √(degree W i) * u i, (hmem _).2 ⟨fun i hi ↦ by simp [hi],
      fun i j h ↦ ?_⟩⟩, funext fun c ↦ ?_⟩
    · rw [hsu i (hdeg h), hsu j (hdeg h.symm)]
      exact hu h
    · rw [hF, hsu _ ((supp_nontrivial_iff_degree_ne_zero hW hloop (hr _)).1 c.property.1),
        hua c.val c.property.2]
      exact dite_eq_left c.property
  rw [(LinearEquiv.ofBijective F ⟨hFi, hFs⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end TauCeti.WeightedGraph
