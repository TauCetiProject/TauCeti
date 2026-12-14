/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic

/-!
# Weight independence of the compactness property

Let `d₀ : E →ₗ.[𝕜] F` and `d₁ : F →ₗ.[𝕜] G` be partial linear maps between Hilbert spaces, with
`d₀` densely defined, `d₁` closed and `range d₀ ≤ ker d₁`. A **weight** on `F` is a bounded
operator `ε` with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some `c > 0`; when `ε` is self-adjoint, `⟪ε ·, ·⟫`
is an inner product on `F` equivalent to the given one, and the adjoint of `d₀` for it is
`d₀† ∘ ε`. The compactness property `LinearPMap.CompactProperty d₀ d₁ ε` with weight `ε` is the
compactness of `dom d₁ ∩ dom (d₀† ∘ ε)`, with its graph norm, in `F`.

This file proves that the compactness property does not depend on the weight
(`LinearPMap.compactProperty_iff_of_coercive`): it holds for one weight exactly when it holds for
any other, in particular for `ε = id` (`LinearPMap.compactProperty_iff_compactProperty_id`), where
the consequences of `TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic` apply:
closed ranges, Poincaré inequalities and a finite-dimensional harmonic space. Self-adjointness of
the weights is not needed. In Picard's proof of his compactness theorem for the `L²` de Rham
complex on a bounded Lipschitz domain, a bi-Lipschitz change of variables turns the codifferential
into a weighted one, and this result removes the weight.

The proof compares the decompositions `F = K ⊕ ker (d₀† ∘ ε)` for the two weights, where
`K = closure (range d₀)` lies in `ker d₁` and `ker (d₀† ∘ ε)` is the preimage of `Kᗮ` under `ε`.
Each decomposition is Lax–Milgram for the compression of the weight to `K`
(`ContinuousLinearMap.exists_mem_sub_mem_orthogonal_of_coercive`). The component of a bounded
sequence in `ker (d₀† ∘ ε')` differs by an element of `K` from a sequence bounded in the graph norm
of weight `ε`, and determines it continuously; the component in `K` is the solution of a
Lax–Milgram problem whose data are again bounded in that graph norm.

## Main results

* `LinearPMap.CompactProperty.of_coercive`: the compactness property passes from one weight to
  another.
* `LinearPMap.compactProperty_iff_of_coercive` and
  `LinearPMap.compactProperty_iff_compactProperty_id`: the compactness property is independent of
  the weight.

## References

* R. Picard, *An elementary proof for a compact imbedding result in generalized electromagnetic
  theory*, Math. Z. 187 (1984), 151–164, Lemma 2.
* Z. Lim, T. Sprekeler, M. Waurick, *Revisiting Picard's proof of the Picard–Weber–Weck selection
  theorem*, arXiv:2608.31054, Theorem 2.11.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G} {ε ε' : F →L[𝕜] F}

/-- A vector `q` differing from a vector `p` of the domain of `f` by an element of `ker f` lies in
the domain, with the same value. -/
private theorem exists_apply_eq_of_sub_mem_ker {H : Type*} [AddCommGroup H] [Module 𝕜 H]
    {f : F →ₗ.[𝕜] H} {p q : F} (hp : p ∈ f.domain) (h : p - q ∈ f.ker) :
    ∃ hq : q ∈ f.domain, f ⟨q, hq⟩ = f ⟨p, hp⟩ := by
  have hq : q ∈ f.domain := by simpa using f.domain.sub_mem hp (f.ker_le_domain h)
  exact ⟨hq, ((sub_mem_ker_iff (x := ⟨p, hp⟩) (y := ⟨q, hq⟩)).1 h).symm⟩

variable {K : Submodule 𝕜 F}

/-- **The decomposition for a weight `N`.** For `K ≤ ker d₁`, every `u ∈ dom d₁` splits as
`u = x + (u - x)` with `x ∈ K` bounded by `‖N‖ ‖u‖ / c`, `N (u - x)` orthogonal to `K`, and
`d₁ (u - x) = d₁ u`. -/
private theorem exists_mem_sub_mem_orthogonal_apply_eq [CompleteSpace K] (hKker : K ≤ d₁.ker)
    {N : F →L[𝕜] F} {c : ℝ} (hc : 0 < c) (hN : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) {u : F}
    (hu : u ∈ d₁.domain) {B : ℝ} (hB : ‖u‖ ≤ B) :
    ∃ x ∈ K, ‖x‖ ≤ ‖N‖ * B / c ∧ N (u - x) ∈ Kᗮ ∧
      ∃ h : u - x ∈ d₁.domain, d₁ ⟨u - x, h⟩ = d₁ ⟨u, hu⟩ := by
  obtain ⟨x, hxK, hxo⟩ := N.exists_mem_sub_mem_orthogonal_of_coercive K hc hN (N u)
  refine ⟨x, hxK, (N.norm_le_of_coercive_of_sub_mem_orthogonal hc hN hxK hxo).trans ?_, ?_,
    exists_apply_eq_of_sub_mem_ker hu ?_⟩
  · gcongr
  · rw [_root_.map_sub, ← neg_sub]
    exact Kᗮ.neg_mem hxo
  · rw [sub_sub_cancel]
    exact hKker hxK

/-- The component of the decomposition for the weight `ε'` outside `K`: under the compactness
property with weight `ε`, a sequence `y` of `dom d₁` with `ε' y ⟂ K`, bounded together with
`d₁ y`, has a convergent subsequence. -/
private theorem exists_tendsto_subseq_of_mem_orthogonal [CompleteSpace K]
    (h : CompactProperty d₀ d₁ ε) (hKker : K ≤ d₁.ker) (hKo : Kᗮ = d₀†.ker) {c c' : ℝ}
    (hc : 0 < c) (hε : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜) (hc' : 0 < c')
    (hε' : ∀ z, c' * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) {B : ℝ} {y : ℕ → F}
    (hy : ∀ i, y i ∈ d₁.domain) (hyo : ∀ i, ε' (y i) ∈ Kᗮ) (hB₀ : ∀ i, ‖y i‖ ≤ B)
    (hB₁ : ∀ i, ‖d₁ ⟨y i, hy i⟩‖ ≤ B) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 a) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hB₀ 0)
  -- Split `y = a + (y - a)` with `a ∈ K` and `ε (y - a) ⟂ K`, so that `y - a` is bounded in the
  -- graph norm of weight `ε`, where `d₀† (ε (y - a)) = 0`.
  choose a haK ha hao hb₁ hd using fun i ↦
    exists_mem_sub_mem_orthogonal_apply_eq hKker hc hε (hy i) (hB₀ i)
  have hbo : ∀ i, ε (y i - a i) ∈ d₀†.ker := fun i ↦ hKo ▸ hao i
  have hb₀ : ∀ i, ε (y i - a i) ∈ d₀†.domain := fun i ↦ d₀†.ker_le_domain (hbo i)
  have hBM : B ≤ B + ‖ε‖ * B / c := le_add_of_nonneg_right (by positivity)
  obtain ⟨b₀, φ, hφ, hb⟩ := h.exists_tendsto_subseq hb₁ hb₀
    (fun i ↦ (norm_sub_le _ _).trans (add_le_add (hB₀ i) (ha i)))
    (fun i ↦ by
      rw [hd i]
      exact (hB₁ i).trans hBM)
    (fun i ↦ by
      rw [(coe_mem_ker_iff (x := ⟨_, hb₀ i⟩)).1 (hbo i), norm_zero]
      exact hB.trans hBM)
  -- `-a ∈ K` solves `ε' (-a) - ε' (y - a) = -ε' y ⟂ K`, so it converges with `y - a`.
  have hao' : ∀ i, ε' (-a i) - ε' (y i - a i) ∈ Kᗮ := fun i ↦ by
    have : ε' (-a i) - ε' (y i - a i) = -ε' (y i) := by
      rw [_root_.map_neg, _root_.map_sub]
      abel
    rw [this]
    exact Kᗮ.neg_mem (hyo i)
  obtain ⟨a₀, ha₀K, ha₀o⟩ := ε'.exists_mem_sub_mem_orthogonal_of_coercive K hc' hε' (ε' b₀)
  have ha₀ := ε'.tendsto_of_coercive_of_sub_mem_orthogonal hc' hε' (x := fun i ↦ -a (φ i))
    (fun i ↦ K.neg_mem (haK _)) (fun i ↦ hao' _) ha₀K ha₀o ((ε'.continuous.tendsto b₀).comp hb)
  exact ⟨b₀ - a₀, φ, hφ, (hb.sub ha₀).congr fun i ↦ by simp⟩

/-- The component of the decomposition for the weight `ε'` in `K`: under the compactness property
with weight `ε`, a sequence `x` of `K` with `ε' x ∈ dom d₀†`, bounded together with `d₀† (ε' x)`,
has a convergent subsequence. -/
private theorem exists_tendsto_subseq_of_mem [CompleteSpace K] (h : CompactProperty d₀ d₁ ε)
    (hKker : K ≤ d₁.ker) (hKo : Kᗮ = d₀†.ker) {c c' : ℝ} (hc : 0 < c)
    (hε : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜) (hc' : 0 < c')
    (hε' : ∀ z, c' * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) {B : ℝ} {x : ℕ → F}
    (hxK : ∀ i, x i ∈ K) (hx₀ : ∀ i, ε' (x i) ∈ d₀†.domain) (hB₀ : ∀ i, ‖x i‖ ≤ B)
    (hB₂ : ∀ i, ‖d₀† ⟨ε' (x i), hx₀ i⟩‖ ≤ B) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hB₀ 0)
  -- Solve for `z ∈ K` with `ε z - ε' x ⟂ K`: then `d₁ z = 0` and `d₀† (ε z) = d₀† (ε' x)`, so `z`
  -- is bounded in the graph norm of weight `ε`.
  choose z hzK hzo using fun i ↦ ε.exists_mem_sub_mem_orthogonal_of_coercive K hc hε (ε' (x i))
  have hzo' : ∀ i, ε' (x i) - ε (z i) ∈ Kᗮ := fun i ↦ by
    rw [← neg_sub]
    exact Kᗮ.neg_mem (hzo i)
  have hz₁ : ∀ i, z i ∈ d₁.domain := fun i ↦ d₁.ker_le_domain (hKker (hzK i))
  choose hz₀ hzd using fun i ↦ exists_apply_eq_of_sub_mem_ker (hx₀ i) (hKo ▸ hzo' i)
  have hzB : ∀ i, ‖z i‖ ≤ ‖ε'‖ * B / c := fun i ↦
    (ε.norm_le_of_coercive_of_sub_mem_orthogonal hc hε (hzK i) (hzo i)).trans <| by
      gcongr
      exact hB₀ i
  have hBM : B ≤ max (‖ε'‖ * B / c) B := le_max_right _ _
  obtain ⟨z₀, φ, hφ, hz⟩ := h.exists_tendsto_subseq hz₁ hz₀
    (fun i ↦ (hzB i).trans (le_max_left _ _))
    (fun i ↦ by
      rw [(coe_mem_ker_iff (x := ⟨_, hz₁ i⟩)).1 (hKker (hzK i)), norm_zero]
      exact hB.trans hBM)
    (fun i ↦ by
      rw [hzd i]
      exact (hB₂ i).trans hBM)
  -- `x ∈ K` solves `ε' x - ε z ⟂ K`, so it converges with `z`.
  obtain ⟨x₀, hx₀K, hx₀o⟩ := ε'.exists_mem_sub_mem_orthogonal_of_coercive K hc' hε' (ε z₀)
  exact ⟨x₀, φ, hφ, ε'.tendsto_of_coercive_of_sub_mem_orthogonal hc' hε' (x := x ∘ φ)
    (fun i ↦ hxK _) (fun i ↦ hzo' _) hx₀K hx₀o ((ε.continuous.tendsto z₀).comp hz)⟩

/-- **The compactness property passes between weights.** Let `d₀` be densely defined, `d₁`
closed and `range d₀ ≤ ker d₁`. If the pair has the compactness property with a weight `ε`, it
has it with every weight `ε'`; both weights are bounded with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some
`c > 0`. -/
theorem CompactProperty.of_coercive [CompleteSpace F] (h : CompactProperty d₀ d₁ ε)
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hε : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜)
    (hε' : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) : CompactProperty d₀ d₁ ε' := by
  obtain ⟨c, hc, hcε⟩ := hε
  obtain ⟨c', hc', hcε'⟩ := hε'
  set K := (LinearMap.range d₀.toFun).topologicalClosure
  have hKker : K ≤ d₁.ker := topologicalClosure_range_le_ker hc₁ hcomplex
  have hKo : Kᗮ = d₀†.ker := by
    rw [Submodule.orthogonal_closure, orthogonal_range_eq_ker_adjoint hd₀]
  refine (compactProperty_iff_tendsto_subseq d₀ d₁ ε').2 fun u hu hu₀ hb ↦ ?_
  -- Split `u = x + (u - x)` with `x ∈ K` and `ε' (u - x) ⟂ K`.
  choose x hxK hx hyo hy₁ hd using fun i ↦
    exists_mem_sub_mem_orthogonal_apply_eq hKker hc' hcε' (hu i) (hb i).1
  choose hx₀ hxd using fun i ↦ exists_apply_eq_of_sub_mem_ker (hu₀ i) (q := ε' (x i))
    (by rw [← _root_.map_sub, ← hKo]; exact hyo i)
  have hC : 0 ≤ ‖ε'‖ * 1 / c' := by positivity
  obtain ⟨y₀, φ, hφ, hy⟩ := exists_tendsto_subseq_of_mem_orthogonal h hKker hKo hc hcε hc' hcε'
    hy₁ hyo (fun i ↦ (norm_sub_le _ _).trans (add_le_add (hb i).1 (hx i))) fun i ↦ by
      rw [hd i]
      exact (hb i).2.1.trans (le_add_of_nonneg_right hC)
  obtain ⟨x₀, ψ, hψ, hxlim⟩ := exists_tendsto_subseq_of_mem h hKker hKo hc hcε hc' hcε'
    (x := fun i ↦ x (φ i)) (fun i ↦ hxK _) (fun i ↦ hx₀ _)
    (fun i ↦ (hx _).trans (le_add_of_nonneg_right zero_le_one)) fun i ↦ by
      rw [hxd]
      exact (hb _).2.2.trans (le_add_of_nonneg_left hC)
  exact ⟨x₀ + y₀, φ ∘ ψ, hφ.comp hψ, (hxlim.add (hy.comp hψ.tendsto_atTop)).congr fun i ↦ by
    simp⟩

/-- **Weight independence of the compactness property.** For `d₀` densely defined, `d₁` closed
and `range d₀ ≤ ker d₁`, the compactness property holds with a weight `ε` if and only if it holds
with a weight `ε'`, where both weights are bounded with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some
`c > 0`. -/
theorem compactProperty_iff_of_coercive [CompleteSpace F] (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hε : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜)
    (hε' : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) :
    CompactProperty d₀ d₁ ε ↔ CompactProperty d₀ d₁ ε' :=
  ⟨fun h ↦ h.of_coercive hd₀ hc₁ hcomplex hε hε', fun h ↦ h.of_coercive hd₀ hc₁ hcomplex hε' hε⟩

/-- **The compactness property with a weight is the unweighted one.** For `d₀` densely defined,
`d₁` closed and `range d₀ ≤ ker d₁`, the compactness property holds with a weight `ε`, bounded
with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some `c > 0`, if and only if it holds with `ε = id`. -/
theorem compactProperty_iff_compactProperty_id [CompleteSpace F]
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hε : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜) :
    CompactProperty d₀ d₁ ε ↔ CompactProperty d₀ d₁ (ContinuousLinearMap.id 𝕜 F) :=
  compactProperty_iff_of_coercive hd₀ hc₁ hcomplex hε
    ⟨1, one_pos, ContinuousLinearMap.one_mul_norm_sq_le_re_inner_one_apply⟩

end LinearPMap
