/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WeakParameter.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Composition

/-!
# Composition of weakly parametric pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, `n ≥ 1`, let `E`, `F` and `G` be smooth complex vector
bundles over `M`, and let `R` be an open set of reciprocal spectral parameters `r = 1 / λ`. This
file shows that weakly parametric pseudodifferential operators between bundles
(`TauCeti.sectionWeakParameterPseudodifferentialOperators`) compose: if the fibres of `F` have
finite dimension and the families `(P(r)) : Γ(F) → Γ(G)` and `(Q(r)) : Γ(E) → Γ(F)` have frequency
orders `m'` and `m` and the same anisotropy `d`, then `(P(r) ∘ Q(r))` has frequency order `m' + m`
and anisotropy `d` (`TauCeti.comp_mem_sectionWeakParameterPseudodifferentialOperators`).

For a system of operators this is what makes the construction of the resolvent possible. Let `P` be
a classical operator of order `d` on the sections of `E` whose principal symbol is symmetric and
positive definite, and let `R` lie in a sector `Re r ≤ c ‖r‖` with `c < 1`, on which `1 - r P` is
parameter-elliptic. The patched right parametrices `G(r)` of `1 - r P` have frequency order `0`,
and `r G(r)` has frequency order `-d`
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix_mem`,
`TauCeti.smul_sectionPatchedExpansionRightNormalizedResolventParametrix_mem`). So the error
`G(r) - r P G(r) - 1` has frequency order `0` uniformly in `r`, also when `R` is unbounded and
`r P` alone is not uniformly bounded in the calculus
(`TauCeti.sub_smul_comp_sub_id_mem_sectionWeakParameterPseudodifferentialOperators`). Likewise the
powers `(r G(r)) ^ k`, which approximate those of the resolvent up to sign, have frequency order
`-k d` (`TauCeti.pow_mem_sectionWeakParameterPseudodifferentialOperators`).

## The proof

Let `K` be a compact set. Since the family `(Q(r))` is uniformly properly supported, all the
`Q(r)` send the sections supported in `K` to sections supported in one compact set `K'`. Over `K'`,
these expand in finitely many cut-off frames `gᵢ tᵢ⁻¹ bⱼ` of `F` with `∑ᵢ gᵢ² = 1`. So on functions
supported in `K` an entry of `P(r) ∘ Q(r)` is a finite sum of compositions of an entry of `P(r)`
with an entry of `Q(r)`, for frames which do not depend on `r`
(`TauCeti.IsSectionUniformlyProperlySupported.exists_sectionEntry_comp_apply_eq_sum`), and these
compositions have frequency order `m' + m` by the scalar theorem
(`TauCeti.comp_mem_weakParameterPseudodifferentialOperators`). Agreement on the functions supported
in compact sets is enough
(`TauCeti.mem_weakParameterPseudodifferentialOperators_iff_forall_isCompact`).

As in the scalar case, the class is not closed under composition in dimension `0`, where the
definition does not control how the operators depend on `r` between different points. So the results
of this file assume `n ≠ 0`.

## Main results

* `TauCeti.comp_mem_sectionWeakParameterPseudodifferentialOperators`: the composition of weakly
  parametric pseudodifferential operators of frequency orders `m'` and `m` between bundles has
  frequency order `m' + m`.
* `TauCeti.comp_mem_sectionWeakParameterPseudodifferentialOperators_of_forall_mem_left`,
  `TauCeti.comp_mem_sectionWeakParameterPseudodifferentialOperators_of_forall_mem_right`: the
  families of every frequency order absorb composition on either side.
* `smul_comp_sub_smul_comp_smul_comp_mem_sectionWeakParameterPseudodifferentialOperators` (namespace
  `TauCeti`): inserting a function `X` between `f P(r)` and `Q(r)`, equal to `1` near the support of
  `f`, changes the composition by a family of every frequency order.
* `TauCeti.pow_mem_sectionWeakParameterPseudodifferentialOperators`: the powers `P(r) ^ k` have
  frequency order `k m`.
* `TauCeti.sub_smul_comp_sub_id_mem_sectionWeakParameterPseudodifferentialOperators`: the error of
  an approximate right inverse `G(r)` of `1 - r P(r)` belongs to the class.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.8
  and Definition 18.1.32 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {R : Opens ℂ} {d m m' : ℝ}

section Comp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {P : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Composition of weakly parametric pseudodifferential operators between bundles.** On a
manifold of positive dimension, let the middle bundle `F` have finite-dimensional fibre, let
`P(r) : Γ(F) → Γ(G)` be a weakly parametric pseudodifferential operator of frequency order `m'` and
`Q(r) : Γ(E) → Γ(F)` one of frequency order `m`, both of anisotropy `d`. Then `(P(r) ∘ Q(r))` is one
of frequency order `m' + m` and anisotropy `d`. In dimension `0` this is false already for the
operators on functions (`TauCeti.comp_mem_weakParameterPseudodifferentialOperators`). -/
theorem comp_mem_sectionWeakParameterPseudodifferentialOperators
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m')
    (hQ : Q ∈ sectionWeakParameterPseudodifferentialOperators R d m) :
    (fun r ↦ P r ∘ₗ Q r) ∈ sectionWeakParameterPseudodifferentialOperators R d (m' + m) := by
  obtain ⟨hPs, hP⟩ := mem_sectionWeakParameterPseudodifferentialOperators_iff.1 hP
  obtain ⟨hQs, hQ⟩ := mem_sectionWeakParameterPseudodifferentialOperators_iff.1 hQ
  refine mem_sectionWeakParameterPseudodifferentialOperators_iff.2 ⟨hPs.comp hQs,
    fun t _ ψ hψ v t' _ χ hχ ℓ ↦ mem_weakParameterPseudodifferentialOperators_iff_forall_isCompact.2
      ⟨(hPs.comp hQs).sectionEntry t ψ hψ v t' χ hχ ℓ, fun K hK ↦ ?_⟩⟩
  -- On functions supported in `K` the entry is a finite sum of compositions of entries, in frames
  -- which do not depend on `r`.
  obtain ⟨ι, _, c, g, hg, h⟩ :=
    hQs.exists_sectionEntry_comp_apply_eq_sum (U := U) (G := G) hK
  refine ⟨∑ i, ∑ j, _, sum_mem fun i _ ↦ sum_mem fun j _ ↦
    comp_mem_weakParameterPseudodifferentialOperators
      (hP (trivializationAt W F (c i)) (g i) (hg i) (Module.finBasis ℂ W j) t' χ hχ ℓ)
      (hQ t ψ hψ v (trivializationAt W F (c i)) (g i) (hg i)
        ((Module.finBasis ℂ W).coord j).toContinuousLinearMap), fun r f hf ↦ ?_⟩
  simp only [h r (P r) t ψ hψ v t' χ hχ ℓ f hf, Finset.sum_apply]

/-- **Families of every frequency order absorb composition on the right.** If `P` has every
frequency order and `Q` has some frequency order `m`, then `(P(r) ∘ Q(r))` has every frequency
order. -/
theorem comp_mem_sectionWeakParameterPseudodifferentialOperators_of_forall_mem_left
    (hP : ∀ k, P ∈ sectionWeakParameterPseudodifferentialOperators R d k)
    (hQ : Q ∈ sectionWeakParameterPseudodifferentialOperators R d m) (k : ℝ) :
    (fun r ↦ P r ∘ₗ Q r) ∈ sectionWeakParameterPseudodifferentialOperators R d k :=
  sub_add_cancel k m ▸ comp_mem_sectionWeakParameterPseudodifferentialOperators (hP (k - m)) hQ

/-- **Families of every frequency order absorb composition on the left.** If `P` has some
frequency order `m'` and `Q` has every frequency order, then `(P(r) ∘ Q(r))` has every frequency
order. -/
theorem comp_mem_sectionWeakParameterPseudodifferentialOperators_of_forall_mem_right
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m')
    (hQ : ∀ k, Q ∈ sectionWeakParameterPseudodifferentialOperators R d k) (k : ℝ) :
    (fun r ↦ P r ∘ₗ Q r) ∈ sectionWeakParameterPseudodifferentialOperators R d k :=
  add_sub_cancel m' k ▸ comp_mem_sectionWeakParameterPseudodifferentialOperators hP (hQ (k - m'))

/-- **Localizing a composition.** If `X` is a smooth function such that the supports of `f` and
`1 - X` are disjoint, that is, `X = 1` near the support of `f`, then `f P(r) Q(r)` and
`f P(r) X Q(r)` differ by a family of every frequency order: their difference is
`f P(r) (1 - X) Q(r)`, and `f P(r) (1 - X)` has every frequency order by uniform pseudolocality. -/
theorem smul_comp_sub_smul_comp_smul_comp_mem_sectionWeakParameterPseudodifferentialOperators
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m')
    (hQ : Q ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    {f X : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfX : Disjoint (tsupport f) (tsupport ⇑(1 - X))) (k : ℝ) :
    (fun r ↦ f • (P r ∘ₗ Q r) - f • (P r ∘ₗ (X • Q r))) ∈
      sectionWeakParameterPseudodifferentialOperators R d k := by
  convert comp_mem_sectionWeakParameterPseudodifferentialOperators_of_forall_mem_left
    (smul_comp_smul_mem_sectionWeakParameterPseudodifferentialOperators hP hfX) hQ k using 2 with r
  refine LinearMap.ext fun s ↦ ?_
  simp [sub_smul, smul_sub]

end Comp

/-- **Powers of weakly parametric pseudodifferential operators on a bundle.** If `P` is a weakly
parametric pseudodifferential operator of frequency order `m` on the sections of a bundle with
finite-dimensional fibre, then `(P(r) ^ k)` is one of frequency order `k m`, with the same
anisotropy. -/
theorem pow_mem_sectionWeakParameterPseudodifferentialOperators [FiniteDimensional ℂ V]
    {P : R → Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m) (k : ℕ) :
    P ^ k ∈ sectionWeakParameterPseudodifferentialOperators R d (k * m) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    simp only [Pi.one_def, Module.End.one_eq_id]
    exact const_mem_sectionWeakParameterPseudodifferentialOperators
      id_mem_sectionClassicalPseudodifferentialOperators
  | succ k ih =>
    rw [pow_succ', Nat.cast_succ, add_one_mul, add_comm]
    simp only [Pi.mul_def, Module.End.mul_eq_comp]
    exact comp_mem_sectionWeakParameterPseudodifferentialOperators hP ih

/-- **The error of an approximate resolvent on a bundle belongs to the calculus.** Let `P` be a
weakly parametric pseudodifferential operator of frequency order `m` on the sections of a bundle
with finite-dimensional fibre, such as a classical operator of order `m`, and let `G` have frequency
order `0` and `r G(r)` frequency order `-m`, as for the parametrices of `1 - r P` when `m = d`. Then
the error `G(r) - r P(r) G(r) - 1` of `G(r)` as a right inverse of `1 - r P(r)` has frequency order
`0`. The factor `r` is absorbed by `G(r)`, so this holds also when the set of parameters is
unbounded. -/
theorem sub_smul_comp_sub_id_mem_sectionWeakParameterPseudodifferentialOperators
    [FiniteDimensional ℂ V]
    {P G : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    (hG : G ∈ sectionWeakParameterPseudodifferentialOperators R d 0)
    (hrG : (fun r : R ↦ (r : ℂ) • G r) ∈
      sectionWeakParameterPseudodifferentialOperators R d (-m)) :
    (fun r : R ↦ G r - (r : ℂ) • P r ∘ₗ G r - LinearMap.id) ∈
      sectionWeakParameterPseudodifferentialOperators R d 0 := by
  have hPG := comp_mem_sectionWeakParameterPseudodifferentialOperators hP hrG
  simp only [LinearMap.comp_smul, add_neg_cancel] at hPG
  exact sub_mem (sub_mem hG hPG) (const_mem_sectionWeakParameterPseudodifferentialOperators
    id_mem_sectionClassicalPseudodifferentialOperators)

end TauCeti
