/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.RingTheory.Idempotented.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport

/-!
# The Hecke algebra is idempotented

Let `G` be a Hausdorff topological group and `A` a commutative semiring such that `G` has a
cofinal family of compact open subgroups of pro-order invertible in `A`
(`TauCeti.HasCofinalUnitProOrder A G`), and let `μ` be an `A`-valued Haar measure giving one
compact open subgroup a unit volume. Then the Hecke algebra `H(G, A)` is idempotented
(`TauCeti.HeckeAlgebra.isIdempotented`): every test function is bi-invariant under a small compact
open subgroup, and the normalized indicator `e_K = μ(K)⁻¹ 1_K` of a small enough compact open
subgroup `K` of invertible pro-order is a two-sided local unit for any finite set of them
(`TauCeti.HeckeAlgebra.exists_normalizedIndicator_forall_mul_eq_self`).

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, p. 12.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Proposition 1, p. 35.
-/

public section

namespace TauCeti.HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {μ : HaarMeasureWithValues A G}

/-- **The normalized indicators are two-sided local units of the Hecke algebra.** If `G` has a
cofinal family of compact open subgroups of invertible pro-order in `A` and `μ` gives a compact open
subgroup an invertible volume, then finitely many elements of `H(G, A)` are fixed on both sides by
the normalized indicator of a common compact open subgroup. -/
theorem exists_normalizedIndicator_forall_mul_eq_self (hG : HasCofinalUnitProOrder A G)
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))
    (s : Finset (HeckeAlgebra μ)) :
    ∃ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (h : IsUnit (μ (K.toCompactOpens hK))),
      ∀ f ∈ s, normalizedIndicator μ K hK h * f = f ∧ f * normalizedIndicator μ K hK h = f := by
  have := hG.nonarchimedeanGroup
  have := hG.locallyCompactSpace
  have hinv (f : HeckeAlgebra μ) : ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ x,
      f.toCompactlySupported.val (u * x) = f.toCompactlySupported.val x ∧
        f.toCompactlySupported.val (x * u) = f.toCompactlySupported.val x := by
    obtain ⟨U, -, hU⟩ := LocallyConstant.exists_isCompact_openSubgroup_forall_mul_eq
      (LocallyConstant.mem_compactlySupported.1 f.toCompactlySupported.property)
    exact ⟨U, hU⟩
  choose U hU using hinv
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le (s.inf U)
  have hunit := μ.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀ hKc hKu
  have key (f) (hf : f ∈ s) (g) (hg : g ∈ K) := hU f g
    (le_iff_mem_imp_mem.1 (Finset.inf_le (f := U) hf) (hK hg))
  exact ⟨K, hKc, hunit, fun f hf ↦
    ⟨(normalizedIndicator_mul_eq_iff hunit f).2 fun g hg x ↦ (key f hf g hg x).1,
      (mul_normalizedIndicator_eq_iff hunit f).2 fun g hg x ↦ (key f hf g hg x).2⟩⟩

/-- **The Hecke algebra is idempotented.** If `G` has a cofinal family of compact open subgroups
of invertible pro-order in `A` and `μ` gives a compact open subgroup a unit volume, then every
finite subset of `H(G, A)` has an idempotent two-sided local unit. -/
theorem isIdempotented (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    IsIdempotented (HeckeAlgebra μ) :=
  ⟨fun s ↦ have ⟨_, _, h, hs⟩ := exists_normalizedIndicator_forall_mul_eq_self hG hU₀ h₀ s
    ⟨_, isIdempotentElem_normalizedIndicator h, hs⟩⟩

end TauCeti.HeckeAlgebra
