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
subgroup `K` of invertible pro-order is a two-sided local unit for any finite set of them.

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

/-- **The Hecke algebra is idempotented.** If `G` has a cofinal family of compact open subgroups
of invertible pro-order in `A` and `μ` gives a compact open subgroup a unit volume, then every
finite subset of `H(G, A)` has an idempotent two-sided local unit. -/
theorem isIdempotented (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    IsIdempotented (HeckeAlgebra μ) := by
  -- `hG` makes `G` nonarchimedean, and the compact neighbourhood `U₀` of `1` makes it locally
  -- compact.
  have : NonarchimedeanGroup G :=
    { is_nonarchimedean := fun s hs ↦ (hG.exists_openSubgroup_subset hs).imp fun _ h ↦ h.2.2 }
  have := hU₀.locallyCompactSpace_of_mem_nhds_of_group (U₀.isOpen.mem_nhds U₀.one_mem)
  refine ⟨fun s ↦ ?_⟩
  have hinv (f : HeckeAlgebra μ) : ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ x,
      f.toCompactlySupported.val (u * x) = f.toCompactlySupported.val x ∧
        f.toCompactlySupported.val (x * u) = f.toCompactlySupported.val x := by
    obtain ⟨U, -, hU⟩ := LocallyConstant.exists_isCompact_openSubgroup_forall_mul_eq
      (LocallyConstant.mem_compactlySupported.1 f.toCompactlySupported.property)
    exact ⟨U, hU⟩
  choose U hU using hinv
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le (s.inf U)
  have hunit := μ.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀ hKc hKu
  refine ⟨normalizedIndicator μ K hKc hunit, isIdempotentElem_normalizedIndicator hunit,
    fun f hf ↦ ⟨(normalizedIndicator_mul_eq_iff hunit f).2 fun g hg x ↦ ?_,
      (mul_normalizedIndicator_eq_iff hunit f).2 fun g hg x ↦ ?_⟩⟩
  · exact (hU f g (IsConcreteLE.le_iff.1 (Finset.inf_le (f := U) hf) (hK hg)) x).1
  · exact (hU f g (IsConcreteLE.le_iff.1 (Finset.inf_le (f := U) hf) (hK hg)) x).2

end TauCeti.HeckeAlgebra
