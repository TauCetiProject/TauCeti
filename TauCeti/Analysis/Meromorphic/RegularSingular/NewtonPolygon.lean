/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon.CyclicBasis
public import TauCeti.Analysis.Meromorphic.RegularSingular
public import TauCeti.Analysis.Meromorphic.Rescale

/-!
# From slope zero to regular singularity for meromorphic germs

The order of a meromorphic germ defines a shift-invariant real additive valuation.
If the Newton face at zero has full width, the cyclic basis spans a full invariant
lattice over the holomorphic stalk. This proves regular singularity without a
restriction on the absolute value of the dilation factor.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang,
  [Local analytic classification of q-difference equations](https://arxiv.org/abs/0903.0853),
  §2.2.2 (slope zero and Fuchsian modules).
* M. van der Put and M. Reversat,
  [Galois theory of q-difference equations](https://arxiv.org/abs/math/0507098),
  §1.2 (the invariant lattice characterization).

Here the cyclic basis and determinant give the lattice directly, without passing
to a constant system or requiring a contracting dilation.
-/

public noncomputable section

open CategoryTheory Module Multiplicative
open scoped ChangeOfRings ModuleCat.Algebra Manifold

namespace TauCeti

local notation "K" => meromorphicGerms ℂ 0

namespace FrobeniusModuleCat

open holomorphicStructureSheaf

/-- Full multiplicity at slope zero implies regular singularity for a cyclic
meromorphic difference module. -/
theorem isRegularSingular_of_slopeMultiplicity_zero_eq (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
      {n : ℕ} {x : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n x),
      M.slopeMultiplicity (meromorphicGerms.orderValuation q)
        (hasCyclicPresentation_of_isCyclicVector h) 0 = n → M.IsRegularSingular := by
  let _ := meromorphicGerms.rescaleAction q
  intro M n x h hm
  let O := (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)
  have hr (z : K) (hz : 0 ≤ (meromorphicGerms.orderValuation q).val z) :
      z ∈ (algebraMap O K).range := by
    rw [algebraMap_meromorphicGerms]
    apply mem_range_toMeromorphicGerms_iff_order_nonneg.mpr
    exact (meromorphicGerms.orderValuation_nonneg_iff q z).mp hz
  refine hasInvariantLattice_iff.mpr ⟨Submodule.span O (Set.range h.basis), inferInstance, ?_⟩
  have hi := invariant_span_of_slopeMultiplicity_zero_eq (meromorphicGerms.orderValuation q)
    (M := M) h hr hm
  -- Both presentations of the dilation have the same forward map. Compare their
  -- inverses on images of Frobenius, which exhaust the module.
  refine ⟨hi.1, fun z hz ↦ ?_⟩
  obtain ⟨y, hy⟩ :=
    (frobeniusEquiv (σ := (meromorphicGerms.rescale q).toRingEquiv) M).surjective z
  let τ := (meromorphicGerms.rescale q).toRingEquiv
  rw [frobeniusEquiv_apply (σ := τ) M y] at hy
  subst z
  rw [frobeniusEquiv_symm_frobenius (σ := τ) M y]
  let σ := MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
  exact Set.mem_of_eq_of_mem (frobeniusEquiv_symm_frobenius (σ := σ) M y).symm (hi.2 hz)

end FrobeniusModuleCat
end TauCeti
