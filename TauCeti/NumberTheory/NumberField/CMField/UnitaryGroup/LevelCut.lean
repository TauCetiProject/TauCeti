/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.LevelCut
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Cutting a level at one finite place

For a compact open subgroup `K` of the finite adelic unitary group and an open local
subgroup `J` at `w`, impose the additional condition `g_w ∈ J` by intersecting `K` with the
preimage of `J`. Removing the components on a conjugation-stable set `S` containing `w`
then changes the test function at this cut level into the original test function restricted
to `g_w ∈ J`, provided the removed components of its support belong to `K`.

The removal uses the existing `cut` along `Sᶜ`; the usual application takes
`S = {w, conjPlace w}`. No injectivity on group-algebra supports is required, so coincident
images of distinct supported elements are combined correctly. This identity is used to
compare traces after imposing an auxiliary local level.

## Attribution

The statement follows `New.convIndicator_mapDomain_offPlace` in
`src/Lib/Adelic/TraceFormula/OffPlace.lean` of [ShortProof], grh-lean
(https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0). The proofs use the existing adelic
cut homomorphisms and the abstract convolution-indicator identity.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField MonoidAlgebra
open scoped NumberField.AdeleRing

open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace OpenSubgroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Removing a place cuts the test function at the auxiliary level.** Remove the components
on a conjugation-stable set `S` containing `w` from every group element occurring in `a`.
If these removed components lie in `K`, the test function at `K ∩ proj_w⁻¹(J)` is the
test function at `K` restricted to `g_w ∈ J`. One may take `S = {w, conjPlace w}`,
also when `w` is fixed by conjugation. -/
theorem convIndicator_mapDomain_cut_compl {R : Type*} [Semiring R]
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    (w : HeightOneSpectrum (𝓞 E)) (J : OpenSubgroup (GL ι (w.adicCompletion E)))
    (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) (hw : w ∈ S)
    (a : R[finiteAdelicUnitaryGroup E ι])
    (ha : ∀ b ∈ a.coeff.support, cut E ι S hS b ∈ K) :
    ⇑(convIndicator R (K ⊓ J.comap (proj E ι w) (continuous_proj w))
      (hK.inter_right (J.comap (proj E ι w) (continuous_proj w)).isClosed)
      (MonoidAlgebra.mapDomain (cut E ι Sᶜ
        (by rw [Set.preimage_compl, hS])) a) : LocallyConstant _ R) =
      ((proj E ι w) ⁻¹' (J : Set (GL ι (w.adicCompletion E)))).indicator
        (convIndicator R K hK a : LocallyConstant _ R) := by
  have hSc : conjPlace ⁻¹' (Sᶜ : Set (HeightOneSpectrum (𝓞 E))) =
      Sᶜ := by rw [Set.preimage_compl, hS]
  -- The cut level is the existing intersection/preimage construction on open subgroups.
  apply convIndicator_mapDomain_eq_indicator K _ hK
    (hK.inter_right (J.comap (proj E ι w) (continuous_proj w)).isClosed)
    (proj E ι w) J (by simp only [toSubgroup_inf, toSubgroup_comap])
  · intro b hb
    have hb' : cut E ι Sᶜ hSc b * cut E ι S hS b = b := by
      simpa only [compl_compl] using cut_mul_cut_compl hSc b
    have hcoset : b⁻¹ * cut E ι Sᶜ hSc b =
        (cut E ι S hS b)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [mul_assoc, hb', inv_mul_cancel]
    rw [hcoset]
    exact K.inv_mem (ha b hb)
  · intro b _
    rw [proj_cut_of_notMem hSc b (by simpa using hw)]
    exact J.one_mem

end OpenSubgroup
