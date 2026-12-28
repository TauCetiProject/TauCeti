/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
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

If moreover `w` is split and the element with its components removed is multiplied on the left by an
element `u` of the group algebra of `GL_n(E_w)`, placed at `w`, then on the support of the test
function at the cut level the component at `w` lies in `supp(u) J`
(`TauCeti.finiteAdelicUnitaryGroup.proj_mem_support_mul_of_convIndicator_ne_zero`).

## Attribution

The statement follows `New.convIndicator_mapDomain_offPlace` in
`grh/src/Lib/Adelic/TraceFormula/OffPlace.lean` of [ShortProof], grh-lean
(https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0). The proofs use the existing adelic
cut homomorphisms and the abstract convolution-indicator identity.

The statement on the support is adapted from `New.exists_atPlace_eq_of_convIndicator_ne_zero` in
`src/Lib/Adelic/TraceFormula/OffPlace.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descended from https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField MonoidAlgebra
open scoped NumberField.AdeleRing Pointwise

open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.finiteAdelicUnitaryGroup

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
  apply convIndicator_mapDomain_eq_indicator K (J.comap (proj E ι w) (continuous_proj w)) hK
  · intro b hb
    have hcoset : b⁻¹ * cut E ι Sᶜ hSc b = (cut E ι S hS b)⁻¹ :=
      inv_mul_eq_of_eq_mul (eq_mul_inv_of_mul_eq (cut_compl_mul_cut hS b))
    rw [hcoset]
    exact K.inv_mem (ha b hb)
  · intro b _
    rw [OpenSubgroup.mem_comap, proj_cut_of_notMem hSc b (by simpa using hw)]
    exact J.one_mem

/-- **The support at `w` after cutting the level.** Let `u` be an element of the group algebra of
`GL_n(E_w)`, at a split place `w`, and `b` one of that of `G_f`, and let `S` be a conjugation-stable
set of places containing `w`. Where the test function of level `{k ∈ K | k_w ∈ J}` of the product
of `u`, placed at `w`, and `b` with its components on `S` removed is not zero, the component at `w`
lies in `supp(u) J`. -/
theorem proj_mem_support_mul_of_convIndicator_ne_zero {R : Type*}
    [Semiring R] (hw : w.conjPlace ≠ w) {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    {J : OpenSubgroup (GL ι (w.adicCompletion E))}
    {hK : IsCompact ((K ⊓ J.comap (proj E ι w) (continuous_proj w) :
      OpenSubgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι))}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' Sᶜ = Sᶜ) (hwS : w ∈ S)
    (u : R[GL ι (w.adicCompletion E)]) (b : R[finiteAdelicUnitaryGroup E ι])
    {g : finiteAdelicUnitaryGroup E ι}
    (hg : (convIndicator R _ hK
      (mapDomain (ofSplitPlace E ι w hw) u * mapDomain (cut E ι Sᶜ hS) b) :
        LocallyConstant _ R) g ≠ 0) :
    proj E ι w g ∈ (u.coeff.support : Set (GL ι (w.adicCompletion E))) * (J : Set _) := by
  classical
  obtain ⟨y, hy, k, hk, rfl⟩ := support_convIndicator_subset _ hg
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset _ _ hy)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy₁)
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy₂)
  exact ⟨x, hx, proj E ι w k, hk.2, by simp [proj_cut_of_notMem hS z (by simpa using hwS)]⟩

end TauCeti.finiteAdelicUnitaryGroup
