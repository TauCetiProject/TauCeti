/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Cuspidal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.LevelCut

/-!
# Cuspidality and supports after cutting a level at one place

Let `K` be a compact open subgroup of the finite adelic unitary group `G_f`, `J` an open subgroup of
`GL_n(E_w)`, and `a` an element of the group algebra of `G_f`. Removing the components of `a` on a
conjugation-stable set `S` of places containing `w` gives a test function of the smaller level
`{k ∈ K | k_w ∈ J}`. This file describes two properties of such test functions.

* If `a ⋆ 1_K` is cuspidal at a split place `v` with `w ≠ v` and `w ≠ conj v`, so is the test
  function of the smaller level.
* If the element with its components removed is multiplied on the left by an element `u` of the
  group algebra of `GL_n(E_w)`, placed at the split place `w`, then on the support of the test
  function of the smaller level the component at `w` lies in `supp(u) J`.

## Main results

* `TauCeti.IsCuspidalAt.convIndicator_mapDomain_cut_compl`: cuspidality at `v`.
* `TauCeti.finiteAdelicUnitaryGroup.proj_mem_support_mul_of_convIndicator_ne_zero`: the support at
  `w`.

## Attribution

Adapted from `New.IsCuspidalAt.convIndicator_offPlace` and
`New.exists_atPlace_eq_of_convIndicator_ne_zero` in `src/Lib/Adelic/TraceFormula/OffPlace.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descended from https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField MonoidAlgebra
open TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {v w : HeightOneSpectrum (𝓞 E)}

/-- **Cuspidality at another place survives cutting the level.** Let `S` be a conjugation-stable set
of places containing `w`, let `v` be a split place with `w ≠ v` and `w ≠ conj v`, and let `K`
contain the components on `S` of the elements occurring in `a`. If `a ⋆ 1_K` is cuspidal at `v`, so
is the test function of level `{k ∈ K | k_w ∈ J}` of the element obtained from `a` by removing the
components on `S`. -/
theorem IsCuspidalAt.convIndicator_mapDomain_cut_compl {R : Type*} [Semiring R]
    {hv : v.conjPlace ≠ v} {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    {hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))}
    {a : R[finiteAdelicUnitaryGroup E ι]}
    (h : IsCuspidalAt hv
      ⇑(convIndicator R K hK a : LocallyConstant (finiteAdelicUnitaryGroup E ι) R))
    (J : OpenSubgroup (GL ι (w.adicCompletion E))) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) (hw : w ∈ S)
    (hwv : w ≠ v) (hwv' : w ≠ v.conjPlace) (ha : ∀ b ∈ a.coeff.support, cut E ι S hS b ∈ K) :
    IsCuspidalAt hv ⇑(convIndicator R (K ⊓ J.comap (proj E ι w) (continuous_proj w))
      (hK.inter_right (J.comap (proj E ι w) (continuous_proj w)).isClosed)
      (mapDomain (cut E ι Sᶜ (by rw [Set.preimage_compl, hS])) a) :
        LocallyConstant (finiteAdelicUnitaryGroup E ι) R) := by
  rw [finiteAdelicUnitaryGroup.convIndicator_mapDomain_cut_compl K hK w J S hS hw a ha]
  refine h.indicator fun g x ↦ ?_
  simp [proj_ofSplitPlace_of_ne hv hwv hwv']

/-- **The support at `w` after cutting the level.** Let `u` be an element of the group algebra of
`GL_n(E_w)`, at a split place `w`, and `b` one of that of `G_f`, and let `S` be a conjugation-stable
set of places containing `w`. Where the test function of level `{k ∈ K | k_w ∈ J}` of the product
of `u`, placed at `w`, and `b` with its components on `S` removed is not zero, the component at `w`
lies in `supp(u) J`. -/
theorem finiteAdelicUnitaryGroup.proj_mem_support_mul_of_convIndicator_ne_zero {R : Type*}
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

end TauCeti
