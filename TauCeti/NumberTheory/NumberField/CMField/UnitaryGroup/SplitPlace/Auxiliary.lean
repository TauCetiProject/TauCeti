/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.NumberTheory.NumberField.CMField.Split.PlaceAvoidance

/-!
# Auxiliary split places

Let `E` be a CM field and `G_f` the finite adelic unitary group of rank `n` over `E`. A finite place
`w` of `E` with `conj w ≠ w` is a split place; there are infinitely many
(`TauCeti.NumberField.IsCMField.infinite_setOf_conjPlace_ne`). For a compact subset `C`
and an open subgroup `H` of `G_f`, at almost all split places `w` the components of the elements of
`C` lie in `GL_n(𝒪_w)`, and `H` contains the image `K_w` of `GL_n(𝒪_w)` in `G_f`. So there is a
split place, outside any given finite set, at which `C` and `H` are unramified. An argument that
changes a level at one place can be made at such a place.

## Main result

* `TauCeti.finiteAdelicUnitaryGroup.exists_conjPlace_ne_and_sphericalSubgroup_le`: the split place
  outside a finite set, for `C` and `H`.

## Attribution

Adapted from `New.exists_auxiliary_place` in
`src/Lib/Adelic/TraceFormula/CuspidalComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descended from https://github.com/lsernau/grh-lean. There `E`
contains the 5040th roots of unity, and the compact set is the support of an element of the group
algebra.
-/

public section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField HeckeRing.GLn

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace finiteAdelicUnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **An auxiliary split place.** For a compact subset `C` and an open subgroup `H` of `G_f` and a
finite set `S` of finite places, there is a split place `w` with `w, conj w ∉ S` such that `H`
contains the image `K_w` of `GL_n(𝒪_w)` in `G_f` and the component at `w` of every element of `C`
lies in `GL_n(𝒪_w)`. -/
theorem exists_conjPlace_ne_and_sphericalSubgroup_le {C : Set (finiteAdelicUnitaryGroup E ι)}
    (hC : IsCompact C) {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι))) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : S.Finite) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w), w ∉ S ∧ w.conjPlace ∉ S ∧
      sphericalSubgroup E ι w hw ≤ H ∧
      ∀ g ∈ C, proj E ι w g ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
  have h_notMem : ∀ᶠ w in cofinite, w ∉ S ∪ conjPlace ⁻¹' S :=
    hS.union_preimage_conjPlace.compl_mem_cofinite
  obtain ⟨w, hw, hwS, hwH, hwC⟩ :=
    ((frequently_cofinite_iff_infinite.2 (NumberField.IsCMField.infinite_setOf_conjPlace_ne E)
      ).and_eventually (h_notMem.and ((eventually_inf_supportedOn_le hH).and
        (eventually_forall_mem_proj_mem_range hC)))).exists
  obtain ⟨hwS, hwS'⟩ := not_or.1 hwS
  -- `integralGL` is the range in `hwC`, as `algebraMap` from `𝒪_w` to `E_w` is the inclusion
  exact ⟨w, hw, hwS, hwS', (sphericalSubgroup_eq hw).trans_le hwH, hwC⟩

end finiteAdelicUnitaryGroup

end TauCeti
