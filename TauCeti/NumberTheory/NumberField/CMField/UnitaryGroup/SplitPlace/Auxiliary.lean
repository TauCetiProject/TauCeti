/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity

/-!
# Auxiliary split places

Let `E` be a CM field and `G_f` the finite adelic unitary group of rank `n` over `E`. A finite place
`w` of `E` with `conj w ≠ w` is a split place; there are infinitely many. For a compact subset `C`
and an open subgroup `H` of `G_f`, at almost all split places `w` the components of the elements of
`C` lie in `GL_n(𝒪_w)`, and `H` contains the image `K_w` of `GL_n(𝒪_w)` in `G_f`. So there is a
split place, outside any given finite set, at which `C` and `H` are unramified. An argument that
changes a level at one place can be made at such a place.

## Main results

* `TauCeti.NumberField.IsCMField.infinite_setOf_conjPlace_ne`: a CM field has infinitely many split
  places.
* `TauCeti.finiteAdelicUnitaryGroup.eventually_forall_mem_proj_mem_integralGL`: at almost all finite
  places, the components of the elements of a compact set are in `GL_n(𝒪_w)`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_conjPlace_ne_and_sphericalSubgroup_le`: the split place
  outside a finite set, for `C` and `H`.

## Attribution

Adapted from `New.eventually_mem_spanOn_atPlace_mem_localIntGL` and `New.exists_auxiliary_place` in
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

variable (E) in
/-- **A CM field has infinitely many split places**, that is, finite places that are not their own
conjugate. -/
theorem NumberField.IsCMField.infinite_setOf_conjPlace_ne :
    {w : HeightOneSpectrum (𝓞 E) | w.conjPlace ≠ w}.Infinite := fun h ↦
  infinite_setOf_prime_absNorm (K := E) <|
    ((NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq E).union h).subset fun w hw ↦
      (em (w.conjPlace = w)).imp (⟨hw, ·⟩) id

namespace finiteAdelicUnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The elements of a compact set are integral at almost all places**: for a compact subset `C` of
`G_f` and all but finitely many finite places `w`, the component at `w` of every element of `C` lies
in `GL_n(𝒪_w)`. -/
theorem eventually_forall_mem_proj_mem_integralGL {C : Set (finiteAdelicUnitaryGroup E ι)}
    (hC : IsCompact C) :
    ∀ᶠ w in cofinite, ∀ g ∈ C,
      proj E ι w g ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
  -- Every `x` has the neighbourhood `x K₀`, on which the components are integral where those of `x`
  -- are; finitely many of these cover `C`.
  refine hC.induction_on (p := fun s ↦ ∀ᶠ w in cofinite, ∀ g ∈ s,
      proj E ι w g ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) (by simp)
    (fun s t hst ht ↦ ht.mono fun w h g hg ↦ h g (hst hg))
    (fun s t hs ht ↦ (hs.and ht).mono fun w h g hg ↦ hg.elim (h.1 g) (h.2 g)) fun x _ ↦ ?_
  refine ⟨(x⁻¹ * ·) ⁻¹' integralAdelicUnitaryGroup E ι, mem_nhdsWithin_of_mem_nhds
    (((isOpen_integralAdelicUnitaryGroup E ι).preimage (continuous_const_mul _)).mem_nhds
      (by simp)), (eventually_proj_mem_range x).mono fun w hw g hg ↦ ?_⟩
  rw [← mul_inv_cancel_left x g, map_mul]
  exact mul_mem hw (mem_integralAdelicUnitaryGroup_iff_forall_place.1 hg w)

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
  have hS' : ∀ᶠ w in cofinite, w ∉ S := hS.compl_mem_cofinite
  have h_conj := (Function.Involutive.injective
    (conjPlace_conjPlace : Function.Involutive (conjPlace (E := E)))).tendsto_cofinite
  obtain ⟨w, hw, hwS, hwS', hwH, hwC⟩ :=
    ((frequently_cofinite_iff_infinite.2 (NumberField.IsCMField.infinite_setOf_conjPlace_ne E)
      ).and_eventually (hS'.and ((h_conj.eventually hS').and ((eventually_inf_supportedOn_le hH).and
        (eventually_forall_mem_proj_mem_integralGL hC))))).exists
  exact ⟨w, hw, hwS, hwS', (sphericalSubgroup_eq hw).trans_le hwH, hwC⟩

end finiteAdelicUnitaryGroup

end TauCeti
