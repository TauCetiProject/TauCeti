/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.Data.Set.Image
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# Local integrality outside a conjugation-stable set of places

A finite family of rational frequencies and an adelic change of lattice coordinates can be
handled in the same product of local completions: outside a finite set stable under conjugation,
nonzero frequencies are local units and the change of coordinates is invertible over the local
integers. The finite-place selection is used in `New.Filling.exists_places_integralOff` in
`New/Spanning/MainTerm/FillingLevel.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open Filter IsDedekindDomain NumberField Set
open scoped Matrix

namespace Matrix.GeneralLinearGroup

/-- Enlarge a prescribed finite set of places to a conjugation-stable finite set outside which
all the indicated rational values and their inverses are integral, and the adelic matrix has
an integral inverse as well as integral entries. In particular, the rational values can include
level parameters together with the finite sets of frequencies used at those levels. -/
theorem exists_places_integral_off {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] (g : GL ι (FiniteAdeleRing (𝓞 E) E))
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) {X : Set E} (hX : X.Finite) :
    ∃ T : Set (HeightOneSpectrum (𝓞 E)), T.Finite ∧ S ⊆ T ∧ HeightOneSpectrum.conjPlace ⁻¹' T = T ∧
      ∀ w ∉ T,
        (∀ x ∈ X, algebraMap E (w.adicCompletion E) x ∈ w.adicCompletionIntegers E ∧
          algebraMap E (w.adicCompletion E) x⁻¹ ∈ w.adicCompletionIntegers E) ∧
        Matrix.GeneralLinearGroup.map (FiniteAdeleRing.proj E w).toRingHom g ∈
          (Matrix.GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  have hRat := (eventually_all_finite hX).2 fun x _ ↦
    ((algebraMap E (FiniteAdeleRing (𝓞 E) E) x).cofinite_mem_adicCompletionIntegers).and
      ((algebraMap E (FiniteAdeleRing (𝓞 E) E) x⁻¹).cofinite_mem_adicCompletionIntegers)
  have hBad := eventually_cofinite.1 (hRat.and (FiniteAdeleRing.eventually_map_proj_mem_range g))
  have hB : (S ∪ _).Finite := hS.union hBad
  have hconj : Function.Involutive (HeightOneSpectrum.conjPlace (E := E)) :=
    HeightOneSpectrum.conjPlace_conjPlace
  refine ⟨_, hB.union (hB.preimage hconj.injective.injOn),
    subset_union_left.trans subset_union_left, hconj.preimage_union_preimage _, ?_⟩
  intro w hw
  have hw' := notMem_subset (subset_union_right.trans subset_union_left) hw
  simpa only [Set.mem_ofPred_eq, not_not, ← FiniteAdeleRing.proj_apply, AlgHomClass.commutes]
    using hw'

end Matrix.GeneralLinearGroup
