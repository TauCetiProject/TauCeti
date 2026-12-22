/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Chart
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The actual finite-index modular compactification

For a subgroup `G` of `SL(2, ℤ)` this works on the compactified quotient of its image
`G.map sl2zToPSL2R` in `PSL(2, ℝ)`; in particular `-I ∈ G` is not assumed.  It shows that an
invariant continuous real-valued function with supplied cusp limits extends continuously, and that
for finite-index `G` a continuous function on the compactification has a maximizer either in the
open stratum or at a cusp.  Compactness and finiteness of the cusp set come from
`TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic`.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open Set
open MulAction
open UpperHalfPlane
open Filter
open scoped Topology
open scoped MatrixGroups
open Matrix.ProjectiveSpecialLinearGroup
open Subgroup CompactifiedQuotient

public noncomputable section

/-- A function on the actual compactification is continuous at a cusp once its values on the
open stratum tend to its cusp value in the cusp datum's scaling coordinate. -/
theorem continuousAt_ofCusp_of_tendsto {G : Subgroup SL(2, ℤ)}
    {F : (G.map sl2zToPSL2R).CompactifiedQuotient → ℝ} {f : ℍ → ℝ}
    (hF : ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = f z) (D : (G.map sl2zToPSL2R).CuspDatum)
    (hD : Tendsto f (Filter.comap (fun z : ℍ ↦ (D.scaling • z).im) atTop)
      (𝓝 (F (ofCusp D.cuspOrbit)))) :
    ContinuousAt F (ofCusp D.cuspOrbit) := by
  rw [ContinuousAt, tendsto_def]
  intro s hs
  rw [mem_nhds_ofCusp_iff D]
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp (hD hs)
  obtain ⟨A, hA⟩ := mem_atTop_sets.mp ht
  refine ⟨A, fun x hx ↦ ?_⟩
  cases x with
  | ofQuotient q =>
      rw [ofQuotient_mem_cuspNhd_iff] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      change F (ofQuotient (Quotient.mk _ z)) ∈ s
      rw [hF z]
      exact hts <| hA (D.scaling • z).im
        (le_of_lt ((TauCeti.Subgroup.CuspDatum.mem_horodisc D).mp hz))
  | ofCusp C' =>
      rw [ofCusp_mem_cuspNhd_iff] at hx
      subst C'
      change F (ofCusp D.cuspOrbit) ∈ s
      exact mem_of_mem_nhds hs

/-- An invariant continuous real-valued function with a supplied limit at every actual cusp
extends continuously to the actual compactification.  The limit hypothesis is expressed in the
native scaling coordinate: height tends to infinity after applying the cusp datum's scaling. -/
theorem exists_actual_continuous_extension (G : Subgroup SL(2, ℤ))
    (f : ℍ → ℝ) (hinv : ∀ (g : G.map sl2zToPSL2R) (z : ℍ), f (g • z) = f z)
    (hcont : Continuous f) (cuspLimit : (G.map sl2zToPSL2R).CuspOrbit → ℝ)
    (hlim : ∀ C : (G.map sl2zToPSL2R).CuspOrbit,
      ∃ D : (G.map sl2zToPSL2R).CuspDatum, D.cuspOrbit = C ∧
        Tendsto f (Filter.comap (fun z : ℍ ↦ (D.scaling • z).im) atTop)
          (𝓝 (cuspLimit C))) :
    ∃ F : (G.map sl2zToPSL2R).CompactifiedQuotient → ℝ, Continuous F ∧
      (∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = f z) ∧
      ∀ C : (G.map sl2zToPSL2R).CuspOrbit, F (ofCusp C) = cuspLimit C := by
  let fbar : orbitRel.Quotient (G.map sl2zToPSL2R) ℍ → ℝ :=
    TauCeti.MulAction.orbitRelQuotientLift f hinv
  let F : (G.map sl2zToPSL2R).CompactifiedQuotient → ℝ := fun x ↦
    Sum.elim fbar cuspLimit (equivSum (G.map sl2zToPSL2R) x)
  have hfbar : Continuous fbar :=
    (TauCeti.continuous_orbitRelQuotientLift_iff).2 hcont
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    cases x with
    | ofQuotient q =>
        apply isOpenEmbedding_ofQuotient.continuousAt_iff.mp
        have hcomp : F ∘ ofQuotient = fbar := by
          funext q
          simp only [F, Function.comp_apply, equivSum_ofQuotient, Sum.elim_inl]
        rw [hcomp]
        exact hfbar.continuousAt
    | ofCusp C =>
        obtain ⟨D, hDC, hD⟩ := hlim C
        subst C
        refine continuousAt_ofCusp_of_tendsto (f := f) (fun z ↦ ?_) D ?_
        · simp only [F, equivSum_ofQuotient, Sum.elim_inl, fbar,
            TauCeti.MulAction.orbitRelQuotientLift_mk]
        · simpa only [F, equivSum_ofCusp, Sum.elim_inr] using hD
  · intro z
    simp only [F, equivSum_ofQuotient, Sum.elim_inl, fbar,
      TauCeti.MulAction.orbitRelQuotientLift_mk]
  · intro C
    simp only [F, equivSum_ofCusp, Sum.elim_inr]

/-- Any continuous real-valued function on the actual compactification attains a maximum, and
the canonical two-stratum cover locates a maximizer either in the coarse quotient or at a cusp.
This is the maximum dichotomy consumed by the weight-zero norm argument. -/
theorem exists_actual_interior_or_cusp_maximum (G : Subgroup SL(2, ℤ)) [G.FiniteIndex]
    (F : (G.map sl2zToPSL2R).CompactifiedQuotient → ℝ) (hF : Continuous F) :
    (∃ q : orbitRel.Quotient (G.map sl2zToPSL2R) ℍ,
      ∀ x : (G.map sl2zToPSL2R).CompactifiedQuotient, F x ≤ F (ofQuotient q)) ∨
    (∃ C : (G.map sl2zToPSL2R).CuspOrbit,
      ∀ x : (G.map sl2zToPSL2R).CompactifiedQuotient, F x ≤ F (ofCusp C)) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.continuousOn
  have hmax : ∀ y : (G.map sl2zToPSL2R).CompactifiedQuotient, F y ≤ F x := fun y ↦ hx (mem_univ y)
  cases x with
  | ofQuotient q => exact Or.inl ⟨q, hmax⟩
  | ofCusp C => exact Or.inr ⟨C, hmax⟩

end

end TauCetiRoadmap.VectorValuedModularFunctions
