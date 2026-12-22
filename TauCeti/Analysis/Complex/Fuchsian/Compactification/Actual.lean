/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Chart
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import Mathlib.Order.Filter.Tendsto
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Finite

/-!
# The actual finite-index modular compactification

This instantiates the public Fuchsian compactification for the effective image of an arbitrary
finite-index subgroup of `SL(2, ℤ)`.  In particular it does not assume that the subgroup contains
`-I`: the image in `PSL(2, ℝ)` automatically passes to the effective action.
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

/-- The effective Fuchsian group attached to a subgroup of `SL(2, ℤ)`. -/
abbrev effectiveGroup (G : Subgroup SL(2, ℤ)) : Subgroup PSL(2, ℝ) :=
  G.map sl2zToPSL2R

/-- A finite-index modular subgroup has a cofinite effective Fuchsian image. -/
theorem effectiveGroup_isCofinite (G : Subgroup SL(2, ℤ)) [G.FiniteIndex] :
    (effectiveGroup G).IsCofinite := by
  rw [Subgroup.isCofinite_iff_isCofinite_and_finiteIndex
    G.map_sl2zToPSL2R_le_range_psl2zToPSL2R]
  exact ⟨TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange, inferInstance⟩

/-- The actual compactified coarse quotient and its two canonical strata. -/
abbrev actualCompactification (G : Subgroup SL(2, ℤ)) :=
  (effectiveGroup G).CompactifiedQuotient

instance (G : Subgroup SL(2, ℤ)) [G.FiniteIndex] :
    CompactSpace (actualCompactification G) :=
  (effectiveGroup_isCofinite G).compactSpace_compactifiedQuotient

instance (G : Subgroup SL(2, ℤ)) [G.FiniteIndex] :
    Finite (effectiveGroup G).CuspOrbit :=
  (effectiveGroup_isCofinite G).finite_cuspOrbit

/-- The open coarse quotient and the finite cusp stratum cover the actual compactification. -/
theorem actualCompactification_cover (G : Subgroup SL(2, ℤ)) :
    range (ofQuotient : orbitRel.Quotient (effectiveGroup G) ℍ → actualCompactification G) ∪
        range (ofCusp : (effectiveGroup G).CuspOrbit → actualCompactification G) = univ := by
  ext x
  cases x <;> simp

/-- The ordinary coarse quotient is the open stratum of the actual compactification. -/
theorem actualCompactification_interior_open (G : Subgroup SL(2, ℤ)) :
    IsOpen (range (ofQuotient : orbitRel.Quotient (effectiveGroup G) ℍ →
      actualCompactification G)) :=
  isOpen_range_ofQuotient

/-- Every actual cusp has an open cusp neighbourhood `cuspNhd D A`, for a cusp datum `D` of that
cusp, that contains the cusp and excludes every other cusp. -/
theorem exists_actual_cusp_isolating_nhd (G : Subgroup SL(2, ℤ))
    (C : (effectiveGroup G).CuspOrbit) :
    ∃ (D : (effectiveGroup G).CuspDatum) (A : ℝ), D.cuspOrbit = C ∧ D.width ≤ A ∧
      IsOpen (cuspNhd D A) ∧ ofCusp C ∈ cuspNhd D A ∧
      (∀ C' : (effectiveGroup G).CuspOrbit, C' ≠ C → ofCusp C' ∉ cuspNhd D A) := by
  let D := C.cuspDatum
  refine ⟨D, D.width, C.cuspOrbit_cuspDatum, le_rfl, isOpen_cuspNhd D D.width, ?_, ?_⟩
  · simpa only [D, C.cuspOrbit_cuspDatum] using ofCusp_mem_cuspNhd D D.width
  · intro C' hC' hmem
    have : C' = D.cuspOrbit := (ofCusp_mem_cuspNhd_iff D D.width).mp hmem
    exact hC' (this.trans C.cuspOrbit_cuspDatum)

/-- A function on the actual compactification is continuous at a cusp once its values on the
open stratum tend to its cusp value in the cusp datum's scaling coordinate. -/
theorem continuousAt_ofCusp_of_tendsto {G : Subgroup SL(2, ℤ)}
    {F : actualCompactification G → ℝ} {f : ℍ → ℝ}
    (hF : ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = f z) (D : (effectiveGroup G).CuspDatum)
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
    (f : ℍ → ℝ) (hinv : ∀ (g : effectiveGroup G) (z : ℍ), f (g • z) = f z)
    (hcont : Continuous f) (cuspLimit : (effectiveGroup G).CuspOrbit → ℝ)
    (hlim : ∀ C : (effectiveGroup G).CuspOrbit,
      ∃ D : (effectiveGroup G).CuspDatum, D.cuspOrbit = C ∧
        Tendsto f (Filter.comap (fun z : ℍ ↦ (D.scaling • z).im) atTop)
          (𝓝 (cuspLimit C))) :
    ∃ F : actualCompactification G → ℝ, Continuous F ∧
      (∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = f z) ∧
      ∀ C : (effectiveGroup G).CuspOrbit, F (ofCusp C) = cuspLimit C := by
  let fbar : orbitRel.Quotient (effectiveGroup G) ℍ → ℝ :=
    TauCeti.MulAction.orbitRelQuotientLift f hinv
  let F : actualCompactification G → ℝ := fun x ↦
    Sum.elim fbar cuspLimit (equivSum (effectiveGroup G) x)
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
    (F : actualCompactification G → ℝ) (hF : Continuous F) :
    (∃ q : orbitRel.Quotient (effectiveGroup G) ℍ,
      ∀ x : actualCompactification G, F x ≤ F (ofQuotient q)) ∨
    (∃ C : (effectiveGroup G).CuspOrbit,
      ∀ x : actualCompactification G, F x ≤ F (ofCusp C)) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.continuousOn
  have hmax : ∀ y : actualCompactification G, F y ≤ F x := fun y ↦ hx (mem_univ y)
  cases x with
  | ofQuotient q => exact Or.inl ⟨q, hmax⟩
  | ofCusp C => exact Or.inr ⟨C, hmax⟩

end

end TauCetiRoadmap.VectorValuedModularFunctions
