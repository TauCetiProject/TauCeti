/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.NormResidueSymbol
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Quadratic

/-!
# The quadratic factors in Hilbert's product formula

Under `TauCeti.intUnitsMulEquivRootsOfUnityTwo` the signs in the product formula for the
norm-equation Hilbert symbol are the degree-two norm-residue symbols. The comparison is
factor by factor: at finite places it uses `TauCeti.normResidueSymbol_two_eq` in the completion,
and at real places both symbols detect simultaneous negativity. Complex places contribute one.
-/

public section

open NumberField TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

/-- The finite-place quadratic norm-residue symbol is the sign of the local norm equation,
read as a square root of unity in the number field. -/
theorem normResidueSymbolAtFinitePlace_two_eq {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    v.normResidueSymbolAtFinitePlace 2 a b = intUnitsMulEquivRootsOfUnityTwo K
      (hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b)) := by
  apply restrictRootsOfUnity_injective (algebraMap K (v.adicCompletion K)) 2
    (algebraMap K (v.adicCompletion K)).injective
  have h (x : Kˣ) : Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x =
      v.unitAtFinitePlace x := Units.ext (by simp)
  rw [restrictRootsOfUnity_normResidueSymbolAtFinitePlace, h, h, TauCeti.normResidueSymbol_two_eq]
  ext
  rw [restrictRootsOfUnity_coe_apply, coe_intUnitsMulEquivRootsOfUnityTwo_apply,
    coe_intUnitsMulEquivRootsOfUnityTwo_apply, map_intCast]

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

/-- The infinite-place quadratic norm-residue symbol is the Hilbert sign in the completion. -/
theorem normResidueSymbol_two_eq {K : Type} [Field K] [NeZero (2 : K)]
    (w : InfinitePlace K) (a b : Kˣ) :
    w.normResidueSymbol 2 a b = intUnitsMulEquivRootsOfUnityTwo K
      (hilbertSymbol (Units.map (algebraMap K w.Completion).toMonoidHom a)
        (Units.map (algebraMap K w.Completion).toMonoidHom b)) := by
  by_cases hw : w.IsReal
  · let r : {w : InfinitePlace K // w.IsReal} := ⟨w, hw⟩
    rw [hilbertSymbol_completion_eq_unitAtRealPlace r]
    rcases Int.units_eq_one_or (hilbertSymbol (unitAtRealPlace r a) (unitAtRealPlace r b)) with
      h | h
    · rw [h, map_one]
      rcases (hilbertSymbol_unitAtRealPlace_eq_one_iff r a b).mp h with ha | hb
      · exact normResidueSymbol_eq_one_of_pos_left hw ha b
      · exact normResidueSymbol_eq_one_of_pos_right hw a hb
    · ext
      rw [h, coe_intUnitsMulEquivRootsOfUnityTwo_apply]
      simpa using (coe_normResidueSymbol_two_eq_neg_one_iff hw a b).mpr
        ((hilbertSymbol_unitAtRealPlace_eq_neg_one_iff r a b).mp h)
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [w.normResidueSymbol_eq_one_of_isComplex hc, hilbertSymbol_completion_eq_one_of_isComplex hc,
      map_one]

end NumberField.InfinitePlace
