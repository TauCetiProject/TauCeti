/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice

/-!
# Complex conjugation of period lattices

The complex conjugate of a period pair `(ω₁, ω₂)` is the period pair `(conj ω₁, conj ω₂)`
(`PeriodPair.instInvolutiveStar`), whose lattice is the complex conjugate `conj Λ` of `Λ`, with
`g₂(conj Λ) = conj g₂(Λ)` and `g₃(conj Λ) = conj g₃(Λ)` (`PeriodPair.g₂_star`,
`PeriodPair.g₃_star`, all in `TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair`).

For a complex elliptic curve `E`, the conjugate curve `Ē = E.map conj` has `c₄(Ē) = conj c₄(E)` and
`c₆(Ē) = conj c₆(E)`. Since the period lattice is pinned by `g₂ = c₄ / 12` and `g₃ = c₆ / 216`
(`WeierstrassCurve.periodLattice_eq_iff_g₂_eq_and_g₃_eq`), the period lattice of `Ē` is the
complex conjugate of that of `E` (`WeierstrassCurve.mem_periodLattice_map_conj`). The two lattices
have the same covolume (`WeierstrassCurve.covolume_periodLattice_map_conj`), since this holds for
the lattice of every conjugate period pair (`PeriodPair.covolume_lattice_star`). For a curve
defined over `ℝ` the conjugate curve is the curve itself, so its period lattice is stable under
complex conjugation (`WeierstrassCurve.conj_mem_periodLattice_map_algebraMap_iff`).

For an elliptic curve over a number field and a complex place, the two conjugate embeddings give
conjugate curves; the covolume statement says that the covolume of the period lattice does not
depend on which embedding represents the place. The stability statement is the starting point for
the shape of the period lattice of a real curve.

## Main results

* `WeierstrassCurve.periodLattice_map_conj_eq`: the period lattice of `Ē` is spanned by the
  conjugate of any period pair spanning that of `E`.
* `WeierstrassCurve.mem_periodLattice_map_conj`: `z ∈ Λ(Ē) ↔ conj z ∈ Λ(E)`.
* `WeierstrassCurve.covolume_periodLattice_map_conj`: `covol Λ(Ē) = covol Λ(E)`.
* `WeierstrassCurve.conj_mem_periodLattice_map_algebraMap_iff`: the period lattice of a real
  elliptic curve is stable under complex conjugation.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
-/

public noncomputable section

open Complex WeierstrassCurve
open scoped ComplexConjugate

namespace WeierstrassCurve

variable {E : WeierstrassCurve ℂ} [E.IsElliptic]

/-- The period lattice of the conjugate curve `E.map conj` is spanned by the conjugate of every
period pair spanning the period lattice of `E`. -/
theorem periodLattice_map_conj_eq {L : PeriodPair} (h : E.periodLattice = L.lattice) :
    (E.map (starRingEnd ℂ)).periodLattice = (star L).lattice := by
  obtain ⟨h₂, h₃⟩ := periodLattice_eq_iff_g₂_eq_and_g₃_eq.mp h
  exact periodLattice_eq_iff_g₂_eq_and_g₃_eq.mpr
    ⟨by simp [h₂, map_c₄, map_ofNat], by simp [h₃, map_c₆, map_ofNat]⟩

/-- **Complex conjugation of the period lattice**: the period lattice of the conjugate curve
`E.map conj` is the complex conjugate of the period lattice of `E`. -/
@[simp] theorem mem_periodLattice_map_conj {z : ℂ} :
    z ∈ (E.map (starRingEnd ℂ)).periodLattice ↔ conj z ∈ E.periodLattice := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  rw [periodLattice_map_conj_eq hL.symm, PeriodPair.mem_lattice_star_iff, hL]

/-- The period lattices of a complex elliptic curve and of its conjugate curve have the same
covolume. -/
@[simp] theorem covolume_periodLattice_map_conj :
    ZLattice.covolume (E.map (starRingEnd ℂ)).periodLattice =
      ZLattice.covolume E.periodLattice := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  convert L.covolume_lattice_star using 2
  exacts [periodLattice_map_conj_eq hL.symm, hL.symm]

/-- **The period lattice of a real elliptic curve is stable under complex conjugation.** -/
@[simp] theorem conj_mem_periodLattice_map_algebraMap_iff (W : WeierstrassCurve ℝ) [W.IsElliptic]
    {z : ℂ} :
    conj z ∈ (W.map (algebraMap ℝ ℂ)).periodLattice ↔
      z ∈ (W.map (algebraMap ℝ ℂ)).periodLattice := by
  -- The conjugate of a curve defined over `ℝ` is the curve itself.
  have hW : (W.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = W.map (algebraMap ℝ ℂ) := by
    rw [map_map]
    congr 1
    ext x
    simp
  -- `rw [hW]` is not possible here: `periodLattice` also depends on the `IsElliptic` instance.
  convert (mem_periodLattice_map_conj (E := W.map (algebraMap ℝ ℂ)) (z := z)).symm using 3
  exact hW.symm

end WeierstrassCurve
