/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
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

On the Weierstrass side, the curve of the conjugate lattice is the conjugate curve,
`E_{conj Λ} = E_Λ.map conj` (`PeriodPair.weierstrassCurve_star`), and since `℘'` also commutes
with conjugation (`PeriodPair.derivWeierstrassP_star`), conjugating the coordinates
`(℘(z), ℘'(z) / 2)` of the point of `z` on `E_Λ` gives the point of `conj z` on `E_{conj Λ}`
(`PeriodPair.mk_map_conj_weierstrassPoint`). So complex conjugation `ℂ / Λ → ℂ / conj Λ` is the
base change of points along `conj` under uniformization.

## Main results

* `WeierstrassCurve.periodLattice_map_conj_eq`: the period lattice of `Ē` is spanned by the
  conjugate of any period pair spanning that of `E`.
* `WeierstrassCurve.mem_periodLattice_map_conj`: `z ∈ Λ(Ē) ↔ conj z ∈ Λ(E)`.
* `WeierstrassCurve.covolume_periodLattice_map_conj`: `covol Λ(Ē) = covol Λ(E)`.
* `WeierstrassCurve.conj_mem_periodLattice_map_algebraMap_iff`: the period lattice of a real
  elliptic curve is stable under complex conjugation.
* `PeriodPair.coe_lattice_star_eq_image_conjugate`: if `Λ = σ(S)` for an embedding `σ`, then
  `conj Λ` is the image of `S` under the conjugate embedding `x ↦ conj (σ x)`.
* `PeriodPair.weierstrassCurve_star`: `E_{conj Λ} = E_Λ.map conj`.
* `PeriodPair.mk_map_conj_weierstrassPoint`: the conjugate of the point of `z` on `E_Λ` is the
  point of `conj z` on `E_{conj Λ}`.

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

namespace PeriodPair

variable (L : PeriodPair)

/-- The derivative of the Weierstrass function of the conjugate lattice is conjugate to that of
the lattice: `℘'_{conj Λ}(conj z) = conj ℘'_Λ(z)`. -/
@[simp] lemma derivWeierstrassP_star (z : ℂ) : ℘'[star L] (conj z) = conj (℘'[L] z) := by
  rw [derivWeierstrassP, derivWeierstrassP, ← L.latticeStarEquiv.tsum_eq, map_neg,
    Complex.conj_tsum]
  simp [map_ofNat]

/-- If the lattice of `L` is the image of a set `S` under an embedding `σ : K → ℂ`, the lattice of
the conjugate period pair is the image of `S` under the conjugate embedding `x ↦ conj (σ x)`. -/
theorem coe_lattice_star_eq_image_conjugate {K : Type*} [Field K] {σ : K →+* ℂ} {S : Set K}
    (h : (L.lattice : Set ℂ) = σ '' S) :
    ((star L).lattice : Set ℂ) = NumberField.ComplexEmbedding.conjugate σ '' S := by
  ext z
  simp only [SetLike.mem_coe, mem_lattice_star_iff, ← SetLike.mem_coe (x := conj z), h,
    Set.mem_image, NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
    rw [← Complex.conj_conj z, (starRingEnd ℂ).injective.eq_iff, Complex.conj_conj]

/-- The Weierstrass curve of the conjugate lattice is the conjugate of the Weierstrass curve of
the lattice: `E_{conj Λ} = E_Λ.map conj`. -/
theorem weierstrassCurve_star :
    (star L).weierstrassCurve = L.weierstrassCurve.map (starRingEnd ℂ) := by
  ext <;> simp [map_ofNat]

/-- **Complex conjugation of the uniformization**: conjugating the coordinates of the point of `z`
on `E_Λ` gives the point of `conj z` on `E_{conj Λ}`. The two points lie on the curves
`E_Λ.map conj` and `E_{conj Λ}`, which are equal by `PeriodPair.weierstrassCurve_star`, so the
statement is an equality of pointed curves. -/
theorem mk_map_conj_weierstrassPoint (z : ℂ) :
    (⟨L.weierstrassCurve.map (starRingEnd ℂ),
        (L.weierstrassPoint z).mapAlong (starRingEnd ℂ) (starRingEnd ℂ).injective⟩ :
        TauCeti.PointedWeierstrassCurve ℂ) =
      ⟨(star L).weierstrassCurve, (star L).weierstrassPoint (conj z)⟩ := by
  refine TauCeti.PointedWeierstrassCurve.ext_cast L.weierstrassCurve_star.symm ?_
  dsimp only
  by_cases hz : z ∈ L.lattice
  · have hz' : conj z ∈ (star L).lattice := by simpa using hz
    rw [L.weierstrassPoint_of_mem hz, (star L).weierstrassPoint_of_mem hz',
      Affine.Point.mapAlong_zero, Affine.Point.cast_zero L.weierstrassCurve_star.symm]
  · have hz' : conj z ∉ (star L).lattice := by simpa using hz
    rw [L.weierstrassPoint_of_notMem hz, (star L).weierstrassPoint_of_notMem hz',
      Affine.Point.mapAlong_some, Affine.Point.cast_some L.weierstrassCurve_star.symm]
    simp [map_div₀, map_ofNat]

end PeriodPair
