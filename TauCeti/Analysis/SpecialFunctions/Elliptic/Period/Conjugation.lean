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
(`PeriodPair.instInvolutiveStar`), whose lattice is the complex conjugate `conj Λ` of the
lattice `Λ` (`PeriodPair.mem_lattice_star_iff`). Reindexing the absolutely convergent lattice sums
along `l ↦ conj l` gives `G_k(conj Λ) = conj G_k(Λ)` (`PeriodPair.G_star`), so
`g₂(conj Λ) = conj g₂(Λ)` and `g₃(conj Λ) = conj g₃(Λ)`.

For a complex elliptic curve `E`, the conjugate curve `Ē = E.map conj` has `c₄(Ē) = conj c₄(E)` and
`c₆(Ē) = conj c₆(E)`. Since the period lattice is pinned by `g₂ = c₄ / 12` and `g₃ = c₆ / 216`
(`WeierstrassCurve.periodLattice_eq_iff_g₂_eq_and_g₃_eq`), the period lattice of `Ē` is the
complex conjugate of that of `E` (`WeierstrassCurve.mem_periodLattice_map_conj`). The two lattices
have the same covolume (`WeierstrassCurve.covolume_periodLattice_map_conj`): conjugation reverses
the orientation of a basis but not the area it spans. For a curve defined over `ℝ` the conjugate
curve is the curve itself, so its period lattice is stable under complex conjugation
(`WeierstrassCurve.conj_mem_periodLattice_map_algebraMap_iff`).

For an elliptic curve over a number field and a complex place, the two conjugate embeddings give
conjugate curves; the covolume statement says that the covolume of the period lattice does not
depend on which embedding represents the place. The stability statement is the starting point for
the shape of the period lattice of a real curve.

## Main definitions

* `PeriodPair.instInvolutiveStar`: the conjugate period pair `(conj ω₁, conj ω₂)`.

## Main results

* `PeriodPair.mem_lattice_star_iff`: the lattice of the conjugate pair is the conjugate lattice.
* `PeriodPair.G_star`, `PeriodPair.g₂_star`, `PeriodPair.g₃_star`: the lattice sums and invariants
  of the conjugate lattice are the conjugates of those of the lattice.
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

namespace PeriodPair

/-- The **complex conjugate** `(conj ω₁, conj ω₂)` of a period pair. Its lattice is the complex
conjugate of the lattice (`PeriodPair.mem_lattice_star_iff`). -/
instance instInvolutiveStar : InvolutiveStar PeriodPair where
  star L :=
    { ω₁ := conj L.ω₁
      ω₂ := conj L.ω₂
      indep := LinearIndependent.pair_iff.mpr fun s t h ↦
        LinearIndependent.pair_iff.mp L.indep s t (by simpa using congrArg conj h) }
  star_involutive L := ext (conj_conj L.ω₁) (conj_conj L.ω₂)

variable (L : PeriodPair)

@[simp] lemma star_ω₁ : (star L).ω₁ = conj L.ω₁ := (rfl)

@[simp] lemma star_ω₂ : (star L).ω₂ = conj L.ω₂ := (rfl)

variable {L} in
/-- The lattice of the conjugate period pair is the complex conjugate of the lattice. -/
@[simp] lemma mem_lattice_star_iff {z : ℂ} : z ∈ (star L).lattice ↔ conj z ∈ L.lattice := by
  simp only [mem_lattice, star_ω₁, star_ω₂]
  refine exists₂_congr fun m n ↦ ⟨fun h ↦ by simp [← h], fun h ↦ ?_⟩
  rw [← conj_conj z, ← h]
  simp

/-- The lattice sums of the conjugate lattice are the conjugates of the lattice sums:
`G_k(conj Λ) = conj G_k(Λ)`. -/
@[simp] lemma G_star (n : ℕ) : (star L).G n = conj (L.G n) := by
  -- Reindex the sum over `conj Λ` by `l ↦ conj l` from `Λ`.
  let e : L.lattice ≃ (star L).lattice :=
    conjAe.toEquiv.subtypeEquiv fun z ↦ by simp [mem_lattice_star_iff]
  rw [G, G, ← e.tsum_eq, conj_tsum]
  simp [e]

/-- The invariant `g₂` of the conjugate lattice is the conjugate of `g₂`. -/
@[simp] lemma g₂_star : (star L).g₂ = conj L.g₂ := by
  simp [g₂, G_star, map_ofNat]

/-- The invariant `g₃` of the conjugate lattice is the conjugate of `g₃`. -/
@[simp] lemma g₃_star : (star L).g₃ = conj L.g₃ := by
  simp [g₃, G_star, map_ofNat]

end PeriodPair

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
  -- A conjugate basis spans the same area with the opposite orientation.
  have h : conj (conj L.ω₁) * conj L.ω₂ = conj (conj L.ω₁ * L.ω₂) := by simp
  rw [covolume_periodLattice_eq_abs_im (periodLattice_map_conj_eq hL.symm),
    covolume_periodLattice_eq_abs_im hL.symm, PeriodPair.star_ω₁, PeriodPair.star_ω₂, h,
    conj_im, abs_neg]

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
  have key : ∀ (F : WeierstrassCurve ℂ) [F.IsElliptic], F = W.map (algebraMap ℝ ℂ) →
      F.periodLattice = (W.map (algebraMap ℝ ℂ)).periodLattice := by
    rintro F _ rfl
    rfl
  rw [← mem_periodLattice_map_conj, key _ hW]

end WeierstrassCurve
