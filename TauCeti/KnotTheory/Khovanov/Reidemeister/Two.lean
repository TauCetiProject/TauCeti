/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.PDCode.Oriented.ClaspInsertion
import TauCeti.KnotTheory.Khovanov.Resolution.Reidemeister.Two

/-!
# The normalized Khovanov complex under the second Reidemeister move

Inserting a clasp between two arcs of an oriented PD-code, with a planar result, preserves the
normalized Khovanov complex up to chain homotopy equivalence in each quantum degree
(`TauCeti.OrientedPDCode.nonempty_homotopyEquiv_khovanovComplex_insertClasp`), and hence Khovanov
homology in every bidegree
(`TauCeti.OrientedPDCode.nonempty_iso_khovanovHomology_insertClasp`), over any commutative
coefficient ring and for both choices of the upper strand.

The unnormalized complex moves up by one in the cochain degree and by one in the quantum degree
(`TauCeti.PDCode.nonempty_homotopyEquiv_khovanovBracket_insertClasp`). Whatever the directions of
the two arcs, the clasp adds one positive and one negative crossing, so the normalization lowers
the cochain degree by `1` and the quantum degree by `2 - 1 = 1`, and the shifts cancel.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §5.3
  (invariance under the second Reidemeister move).
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.5.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace TauCeti.OrientedPDCode

universe u

variable {n : ℕ} (D : OrientedPDCode n) {p q : Fin (4 * n)} (b : Bool) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p) (hC : (D.toPDCode.insertClasp p q b hqp hqe).IsPlanar)
  (R : Type u) [CommRing R]

/-- **The normalized Khovanov complex is invariant under the second Reidemeister move** on two
arcs: inserting a clasp between two arcs of an oriented code, with a planar result, preserves each
quantum component of the normalized Khovanov complex up to chain homotopy equivalence. -/
theorem nonempty_homotopyEquiv_khovanovComplex_insertClasp (j : ℤ) :
    Nonempty (HomotopyEquiv
      ((D.insertClasp p q b hqp hqe).khovanovComplex
        (by simpa only [toPDCode_insertClasp] using hC) R j)
      (D.khovanovComplex hC.of_insertClasp R j)) := by
  let k := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  exact (D.toPDCode.nonempty_homotopyEquiv_khovanovBracket_insertClasp b hqp hqe hC R (k + 1)).map
    fun e ↦ D.khovanovComplexHomotopyEquivOfBracket _ R (D.insertClasp p q b hqp hqe) _
      (k := k + 1 - 1) (k' := k + 1) (s := -1) (by simp [k]; ring) (by simp [k]) (by simp)
      (by simpa only [toPDCode_insertClasp] using e)

/-- **Khovanov homology is invariant under the second Reidemeister move** on two arcs, in every
bidegree. -/
theorem nonempty_iso_khovanovHomology_insertClasp (i j : ℤ) :
    Nonempty ((D.insertClasp p q b hqp hqe).khovanovHomology
        (by simpa only [toPDCode_insertClasp] using hC) R i j ≅
      D.khovanovHomology hC.of_insertClasp R i j) :=
  (D.nonempty_homotopyEquiv_khovanovComplex_insertClasp b hqp hqe hC R j).map
    fun e ↦ e.toHomologyIso i

end TauCeti.OrientedPDCode
