/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.RightMul
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Parabolic

/-!
# Closed orbits of `SL₂` in projective space

Over an algebraically closed field of characteristic zero, let `SL₂` act on the projective space of
a finite-dimensional representation, and let `m` be a nonzero vector whose orbit in projective space
is closed. The orbit scheme of `[m]` is then proper, so the stabilizer of the line `k ∙ m` is a
parabolic subgroup of `SL₂`: the whole group or a Borel subgroup. If the line is not stable under
`SL₂`, its orbit is therefore isomorphic to `SL₂/B`, the projective line.

## Main results

* `TauCeti.SpecialLinear.Borel.`
  `nonempty_projectiveOrbitScheme_iso_projectiveLine_of_isClosed`: a closed orbit of `SL₂` in
  projective space that is not a fixed point is a projective line.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, Section 21.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.SpecialLinear.Borel

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M] [Module.Finite k M]

/-- **A closed orbit of `SL₂` in projective space that is not a fixed point is a projective line.**
The hypothesis on the stabilizer says that `SL₂` does not preserve the line `k ∙ m`; otherwise the
orbit is a point. The isomorphism is one of schemes over `k`. -/
theorem nonempty_projectiveOrbitScheme_iso_projectiveLine_of_isClosed
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range
      (Comodule.projectiveOrbitMap (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm)))
    (hstab : (k ∙ m).stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) ≠ ⊥) :
    Nonempty (Over.mk (Comodule.projectiveOrbitToSpec
        (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) ≅
      Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))) := by
  let e := Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints
    (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm
  have hparabolic := (isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero _
    e).mp ((Comodule.isProper_projectiveOrbitToSpec_iff_isClosed m hm).mpr hclosed)
  obtain ⟨g, hg⟩ := ((isParabolicOverAlgClosed_iff_eq_bot_or_exists_eq_conjugate _).mp
    hparabolic).resolve_left hstab
  have := (CommHopfAlgCat.isIso_fppfHomogeneousQuotientRightMul_iff _ g hg.ge).mpr hg.symm
  exact ⟨(CommAlgCat.pointsSheafFunctor k).preimageIso (e.symm ≪≫
    asIso (CommHopfAlgCat.fppfHomogeneousQuotientRightMul _ g hg.ge) ≪≫
    fppfHomogeneousQuotientIsoProjectiveLine k)⟩

end TauCeti.SpecialLinear.Borel
