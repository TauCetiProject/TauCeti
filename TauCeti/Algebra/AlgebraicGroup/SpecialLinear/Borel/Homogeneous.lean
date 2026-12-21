/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Homogeneous
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Iso
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Classification of proper homogeneous `SL₂`-schemes

Let `X` be a reduced scheme of locally finite type over an algebraically closed field `k`, with an
action of `SL₂` transitive on rational points, and let `x` be a rational point of `X`. Suppose the
scheme-theoretic stabilizer of `x` is smooth. Then `X` is proper over `k` exactly when it is one
of the two flag varieties of `SL₂`: the point `SL₂/SL₂`, or the projective line `ℙ¹ = SL₂/B` with
its quotient action. On the level of stabilizers, the stabilizer of `x` is then the whole group or
a conjugate of the upper-triangular subgroup `B`.

The two cases exclude each other: the stabilizer of a point of `ℙ¹` is a proper subgroup.
In characteristic zero Cartier's theorem makes every stabilizer smooth, so the smoothness
hypothesis can be dropped. In characteristic `p` it cannot: `SL₂` acting on `ℙ¹` through the
Frobenius morphism is proper and homogeneous, but its stabilizer, the Frobenius preimage of `B`,
is not smooth, and this action is not equivariantly isomorphic to the standard one.

The statements concern the scheme-theoretic stabilizer of the given action and equivariant
isomorphisms of schemes, not only the abstract action on rational points. The conjugation
convention is `B.conjugate g = g B g⁻¹`.

## Main declarations

All declarations below are in the `TauCeti.SpecialLinear.Borel` namespace.

* `isProper_iff_stabilizerHopfIdeal_eq_bot_or_exists_conjugate_eq`: `X` is proper exactly when
  the stabilizer of `x` is `SL₂` or a conjugate of `B`.
* `isProper_iff_isIso_or_exists_iso_isModHom_projectiveLine`: `X` is proper exactly when it is
  the point or equivariantly isomorphic to the projective line.
* `not_isIso_of_nonempty_iso_projectiveLine`: the two cases exclude each other.
* `isProper_iff_isIso_or_exists_iso_isModHom_projectiveLine_of_charZero`: the classification in
  characteristic zero, with no smoothness hypothesis.

The formalization follows the pattern of
`TauCeti.GeneralLinear.isProper_iff_exists_unique_iso_isModHom_flagScheme`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3 and §30.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16 and Example 17.19.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.SpecialLinear.Borel

attribute [local instance] ModObj.regular

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  [ModObj ((Spec (CommRingCat.of (SpecialLinear.coordinateHopfAlgebra k 2))).asOver
    (Spec (CommRingCat.of k))) (X.asOver (Spec (CommRingCat.of k)))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))] [IsReduced X]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X.asOver (Spec (CommRingCat.of k)))
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      X.asOver (Spec (CommRingCat.of k)),
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of (SpecialLinear.coordinateHopfAlgebra k 2))).asOver
        (Spec (CommRingCat.of k)), g • x = y)

include htrans

/-- A homogeneous `SL₂`-scheme with smooth stabilizer is proper exactly when the
scheme-theoretic stabilizer of a rational point is the whole group or a conjugate of the
upper-triangular subgroup `B`. -/
theorem isProper_iff_stabilizerHopfIdeal_eq_bot_or_exists_conjugate_eq
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2))
      (SchemeAction.stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) x)).obj) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      SchemeAction.stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) x = ⊥ ∨
        ∃ g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k),
          (definingHopfIdeal k).conjugate g =
            SchemeAction.stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) x := by
  rw [SchemeAction.isProper_iff_isParabolicOverAlgClosed_stabilizerHopfIdeal
    (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) x htrans hsmooth,
    isParabolicOverAlgClosed_iff_eq_bot_or_exists_eq_conjugate]
  exact or_congr_right (exists_congr fun _ ↦ eq_comm)

/-- An equivariant isomorphism of a homogeneous `SL₂`-scheme with the projective line `ℙ¹`,
carrying the quotient action of `SL₂/B`, exists exactly when the stabilizer of a rational point
is a conjugate of the upper-triangular subgroup `B`. -/
theorem exists_iso_isModHom_projectiveLine_iff_exists_conjugate_eq :
    (let := CommHopfAlgCat.representedQuotientModObj _ _
        (fppfHomogeneousQuotientIsoProjectiveLine k)
      ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
          Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))),
        IsModHom ((Spec (CommRingCat.of (SpecialLinear.coordinateHopfAlgebra k 2))).asOver
          (Spec (CommRingCat.of k))) e.hom) ↔
      ∃ g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k),
        (definingHopfIdeal k).conjugate g =
          SchemeAction.stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) x := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  exact CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal
    _ x htrans (fppfHomogeneousQuotientIsoProjectiveLine k)

/-- **The proper homogeneous `SL₂`-schemes.** A reduced homogeneous `SL₂`-scheme with smooth
scheme-theoretic stabilizer is proper exactly when it is the point, or it is equivariantly
isomorphic to the projective line `ℙ¹ = SL₂/B` with its quotient action. The two cases exclude
each other by `not_isIso_of_nonempty_iso_projectiveLine`. -/
theorem isProper_iff_isIso_or_exists_iso_isModHom_projectiveLine
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2))
      (SchemeAction.stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) x)).obj) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      IsIso (X ↘ Spec (CommRingCat.of k)) ∨
        let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientIsoProjectiveLine k)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))),
          IsModHom ((Spec (CommRingCat.of (SpecialLinear.coordinateHopfAlgebra k 2))).asOver
            (Spec (CommRingCat.of k))) e.hom := by
  rw [isProper_iff_stabilizerHopfIdeal_eq_bot_or_exists_conjugate_eq x htrans hsmooth,
    exists_iso_isModHom_projectiveLine_iff_exists_conjugate_eq x htrans]
  refine or_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ Iff.rfl
  · let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
    exact CommHopfAlgCat.isIso_hom_of_stabilizerHopfIdeal_eq_bot _ x htrans h
  · have : IsIso (X.asOver (Spec (CommRingCat.of k))).hom := h
    exact CommHopfAlgCat.stabilizerHopfIdeal_eq_bot_of_isIso_hom _ x

omit htrans in
/-- A scheme isomorphic over the base to the projective line is not the base point.
No action or homogeneity assumptions on the scheme are needed. -/
theorem not_isIso_of_nonempty_iso_projectiveLine
    {Y : Over (Spec (CommRingCat.of k))}
    (h : Nonempty (Y ≅
      Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))))) :
    ¬ IsIso Y.hom := by
  intro hiso
  obtain ⟨e⟩ := h
  have hline : IsIso (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))) := by
    -- Expose the structure map of the over-category object to use the triangle identity.
    change IsIso (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))).hom
    rw [← Over.w e.inv]
    infer_instance
  let H := SpecialLinear.coordinateHopfAlgebra k 2
  let eL := fppfHomogeneousQuotientIsoProjectiveLine k
  have hmem := (CommHopfAlgCat.mapMulEquiv_comp_representedQuotientProjection_eq_iff
    H (definingHopfIdeal k) eL (A := CommAlgCat.of k H) (1 : WithConv (H →ₐ[k] H))
      (WithConv.toConv (AlgHom.id k H))).mp (by
        ext1
        rw [← cancel_mono (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))]
        exact (Over.w (Spec.mapMulEquiv (1 : WithConv (H →ₐ[k] H)) ≫
          CommHopfAlgCat.representedQuotientProjection H _ eL)).trans
            (Over.w (Spec.mapMulEquiv (WithConv.toConv (AlgHom.id k H)) ≫
              CommHopfAlgCat.representedQuotientProjection H _ eL)).symm)
  simp only [inv_one, one_mul] at hmem
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker] at hmem
  exact definingHopfIdeal_ne_bot k
    ((HopfIdeal.toIdeal_le_ker_iff_of_injective (f := AlgHom.id k H)
      Function.injective_id).mp hmem)

/-- **The proper homogeneous `SL₂`-schemes in characteristic zero.** Over an algebraically closed
field of characteristic zero, a reduced homogeneous `SL₂`-scheme is proper exactly when it is the
point or equivariantly isomorphic to the projective line. Cartier's theorem makes the stabilizer
smooth. -/
theorem isProper_iff_isIso_or_exists_iso_isModHom_projectiveLine_of_charZero [CharZero k] :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      IsIso (X ↘ Spec (CommRingCat.of k)) ∨
        let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientIsoProjectiveLine k)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))),
          IsModHom ((Spec (CommRingCat.of (SpecialLinear.coordinateHopfAlgebra k 2))).asOver
            (Spec (CommRingCat.of k))) e.hom :=
  isProper_iff_isIso_or_exists_iso_isModHom_projectiveLine x htrans
    (smoothCommHopfAlgProperty_of_charZero k _)

end TauCeti.SpecialLinear.Borel
