/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Conjugacy
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Homogeneous
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Flag
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Iso
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected

/-!
# Classification of homogeneous general-linear schemes by partial flags

A reduced homogeneous scheme for `GLₙ₊₁` with smooth scheme-theoretic stabilizer is proper
exactly when the stabilizer is conjugate to a standard block parabolic. The block label is
unique. Equivalently, the given scheme is equivariantly isomorphic to the partial flag scheme
of a unique block label. The flag scheme carries the quotient action through
`fppfHomogeneousQuotientStandardWeightIsoFlagScheme`; properness and projectivity agree here.

The statement concerns the scheme-theoretic stabilizer of the given action, rather than
only the abstract stabilizer on rational points. The conjugation convention is
`P_J.conjugate g = g P_J g⁻¹`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§21–23 and §30.1.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GeneralLinear

attribute [local instance] ModObj.regular

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
    (Spec (CommRingCat.of k))) (X.asOver (Spec (CommRingCat.of k)))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))] [IsReduced X]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X.asOver (Spec (CommRingCat.of k)))
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      X.asOver (Spec (CommRingCat.of k)),
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
        (Spec (CommRingCat.of k)), g • x = y)

include htrans

/-- A homogeneous `GLₙ₊₁`-scheme with smooth stabilizer is proper exactly when the
scheme-theoretic stabilizer is conjugate to a standard block parabolic of a unique label.
Uniqueness is of the label, not of the conjugating rational point. -/
theorem isProper_iff_exists_unique_conjugate_standardWeight_eq_stabilizerHopfIdeal
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x)).obj) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      ∃! J : Finset (Fin n), ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
        (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g =
          SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x := by
  let : _root_.IsReduced (FiniteTypeCommHopfAlgCat.of k
      (coordinateHopfAlgebra k (n + 1))).obj :=
    isReduced_of_smooth k (coordinateHopfAlgebra k (n + 1))
  rw [SchemeAction.isProper_iff_isParabolicOverAlgClosed_stabilizerHopfIdeal
    (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) x htrans hsmooth]
  exact ⟨exists_unique_conjugate_standardWeight_eq, fun h ↦
    (isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq _).mpr
      (ExistsUnique.exists h)⟩

/-- **Classification by partial flag varieties.** A reduced homogeneous `GLₙ₊₁`-scheme with
smooth scheme-theoretic stabilizer is proper exactly when it is equivariantly isomorphic to
the partial flag scheme of a unique standard block label. The action on each flag scheme is
the quotient action, transported through its native fppf quotient comparison. -/
theorem isProper_iff_exists_unique_iso_isModHom_flagScheme
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x)).obj) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      ∃! J : Finset (Fin n),
        let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k J)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            AlgebraicGeometry.flagScheme k (Fin (n + 1) → k)
              (fun l : Fin Jᶜ.card ↦ (Finset.Iic (Jᶜ.orderEmbOfFin rfl l).castSucc)ᶜ.card),
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
            (Spec (CommRingCat.of k))) e.hom := by
  let H := coordinateHopfAlgebra k (n + 1)
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  let eX := SchemeAction.fppfHomogeneousQuotientStabilizerIso H x htrans
  have : IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (CommHopfAlgCat.representedQuotientProjection H _ eX) := by
    rw [SchemeAction.representedQuotientProjection_fppfHomogeneousQuotientStabilizerIso]
    exact isModHom_orbitMap _ rfl x
  rw [isProper_iff_exists_unique_conjugate_standardWeight_eq_stabilizerHopfIdeal x htrans hsmooth]
  apply existsUnique_congr
  intro J
  let eJ := fppfHomogeneousQuotientStandardWeightIsoFlagScheme k J
  let := CommHopfAlgCat.representedQuotientModObj H _ eJ
  have := CommHopfAlgCat.isModHom_representedQuotientProjection H _ eJ
  exact (CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq eX eJ).symm

end TauCeti.GeneralLinear
