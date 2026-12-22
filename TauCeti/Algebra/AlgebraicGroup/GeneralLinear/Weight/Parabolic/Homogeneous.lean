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
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Classification of homogeneous general-linear schemes by partial flags

A reduced homogeneous scheme for `GLₙ₊₁` with smooth scheme-theoretic stabilizer is proper
exactly when the stabilizer is conjugate to a standard block parabolic. The block label is
unique. Equivalently, the given scheme is equivariantly isomorphic to the partial flag scheme
of a unique block label. The flag scheme carries the quotient action through
`fppfHomogeneousQuotientStandardWeightIsoFlagScheme`; properness and projectivity agree here.

The label is read off from the stabilizer: when the stabilizer is parabolic, the given scheme
is equivariantly isomorphic to a scheme representing `GLₙ₊₁/P_J` exactly when the type of the
stabilizer is `J`, and it is the point exactly when this type is the full label.

For `GL₃` there are four labels, and the classification lists the four proper homogeneous
schemes: the point, the projective plane of lines, the projective plane of planes, and the
scheme of full flags in `k³`, for the labels `{0, 1}`, `{1}`, `{0}` and `∅`. The two projective
planes are isomorphic schemes, but they are distinct homogeneous `GL₃`-schemes
(`TauCeti.GeneralLinear.nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes`).

The statement concerns the scheme-theoretic stabilizer of the given action, rather than
only the abstract stabilizer on rational points. The conjugation convention is
`P_J.conjugate g = g P_J g⁻¹`.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `isProper_iff_exists_unique_conjugate_standardWeight_eq_stabilizerHopfIdeal`: a homogeneous
  `GLₙ₊₁`-scheme with smooth stabilizer is proper exactly when the stabilizer is conjugate to
  `P_J` for a unique label `J`.
* `isProper_iff_exists_unique_iso_isModHom_flagScheme`: such a scheme is proper exactly when it
  is equivariantly isomorphic to the partial flag scheme of a unique label.
* `parabolicType_stabilizerHopfIdeal_eq`: the stabilizers of any two rational points of a
  homogeneous `GLₙ₊₁`-scheme have the same type.
* `exists_iso_isModHom_iff_parabolicType_stabilizerHopfIdeal_eq` and
  `isIso_hom_iff_parabolicType_stabilizerHopfIdeal_eq_univ`: for a parabolic stabilizer, the
  label of the homogeneous scheme is the type of the stabilizer.
* `isProper_iff_isIso_or_exists_iso_isModHom_projectivePlane_or_flagScheme`: the proper
  homogeneous `GL₃`-schemes with smooth stabilizer are the point, the two projective planes and
  the full flag scheme.
* `isProper_iff_isIso_or_exists_iso_isModHom_projectivePlane_or_flagScheme_of_charZero`: the
  same classification in characteristic zero, without the smoothness hypothesis.

The `GL₃` classification, including its characteristic-zero corollary, follows the pattern of
the `SL₂` classification
`TauCeti.SpecialLinear.Borel.isProper_iff_isIso_or_exists_iso_isModHom_projectiveLine`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§21–23 and §30.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GeneralLinear

attribute [local instance] ModObj.regular

universe u

section Field

variable {k : Type u} [Field k] {n : ℕ} {X : Over (Spec (CommRingCat.of k))}
  [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
    (Spec (CommRingCat.of k))) X]
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}

/-- **The type of a homogeneous scheme does not depend on the point.** If `GLₙ₊₁(k)` acts
transitively on the rational points of `X`, the scheme-theoretic stabilizers of any two
rational points have the same type, since they are conjugate. -/
theorem parabolicType_stabilizerHopfIdeal_eq
    (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
        (Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
          (Spec (CommRingCat.of k)), g • x = y)
    (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) y) =
      parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x) := by
  obtain ⟨g, hg⟩ := SchemeAction.exists_conjugate_stabilizerHopfIdeal_eq _ htrans y
  rw [← hg, parabolicType_conjugate]

end Field

section General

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
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  rw [isProper_iff_exists_unique_conjugate_standardWeight_eq_stabilizerHopfIdeal x htrans hsmooth]
  apply existsUnique_congr
  intro J
  exact (CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal
    _ x htrans (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k J)).symm

/-- **The label of a homogeneous scheme is the type of its stabilizer.** Let the
scheme-theoretic stabilizer of a reduced homogeneous `GLₙ₊₁`-scheme be parabolic, and let `Y`
represent `GLₙ₊₁/P_J`, with its quotient action. Then the given scheme is equivariantly
isomorphic to `Y` exactly when the type of the stabilizer is `J`. -/
theorem exists_iso_isModHom_iff_parabolicType_stabilizerHopfIdeal_eq
    (hpar : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x))
    {J : Finset (Fin n)} {Y : Over (Spec (CommRingCat.of k))}
    (eJ : CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 1))
      (weightParabolicDefiningHopfIdeal k (standardWeight J)) ≅ CommAlgCat.pointsSheaf Y) :
    (let := CommHopfAlgCat.representedQuotientModObj _ _ eJ
      ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅ Y,
        IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
          (Spec (CommRingCat.of k))) e.hom) ↔
      parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x) =
        J := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  rw [parabolicType_eq_iff hpar]
  exact CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal
    _ x htrans eJ

/-- **A homogeneous scheme is the point exactly for the full label.** If the scheme-theoretic
stabilizer of a reduced homogeneous `GLₙ₊₁`-scheme is parabolic, the scheme is the point
`GLₙ₊₁/GLₙ₊₁` exactly when the type of the stabilizer is the full label. -/
theorem isIso_hom_iff_parabolicType_stabilizerHopfIdeal_eq_univ
    (hpar : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x)) :
    IsIso (X ↘ Spec (CommRingCat.of k)) ↔
      parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x) =
        Finset.univ := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  rw [parabolicType_eq_iff hpar, weightParabolicDefiningHopfIdeal_standardWeight_univ]
  simp only [HopfIdeal.conjugate_bot, exists_const, eq_comm (a := ⊥)]
  exact (CommHopfAlgCat.stabilizerHopfIdeal_eq_bot_iff_isIso_hom _ x htrans).symm

end General

section GL3

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
    (Spec (CommRingCat.of k))) (X.asOver (Spec (CommRingCat.of k)))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))] [IsReduced X]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X.asOver (Spec (CommRingCat.of k)))
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      X.asOver (Spec (CommRingCat.of k)),
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
        (Spec (CommRingCat.of k)), g • x = y)

include htrans

/-- **The proper homogeneous `GL₃`-schemes.** A reduced homogeneous `GL₃`-scheme with smooth
scheme-theoretic stabilizer is proper exactly when it is one of the four flag varieties of
`GL₃`: the point, or it is equivariantly isomorphic to the projective plane of lines in `k³`,
to the projective plane of planes in `k³`, or to the scheme of full flags in `k³`. These three
models carry the quotient actions of `GL₃/P_{1}`, `GL₃/P_{0}` and `GL₃/B`, where `{1} = {0}ᶜ` and
`{0} = {1}ᶜ` are the labels of `fppfHomogeneousQuotientStandardWeightIsoGrassmannian`.

The four cases exclude each other: they are the cases where the type of the stabilizer is
`{0, 1}`, `{1}`, `{0}` and `∅` (`isIso_hom_iff_parabolicType_stabilizerHopfIdeal_eq_univ`,
`exists_iso_isModHom_iff_parabolicType_stabilizerHopfIdeal_eq`). -/
theorem isProper_iff_isIso_or_exists_iso_isModHom_projectivePlane_or_flagScheme
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 3))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k 3) x)).obj) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      IsIso (X ↘ Spec (CommRingCat.of k)) ∨
      (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k (0 : Fin 2))
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (Module.Grassmannian.toSpec k (Fin 3 → k) 2),
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) ∨
      -- The label is written `⟨1, _⟩` so that the rank `2 - 1` reduces to `1` during instance
      -- resolution for the transported action.
      (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k ⟨1, Nat.one_lt_two⟩)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (Module.Grassmannian.toSpec k (Fin 3 → k) 1),
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) ∨
      (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme k 2)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            TauCeti.AlgebraicGeometry.flagScheme k (Fin 3 → k) fun l : Fin 2 ↦ 2 - l,
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  let : _root_.IsReduced (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 3)).obj :=
    isReduced_of_smooth k (coordinateHopfAlgebra k 3)
  rw [SchemeAction.isProper_iff_isParabolicOverAlgClosed_stabilizerHopfIdeal
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 3)) x htrans hsmooth,
    isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq (n := 2)]
  -- Each of the four cases says that the stabilizer is conjugate to `P_J` for one label `J`.
  refine Iff.trans ?_ (or_congr
    (CommHopfAlgCat.stabilizerHopfIdeal_eq_bot_iff_isIso_hom _ x htrans)
    (or_congr (CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal
        _ x htrans (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k (0 : Fin 2))).symm
      (or_congr (CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal
          _ x htrans
          (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k ⟨1, Nat.one_lt_two⟩)).symm
        (CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal
          _ x htrans (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme k 2)).symm)))
  have hbot (g : WithConv (coordinateHopfAlgebra k 3 →ₐ[k] k)) :
      (weightParabolicDefiningHopfIdeal k (standardWeight (Finset.univ : Finset (Fin 2)))).conjugate
        g = ⊥ := by
    rw [weightParabolicDefiningHopfIdeal_standardWeight_univ, HopfIdeal.conjugate_bot]
  constructor
  · rintro ⟨J, g, hg⟩
    have hJ : ∀ J : Finset (Fin 2), J = Finset.univ ∨ J = {0}ᶜ ∨ J = {1}ᶜ ∨ J = ∅ := by decide
    rcases hJ J with rfl | rfl | rfl | rfl
    · exact Or.inl (hg ▸ hbot g)
    · exact Or.inr (Or.inl ⟨g, hg⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g, hg⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g, hg⟩))
  · rintro (h | ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨g, hg⟩)
    · exact ⟨Finset.univ, 1, (hbot 1).trans h.symm⟩
    all_goals exact ⟨_, g, hg⟩

/-- **The proper homogeneous `GL₃`-schemes in characteristic zero.** Over an algebraically
closed field of characteristic zero, a reduced homogeneous `GL₃`-scheme is proper exactly when it
is the point, or it is equivariantly isomorphic to the projective plane of lines, the projective
plane of planes, or the scheme of full flags in `k³`. Cartier's theorem makes the stabilizer
smooth. -/
theorem isProper_iff_isIso_or_exists_iso_isModHom_projectivePlane_or_flagScheme_of_charZero
    [CharZero k] :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      IsIso (X ↘ Spec (CommRingCat.of k)) ∨
      (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k (0 : Fin 2))
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (Module.Grassmannian.toSpec k (Fin 3 → k) 2),
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) ∨
      (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k ⟨1, Nat.one_lt_two⟩)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (Module.Grassmannian.toSpec k (Fin 3 → k) 1),
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) ∨
      (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme k 2)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            TauCeti.AlgebraicGeometry.flagScheme k (Fin 3 → k) fun l : Fin 2 ↦ 2 - l,
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) :=
  isProper_iff_isIso_or_exists_iso_isModHom_projectivePlane_or_flagScheme x htrans
    (smoothCommHopfAlgProperty_of_charZero k _)

end GL3

end TauCeti.GeneralLinear
