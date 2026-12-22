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

The label of the partial flag variety is the type of the stabilizer
(`TauCeti.GeneralLinear.parabolicType`): `X` is equivariantly isomorphic to a scheme
representing `GLₙ₊₁/P_J` exactly when `X` is proper and its stabilizer has type `J`, and `X` is
the point exactly when it is proper and its stabilizer has the full type.

For `GL₃` this lists the proper homogeneous schemes explicitly. The four labels `{0, 1}`, `{1}`,
`{0}` and `∅` give the point, the projective plane of lines in `k³`, the projective plane of planes
in `k³`, and the full flag scheme of a line inside a plane. The three nontrivial models carry the
quotient actions transported through `fppfHomogeneousQuotientIsoGrassmannianLines`,
`fppfHomogeneousQuotientIsoGrassmannianPlanes` and `fppfHomogeneousQuotientIsoFullFlagScheme`.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `isProper_iff_exists_unique_iso_isModHom_flagScheme`: a homogeneous `GLₙ₊₁`-scheme with
  smooth stabilizer is proper exactly when it is a partial flag scheme of a unique label.
* `exists_iso_isModHom_iff_isProper_and_parabolicType_eq`: it is equivariantly isomorphic to
  `GLₙ₊₁/P_J` exactly when it is proper and its stabilizer has type `J`.
* `isIso_iff_isProper_and_parabolicType_eq_univ`: it is the point exactly when it is proper and
  its stabilizer has the full type.
* `isProper_iff_isIso_or_exists_iso_isModHom_grassmannian_or_flagScheme`: **the proper
  homogeneous `GL₃`-schemes** are the point, the two projective planes and the full flag scheme.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§21–23 and §30.1.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GeneralLinear

attribute [local instance] ModObj.regular

universe u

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

/-- **The stabilizer type determines the partial flag variety.** For a reduced homogeneous
`GLₙ₊₁`-scheme with smooth stabilizer, the scheme-theoretic stabilizer of `x` is conjugate to the
standard block parabolic `P_J` exactly when the scheme is proper and the stabilizer has type `J`.
Since the type is a function of the stabilizer, at most one label `J` occurs. -/
theorem exists_conjugate_standardWeight_eq_stabilizerHopfIdeal_iff
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x)).obj)
    (J : Finset (Fin n)) :
    (∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
        (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g =
          SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x) ↔
      IsProper (X ↘ Spec (CommRingCat.of k)) ∧
        parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x) =
          J := by
  rw [isProper_iff_exists_unique_conjugate_standardWeight_eq_stabilizerHopfIdeal x htrans hsmooth]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨J, ⟨g, hg⟩, fun K ⟨h, hh⟩ ↦
      eq_of_conjugate_standardWeight_eq_conjugate (hh.trans hg.symm)⟩,
      hg ▸ parabolicType_conjugate_standardWeight J g⟩
  · rintro ⟨⟨K, ⟨g, hg⟩, -⟩, hK⟩
    obtain rfl : K = J := by rw [← hK, ← hg, parabolicType_conjugate_standardWeight]
    exact ⟨g, hg⟩

/-- **Equivariant isomorphism with `GLₙ₊₁/P_J` is detected by the stabilizer type.** A reduced
homogeneous `GLₙ₊₁`-scheme with smooth stabilizer is equivariantly isomorphic to a scheme
representing `GLₙ₊₁/P_J`, with its quotient action, exactly when it is proper and the
scheme-theoretic stabilizer of `x` has type `J`. -/
theorem exists_iso_isModHom_iff_isProper_and_parabolicType_eq
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x)).obj)
    {J : Finset (Fin n)} {Y : Over (Spec (CommRingCat.of k))}
    (eJ : CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 1))
      (weightParabolicDefiningHopfIdeal k (standardWeight J)) ≅ CommAlgCat.pointsSheaf Y) :
    (let := CommHopfAlgCat.representedQuotientModObj _ _ eJ
      ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅ Y,
        IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
          (Spec (CommRingCat.of k))) e.hom) ↔
      IsProper (X ↘ Spec (CommRingCat.of k)) ∧
        parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x) =
          J := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  rw [CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal _ x htrans eJ]
  exact exists_conjugate_standardWeight_eq_stabilizerHopfIdeal_iff x htrans hsmooth J

/-- **The point is the homogeneous scheme of full type.** A reduced homogeneous `GLₙ₊₁`-scheme
with smooth stabilizer is the point `Spec k` exactly when it is proper and the
scheme-theoretic stabilizer of `x` has the full type `Finset.univ`, so that `P_univ = GLₙ₊₁`. -/
theorem isIso_iff_isProper_and_parabolicType_eq_univ
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x)).obj) :
    IsIso (X ↘ Spec (CommRingCat.of k)) ↔
      IsProper (X ↘ Spec (CommRingCat.of k)) ∧
        parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) x) =
          Finset.univ := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  rw [← exists_conjugate_standardWeight_eq_stabilizerHopfIdeal_iff x htrans hsmooth,
    weightParabolicDefiningHopfIdeal_standardWeight_univ]
  simp only [HopfIdeal.conjugate_bot, exists_const]
  exact (CommHopfAlgCat.stabilizerHopfIdeal_eq_bot_iff_isIso_hom _ x htrans).symm.trans eq_comm

end General

/-! ### The four homogeneous varieties of `GL₃` -/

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

/-- **The proper homogeneous `GL₃`-schemes.** A reduced homogeneous `GL₃`-scheme `X` with smooth
scheme-theoretic stabilizer is proper exactly when it is one of the following four, with the
quotient action of `GL₃` on each model:

* the point `Spec k`, for the type `{0, 1}`;
* the projective plane of lines in `k³`, for the type `{1}`;
* the projective plane of planes in `k³`, for the type `{0}`;
* the full flag scheme of a line inside a plane in `k³`, for the type `∅`.

These cases exclude each other: each one holds exactly when `X` is proper and the stabilizer of
`x` has the corresponding type (`isIso_iff_isProper_and_parabolicType_eq_univ` and
`exists_iso_isModHom_iff_isProper_and_parabolicType_eq`). The two projective planes are
isomorphic schemes, but not `GL₃`-equivariantly
(`nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes`). -/
theorem isProper_iff_isIso_or_exists_iso_isModHom_grassmannian_or_flagScheme
    (hsmooth : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 3))
      (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k 3) x)).obj) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      IsIso (X ↘ Spec (CommRingCat.of k)) ∨
        (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientIsoGrassmannianLines k)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (Module.Grassmannian.toSpec k (Fin 3 → k) 2),
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) ∨
        (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientIsoGrassmannianPlanes k)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            Over.mk (Module.Grassmannian.toSpec k (Fin 3 → k) 1),
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) ∨
        (let := CommHopfAlgCat.representedQuotientModObj _ _
          (fppfHomogeneousQuotientIsoFullFlagScheme k)
        ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅
            TauCeti.AlgebraicGeometry.flagScheme k (Fin 3 → k) ![2, 1],
          IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
            (Spec (CommRingCat.of k))) e.hom) := by
  rw [isIso_iff_isProper_and_parabolicType_eq_univ (n := 2) x htrans hsmooth,
    exists_iso_isModHom_iff_isProper_and_parabolicType_eq (n := 2) x htrans hsmooth,
    exists_iso_isModHom_iff_isProper_and_parabolicType_eq (n := 2) x htrans hsmooth,
    exists_iso_isModHom_iff_isProper_and_parabolicType_eq (n := 2) x htrans hsmooth]
  have hJ : ∀ J : Finset (Fin 2), J = Finset.univ ∨ J = {1} ∨ J = {0} ∨ J = ∅ := by decide
  constructor
  · intro h
    rcases hJ (parabolicType (SchemeAction.stabilizerHopfIdeal (coordinateHopfAlgebra k 3) x))
      with hJ | hJ | hJ | hJ <;> simp only [h, hJ, true_and, true_or, or_true]
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact h

end GL3

end TauCeti.GeneralLinear
