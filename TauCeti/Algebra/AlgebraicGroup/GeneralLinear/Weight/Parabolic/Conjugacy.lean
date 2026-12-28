/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Normalizer
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Classification
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.TitsSystem
import TauCeti.GroupTheory.TitsSystem.Parabolic.Conjugate
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Conjugacy classes of parabolic subgroups of `GLₙ₊₁`

For a subset `J` of the adjacent coordinate pairs `Fin n`, let `P_J` be the standard block
parabolic of `GLₙ₊₁`, cut out by `weightParabolicDefiningHopfIdeal k (standardWeight J)`: the
block upper-triangular matrices whose diagonal blocks are the runs of coordinates joined by the
pairs in `J`. This file classifies the parabolic subgroup schemes of `GLₙ₊₁` up to conjugacy by
rational points.

**Conjugate standard parabolics are equal.** Over every field,
`g P_J g⁻¹ = P_K` holds exactly when `J = K` and `g ∈ P_J(k)`. This is an equality of subgroup
schemes, not just of rational points. In particular distinct labels give non-conjugate
parabolics, and each `P_J` is its own pointwise normalizer.

**Every parabolic is conjugate to exactly one standard parabolic.** Over an algebraically
closed field, a closed subgroup scheme of `GLₙ₊₁` is parabolic exactly when it is conjugate to
some `P_J`, and the label `J` is then unique. Its **type** `GeneralLinear.parabolicType I` is
this label. The type is invariant under conjugation and, among parabolic subgroups, two have the
same type exactly when they are conjugate, so `J ↦ P_J` is a bijection from the subsets of
`Fin n` to the conjugacy classes of parabolic subgroups.

Uniqueness follows from the abstract statement `TitsSystem.conj_standardParabolic_eq_iff` for
the general-linear Tits system, whose standard parabolics are the rational points of the `P_J`
(`GeneralLinear.standardParabolic_weightParabolicSimple`). Existence conjugates a parabolic over
the upper-triangular Borel subgroup and applies the classification of reduced closed subgroups
containing it, `GeneralLinear.exists_unique_standardWeight_eq`.

**Every parabolic is self-normalizing.** Over an algebraically closed field, a closed subgroup
scheme `P` of `GLₙ₊₁` containing some Borel subgroup, standard or not, satisfies `g P g⁻¹ = P`
exactly when `g ∈ P(k)`, and `P(k)` is its own normalizer in `GLₙ₊₁(k)`.
This transports the self-normalization of the upper-triangular subgroup along conjugation.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `conjugate_weightParabolicDefiningHopfIdeal_standardWeight_eq_iff`: `g P_J g⁻¹ = P_K` exactly
  when `J = K` and `g ∈ P_J(k)`.
* `isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq`: the parabolic subgroups
  are the conjugates of the standard block parabolics.
* `exists_unique_conjugate_standardWeight_eq`: a parabolic subgroup is conjugate to exactly one
  standard block parabolic.
* `parabolicType`: the label of the standard block parabolic conjugate to a closed subgroup.
* `parabolicType_conjugate`, `parabolicType_eq_iff` and
  `exists_conjugate_eq_iff_parabolicType_eq`: the type is a complete conjugacy invariant of
  parabolic subgroups.
* `parabolicConjugacyClassEquiv`: the bijection `J ↦ P_J` from the subsets of `Fin n` to the
  conjugacy classes of parabolic subgroups, with inverse the type.
* `conjugate_eq_self_iff_of_isBorelOverAlgClosed_of_le` and
  `normalizer_quotientPointsSubgroup_of_isBorelOverAlgClosed_of_le`: every parabolic subgroup is
  its own normalizer.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §29.3 and §30.1.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49 and Theorem 21.91.
* N. Bourbaki, *Groupes et algèbres de Lie*, Ch. IV, §2, nos. 5–6.
-/

public section

open Pointwise

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- **Conjugate standard block parabolics of `GLₙ₊₁` are equal.** Over every field,
conjugation by a rational point `g` carries `P_J` onto `P_K` exactly when `J = K`
and `g` is a rational point of `P_J`. With `HopfIdeal.conjugate` cutting out `g P g⁻¹`, this is
an equality of closed subgroup schemes. -/
theorem conjugate_weightParabolicDefiningHopfIdeal_standardWeight_eq_iff
    (J K : Finset (Fin n)) (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) :
    (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g =
        weightParabolicDefiningHopfIdeal k (standardWeight K) ↔
      J = K ∧ g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k (n + 1))
        (weightParabolicDefiningHopfIdeal k (standardWeight J)) (CommAlgCat.of k k) := by
  refine ⟨fun h ↦ ?_, fun ⟨hJK, hg⟩ ↦ ?_⟩
  · let T := glTitsSystem k n
    let e := pointsMulEquiv (R := k) (A := k) (n + 1)
    -- On rational points, `g⁻¹ y g` lies in `P_J` exactly when `y` lies in `P_K`.
    have hpoints (y : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) :
        g⁻¹ * y * g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k (n + 1))
            (weightParabolicDefiningHopfIdeal k (standardWeight J)) (CommAlgCat.of k k) ↔
          y ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k (n + 1))
            (weightParabolicDefiningHopfIdeal k (standardWeight K)) (CommAlgCat.of k k) := by
      have key := CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff
        (weightParabolicDefiningHopfIdeal k (standardWeight J)) g (g⁻¹ * y * g)
      simp only [h, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] at key
      rw [mul_assoc]
      exact key.symm
    -- Hence the matrix conjugation by `g` carries the Tits-system parabolic of `J` onto that
    -- of `K`.
    have hconj : MulAut.conj (e g) • T.standardParabolic (weightParabolicSimple k
        (standardWeight J)) = T.standardParabolic (weightParabolicSimple k (standardWeight K)) := by
      rw [standardParabolic_weightParabolicSimple k _ (standardWeight_antitone J),
        standardParabolic_weightParabolicSimple k _ (standardWeight_antitone K)]
      ext m
      obtain ⟨y, rfl⟩ := e.surjective m
      simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv, ← map_mul]
      rw [pointsMulEquiv_mem_weightParabolicPoints_iff,
        pointsMulEquiv_mem_weightParabolicPoints_iff, hpoints]
    obtain ⟨hsimple, hg⟩ := (T.conj_standardParabolic_eq_iff _ _ _).mp hconj
    rw [standardParabolic_weightParabolicSimple k _ (standardWeight_antitone J),
      pointsMulEquiv_mem_weightParabolicPoints_iff] at hg
    refine ⟨Finset.ext fun i ↦ ?_, hg⟩
    rw [← glTitsSystemSimple_mem_weightParabolicSimple_standardWeight_iff k J i, hsimple,
      glTitsSystemSimple_mem_weightParabolicSimple_standardWeight_iff]
  · rw [← hJK]
    exact HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _ hg

/-- Two conjugates of standard block parabolics that coincide have the same label. -/
theorem eq_of_conjugate_standardWeight_eq_conjugate {J K : Finset (Fin n)}
    {g h : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)}
    (hgh : (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g =
      (weightParabolicDefiningHopfIdeal k (standardWeight K)).conjugate h) :
    J = K := by
  refine ((conjugate_weightParabolicDefiningHopfIdeal_standardWeight_eq_iff J K (h⁻¹ * g)).mp
    ?_).1
  rw [HopfIdeal.conjugate_mul, hgh, HopfIdeal.conjugate_inv_conjugate]

/-- **Closed overgroups of Borel subgroups of `GLₙ₊₁` are self-normalizing.** Over an
algebraically closed field, let `P` be a closed subgroup scheme of `GLₙ₊₁` containing some Borel
subgroup, for instance a parabolic subgroup. A rational point `g` satisfies `g P g⁻¹ = P` exactly
when `g ∈ P(k)`. Unlike `conjugate_weightParabolicDefiningHopfIdeal_standardWeight_eq_iff`, `P`
need not contain the upper-triangular subgroup, and it need not be reduced. -/
theorem conjugate_eq_self_iff_of_isBorelOverAlgClosed_of_le
    {I C : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hC : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) C)
    (hIC : I ≤ C) (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) :
    I.conjugate g = I ↔ g ∈ CommHopfAlgCat.quotientPointsSubgroup
      (coordinateHopfAlgebra k (n + 1)) I (CommAlgCat.of k k) :=
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hC).1
  (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1)).conjugate_eq_self_iff_of_le
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp) hC hIC g

/-- **Every parabolic subgroup of `GLₙ₊₁` is its own normalizer.** Over an algebraically closed
field, let `P` be a closed subgroup scheme of `GLₙ₊₁` containing some Borel subgroup, for instance
a parabolic subgroup. Then `P(k)` is its own normalizer in `GLₙ₊₁(k)`. -/
theorem normalizer_quotientPointsSubgroup_of_isBorelOverAlgClosed_of_le
    {I C : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hC : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) C)
    (hIC : I ≤ C) :
    Subgroup.normalizer (CommHopfAlgCat.quotientPointsSubgroup
        (coordinateHopfAlgebra k (n + 1)) I (CommAlgCat.of k k) : Set _) =
      CommHopfAlgCat.quotientPointsSubgroup
        (coordinateHopfAlgebra k (n + 1)) I (CommAlgCat.of k k) :=
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hC).1
  (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1)
    ).normalizer_quotientPointsSubgroup_of_le
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp) hC hIC

section AlgClosed

variable [IsAlgClosed k]

/-- **The parabolic subgroups of `GLₙ₊₁` are the conjugates of the standard block
parabolics.** Over an algebraically closed field, a closed subgroup scheme of `GLₙ₊₁` is
parabolic exactly when some rational point conjugates a standard block parabolic `P_J` onto
it. -/
theorem isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq
    (I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))) :
    HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I ↔
      ∃ J : Finset (Fin n), ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
        (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g = I := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · -- Conjugate `I` over the upper-triangular Borel subgroup and read off its block label.
    obtain ⟨g, hg⟩ :=
      hI.exists_conjugate_le (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1))
    let _ : Algebra.Smooth k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1))
        (I.conjugate g)) :=
      (smoothCommHopfAlgProperty_iff _).mp (hI.conjugate g).smooth
    let _ : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1))
        (I.conjugate g)) :=
      isReduced_of_smooth k _
    obtain ⟨J, hJ, -⟩ := exists_unique_standardWeight_eq k (I.conjugate g) hg
    exact ⟨J, g⁻¹, by rw [← hJ, HopfIdeal.conjugate_inv_conjugate]⟩
  · rintro ⟨J, g, rfl⟩
    exact (isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _).conjugate g

/-- **Every parabolic subgroup of `GLₙ₊₁` is conjugate to exactly one standard block
parabolic.** Over an algebraically closed field, the label `J` of a standard block parabolic
`P_J` conjugate to a parabolic subgroup is unique. -/
theorem exists_unique_conjugate_standardWeight_eq
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I) :
    ∃! J : Finset (Fin n), ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g = I := by
  obtain ⟨J, g, hg⟩ := (isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq I).mp hI
  exact ⟨J, ⟨g, hg⟩, fun K ⟨h, hh⟩ ↦
    eq_of_conjugate_standardWeight_eq_conjugate (hh.trans hg.symm)⟩

end AlgClosed

section ParabolicType

open Classical in
/-- The **type** of a closed subgroup scheme `I` of `GLₙ₊₁`: the label `J` of a standard block
parabolic `P_J` that some rational point conjugates onto `I`. Over every field
this label is unique (`parabolicType_conjugate_standardWeight`), and over an
algebraically closed field such a label exists exactly when `I` is parabolic
(`isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq`). When no such label exists,
the type is `∅` by convention. -/
noncomputable def parabolicType (I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))) :
    Finset (Fin n) :=
  if h : ∃ J : Finset (Fin n), ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g = I then
    h.choose
  else ∅

/-- The type of a conjugate of the standard block parabolic `P_J` is `J`. -/
theorem parabolicType_conjugate_standardWeight (J : Finset (Fin n))
    (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) :
    parabolicType ((weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g) = J := by
  have h : ∃ K : Finset (Fin n), ∃ h : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      (weightParabolicDefiningHopfIdeal k (standardWeight K)).conjugate h =
        (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g := ⟨J, g, rfl⟩
  rw [parabolicType, dite_eq_left h]
  obtain ⟨h', hh'⟩ := h.choose_spec
  exact eq_of_conjugate_standardWeight_eq_conjugate hh'

/-- The type of the standard block parabolic `P_J` is `J`. -/
@[simp]
theorem parabolicType_standardWeight (J : Finset (Fin n)) :
    parabolicType (weightParabolicDefiningHopfIdeal k (standardWeight J)) = J := by
  simpa only [HopfIdeal.conjugate_one] using parabolicType_conjugate_standardWeight J 1

/-- **The type is invariant under conjugation** by rational points. This holds for every
closed subgroup scheme, parabolic or not. -/
@[simp]
theorem parabolicType_conjugate (I : HopfIdeal k (coordinateHopfAlgebra k (n + 1)))
    (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) :
    parabolicType (I.conjugate g) = parabolicType I := by
  by_cases hI : ∃ J : Finset (Fin n), ∃ h : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate h = I
  · obtain ⟨J, h, rfl⟩ := hI
    rw [← HopfIdeal.conjugate_mul, parabolicType_conjugate_standardWeight,
      parabolicType_conjugate_standardWeight]
  · have hIg : ¬∃ J : Finset (Fin n), ∃ h : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
        (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate h = I.conjugate g :=
      fun ⟨J, h, hh⟩ ↦ hI ⟨J, g⁻¹ * h, by rw [HopfIdeal.conjugate_mul, hh,
        HopfIdeal.conjugate_inv_conjugate]⟩
    rw [parabolicType, dite_eq_right hIg, parabolicType, dite_eq_right hI]

variable [IsAlgClosed k]

/-- A parabolic subgroup of `GLₙ₊₁` is conjugate to the standard block parabolic of its type. -/
theorem exists_conjugate_standardWeight_parabolicType_eq
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I) :
    ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      (weightParabolicDefiningHopfIdeal k (standardWeight (parabolicType I))).conjugate g = I := by
  obtain ⟨J, g, rfl⟩ := (isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq I).mp hI
  exact ⟨g, by rw [parabolicType_conjugate_standardWeight]⟩

/-- The type of a parabolic subgroup of `GLₙ₊₁` is `J` exactly when the subgroup is conjugate
to the standard block parabolic `P_J`. -/
theorem parabolicType_eq_iff {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I)
    (J : Finset (Fin n)) :
    parabolicType I = J ↔ ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g = I := by
  refine ⟨fun hIJ ↦ hIJ ▸ exists_conjugate_standardWeight_parabolicType_eq hI, ?_⟩
  rintro ⟨g, rfl⟩
  exact parabolicType_conjugate_standardWeight J g

/-- **Parabolic subgroups of `GLₙ₊₁` are conjugate exactly when they have the same type.** -/
theorem exists_conjugate_eq_iff_parabolicType_eq
    {I I' : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I)
    (hI' : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I') :
    (∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k), I.conjugate g = I') ↔
      parabolicType I = parabolicType I' := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ (parabolicType_conjugate I g).symm, fun hII' ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_conjugate_standardWeight_parabolicType_eq hI
  obtain ⟨g', hg'⟩ := exists_conjugate_standardWeight_parabolicType_eq hI'
  refine ⟨g' * g⁻¹, ?_⟩
  rw [← hg, ← hg', hII', ← HopfIdeal.conjugate_mul, mul_assoc, inv_mul_cancel, mul_one]

variable (k n) in
/-- **Conjugacy classes of parabolic subgroups of `GLₙ₊₁` are labelled by subsets of
`Fin n`.** Over an algebraically closed field, `J ↦ P_J` is a bijection from the subsets of the
adjacent coordinate pairs to the orbits, under conjugation by rational points, of the parabolic
subgroup schemes of `GLₙ₊₁`. The inverse sends a conjugacy class to its type. -/
noncomputable def parabolicConjugacyClassEquiv :
    Finset (Fin n) ≃
      {O : MulAction.orbitRel.Quotient (WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k))
          (HopfIdeal k (coordinateHopfAlgebra k (n + 1))) //
        ∀ I ∈ O.orbit, HopfIdeal.IsParabolicOverAlgClosed k
          (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I} where
  toFun J := ⟨Quotient.mk'' (weightParabolicDefiningHopfIdeal k (standardWeight J)), by
    rintro _ ⟨g, rfl⟩
    simp only [HopfIdeal.smul_eq_conjugate]
    exact (isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _).conjugate g⟩
  invFun O := Quotient.liftOn' O.val parabolicType fun _ _ ⟨g, hg⟩ ↦ by
    simp only [← hg, HopfIdeal.smul_eq_conjugate, parabolicType_conjugate]
  left_inv := parabolicType_standardWeight
  right_inv := by
    rintro ⟨O, hO⟩
    induction O using Quotient.inductionOn with | h I => ?_
    obtain ⟨g, hg⟩ := exists_conjugate_standardWeight_parabolicType_eq
      (hO I (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl))
    have hP := HopfIdeal.conjugate_inv_conjugate
      (weightParabolicDefiningHopfIdeal k (standardWeight (parabolicType I))) g
    rw [hg] at hP
    exact Subtype.ext (Quotient.sound' ⟨g⁻¹, (HopfIdeal.smul_eq_conjugate _ _).trans hP⟩)

/-- The conjugacy class labelled by `J` is the class of the standard block parabolic `P_J`. -/
@[simp]
theorem coe_parabolicConjugacyClassEquiv_apply (J : Finset (Fin n)) :
    (parabolicConjugacyClassEquiv k n J :
        MulAction.orbitRel.Quotient (WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k))
          (HopfIdeal k (coordinateHopfAlgebra k (n + 1)))) =
      Quotient.mk'' (weightParabolicDefiningHopfIdeal k (standardWeight J)) := by
  unfold parabolicConjugacyClassEquiv
  rfl

/-- The label of the conjugacy class of a parabolic subgroup is its type. -/
@[simp]
theorem parabolicConjugacyClassEquiv_symm_apply_mk
    (I : HopfIdeal k (coordinateHopfAlgebra k (n + 1)))
    (hI : ∀ I' ∈ MulAction.orbitRel.Quotient.orbit (Quotient.mk'' I : MulAction.orbitRel.Quotient
        (WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k))
        (HopfIdeal k (coordinateHopfAlgebra k (n + 1)))),
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) I') :
    (parabolicConjugacyClassEquiv k n).symm ⟨Quotient.mk'' I, hI⟩ = parabolicType I := by
  unfold parabolicConjugacyClassEquiv
  rfl

end ParabolicType

end TauCeti.GeneralLinear
