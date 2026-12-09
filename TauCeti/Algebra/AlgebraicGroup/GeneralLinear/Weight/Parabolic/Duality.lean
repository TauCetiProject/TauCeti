/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Congr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Equivariant

/-!
# Duality of partial flag varieties of `GLₙ₊₁`

Let `w₀` be the permutation matrix of the order-reversing permutation `i ↦ n - i` of the
coordinates of `Rⁿ⁺¹`. The automorphism

```text
θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹
```

of `GLₙ₊₁` preserves the upper-triangular subgroup and reverses the order of the simple roots:
it carries the standard block parabolic `P_J` onto `P_{J*}`, where `J* = {n - 1 - j | j ∈ J}` is the
reversed label. Over any commutative ring `R`, `θ` therefore induces an isomorphism of fppf
homogeneous quotients `GLₙ₊₁/P_J ≅ GLₙ₊₁/P_{J*}`, and of any schemes representing them.
Classically this is the duality of partial flag varieties sending a flag of subspaces of `Rⁿ⁺¹` to
the flag of their annihilators in the dual space.

The isomorphism is not `GLₙ₊₁`-equivariant unless `J* = J`. For `n = 2` the labels `{0}` and `{1}`
give the projective plane of planes and the projective plane of lines in `k³`: they are
isomorphic schemes, but over an algebraically closed field no `GL₃`-equivariant isomorphism
relates them (`TauCeti.GeneralLinear.nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes`).

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `reverseInverseTransposeCoordinateIso`: the coordinate automorphism of `θ`.
* `pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso`: `θ` on matrices.
* `comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight`: `θ` carries `P_J`
  onto `P_{J*}`.
* `fppfHomogeneousQuotientStandardWeightRevIso`: the isomorphism `GLₙ₊₁/P_J ≅ GLₙ₊₁/P_{J*}`.
* `nonempty_iso_of_standardWeight_map_revPerm`: schemes representing `GLₙ₊₁/P_J` and
  `GLₙ₊₁/P_{J*}` are isomorphic over `Spec R`.
* `nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes`: the two projective planes of
  `GL₃` are isomorphic, but not `GL₃`-equivariantly.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §30.1 (standard parabolic subgroups).
-/

public section

open CategoryTheory AlgebraicGeometry WithConv CommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The coordinate Hopf-algebra automorphism of `GLₙ₊₁` over `R` of the group automorphism
`g ↦ w₀ (g⁻¹)ᵀ w₀⁻¹`, where `w₀` is the permutation matrix reversing the coordinates. -/
noncomputable def reverseInverseTransposeCoordinateIso :
    coordinateHopfAlgebra R (n + 1) ≅ coordinateHopfAlgebra R (n + 1) :=
  conjCoordinateIso (permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) ≪≫
    inverseTransposeCoordinateIso R (n + 1)

variable {R n}

/-- **The reversed inverse transpose on matrices.** Precomposing a point of `GLₙ₊₁` with
`reverseInverseTransposeCoordinateIso` applies inverse transpose to its matrix and reverses the
order of the rows and of the columns. -/
theorem pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso (A : Type v)
    [CommRing A] [Algebra R A] (f : WithConv (coordinateHopfAlgebra R (n + 1) →ₐ[R] A)) :
    pointsMulEquiv (n + 1)
        (toConv (f.ofConv.comp ((reverseInverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)))) =
      Fin.revPerm.reindexGL A
        (Matrix.GeneralLinearGroup.inverseTranspose (pointsMulEquiv (n + 1) f)) := by
  have hcomp : ((reverseInverseTransposeCoordinateIso R n).hom.hom :
        coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)) =
      ((inverseTransposeCoordinateIso R (n + 1)).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)).comp
        ((conjCoordinateIso
            (permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin (n + 1))))).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)) := by
    rw [reverseInverseTransposeCoordinateIso, Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.comp_toAlgHom]
  rw [hcomp, ← AlgHom.comp_assoc, ← ofConv_toConv (f.ofConv.comp _),
    pointsMulEquiv_toConv_comp_conjCoordinateIso,
    pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso,
    map_permutationGL, permutationGL_mul_mul_inv]

/-- The entries of the reversed inverse transpose: its `(i, j)` entry is the `(n - j, n - i)` entry
of the inverse matrix. -/
theorem coe_pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso_apply (A : Type v)
    [CommRing A] [Algebra R A] (f : WithConv (coordinateHopfAlgebra R (n + 1) →ₐ[R] A))
    (i j : Fin (n + 1)) :
    (pointsMulEquiv (n + 1)
        (toConv (f.ofConv.comp ((reverseInverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)))) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) A) i j =
      (((pointsMulEquiv (n + 1) f)⁻¹ : GL (Fin (n + 1)) A) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) A) j.rev i.rev := by
  rw [pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso, Equiv.coe_reindexGL,
    Matrix.submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.revPerm_apply,
    Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.transpose_apply]

/-- **Reversing a label reverses the standard weight.** The weights of the reversed label
`J* = {n - 1 - j | j ∈ J}` compare at `i` and `j` as the weights of `J` compare at `n - j` and
`n - i`. -/
theorem standardWeight_map_revPerm_lt_iff (J : Finset (Fin n)) (i j : Fin (n + 1)) :
    standardWeight (J.map Fin.revPerm.toEmbedding) i <
        standardWeight (J.map Fin.revPerm.toEmbedding) j ↔
      standardWeight J j.rev < standardWeight J i.rev := by
  rw [standardWeight_lt_iff, standardWeight_lt_iff]
  simp only [Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
  constructor
  · rintro ⟨a, hja, hai, haJ⟩
    exact ⟨a.rev, by rw [Fin.val_rev]; omega, by rw [Fin.val_rev]; omega, haJ⟩
  · rintro ⟨b, hib, hbj, hbJ⟩
    refine ⟨b.rev, by rw [Fin.val_rev]; omega, by rw [Fin.val_rev]; omega, ?_⟩
    rwa [Fin.rev_rev]

variable (R) in
/-- **The reversed inverse transpose carries `P_J` onto `P_{J*}`.** The inverse image of the
standard block parabolic of `J` under the coordinate automorphism of `g ↦ w₀ (g⁻¹)ᵀ w₀⁻¹` is the
standard block parabolic of the reversed label `J* = {n - 1 - j | j ∈ J}`. -/
theorem comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight
    (J : Finset (Fin n)) :
    (weightParabolicDefiningHopfIdeal R (standardWeight J)).comapOfSurjective
        (reverseInverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso (reverseInverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding)) := by
  rw [HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup]
  intro A g
  rw [← pointsMulEquiv_mem_weightParabolicPoints_iff,
    ← pointsMulEquiv_mem_weightParabolicPoints_iff, mem_weightParabolicPoints_iff,
    ← inv_mem_iff, mem_weightParabolicPoints_iff]
  simp only [coe_pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso_apply,
    standardWeight_map_revPerm_lt_iff]
  -- Both conditions say that the inverse matrix is block triangular; reindex along `Fin.rev`.
  constructor
  · intro h a b hab
    simpa using h b.rev a.rev (by simpa using hab)
  · intro h i j hij
    exact h _ _ hij

variable (R) in
/-- **Duality of partial flag varieties.** The automorphism `g ↦ w₀ (g⁻¹)ᵀ w₀⁻¹` of `GLₙ₊₁` induces
an isomorphism of fppf homogeneous quotients `GLₙ₊₁/P_J ≅ GLₙ₊₁/P_{J*}`, where
`J* = {n - 1 - j | j ∈ J}`. It sends the class of `g` to the class of `w₀ (g⁻¹)ᵀ w₀⁻¹`. -/
noncomputable def fppfHomogeneousQuotientStandardWeightRevIso (J : Finset (Fin n)) :
    fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R (standardWeight J)) ≅
      fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding))) :=
  fppfHomogeneousQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
    (comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight R J)

/-- The duality isomorphism is the isomorphism of homogeneous quotients induced by the reversed
inverse transpose. -/
theorem fppfHomogeneousQuotientStandardWeightRevIso_def (J : Finset (Fin n)) :
    fppfHomogeneousQuotientStandardWeightRevIso R J =
      fppfHomogeneousQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
        (comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight R J) :=
  (rfl)

/-- The duality isomorphism sends the class of an `A`-point `g` of `GLₙ₊₁` to the class of
`w₀ (g⁻¹)ᵀ w₀⁻¹`. -/
@[simp]
theorem fppfHomogeneousQuotientStandardWeightRevIso_hom_app_projection (J : Finset (Fin n))
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (n + 1)) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientStandardWeightRevIso R J).hom.hom.app A
        ((fppfHomogeneousQuotientProjection _ _).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection _ _).app A
        (ULift.up (toConv (g.ofConv.comp ((reverseInverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1))))) :=
  fppfHomogeneousQuotientCongr_hom_app_projection _ _ _ _ A g

/-- **Dual partial flag varieties are isomorphic.** Schemes over `Spec R` representing
`GLₙ₊₁/P_J` and `GLₙ₊₁/P_{J*}`, with `J* = {n - 1 - j | j ∈ J}`, are isomorphic over `Spec R`. -/
theorem nonempty_iso_of_standardWeight_map_revPerm {J : Finset (Fin n)}
    {X Y : Over (Spec (CommRingCat.of R))}
    (eJ : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R (standardWeight J)) ≅ CommAlgCat.pointsSheaf X)
    (eK : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding))) ≅
        CommAlgCat.pointsSheaf Y) :
    Nonempty (X ≅ Y) :=
  ⟨representedQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
    (comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight R J) eJ eK⟩

attribute [local instance] ModObj.regular

/-- **The two projective planes of `GL₃`.** Over an algebraically closed field `k`, let `X`
represent `GL₃/P_{0}`, the projective plane of planes in `k³`, and `Y` represent `GL₃/P_{1}`, the
projective plane of lines, each with an action of `GL₃` for which the projection from `GL₃` is
equivariant. Then `X` and `Y` are isomorphic over `Spec k`, but no isomorphism between them is
`GL₃`-equivariant. -/
theorem nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes {k : Type u} [Field k]
    [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
    (eJ : fppfHomogeneousQuotient (coordinateHopfAlgebra k 3)
      (weightParabolicDefiningHopfIdeal k (standardWeight ({0} : Finset (Fin 2)))) ≅
        CommAlgCat.pointsSheaf X)
    (eK : fppfHomogeneousQuotient (coordinateHopfAlgebra k 3)
      (weightParabolicDefiningHopfIdeal k (standardWeight ({1} : Finset (Fin 2)))) ≅
        CommAlgCat.pointsSheaf Y)
    [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) X]
    [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) Y]
    [IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) (representedQuotientProjection _ _ eJ)]
    [IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) (representedQuotientProjection _ _ eK)] :
    Nonempty (X ≅ Y) ∧
      ¬ ∃ e : X ≅ Y, IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
        (Spec (CommRingCat.of k))) e.hom := by
  have hrev : ({0} : Finset (Fin 2)).map Fin.revPerm.toEmbedding = {1} := by decide
  refine ⟨nonempty_iso_of_standardWeight_map_revPerm eJ (hrev ▸ eK), ?_⟩
  rw [exists_iso_isModHom_iff_eq_standardWeight eJ eK]
  decide

end TauCeti.GeneralLinear
