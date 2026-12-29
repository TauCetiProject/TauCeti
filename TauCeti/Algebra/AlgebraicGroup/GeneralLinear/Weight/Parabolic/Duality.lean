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
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.AutAction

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

More generally, `θ` carries the weight parabolic `P_w` onto `P_{w'}` whenever `w'` compares at
`i` and `j` as `w` compares at `n - j` and `n - i`.

The duality isomorphism intertwines left translation by `g` with left translation by `θ(g)`.
Over an algebraically closed field, schemes representing `GLₙ₊₁/P_J` and `GLₙ₊₁/P_{J*}` are
`GLₙ₊₁`-equivariantly isomorphic only when `J* = J`
(`TauCeti.GeneralLinear.exists_iso_isModHom_iff_eq_standardWeight`). For `n = 2` the labels `{0}`
and `{1}` give the projective plane of planes and the projective plane of lines in `k³`: they are
isomorphic schemes, but no `GL₃`-equivariant isomorphism relates them
(`TauCeti.GeneralLinear.nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes`).

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `reverseInverseTransposeCoordinateIso`: the coordinate automorphism of `θ`.
* `pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso`: `θ` on matrices.
* `reverseInverseTransposeCoordinateIso_mul_self`: `θ` is an involution.
* `comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal`: `θ`
  carries `P_w` onto `P_{w'}` for weights compared in reverse order.
* `comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight`: `θ` carries `P_J`
  onto `P_{J*}`.
* `reverseInverseTransposeCoordinateIso_smul_weightParabolicDefiningHopfIdeal` and
  `reverseInverseTransposeCoordinateIso_smul_standardWeight`: the same statements for the action of
  the automorphisms of `GLₙ₊₁` on its closed subgroups.
* `comapOfSurjective_conjCoordinateIso_reverseInverseTransposeCoordinateIso_weightParabolic`:
  `g ↦ t θ(g) t⁻¹` also carries `P_w` onto `P_{w'}`, for a matrix `t` in `P_{w'}`.
* `comapOfSurjective_conjCoordinateIso_reverseInverseTransposeCoordinateIso_standardWeight`:
  `g ↦ t θ(g) t⁻¹` carries `P_J` onto `P_{J*}`, for an upper-triangular matrix `t`.
* `fppfHomogeneousQuotientWeightRevIso`: the isomorphism `GLₙ₊₁/P_w ≅ GLₙ₊₁/P_{w'}`, in
  particular `GLₙ₊₁/P_J ≅ GLₙ₊₁/P_{J*}`.
* `nonempty_iso_of_forall_lt_iff_rev`: schemes representing `GLₙ₊₁/P_w` and `GLₙ₊₁/P_{w'}`
  are isomorphic over `Spec R`.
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
  rw [pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso]
  simp

variable (R) in
/-- **The reversed inverse transpose on weight parabolics.** Let `w` and `w'` be weights on the
coordinates of `Rⁿ⁺¹` such that `w'` compares at `i` and `j` as `w` compares at `n - j` and
`n - i`, for example `w' i = -w (n - i)`. The inverse image of the weight parabolic of `w` under
the coordinate automorphism of `g ↦ w₀ (g⁻¹)ᵀ w₀⁻¹` is the weight parabolic of `w'`. -/
theorem comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal
    {w w' : Fin (n + 1) → ℤ} (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) :
    (weightParabolicDefiningHopfIdeal R w).comapOfSurjective
        (reverseInverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso (reverseInverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R w' := by
  rw [HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup]
  intro A g
  rw [← pointsMulEquiv_mem_weightParabolicPoints_iff,
    ← pointsMulEquiv_mem_weightParabolicPoints_iff, mem_weightParabolicPoints_iff,
    ← inv_mem_iff, mem_weightParabolicPoints_iff]
  simp only [coe_pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso_apply, hw]
  -- Both conditions say that the inverse matrix is block triangular; reindex along `Fin.rev`.
  constructor
  · intro h a b hab
    simpa only [Fin.rev_rev] using h b.rev a.rev (by simpa only [Fin.rev_rev] using hab)
  · intro h i j hij
    exact h _ _ hij

variable (R) in
/-- **The reversed inverse transpose carries `P_J` onto `P_{J*}`.** The inverse image of the
standard block parabolic of `J` under the coordinate automorphism of `g ↦ w₀ (g⁻¹)ᵀ w₀⁻¹` is the
standard block parabolic of the reversed label `J* = {n - 1 - j | j ∈ J}`. -/
theorem comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight
    (J : Finset (Fin n)) :
    (weightParabolicDefiningHopfIdeal R (standardWeight J)).comapOfSurjective
        (reverseInverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso (reverseInverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding)) :=
  comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R
    (standardWeight_map_revPerm_lt_iff J)

/-- Let the weights `w` and `w'` satisfy the condition of
`comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal`, and let
`t` be a matrix in the weight parabolic of `w'`. The inverse image of the weight parabolic of `w`
under the coordinate automorphism of `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹` is the weight parabolic of `w'`. -/
theorem comapOfSurjective_conjCoordinateIso_reverseInverseTransposeCoordinateIso_weightParabolic
    {w w' : Fin (n + 1) → ℤ} (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev)
    {t : GL (Fin (n + 1)) R} (ht : t ∈ weightParabolicPoints R w' R) :
    (weightParabolicDefiningHopfIdeal R w).comapOfSurjective
        (conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R w' := by
  -- Conjugation by `t` fixes the weight parabolic of `w'`, since `t` is a point of it.
  have ht' := HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _
    ((pointsMulEquiv_mem_weightParabolicPoints_iff R w' ((pointsMulEquiv (n + 1)).symm t)).mp
      (by rwa [MulEquiv.apply_symm_apply]))
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← ht', ← comapOfSurjective_conjCoordinateIso_eq_conjugate,
    ← comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R hw]
  simp [HopfIdeal.mem_comapOfSurjective]

/-- Let `t` be an upper-triangular matrix. The inverse image of the standard block parabolic `P_J`
under the coordinate automorphism of `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹` is the standard block parabolic of
the reversed label `J* = {n - 1 - j | j ∈ J}`. -/
theorem comapOfSurjective_conjCoordinateIso_reverseInverseTransposeCoordinateIso_standardWeight
    (J : Finset (Fin n)) {t : GL (Fin (n + 1)) R} (ht : t ∈ upperTriangularGroup (Fin (n + 1)) R) :
    (weightParabolicDefiningHopfIdeal R (standardWeight J)).comapOfSurjective
        (conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding)) :=
  comapOfSurjective_conjCoordinateIso_reverseInverseTransposeCoordinateIso_weightParabolic
    (standardWeight_map_revPerm_lt_iff J)
    (upperTriangularGroup_le_weightParabolicPoints (standardWeight_antitone _) ht)

variable (R n) in
/-- **The reversed inverse transpose is an involution**, as an element of the automorphism group of
the coordinate Hopf algebra of `GLₙ₊₁`. -/
@[simp]
theorem reverseInverseTransposeCoordinateIso_mul_self :
    (.of (reverseInverseTransposeCoordinateIso R n) : Aut (coordinateHopfAlgebra R (n + 1))) *
      .of (reverseInverseTransposeCoordinateIso R n) = 1 := by
  let θ : coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1) :=
    (reverseInverseTransposeCoordinateIso R n).hom.hom
  -- It suffices to compare the images of the generic matrix under both sides.
  have h : θ.comp θ = AlgHom.id R _ := by
    apply toConv_injective
    apply (pointsMulEquiv (n + 1)).injective
    have hθ := pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso (R := R) (n := n)
      (coordinateHopfAlgebra R (n + 1))
    refine (hθ (toConv θ)).trans ?_
    have h1 := hθ (toConv (AlgHom.id R _))
    rw [ofConv_toConv, AlgHom.id_comp] at h1
    rw [h1]
    ext i j
    simp
  ext1
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  simpa only [Aut.mul_asIso, Aut.one_asIso, Iso.trans_hom, Iso.refl_hom,
    _root_.CommHopfAlgCat.hom_comp, TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id,
    BialgHom.comp_toAlgHom, BialgHom.id_toAlgHom] using h

variable (R) in
/-- **The reversed inverse transpose on weight parabolics**, stated for the action
`TauCeti.HopfIdeal.instMulActionAut` of the automorphisms of `GLₙ₊₁` on its closed subgroups. For
weights `w` and `w'` such that `w'` compares at `i` and `j` as `w` compares at `n - j` and `n - i`,
the automorphism `g ↦ w₀ (g⁻¹)ᵀ w₀⁻¹` sends the weight parabolic of `w` to that of `w'`. -/
theorem reverseInverseTransposeCoordinateIso_smul_weightParabolicDefiningHopfIdeal
    {w w' : Fin (n + 1) → ℤ} (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) :
    (.of (reverseInverseTransposeCoordinateIso R n) : Aut (coordinateHopfAlgebra R (n + 1))) •
        weightParabolicDefiningHopfIdeal R w =
      weightParabolicDefiningHopfIdeal R w' := by
  -- The automorphism is its own inverse, and its inverse acts by the inverse image.
  rw [← inv_eq_of_mul_eq_one_left (reverseInverseTransposeCoordinateIso_mul_self R n),
    HopfIdeal.aut_inv_smul_eq_comapOfSurjective]
  exact comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R hw

variable (R) in
/-- **The reversed inverse transpose exchanges `P_J` and `P_{J*}`**, stated for the action
`TauCeti.HopfIdeal.instMulActionAut` of the automorphisms of `GLₙ₊₁` on its closed subgroups. -/
theorem reverseInverseTransposeCoordinateIso_smul_standardWeight (J : Finset (Fin n)) :
    (.of (reverseInverseTransposeCoordinateIso R n) : Aut (coordinateHopfAlgebra R (n + 1))) •
        weightParabolicDefiningHopfIdeal R (standardWeight J) =
      weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding)) :=
  reverseInverseTransposeCoordinateIso_smul_weightParabolicDefiningHopfIdeal R
    (standardWeight_map_revPerm_lt_iff J)

variable (R) in
/-- **Duality of weight parabolic quotients.** For weights `w` and `w'` with `w'` comparing at
`i` and `j` as `w` compares at `n - j` and `n - i`, the automorphism `g ↦ w₀ (g⁻¹)ᵀ w₀⁻¹` of
`GLₙ₊₁` induces an isomorphism of fppf homogeneous quotients `GLₙ₊₁/P_w ≅ GLₙ₊₁/P_{w'}`. It sends
the class of `g` to the class of `w₀ (g⁻¹)ᵀ w₀⁻¹`. For standard weights, with
`hw := standardWeight_map_revPerm_lt_iff J`, this is the duality `GLₙ₊₁/P_J ≅ GLₙ₊₁/P_{J*}` of
partial flag varieties. -/
noncomputable def fppfHomogeneousQuotientWeightRevIso {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) :
    fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R w) ≅
      fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R w') :=
  fppfHomogeneousQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
    (comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R hw)

/-- The duality isomorphism is the isomorphism of homogeneous quotients induced by the reversed
inverse transpose. -/
theorem fppfHomogeneousQuotientWeightRevIso_def {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) :
    fppfHomogeneousQuotientWeightRevIso R hw =
      fppfHomogeneousQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
        (comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R
          hw) :=
  (rfl)

/-- The duality isomorphism sends the class of an `A`-point `g` of `GLₙ₊₁` to the class of
`w₀ (g⁻¹)ᵀ w₀⁻¹`. -/
@[simp]
theorem fppfHomogeneousQuotientWeightRevIso_hom_app_projection {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (n + 1)) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientWeightRevIso R hw).hom.hom.app A
        ((fppfHomogeneousQuotientProjection _ _).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection _ _).app A
        (ULift.up (toConv (g.ofConv.comp ((reverseInverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1))))) :=
  fppfHomogeneousQuotientCongr_hom_app_projection _ _ _ _ A g

/-- **Duality of schemes representing weight parabolic quotients.** For weights `w` and `w'` with
`w'` comparing at `i` and `j` as `w` compares at `n - j` and `n - i`, schemes over `Spec R`
representing `GLₙ₊₁/P_w` and `GLₙ₊₁/P_{w'}` are isomorphic over `Spec R`. -/
theorem nonempty_iso_of_forall_lt_iff_rev {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) {X Y : Over (Spec (CommRingCat.of R))}
    (eX : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R w) ≅ CommAlgCat.pointsSheaf X)
    (eY : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R w') ≅ CommAlgCat.pointsSheaf Y) :
    Nonempty (X ≅ Y) :=
  ⟨representedQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
    (comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R hw)
    eX eY⟩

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
  nonempty_iso_of_forall_lt_iff_rev (standardWeight_map_revPerm_lt_iff J) eJ eK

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
