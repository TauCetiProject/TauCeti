/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Subcomodule
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.RingTheory.OrzechProperty

/-!
# The dynamic parabolic and Levi in a faithful representation

Let `l` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`, and `V` a
representation of `G`. The cocharacter grades `V` by weight spaces `Vₙ` and defines the decreasing
filtration `Fᵃ V = ⨁_{n ≥ a} Vₙ`. Let `g` be a point of `G` with values in a commutative
`R`-algebra `A`.

If `V` is faithful, then `g` lies in the dynamic parabolic `P(l)` exactly when it maps every
`A ⊗ Fᵃ V` into itself, and in the dynamic Levi `Z(l)` exactly when it maps every `A ⊗ Vₙ` into
itself. In particular the stabilizer of the filtration, and that of the grading, do not depend on
the faithful representation. Neither smoothness nor reductivity of `G` is needed, and `A` may be
nonreduced.

More generally, suppose only that the matrix coefficients of `V` and their antipode images generate
the algebra `H`. The criterion for the Levi holds for every such `V`. The one for the parabolic
holds if the quotients of `A ⊗ V` by the submodules `A ⊗ Fᵃ V` are finitely generated over `A`, for
instance if `V` is finitely generated. With "onto itself" in place of "into itself" it needs no
finiteness.

For a vector `v` of weight `n`, the coefficient of `tʲ` in `l(t) g l(t)⁻¹ · v` is the component of
`g · v` of weight `n + j`. So if `g` preserves the filtration of `V`, then `l(t) g l(t)⁻¹` takes
polynomial values on the matrix coefficients of `V`. Applying this to `g⁻¹` as well gives the same
on their antipode images, hence on all of `H`, and this is membership in `P(l)`. The Levi is the
intersection of the parabolics of `l` and of its opposite.

## Main results

* `BialgHom.mem_parabolic_iff_map_baseChange_weightFiltration_eq` and
  `BialgHom.mem_levi_iff_map_baseChange_cocharacterWeightSpace_eq`: the criteria for a
  representation whose matrix coefficients and their antipode images generate `H`.
* `BialgHom.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_of_sup_antipode_eq_top`: the
  second of these with inclusions.
* `BialgHom.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_finite_quotient` and
  `BialgHom.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_finite`: the first of these with
  inclusions, if the quotients by the filtration steps, or `V` itself, are finitely generated.
* `TauCeti.Comodule.IsFaithful.mem_parabolic_iff_mapsTo_baseChange_weightFiltration` and
  `TauCeti.Comodule.IsFaithful.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace`: the criteria
  for a faithful representation.
* `TauCeti.Comodule.IsFaithful.mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration`
  and
  `TauCeti.Comodule.IsFaithful.mem_levi_iff_mapsTo_basePointsRepresentation_cocharacterWeightSpace`:
  the criteria for a base-valued point, on the representation itself.
* `TauCeti.Comodule.IsFaithful.eq_of_forall_cocharacterWeightSpace_eq` and
  `TauCeti.Comodule.IsFaithful.parabolicDefiningHopfIdeal_eq_of_forall_weightFiltration_eq`: in a
  faithful representation, the weight spaces determine the cocharacter, and the weight filtration
  determines the dynamic parabolic.
* `BialgHom.eq_of_forall_weightFiltration_cocharacter_eq`: in a faithful representation, the weight
  filtration determines a cocharacter of a closed diagonalizable subgroup.

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(b)(i)–(iii),
  pp. 550–551, for the filtrations of all representations of an algebraic group over a field.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  [arXiv:1111.1981v4](https://arxiv.org/abs/1111.1981v4), proof of Lemma 4.17, for the stabilizer of
  the filtration in one faithful representation over a field.
* J. S. Milne, *Introduction to Shimura varieties*, §2, *Flag varieties*, pp. 23–24, for the
  stabilizer of a flag as a parabolic subgroup of `GL(V)`.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

variable {R H V A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [CommRing A] [Algebra R A]
  (l : H →ₐc[R] LaurentPolynomial R) {g : WithConv (H →ₐ[R] A)}

/-- If `g` preserves the weight filtration of `V`, then the conjugate `l(T) g l(T)⁻¹` takes values
in `A[T]` on the algebra generated by the matrix coefficients of `V`. -/
private theorem matrixCoefficientSubalgebra_le_polynomialSubalgebra
    (hg : ∀ a, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A)) :
    Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ≤
      (conjugate A l g).ofConv.polynomialSubalgebra := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  refine Comodule.matrixCoefficientSubalgebra_le fun φ v ↦ ?_
  have hv : v ∈ ⨆ n, l.cocharacterWeightSpace V n := by simp
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => simpa using add_mem hv hw
  | mem n v hv =>
    refine AlgHom.mem_polynomialSubalgebra.mpr fun j hj ↦ ?_
    -- The projection to weight `n + j` vanishes on the filtration step at `n`.
    have hker : l.weightFiltration V n ≤
        LinearMap.ker (φ ∘ₗ l.cocharacterWeightProj V (n + j)) := fun w hw ↦ by
      simp [l.mem_weightFiltration_iff.mp hw (n + j) (by omega)]
    rw [coeff_conjugate, ← conjugationCoeff_apply,
      l.conjugationCoeff_matrixCoefficient_of_mem_cocharacterWeightSpace φ hv,
      ← Submodule.liftQ_mkQ _ _ hker]
    exact Submodule.apply_matrixCoefficient_comp_mkQ_eq_zero_of_endOfPoint_mem_baseChange _ _
      (hg n (Submodule.tmul_mem_baseChange_of_mem 1
        (l.cocharacterWeightSpace_le_weightFiltration V le_rfl hv))) _

/-- **The dynamic parabolic is the stabilizer of the weight filtration.** Let `V` be a
representation whose matrix coefficients, together with their antipode images, generate the
coordinate algebra. A point lies in `P(l)` exactly when it maps the scalar extension of every step
of the weight filtration of `V` onto itself. -/
theorem mem_parabolic_iff_map_baseChange_weightFiltration_eq
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ⊔
      (Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V)).map
        (HopfAlgebra.antipodeAlgHom R H) = ⊤) :
    g ∈ parabolic A l ↔ ∀ a, ((l.weightFiltration V a).baseChange A).map
      (Comodule.endOfPoint V g.ofConv) = (l.weightFiltration V a).baseChange A := by
  refine ⟨l.map_endOfPoint_baseChange_weightFiltration_of_mem_parabolic V, fun hg ↦ ?_⟩
  simp only [Comodule.map_endOfPoint_eq_iff_mapsTo] at hg
  have hle : ⊤ ≤ (conjugate A l g).ofConv.polynomialSubalgebra := by
    rw [← hV, sup_le_iff, Subalgebra.map_le]
    refine ⟨l.matrixCoefficientSubalgebra_le_polynomialSubalgebra fun a ↦ (hg a).1, fun x hx ↦ ?_⟩
    -- The conjugate of `g⁻¹` is the inverse of that of `g`, its composite with the antipode.
    have h := l.matrixCoefficientSubalgebra_le_polynomialSubalgebra (fun a ↦ (hg a).2) hx
    rw [AlgHom.mem_polynomialSubalgebra, map_inv] at h
    simpa only [Subalgebra.mem_comap, AlgHom.mem_polynomialSubalgebra,
      HopfAlgebra.antipodeAlgHom_apply, WithConv.algHom_inv_apply] using h
  rw [mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  exact fun h ↦ AlgHom.mem_polynomialSubalgebra.mp (hle Algebra.mem_top)

/-- **The dynamic Levi is the stabilizer of the weight grading.** Let `V` be a representation whose
matrix coefficients, together with their antipode images, generate the coordinate algebra. A point
lies in `Z(l)` exactly when it maps the scalar extension of every weight space of `V` onto
itself. -/
theorem mem_levi_iff_map_baseChange_cocharacterWeightSpace_eq
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ⊔
      (Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V)).map
        (HopfAlgebra.antipodeAlgHom R H) = ⊤) :
    g ∈ levi A l ↔ ∀ a, ((l.cocharacterWeightSpace V a).baseChange A).map
      (Comodule.endOfPoint V g.ofConv) = (l.cocharacterWeightSpace V a).baseChange A := by
  refine ⟨l.map_endOfPoint_baseChange_cocharacterWeightSpace_of_mem_levi V, fun hg ↦ ?_⟩
  have h (l' : H →ₐc[R] LaurentPolynomial R)
      (hg : ∀ a, ((l'.cocharacterWeightSpace V a).baseChange A).map
        (Comodule.endOfPoint V g.ofConv) = (l'.cocharacterWeightSpace V a).baseChange A) :
      g ∈ parabolic A l' := by
    rw [l'.mem_parabolic_iff_map_baseChange_weightFiltration_eq hV]
    intro a
    simp only [weightFiltration_def, Submodule.baseChange_iSup, Submodule.map_iSup, hg]
  rw [← parabolic_inf_oppositeCocharacter]
  exact ⟨h l hg, h l.oppositeCocharacter fun a ↦ by simpa using hg (-a)⟩

/-- **The dynamic parabolic is the stabilizer of the weight filtration.** Let `V` be a
representation whose matrix coefficients, together with their antipode images, generate the
coordinate algebra, and suppose that the quotients of `A ⊗ V` by the scalar extensions of the
filtration steps are finitely generated. Then a point lies in `P(l)` exactly when it maps the scalar
extension of every step into itself. -/
theorem mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_finite_quotient
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ⊔
      (Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V)).map
        (HopfAlgebra.antipodeAlgHom R H) = ⊤)
    (hfin : ∀ a, Module.Finite A ((A ⊗[R] V) ⧸ (l.weightFiltration V a).baseChange A)) :
    g ∈ parabolic A l ↔ ∀ a, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A) := by
  rw [l.mem_parabolic_iff_map_baseChange_weightFiltration_eq hV]
  refine forall_congr' fun a ↦ Submodule.map_eq_iff_mapsTo_of_surjective ?_
  exact Comodule.pointsAction_toLinearMap (A := A) V g ▸ (Comodule.pointsAction V g).surjective

/-- **The dynamic parabolic is the stabilizer of the weight filtration**, for a finitely generated
representation whose matrix coefficients, together with their antipode images, generate the
coordinate algebra. A point lies in `P(l)` exactly when it maps the scalar extension of every step
into itself. -/
theorem mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_finite [Module.Finite R V]
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ⊔
      (Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V)).map
        (HopfAlgebra.antipodeAlgHom R H) = ⊤) :
    g ∈ parabolic A l ↔ ∀ a, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A) :=
  l.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_finite_quotient hV fun _ ↦ inferInstance

/-- **The dynamic Levi is the stabilizer of the weight grading.** Let `V` be a representation whose
matrix coefficients, together with their antipode images, generate the coordinate algebra. A point
lies in `Z(l)` exactly when it maps the scalar extension of every weight space into itself. No
finiteness is needed, since `A ⊗ V` is the direct sum of these submodules. -/
theorem mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_of_sup_antipode_eq_top
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ⊔
      (Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V)).map
        (HopfAlgebra.antipodeAlgHom R H) = ⊤) :
    g ∈ levi A l ↔ ∀ a, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.cocharacterWeightSpace V a).baseChange A)
      ((l.cocharacterWeightSpace V a).baseChange A) := by
  have hsurj : Function.Surjective (Comodule.endOfPoint V g.ofConv) :=
    Comodule.pointsAction_toLinearMap (A := A) V g ▸ (Comodule.pointsAction V g).surjective
  -- The images of the summands `A ⊗ Vₙ` span `A ⊗ V`, since `g` acts surjectively.
  have htop : ⨆ a, ((l.cocharacterWeightSpace V a).baseChange A).map
      (Comodule.endOfPoint V g.ofConv) = ⊤ := by
    simp [← Submodule.map_iSup, ← Submodule.baseChange_iSup, LinearMap.range_eq_top.mpr hsurj]
  have h := (DirectSum.IsInternal.baseChange (S := A) _
    (l.isInternal_cocharacterWeightSpace V)).submodule_iSupIndep.le_iff_eq_of_iSup_eq_top htop
  rw [l.mem_levi_iff_map_baseChange_cocharacterWeightSpace_eq hV, ← funext_iff, ← h]
  exact forall_congr' fun a ↦ Submodule.map_le_iff_le_comap

end BialgHom

namespace TauCeti.Comodule.IsFaithful

universe u

variable {R H V : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommMonoid V]
  [Module R V] [Comodule R H V] {A : Type*} [CommRing A] [Algebra R A]

/-- **The dynamic parabolic in a faithful representation.** A point lies in `P(l)` exactly when it
maps the scalar extension of every step of the weight filtration of a faithful representation into
itself. -/
theorem mem_parabolic_iff_mapsTo_baseChange_weightFiltration
    (hV : IsFaithful (k := R) (H := H) (V := V)) (l : H →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ parabolic A l ↔ ∀ a, Set.MapsTo (endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A) := by
  have := hV.finite
  exact l.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_finite
    hV.matrixCoefficientSubalgebra_sup_antipode_eq_top

/-- A base-valued point lies in `P(l)` exactly when it maps every step of the weight filtration of a
faithful representation into itself. -/
theorem mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration
    (hV : IsFaithful (k := R) (H := H) (V := V)) (l : H →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H →ₐ[R] R)} :
    g ∈ parabolic R l ↔ ∀ a, Set.MapsTo (basePointsRepresentation (H := H) V g)
      (l.weightFiltration V a) (l.weightFiltration V a) := by
  rw [hV.mem_parabolic_iff_mapsTo_baseChange_weightFiltration l]
  exact forall_congr' fun a ↦ mapsTo_endOfPoint_baseChange_iff_basePointsRepresentation g _

/-- **The dynamic Levi in a faithful representation.** A point lies in `Z(l)` exactly when it maps
the scalar extension of every weight space of a faithful representation into itself. -/
theorem mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace
    (hV : IsFaithful (k := R) (H := H) (V := V)) (l : H →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ levi A l ↔ ∀ a, Set.MapsTo (endOfPoint V g.ofConv)
      ((l.cocharacterWeightSpace V a).baseChange A)
      ((l.cocharacterWeightSpace V a).baseChange A) :=
  l.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_of_sup_antipode_eq_top
    hV.matrixCoefficientSubalgebra_sup_antipode_eq_top

/-- A base-valued point lies in `Z(l)` exactly when it maps every weight space of a faithful
representation into itself. -/
theorem mem_levi_iff_mapsTo_basePointsRepresentation_cocharacterWeightSpace
    (hV : IsFaithful (k := R) (H := H) (V := V)) (l : H →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H →ₐ[R] R)} :
    g ∈ levi R l ↔ ∀ a, Set.MapsTo (basePointsRepresentation (H := H) V g)
      (l.cocharacterWeightSpace V a) (l.cocharacterWeightSpace V a) := by
  rw [hV.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace l]
  exact forall_congr' fun a ↦ mapsTo_endOfPoint_baseChange_iff_basePointsRepresentation g _

/-- **A cocharacter is determined by its weight spaces in a faithful representation.** -/
theorem eq_of_forall_cocharacterWeightSpace_eq (hV : IsFaithful (k := R) (H := H) (V := V))
    {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ n, l.cocharacterWeightSpace V n = l'.cocharacterWeightSpace V n) : l = l' := by
  refine genericPoint_injective (pointsAction_injective_of_isFaithful hV
    (LinearEquiv.toLinearMap_injective ?_))
  rw [pointsAction_toLinearMap, pointsAction_toLinearMap]
  refine TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.ext fun v ↦ ?_))
  have hv : v ∈ ⨆ n, l.cocharacterWeightSpace V n := by simp
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, hv, hw]
  | mem n v hv =>
    simp [l.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace 1 hv,
      l'.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace 1 (h n ▸ hv)]

/-- **The dynamic parabolic is determined by the weight filtration of a faithful representation.**
If two cocharacters define the same filtration on such a representation, their dynamic parabolics
are the same closed subgroup scheme. -/
theorem parabolicDefiningHopfIdeal_eq_of_forall_weightFiltration_eq
    (hV : IsFaithful (k := R) (H := H) (V := V)) {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ a, l.weightFiltration V a = l'.weightFiltration V a) :
    parabolicDefiningHopfIdeal l = parabolicDefiningHopfIdeal l' := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := .of R H) ?_
  rintro ⟨A⟩
  ext g
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    hV.mem_parabolic_iff_mapsTo_baseChange_weightFiltration,
    hV.mem_parabolic_iff_mapsTo_baseChange_weightFiltration]
  simp only [h]

end TauCeti.Comodule.IsFaithful

namespace BialgHom

universe u

variable {R H V : Type u} {X : Type*} [CommRing R] [Nontrivial R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **A cocharacter of a closed diagonalizable subgroup is determined by its weight filtration on a
faithful representation.** -/
theorem eq_of_forall_weightFiltration_cocharacter_eq {π : H →ₐc[R] MonoidAlgebra R X}
    (hπ : Function.Surjective π)
    (hV : Comodule.IsFaithful (k := R) (H := H) (V := V)) {ψ ψ' : X →* Multiplicative ℤ}
    (h : ∀ a, (π.cocharacter ψ).weightFiltration V a = (π.cocharacter ψ').weightFiltration V a) :
    ψ = ψ' := by
  refine cocharacter_injective hπ (hV.eq_of_forall_cocharacterWeightSpace_eq fun n ↦ ?_)
  rw [cocharacterWeightSpace_cocharacter, cocharacterWeightSpace_cocharacter]
  refine iSup_congr fun χ ↦ ?_
  by_cases hχ : DiagonalizableGroup.weightSpace V π.toCoalgHom χ = ⊥
  · simp [hχ]
  · rw [(π.pairing_le_pairing_of_forall_weightFiltration_le (fun a ↦ (h a).le) hχ).antisymm
      (π.pairing_le_pairing_of_forall_weightFiltration_le (fun a ↦ (h a).ge) hχ)]

end BialgHom
