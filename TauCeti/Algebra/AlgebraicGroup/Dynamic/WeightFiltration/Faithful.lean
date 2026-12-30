/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.OrzechProperty

/-!
# The dynamic parabolic, Levi and unipotent subgroups in a faithful representation

Let `l` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`, and `V` a
representation of `G`. The cocharacter grades `V` by weight spaces `Vₙ` and defines the decreasing
filtration `Fᵃ V = ⨁_{n ≥ a} Vₙ`. Let `g` be a point of `G` with values in a commutative
`R`-algebra `A`.

If `V` is faithful, then `g` lies in the dynamic parabolic `P(l)` exactly when it maps every
`A ⊗ Fᵃ V` into itself, and in the dynamic Levi `Z(l)` exactly when it maps every `A ⊗ Vₙ` into
itself. It lies in the dynamic unipotent subgroup `U(l)` exactly when it maps every `A ⊗ Fᵃ V` into
itself and acts as the identity on the quotients of consecutive steps. This says that `g · x - x`
lies in `A ⊗ Fᵃ⁺¹ V` for every `x` in `A ⊗ Fᵃ V`. In particular the subgroups cut out by these
three conditions do not depend on the faithful representation. Neither smoothness nor reductivity of
`G` is needed, and `A` may be nonreduced.

More generally, suppose only that the matrix coefficients of `V` and their antipode images generate
the algebra `H`. The criteria for the Levi and the unipotent subgroup hold for every such `V`. The
criterion for the parabolic holds if the quotients of `A ⊗ V` by the submodules `A ⊗ Fᵃ V` are
finitely generated over `A`, for instance if `V` is finitely generated. With "onto itself" in place
of "into itself" it needs no finiteness. For all these criteria `R` may be a commutative semiring,
and so may `A` in the criteria for the Levi and in the one for the parabolic with "onto itself". In
the others `A` is a ring, because they are stated or proved with quotients of `A ⊗ V` or with the
difference `g · x - x`.

For a vector `v` of weight `n`, the coefficient of `tʲ` in `l(t) g l(t)⁻¹ · v` is the component of
`g · v` of weight `n + j`. So if `g` preserves the filtration of `V`, then `l(t) g l(t)⁻¹` takes
polynomial values on the matrix coefficients of `V`. Applying this to `g⁻¹` as well gives the same
on their antipode images, hence on all of `H`, and this is membership in `P(l)`. The Levi is the
intersection of the parabolics of `l` and of its opposite.

If `g` acts as the identity on the quotients of consecutive steps, then it maps every step onto
itself, because every vector lies in some step. So `g` lies in `P(l)`. Its limit in `Z(l)` acts on
`Vₙ` as `g` acts on `Fⁿ V ⧸ Fⁿ⁺¹ V`. So the limit acts trivially on `V`, and it is `1` because `V`
separates points.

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
* `TauCeti.Comodule.IsFaithful.mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff`: over a field, the
  Lie algebra of `P(l)` consists of the tangent vectors that preserve the filtration.
* `TauCeti.Comodule.IsFaithful.eq_of_forall_cocharacterWeightSpace_le` and
  `TauCeti.Comodule.IsFaithful.parabolicDefiningHopfIdeal_eq_of_forall_weightFiltration_eq`: in a
  faithful representation, the weight spaces determine the cocharacter, and the weight filtration
  determines the dynamic parabolic.
* `BialgHom.eq_of_forall_cocharacterWeightSpace_self_eq`: the weight spaces in the regular
  representation determine the cocharacter.
* `BialgHom.eq_of_forall_weightFiltration_cocharacter_eq`: in a faithful representation, the weight
  filtration determines a cocharacter of a closed diagonalizable subgroup.
* `mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_of_sup_antipode_eq_top`, in
  `BialgHom`: the criterion for the unipotent subgroup, for a representation as in the first item.
* `TauCeti.Comodule.IsFaithful.mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration`:
  the same for a faithful representation.

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(b)(i)–(iii),
  pp. 550–551, for the filtrations of all representations of an algebraic group over a field.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  [arXiv:1111.1981v4](https://arxiv.org/abs/1111.1981v4), proof of Lemma 4.17, for the stabilizer of
  the filtration in one faithful representation over a field, and for the subgroup of it acting as
  the identity on the graded pieces.
* J. S. Milne, *Introduction to Shimura varieties*, §2, *Flag varieties*, pp. 23–24, for the
  stabilizer of a flag as a parabolic subgroup of `GL(V)`.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

variable {R H V A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] (l : H →ₐc[R] LaurentPolynomial R)

section Semiring

variable [CommSemiring A] [Algebra R A] {g : WithConv (H →ₐ[R] A)}

/-- If `g` preserves the weight filtration of `V`, then the conjugate `l(T) g l(T)⁻¹` takes values
in `A[T]` on the algebra generated by the matrix coefficients of `V`. -/
private theorem matrixCoefficientSubalgebra_le_polynomialSubalgebra
    (hg : ∀ a, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A)) :
    Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ≤
      (conjugate A l g).ofConv.polynomialSubalgebra :=
  Comodule.matrixCoefficientSubalgebra_le fun φ v ↦
    AlgHom.mem_polynomialSubalgebra.mpr fun _ hj ↦
      l.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_weightFiltration hg φ v hj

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
    rw [← hV, sup_le_iff, Subalgebra.map_le, comap_antipodeAlgHom_polynomialSubalgebra]
    rw [← map_inv]
    exact ⟨l.matrixCoefficientSubalgebra_le_polynomialSubalgebra fun a ↦ (hg a).1,
      l.matrixCoefficientSubalgebra_le_polynomialSubalgebra fun a ↦ (hg a).2⟩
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
  refine ⟨l.mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi V, fun hg ↦
    (l.mem_levi_iff_map_baseChange_cocharacterWeightSpace_eq hV).mpr ?_⟩
  -- Both the submodules `A ⊗ Vₙ` and their images under `g` decompose `A ⊗ V`.
  have h := DirectSum.IsInternal.baseChange (S := A) _ (l.isInternal_cocharacterWeightSpace V)
  have hmap := h.map_linearEquiv (Comodule.pointsAction V g)
  rw [Comodule.pointsAction_toLinearMap] at hmap
  let := h.chooseDecomposition
  let := hmap.chooseDecomposition
  exact congrFun (DirectSum.Decomposition.eq_of_subset
    (fun a ↦ ((l.cocharacterWeightSpace V a).baseChange A).map (Comodule.endOfPoint V g.ofConv))
    (fun a ↦ (l.cocharacterWeightSpace V a).baseChange A)
    fun a ↦ by rintro _ ⟨x, hx, rfl⟩; exact hg a hx)

end Semiring

section Ring

variable [CommRing A] [Algebra R A] {g : WithConv (H →ₐ[R] A)}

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

/-- **The dynamic unipotent subgroup is characterized by its action on the graded pieces of one
representation.** Let `V` be a representation whose matrix coefficients, together with their
antipode images, generate the coordinate algebra. A point `g` lies in `U(l)` exactly when, for
every `a`, it maps the scalar extension of the step of the weight filtration of `V` at `a` into
itself and acts as the identity on its quotient by the step at `a + 1`. No finiteness is needed. -/
theorem mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_of_sup_antipode_eq_top
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ⊔
      (Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V)).map
        (HopfAlgebra.antipodeAlgHom R H) = ⊤) :
    g ∈ unipotent A l ↔ ∀ (a : ℤ), ∀ x ∈ (l.weightFiltration V a).baseChange A,
      Comodule.endOfPoint V g.ofConv x - x ∈ (l.weightFiltration V (a + 1)).baseChange A := by
  refine ⟨fun hg _ _ ↦ l.endOfPoint_sub_mem_baseChange_weightFiltration_of_mem_unipotent hg,
    fun hg ↦ ?_⟩
  have hp : g ∈ parabolic A l := (l.mem_parabolic_iff_map_baseChange_weightFiltration_eq hV).mpr
    (l.map_endOfPoint_baseChange_weightFiltration_of_sub_mem hg)
  refine mem_unipotent_iff.mpr ⟨hp, WithConv.ofConv_injective ?_⟩
  -- Points are separated by `V`, so it suffices that the limit of `g` acts trivially on `V`.
  refine Comodule.eq_of_endOfPoint_eq_of_matrixCoefficientSubalgebra_sup_antipode_eq_top _ _ ?_ hV
  rw [Comodule.endOfPoint_convOne]
  refine LinearMap.ext_one_tmul fun v ↦ ?_
  have hv : v ∈ ⨆ n, l.cocharacterWeightSpace V n := by simp
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
  | mem n v hv =>
    -- The limit of `g` sends `v` to the component of `g · v` of weight `n`, which is `v`.
    have hx := Submodule.tmul_mem_baseChange_of_mem (1 : A)
      (l.cocharacterWeightSpace_le_weightFiltration V le_rfl hv)
    have hgx := l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V hp n hx
    have h := (l.sub_mem_baseChange_weightFiltration_iff hgx hx).mp (hg n _ hx)
    rwa [l.baseChange_cocharacterWeightProj_endOfPoint ⟨g, hp⟩ hx, LinearMap.baseChange_tmul,
      l.cocharacterWeightProj_of_mem hv] at h

end Ring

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

/-- **The Lie algebra of the dynamic parabolic in a faithful representation.** A tangent vector `d`
at the identity is tangent to `P(l)` exactly when its differentiated action maps every step of the
weight filtration of a faithful representation into itself. -/
theorem mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff {k H V : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : IsFaithful (k := k) (H := H) (V := V)) (l : H →ₐc[k] LaurentPolynomial k)
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    d ∈ (parabolicDefiningHopfIdeal l).lieSubalgebra (B := k) ↔
      ∀ a, ∀ v ∈ l.weightFiltration V a,
        differential (R := k) (H := H) (M := V) d v ∈ l.weightFiltration V a := by
  -- The dual-number point of `d` lies in `P(l)` exactly when it stabilizes every filtration step.
  simp_rw [← Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff (H := H),
    ← HopfIdeal.mem_quotientPointsSubgroup_derivationMulEquivTangentKer_iff]
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    BialgHom.mem_parabolic_iff_map_baseChange_weightFiltration_eq l
      hV.matrixCoefficientSubalgebra_sup_antipode_eq_top]
  exact forall_congr' fun a ↦ (Submodule.stabilizerHopfIdeal_le_ker_iff _ _).symm.trans
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker (.of k H)
      ((l.weightFiltration V a).stabilizerHopfIdeal H)
      (.of k (DualNumber (Bialgebra.CounitAlgebra k H k))) _).symm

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

/-- **The dynamic unipotent subgroup in a faithful representation.** A point `g` lies in `U(l)`
exactly when, for every `a`, it maps the scalar extension of the step at `a` of the weight
filtration of a faithful representation into itself and acts as the identity on its quotient by the
step at `a + 1`. -/
theorem mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration
    (hV : IsFaithful (k := R) (H := H) (V := V)) (l : H →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ unipotent A l ↔ ∀ (a : ℤ), ∀ x ∈ (l.weightFiltration V a).baseChange A,
      endOfPoint V g.ofConv x - x ∈ (l.weightFiltration V (a + 1)).baseChange A :=
  l.mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_of_sup_antipode_eq_top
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

/-- **A cocharacter is determined by its weight spaces in a faithful representation.** If each
weight space of `l` there lies in the weight space of `l'` of the same weight, then `l = l'`. -/
theorem eq_of_forall_cocharacterWeightSpace_le (hV : IsFaithful (k := R) (H := H) (V := V))
    {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ n, l.cocharacterWeightSpace V n ≤ l'.cocharacterWeightSpace V n) : l = l' := by
  refine genericPoint_injective (pointsAction_injective_of_isFaithful hV
    (LinearEquiv.toLinearMap_injective ?_))
  rw [pointsAction_toLinearMap, pointsAction_toLinearMap]
  exact BialgHom.endOfPoint_genericPoint_eq_of_forall_cocharacterWeightSpace_le R h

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

/-- **A cocharacter is determined by its weight spaces in the regular representation.** The regular
representation need not be finite, so this holds without a finiteness hypothesis on the group. -/
theorem eq_of_forall_cocharacterWeightSpace_self_eq {R H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ n, l.cocharacterWeightSpace H n = l'.cocharacterWeightSpace H n) : l = l' := by
  ext1 x
  apply (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective
  simpa using DFunLike.congr_fun (DiagonalizableGroup.eq_of_forall_weightSpace_self_eq
    (π := ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom)
    (π' := ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l').toCoalgHom)
    fun n ↦ by simpa only [cocharacterWeightSpace_def, ofAdd_toAdd] using h n.toAdd) x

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
  refine cocharacter_injective hπ (hV.eq_of_forall_cocharacterWeightSpace_le fun n ↦ Eq.le ?_)
  rw [cocharacterWeightSpace_cocharacter, cocharacterWeightSpace_cocharacter]
  refine iSup_congr fun χ ↦ ?_
  by_cases hχ : DiagonalizableGroup.weightSpace V π.toCoalgHom χ = ⊥
  · simp [hχ]
  · rw [(π.pairing_le_pairing_of_forall_weightFiltration_le (fun a ↦ (h a).le) hχ).antisymm
      (π.pairing_le_pairing_of_forall_weightFiltration_le (fun a ↦ (h a).ge) hχ)]

end BialgHom
