/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.RingTheory.Pure.Basic
import TauCeti.Algebra.DirectSum.Supported
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# The weight decomposition of a comodule over a monoid algebra

Let `R[G]` be the monoid algebra of a type `G` over a commutative semiring `R`. Its coalgebra
structure makes every `single g 1` a group-like element. This file proves that a right
`R[G]`-comodule `V` is the internal direct sum of its weight submodules

`weightSpace R G V g = {v | ρ v = v ⊗ single g 1}`,

each of which is a subcomodule. When `G` is a commutative group, `R[G]` is the coordinate Hopf
algebra of the diagonalizable group `D(G)`, and this says that its representations decompose into
character spaces.

The proof is the classical one and uses nothing beyond the comodule axioms. Writing the coaction
of `v` as `ρ v = ∑ g, v g ⊗ single g 1`, which is possible because `R[G]` is free on the
group-like elements, the counit axiom says that the coefficients sum to `v` and coassociativity
says that the `h`-coefficient of `v g` is `v g` when `h = g` and `0` otherwise. The coefficient
maps are therefore orthogonal idempotents with images the weight submodules, which gives both the
spanning and the independence half of the decomposition.

The file also shows that every finite-dimensional comodule over a field has a basis of weight
vectors, whose vectors of a given weight span that weight space, and that a tensor product of
weight vectors is a weight vector whose weight is the product of their weights.

## Main definitions

* `TauCeti.Comodule.tensorCoeffEquiv`: the coefficients of an element of `V ⊗[R] R[G]`, as a
  finitely supported family.
* `TauCeti.Comodule.weightDecomposition`: the weight components of a comodule, as a linear map to
  finitely supported families.
* `TauCeti.Comodule.weightProj`: the projection onto the `g`-weight component.
* `TauCeti.Comodule.weightSpace`: the `g`-weight submodule, where the coaction is `v ↦ v ⊗ g`.
* `TauCeti.Comodule.weightSubcomodule`: the weight submodule as a subcomodule.

## Main results

* `TauCeti.Comodule.weightDecomposition_sum`: the weight components of a vector sum to it.
* `TauCeti.Comodule.eq_of_forall_rTensor_weightProj_eq`: an element of `V ⊗ N` is determined by
  its images under the weight projections of `V`.
* `TauCeti.Comodule.weightProj_weightProj_self` and
  `TauCeti.Comodule.weightProj_weightProj_of_ne`: the weight projections are orthogonal
  idempotents.
* `TauCeti.Comodule.orthogonalIdempotents_toConv_monoidCoeff`: the coefficient functionals of
  `R[G]` are orthogonal idempotents for convolution.
* `TauCeti.Comodule.weightProj_mem_weightSpace`: each weight component lies in its weight
  submodule.
* `TauCeti.Comodule.isInternal_weightSpace`: **a comodule over a monoid algebra is the internal
  direct sum of its weight submodules.**
* `TauCeti.Comodule.endOfPoint_tmul_of_mem_weightSpace`: an algebra map out of `R[G]` acts on the
  `g`-weight submodule by multiplication by its value at the group-like element `single g 1`.
* `TauCeti.Comodule.tmul_mem_weightSpace_tensor`: a tensor product of weight vectors of weights
  `g` and `h` is a weight vector of weight `g * h`.
* `TauCeti.Comodule.matrixCoefficient_of_mem_weightSpace`: the matrix coefficients of a vector of
  weight `g` are multiples of `g`.
* `TauCeti.Comodule.Hom.map_mem_weightSpace`: a comodule morphism preserves the weight
  submodules.
* `TauCeti.Comodule.Hom.isStrict_iSup_weightSpace`: a comodule morphism is strict for the sums of
  weight submodules over sets of weights. For single weights this is
  `TauCeti.Comodule.Hom.isStrict_weightSpace`.
* `TauCeti.Comodule.Hom.weightSpace_eq_comap_of_injective`: an injective comodule morphism pulls
  the weight submodules of its target back to those of its source; for a subcomodule this is
  `TauCeti.Comodule.weightSpace_subcomodule`.
* `TauCeti.Comodule.Hom.weightSpace_eq_map_of_surjective`: a surjective comodule morphism maps the
  weight submodules of its source onto those of its target.
* `TauCeti.Comodule.weightProj_mem_subcomodule`: every subcomodule is stable under the weight
  projections.
* `Submodule.coact_mem_range_iff_eq_iSup_inf_weightSpace`: a submodule is a subcomodule
  exactly when it is the sum of its intersections with the weight submodules.
* `TauCeti.Comodule.range_weightProj`: the `g`-weight submodule is the range of the `g`-weight
  projection.
* `TauCeti.Comodule.isPure_subtype_weightSpace`: the weight submodules are pure submodules.
* `TauCeti.Comodule.finite_setOf_weightSpace_ne_bot`: **a comodule finitely generated as a module
  has only finitely many weights.**
* `TauCeti.Comodule.exists_basis_mem_weightSpace`: **every finite-dimensional comodule over
  `k[G]` has a basis of weight vectors.** `TauCeti.Comodule.exists_basis_fin_mem_weightSpace`
  indexes one by `Fin (finrank k V)`.
* `Module.Basis.comoduleWeightSpace_eq_span`: in a basis of weight vectors, the basis vectors of
  weight `g` span the `g`-weight submodule.
* `Module.Basis.finrank_comoduleWeightSpace_eq_card`: the dimension of a weight space is the
  number of basis vectors of that weight.
* `Module.Basis.exists_equiv_comoduleWeight_eq`: the weights of a basis of weight vectors do not
  depend on the basis, up to order.

## Implementation notes

The weight decomposition uses only the coalgebra structure of `R[G]`, so there `G` is an
arbitrary type: no multiplication on `G` and no algebra structure on `R[G]` enter the argument.
Only the sections on algebra maps out of `R[G]` and on tensor products of weight vectors assume a
monoid structure on `G`; the latter uses the bialgebra structure of `R[G]`. That `R[G]` is free on
`G` is used through `TensorProduct.finsuppScalarRight`, which presents `V ⊗[R] R[G]` as the
finitely supported functions `G →₀ V` and so supplies the finite support of the weight
decomposition for free; this is also the only place where decidable equality on `G` is used
internally, and it is discharged classically.

## References

For a commutative group `G`, this specializes to the standard statement that representations of a
diagonalizable group are diagonalizable; see Waterhouse, *Introduction to Affine Group Schemes*,
§3.2, and Milne, *Algebraic Groups* (2017), Theorem 12.12.

The weight projections are the main input to `TauCeti.Coalgebra.isLinearlyReductive_monoidAlgebra`,
which shows that a monoid algebra over a field is linearly reductive; for a commutative group `G`
this is the linear reductivity of the diagonalizable group `D(G)`, in particular of a split torus.
The diagonalizable group `D(G) = Spec R[G]` itself is in
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic`.
-/

public section

open scoped DirectSum TensorProduct

namespace TauCeti

universe u v w

namespace Comodule

variable (R : Type u) (G : Type v) (V : Type w)
variable [CommSemiring R] [AddCommMonoid V] [Module R V]

/-! ## Coefficients of a tensor with a monoid algebra -/

section Component

/-- The coefficient functional at a basis element of a monoid algebra. -/
noncomputable def monoidCoeff (g : G) : MonoidAlgebra R G →ₗ[R] R :=
  FunLike.evalLinearMap R (G →₀ R) g ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
theorem monoidCoeff_apply (g : G) (x : MonoidAlgebra R G) :
    monoidCoeff R G g x = x.coeff g := by
  simp [monoidCoeff]

variable {R G V}

variable (R G V)

/-- The coefficients of an element of `V ⊗[R] R[G]`, as a finitely supported family. -/
noncomputable def tensorCoeffEquiv : V ⊗[R] MonoidAlgebra R G ≃ₗ[R] G →₀ V := by
  classical
  exact (LinearEquiv.lTensor V (MonoidAlgebra.coeffLinearEquiv R)).trans
    (TensorProduct.finsuppScalarRight R R V G)

variable {R G V}

/-- The coefficient family of an element of `V ⊗[R] R[G]` is given by the coefficient maps. -/
@[simp]
theorem tensorCoeffEquiv_apply (t : V ⊗[R] MonoidAlgebra R G) (g : G) :
    tensorCoeffEquiv R G V t g =
      _root_.LinearMap.tensorComponent (R := R) (M := V) (monoidCoeff R G g) t := by
  classical
  have h : (FunLike.evalLinearMap R (G →₀ V) g).comp (tensorCoeffEquiv R G V).toLinearMap =
      _root_.LinearMap.tensorComponent (R := R) (M := V) (monoidCoeff R G g) :=
    TensorProduct.ext' fun v x => by simp [tensorCoeffEquiv, monoidCoeff]
  exact congr($h t)

/-- The coefficient family of a pure tensor scales the vector by the coefficients. -/
@[simp]
theorem tensorCoeffEquiv_tmul (v : V) (x : MonoidAlgebra R G) :
    tensorCoeffEquiv R G V (v ⊗ₜ[R] x) =
      Finsupp.mapRange (fun r : R => r • v) (zero_smul R v) x.coeff :=
  by
    classical
    exact Finsupp.ext fun g => by simp

@[simp]
theorem tensorCoeffEquiv_symm_single (g : G) (v : V) :
    (tensorCoeffEquiv R G V).symm (Finsupp.single g v) =
      v ⊗ₜ[R] MonoidAlgebra.single g (1 : R) := by
  classical
  simp [tensorCoeffEquiv, LinearEquiv.symm_lTensor]

/-- Contracting the last leg of the comultiplication against a basis coefficient leaves
that coefficient times the corresponding group-like basis vector. -/
@[simp]
theorem tensorComponent_monoidCoeff_comul (g : G) (a : MonoidAlgebra R G) :
    LinearMap.tensorComponent (monoidCoeff R G g) (Coalgebra.comul a) =
      a.coeff g • MonoidAlgebra.single g (1 : R) := by
  classical
  have h : LinearMap.tensorComponent (monoidCoeff R G g) ∘ₗ Coalgebra.comul =
      (monoidCoeff R G g).smulRight (MonoidAlgebra.single g (1 : R)) := by
    refine MonoidAlgebra.lhom_ext' fun h ↦ ?_
    ext r
    by_cases hh : h = g <;> simp [hh]
  simpa only [LinearMap.comp_apply, LinearMap.smulRight_apply, monoidCoeff_apply] using
    LinearMap.congr_fun h a

/-- Contracting the last leg of the comultiplication on a tensor with `R[G]` leaves
its coefficient tensored with the corresponding group-like basis vector. -/
@[simp]
theorem tensorComponent_monoidCoeff_comul_lTensor (g : G)
    (b : V ⊗[R] MonoidAlgebra R G) :
    (LinearMap.tensorComponent (monoidCoeff R G g)).lTensor V
        (Coalgebra.comul.lTensor V b) =
      LinearMap.tensorComponent (monoidCoeff R G g) b ⊗ₜ[R]
        MonoidAlgebra.single g 1 := by
  induction b using TensorProduct.inductionOn with
  | add b c hb hc => simp [hb, hc, TensorProduct.add_tmul]
  | tmul v a =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tensorComponent_monoidCoeff_comul]
    simp only [LinearMap.tensorComponent_tmul, monoidCoeff_apply,
      TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end Component

/-! ## The weight components of a comodule -/

section Weight

variable [Comodule R (MonoidAlgebra R G) V]

/-- The projection of a comodule over `R[G]` onto its `g`-weight component. -/
noncomputable def weightProj (g : G) : V →ₗ[R] V :=
  coactComponent (R := R) (C := MonoidAlgebra R G) (M := V) (monoidCoeff R G g)

variable {R G V} in
/-- The `g`-weight component of `v` is the `g`-th coefficient of its coaction.

This is deliberately not a `simp` lemma: `weightProj_weightProj_self` and
`weightProj_weightProj_of_ne` are the simp-normal form of a composite of weight projections, and
they could never fire if `simp` first unfolded every `weightProj` to a coefficient of a coaction. -/
theorem weightProj_apply (g : G) (v : V) :
    weightProj R G V g v =
      _root_.LinearMap.tensorComponent (R := R) (M := V) (monoidCoeff R G g)
        (coact (R := R) (C := MonoidAlgebra R G) v) :=
  by rw [weightProj, coactComponent_apply]

/-- The weight components of a comodule over `R[G]`, read off its coaction as a finitely supported
family. -/
noncomputable def weightDecomposition : V →ₗ[R] (G →₀ V) :=
  (tensorCoeffEquiv R G V).toLinearMap ∘ₗ coact (R := R) (C := MonoidAlgebra R G) (M := V)

variable {R G V}

@[simp]
theorem weightDecomposition_apply (v : V) (g : G) :
    weightDecomposition R G V v g = weightProj R G V g v := by
  simp [weightDecomposition, weightProj_apply]

/-- The coaction is determined by the weight components. -/
theorem coact_eq_symm_weightDecomposition (v : V) :
    coact (R := R) (C := MonoidAlgebra R G) v =
      (tensorCoeffEquiv R G V).symm (weightDecomposition R G V v) := by
  simp [weightDecomposition]

end Weight

/-! ### The counit axiom: the weight components sum to the vector -/

section Counit

variable {R G V}

private theorem counit_eq_sum (x : MonoidAlgebra R G) :
    Coalgebra.counit (R := R) x = x.coeff.sum fun _ r => r := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun g _ => by simp

variable (R G V) in
/-- Adding up all the coefficients of a finitely supported family. -/
private noncomputable def totalSum : (G →₀ V) →ₗ[R] V := Finsupp.lsum R fun _ => LinearMap.id

private theorem totalSum_apply (f : G →₀ V) : totalSum R G V f = f.sum fun _ w => w := rfl

variable (R G V) in
private theorem totalSum_comp_tensorCoeffEquiv :
    totalSum R G V ∘ₗ (tensorCoeffEquiv R G V).toLinearMap =
      (TensorProduct.rid R V).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := MonoidAlgebra R G)).lTensor V := by
  classical
  refine TensorProduct.ext' fun v x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, counit_eq_sum, totalSum_apply,
    tensorCoeffEquiv_tmul]
  rw [Finsupp.sum_mapRange_index (fun _ => rfl), Finsupp.sum, Finsupp.sum, Finset.sum_smul]

variable [Comodule R (MonoidAlgebra R G) V]

/-- **The weight components of a vector sum to it.** This is the counit axiom of the coaction. -/
theorem weightDecomposition_sum (v : V) :
    (weightDecomposition R G V v).sum (fun _ w => w) = v := by
  classical
  have h := congr($(totalSum_comp_tensorCoeffEquiv R G V)
    (coact (R := R) (C := MonoidAlgebra R G) v))
  simpa [totalSum_apply, weightDecomposition] using h

/-- **A tensor is determined by its weight components.** Two elements of `V ⊗ N` with the same
image under `p ⊗ id`, for every weight projection `p` of `V`, are equal. -/
theorem eq_of_forall_rTensor_weightProj_eq {N : Type*} [AddCommMonoid N] [Module R N]
    {y y' : V ⊗[R] N}
    (h : ∀ g, (weightProj R G V g).rTensor N y = (weightProj R G V g).rTensor N y') : y = y' := by
  classical
  -- The weight decomposition has a linear left inverse, the sum of the components.
  have hsum : totalSum R G V ∘ₗ weightDecomposition R G V = LinearMap.id :=
    LinearMap.ext fun v ↦ (totalSum_apply _).trans (weightDecomposition_sum v)
  have hinj : Function.Injective ((weightDecomposition R G V).rTensor N) :=
    Function.LeftInverse.injective (g := (totalSum R G V).rTensor N) fun z ↦ by
      rw [← LinearMap.rTensor_comp_apply, hsum, LinearMap.rTensor_id, LinearMap.id_apply]
  -- The components of the decomposition of a tensor are its images under the projections.
  have hcomp (g : G) :
      FunLike.evalLinearMap R (G →₀ V) g ∘ₗ weightDecomposition R G V = weightProj R G V g :=
    LinearMap.ext fun v ↦ weightDecomposition_apply v g
  refine hinj ((TensorProduct.finsuppLeft R R V N G).injective (Finsupp.ext fun g ↦ ?_))
  rw [TensorProduct.finsuppLeft_apply, TensorProduct.finsuppLeft_apply,
    ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, hcomp, h]

end Counit

/-! ### Coassociativity: the weight projections are orthogonal idempotents -/

section Coassoc

variable {R G V}

/-- Composed with the comultiplication of `R[G]`, the pair of coefficient maps at equal indices is
a single coefficient map: the elements `single g 1` are group-like. -/
private theorem coeff_comp_tensorComponent_comp_comul_self (g : G) :
    monoidCoeff R G g ∘ₗ _root_.LinearMap.tensorComponent (monoidCoeff R G g) ∘ₗ
        Coalgebra.comul (R := R) (A := MonoidAlgebra R G) = monoidCoeff R G g := by
  classical
  exact LinearMap.ext fun a ↦ by simp

/-- Composed with the comultiplication of `R[G]`, the pair of coefficient maps at distinct indices
vanishes. -/
private theorem coeff_comp_tensorComponent_comp_comul_of_ne {h g : G} (hne : h ≠ g) :
    monoidCoeff R G h ∘ₗ _root_.LinearMap.tensorComponent (monoidCoeff R G g) ∘ₗ
        Coalgebra.comul (R := R) (A := MonoidAlgebra R G) = 0 := by
  classical
  exact LinearMap.ext fun a ↦ by simp [hne]

variable (R G) in
/-- **The coefficient functionals of `R[G]` are orthogonal idempotents for convolution**, because
each `single g 1` is group-like. -/
theorem orthogonalIdempotents_toConv_monoidCoeff :
    OrthogonalIdempotents fun g : G ↦ WithConv.toConv (monoidCoeff R G g) := by
  classical
  refine OrthogonalIdempotents.iff_mul_eq.mpr fun g h ↦ WithConv.ofConv_injective ?_
  rw [LinearMap.convMul_eq_comp_tensorComponent]
  rcases eq_or_ne g h with rfl | hgh
  · simp [coeff_comp_tensorComponent_comp_comul_self]
  · simp [hgh, coeff_comp_tensorComponent_comp_comul_of_ne hgh]

variable [Comodule R (MonoidAlgebra R G) V]

/-- **The weight projections are idempotent.** -/
@[simp]
theorem weightProj_weightProj_self (g : G) (v : V) :
    weightProj R G V g (weightProj R G V g v) = weightProj R G V g v := by
  simp only [weightProj, coactComponent_coactComponent,
    coeff_comp_tensorComponent_comp_comul_self]

/-- **The weight projections at distinct indices are orthogonal.** -/
@[simp]
theorem weightProj_weightProj_of_ne {h g : G} (hne : h ≠ g) (v : V) :
    weightProj R G V h (weightProj R G V g v) = 0 := by
  rw [weightProj, weightProj, coactComponent_coactComponent,
    coeff_comp_tensorComponent_comp_comul_of_ne hne, coactComponent_apply]
  simp

end Coassoc

/-! ## The weight submodules -/

section WeightSpace

variable [Comodule R (MonoidAlgebra R G) V]

/-- The `g`-weight submodule of a comodule over `R[G]`: the vectors whose coaction is
`v ↦ v ⊗ single g 1`. -/
def weightSpace (g : G) : Submodule R V where
  carrier := {v | coact (R := R) (C := MonoidAlgebra R G) v =
    v ⊗ₜ[R] MonoidAlgebra.single g (1 : R)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, TensorProduct.add_tmul]
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_smul, ha, TensorProduct.smul_tmul']

variable {R G V}

@[simp]
theorem mem_weightSpace {g : G} {v : V} :
    v ∈ weightSpace R G V g ↔
      coact (R := R) (C := MonoidAlgebra R G) v = v ⊗ₜ[R] MonoidAlgebra.single g (1 : R) :=
  Iff.rfl

/-- On its own weight submodule the weight projection is the identity. -/
theorem weightProj_of_mem {g : G} {v : V} (hv : v ∈ weightSpace R G V g) :
    weightProj R G V g v = v := by
  simp [weightProj_apply, mem_weightSpace.mp hv]

/-- A weight projection kills the weight submodules at all other indices. -/
theorem weightProj_of_mem_of_ne {h g : G} (hne : h ≠ g) {v : V} (hv : v ∈ weightSpace R G V g) :
    weightProj R G V h v = 0 := by
  classical
  simp [weightProj_apply, mem_weightSpace.mp hv, hne]

/-- **Each weight component lies in its weight submodule.** -/
theorem weightProj_mem_weightSpace (g : G) (v : V) :
    weightProj R G V g v ∈ weightSpace R G V g := by
  classical
  have hsingle : weightDecomposition R G V (weightProj R G V g v) =
      Finsupp.single g (weightProj R G V g v) := by
    refine Finsupp.ext fun h => ?_
    rw [weightDecomposition_apply]
    by_cases hh : g = h
    · subst hh
      simp
    · simp [hh, weightProj_weightProj_of_ne (Ne.symm hh)]
  rw [mem_weightSpace, coact_eq_symm_weightDecomposition, hsingle,
    tensorCoeffEquiv_symm_single]

/-- The coaction on a weight component is diagonal. This is `weightProj_mem_weightSpace` in the
`simp` normal form of membership in `weightSpace`, and is what discharges such membership goals. -/
@[simp]
theorem coact_weightProj (g : G) (v : V) :
    coact (R := R) (C := MonoidAlgebra R G) (weightProj R G V g v) =
      weightProj R G V g v ⊗ₜ[R] MonoidAlgebra.single g (1 : R) :=
  weightProj_mem_weightSpace g v

variable (R G V)

/-- The weight submodules span the whole comodule. -/
theorem iSup_weightSpace_eq_top : ⨆ g : G, weightSpace R G V g = ⊤ := by
  classical
  refine top_unique fun v _ => ?_
  rw [← weightDecomposition_sum (R := R) (G := G) (V := V) v, Finsupp.sum]
  refine Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem g ?_
  rw [weightDecomposition_apply]
  exact weightProj_mem_weightSpace g v

/-- The weight submodules are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace R G V) := by
  intro g
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hker : (⨆ h, ⨆ _ : h ≠ g, weightSpace R G V h) ≤
      LinearMap.ker (weightProj R G V g) :=
    iSup_le fun h => iSup_le fun hne => fun w hw => weightProj_of_mem_of_ne (Ne.symm hne) hw
  have h0 : weightProj R G V g v = 0 := hker hv'
  rwa [weightProj_of_mem hv] at h0

section Internal

attribute [local instance] Classical.decEq

variable {R G V}

/-- The weight projections read off the components of an element of the direct sum of the weight
submodules. -/
private theorem weightProj_coeAddMonoidHom (g : G)
    (x : ⨁ h : G, weightSpace R G V h) :
    weightProj R G V g (DirectSum.coeAddMonoidHom (weightSpace R G V) x) = (x g : V) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of h w =>
    rw [DirectSum.coeAddMonoidHom_of, DirectSum.coe_of_apply]
    by_cases hh : h = g
    · subst hh
      simp [weightProj_of_mem w.property]
    · simp [hh, weightProj_of_mem_of_ne (Ne.symm hh) w.property]
  | add x y hx hy => simp [hx, hy]

variable (R G V)

/-- **A comodule over a monoid algebra is the internal direct sum of its weight submodules.**
When `G` is a commutative group, this is the weight-space decomposition of a representation of
the diagonalizable group `D(G) = Spec R[G]`.

The independence and spanning statements above are packaged here by hand rather than through
`DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`, which needs a ring: over a semiring
the lattice-theoretic independence is too weak, whereas the weight projections give the
decomposition directly. -/
theorem isInternal_weightSpace : DirectSum.IsInternal (weightSpace R G V) := by
  classical
  refine ⟨fun x y hxy => DFinsupp.ext fun g => Subtype.ext ?_, fun v => ?_⟩
  · rw [← weightProj_coeAddMonoidHom (R := R) (G := G) (V := V) g x,
      ← weightProj_coeAddMonoidHom (R := R) (G := G) (V := V) g y, hxy]
  · refine ⟨∑ g ∈ (weightDecomposition R G V v).support,
      DirectSum.of (fun h : G => weightSpace R G V h) g
        ⟨weightProj R G V g v, weightProj_mem_weightSpace g v⟩, ?_⟩
    rw [map_sum]
    simpa [Finsupp.sum] using weightDecomposition_sum (R := R) (G := G) (V := V) v

end Internal

/-- The `g`-weight submodule as a subcomodule: the decomposition is one of comodules, not merely
of modules. -/
def weightSubcomodule (g : G) : Subcomodule R (MonoidAlgebra R G) V where
  carrier := weightSpace R G V g
  coact_mem' v hv := by
    refine ⟨(⟨v, hv⟩ : weightSpace R G V g) ⊗ₜ[R] MonoidAlgebra.single g (1 : R), ?_⟩
    rw [TensorProduct.map_tmul]
    exact (mem_weightSpace.mp hv).symm

variable {R G V}

@[simp]
theorem weightSubcomodule_toSubmodule (g : G) :
    (weightSubcomodule R G V g).toSubmodule = weightSpace R G V g :=
  (rfl)

@[simp]
theorem mem_weightSubcomodule {g : G} {v : V} :
    v ∈ weightSubcomodule R G V g ↔ v ∈ weightSpace R G V g :=
  (Iff.rfl)

/-! ### Functoriality and finiteness -/

variable {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R (MonoidAlgebra R G) W]

namespace Hom

/-- A linear map between comodules over a monoid algebra is a comodule morphism if it preserves
every weight space. -/
noncomputable def ofMapWeightSpace (f : V →ₗ[R] W)
    (hf : ∀ (g : G) {v : V}, v ∈ weightSpace R G V g → f v ∈ weightSpace R G W g) :
    Hom R (MonoidAlgebra R G) V W where
  toLinearMap := f
  map_coact := by
    apply LinearMap.ext
    intro v
    rw [← weightDecomposition_sum (R := R) (G := G) (V := V) v]
    simp only [Finsupp.sum, map_sum, LinearMap.coe_comp, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro g _
    rw [weightDecomposition_apply,
      mem_weightSpace.mp (weightProj_mem_weightSpace g v), TensorProduct.map_tmul,
      mem_weightSpace.mp (hf g (weightProj_mem_weightSpace g v))]
    rfl

@[simp]
theorem ofMapWeightSpace_toLinearMap (f : V →ₗ[R] W)
    (hf : ∀ (g : G) {v : V}, v ∈ weightSpace R G V g → f v ∈ weightSpace R G W g) :
    (ofMapWeightSpace f hf).toLinearMap = f :=
  (rfl)

/-- A comodule morphism over a monoid algebra commutes with every weight projection. -/
@[simp]
theorem map_weightProj (f : Hom R (MonoidAlgebra R G) V W) (g : G) (v : V) :
    f (weightProj R G V g v) = weightProj R G W g (f v) := by
  rw [weightProj_apply, weightProj_apply]
  calc
    f (_root_.LinearMap.tensorComponent (monoidCoeff R G g)
        (coact (R := R) (C := MonoidAlgebra R G) v)) =
      _root_.LinearMap.tensorComponent (monoidCoeff R G g)
        (TensorProduct.map f.toLinearMap LinearMap.id
          (coact (R := R) (C := MonoidAlgebra R G) v)) := by
            rw [← Hom.coe_toLinearMap f]
            simpa only [LinearMap.comp_id] using
              (_root_.LinearMap.tensorComponent_map (monoidCoeff R G g) f.toLinearMap
                LinearMap.id (coact (R := R) (C := MonoidAlgebra R G) v)).symm
    _ = _ := congrArg
      (_root_.LinearMap.tensorComponent (R := R) (M := W) (monoidCoeff R G g))
      (f.map_coact_apply v)

/-- A morphism of comodules over `R[G]` sends the `g`-weight submodule into the `g`-weight
submodule. -/
theorem map_mem_weightSpace (f : Hom R (MonoidAlgebra R G) V W) {g : G} {v : V}
    (hv : v ∈ weightSpace R G V g) : f v ∈ weightSpace R G W g := by
  rw [mem_weightSpace] at hv ⊢
  rw [← Hom.map_coact_apply f v, hv, TensorProduct.map_tmul]
  rfl

/-- A morphism of comodules over `R[G]` maps the `g`-weight submodule into the `g`-weight
submodule. -/
theorem map_weightSpace_le (f : Hom R (MonoidAlgebra R G) V W) (g : G) :
    (weightSpace R G V g).map f.toLinearMap ≤ weightSpace R G W g := by
  rintro _ ⟨v, hv, rfl⟩
  exact f.map_mem_weightSpace hv

/-- **Comodule morphisms over `R[G]` are strict for sums of weight submodules**: for every set `s`
of weights, the image of the sum of the weight submodules in `s` is the intersection of the range
with the corresponding sum in the target. -/
theorem isStrict_iSup_weightSpace (f : Hom R (MonoidAlgebra R G) V W) :
    f.toLinearMap.IsStrict (fun s : Set G ↦ ⨆ g ∈ s, weightSpace R G V g)
      (fun s ↦ ⨆ g ∈ s, weightSpace R G W g) := by
  -- Match the equality decision used by the internal direct sum of the weight submodules.
  let : DecidableEq G := Classical.decEq G
  let := (isInternal_weightSpace R G W).chooseDecomposition
  simp only [← iSup_subtype'']
  exact f.toLinearMap.isStrict_iSup_preimage (e := _root_.id) (iSup_weightSpace_eq_top R G V)
    fun _ _ ↦ f.map_mem_weightSpace

/-- **Comodule morphisms over `R[G]` are strict for the weight grading**: the image of the
`g`-weight submodule is the intersection of the range with the `g`-weight submodule of the
target. -/
theorem isStrict_weightSpace (f : Hom R (MonoidAlgebra R G) V W) :
    f.toLinearMap.IsStrict (weightSpace R G V) (weightSpace R G W) :=
  LinearMap.isStrict_iff.mpr fun g ↦ by
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using
      LinearMap.isStrict_iff.mp f.isStrict_iSup_weightSpace {g}

/-- **An injective comodule morphism over `R[G]` identifies the `g`-weight submodule of its source
with the preimage of that of its target.** This is strictness for the weight grading when the
morphism is injective. -/
theorem weightSpace_eq_comap_of_injective (f : Hom R (MonoidAlgebra R G) W V)
    (hf : Function.Injective f) (g : G) :
    weightSpace R G W g = (weightSpace R G V g).comap f.toLinearMap :=
  (f.isStrict_weightSpace.comap_eq_of_injective hf g).symm

/-- **A surjective comodule morphism over `R[G]` maps the `g`-weight submodule of its source onto
that of its target.** This is strictness for the weight grading when the range is everything. -/
theorem weightSpace_eq_map_of_surjective (f : Hom R (MonoidAlgebra R G) V W)
    (hf : Function.Surjective f) (g : G) :
    weightSpace R G W g = (weightSpace R G V g).map f.toLinearMap :=
  (f.isStrict_weightSpace.map_eq_of_surjective hf g).symm

end Hom

/-- Every subcomodule over a monoid algebra is stable under the weight projections. -/
theorem weightProj_mem_subcomodule (N : Subcomodule R (MonoidAlgebra R G) V)
    (g : G) {v : V} (hv : v ∈ N) : weightProj R G V g v ∈ N := by
  let _ : Comodule R (MonoidAlgebra R G) N := Subcomodule.instComodule N
  have hmap := (Subcomodule.subtype N).map_weightProj g (⟨v, hv⟩ : N)
  rw [Subcomodule.subtype_apply] at hmap
  have hmap' :
      (weightProj R G N g (⟨v, hv⟩ : N) : V) = weightProj R G V g v := by
    simpa only [Subcomodule.subtype_apply] using hmap
  rw [← hmap']
  exact (weightProj R G N g (⟨v, hv⟩ : N)).property

/-- The `g`-weight submodule of a subcomodule, with its inherited coaction, is the trace on it of
the `g`-weight submodule of the ambient comodule. -/
@[simp]
theorem weightSpace_subcomodule (N : Subcomodule R (MonoidAlgebra R G) V) (g : G) :
    letI : Comodule R (MonoidAlgebra R G) N := Subcomodule.instComodule N
    weightSpace R G N g = (weightSpace R G V g).comap (SMulMemClass.subtype N) := by
  rw [Hom.weightSpace_eq_comap_of_injective (Subcomodule.subtype N)
    (Subcomodule.subtype_injective N) g, Subcomodule.subtype_toLinearMap]

/-- **A submodule is a subcomodule exactly when it is spanned by its weight vectors**: the
coaction maps `N` into `N ⊗ R[G]` exactly when `N` is the sum of its intersections with the weight
submodules. -/
theorem _root_.Submodule.coact_mem_range_iff_eq_iSup_inf_weightSpace (N : Submodule R V) :
    (∀ v ∈ N, coact (R := R) (C := MonoidAlgebra R G) v ∈
        LinearMap.range (TensorProduct.map N.subtype (LinearMap.id : MonoidAlgebra R G →ₗ[R] _))) ↔
      N = ⨆ g : G, N ⊓ weightSpace R G V g := by
  classical
  constructor
  · intro hN
    let N' : Subcomodule R (MonoidAlgebra R G) V := Subcomodule.ofSubmodule N fun _ hm ↦ hN _ hm
    let _ : Comodule R (MonoidAlgebra R G) N' := Subcomodule.instComodule N'
    have h := congrArg (Submodule.map (SMulMemClass.subtype N')) (iSup_weightSpace_eq_top R G N')
    simp only [weightSpace_subcomodule, Submodule.map_iSup, Submodule.map_comap_eq,
      Submodule.map_top, ← Subcomodule.subtype_toLinearMap, Subcomodule.range_subtype_toLinearMap,
      Subcomodule.toSubmodule_carrier, Subcomodule.ofSubmodule_carrier, N'] at h
    exact h.symm
  · intro hN v hv
    rw [hN] at hv
    refine Submodule.iSup_induction _ (motive := fun x ↦ coact (R := R)
      (C := MonoidAlgebra R G) x ∈ LinearMap.range (TensorProduct.map N.subtype LinearMap.id)) hv
      (fun g w hw ↦ ?_) (by simp) fun x y hx hy ↦ by simpa using add_mem hx hy
    refine ⟨⟨w, hw.1⟩ ⊗ₜ MonoidAlgebra.single g 1, ?_⟩
    rw [mem_weightSpace.mp hw.2, TensorProduct.map_tmul, Submodule.subtype_apply,
      LinearMap.id_apply]

variable (R G V)

/-- The `g`-weight submodule is the range of the `g`-weight projection: the projection is
idempotent with image the submodule it projects onto. -/
@[simp]
theorem range_weightProj (g : G) :
    LinearMap.range (weightProj R G V g) = weightSpace R G V g := by
  refine le_antisymm ?_ fun v hv => ⟨v, weightProj_of_mem hv⟩
  rintro _ ⟨v, rfl⟩
  exact weightProj_mem_weightSpace g v

/-- The `g`-weight submodule is a pure submodule: it is a direct summand, onto which the `g`-weight
projection projects. -/
theorem isPure_subtype_weightSpace {R G V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Comodule R (MonoidAlgebra R G) V] (g : G) : (weightSpace R G V g).subtype.IsPure :=
  LinearMap.isPure_of_comp_eq_id
    (g := (weightProj R G V g).codRestrict _ (weightProj_mem_weightSpace g))
    (LinearMap.ext fun v ↦ Subtype.ext (weightProj_of_mem v.property))

private theorem finite_setOf_weightSpace_ne_bot_aux [Module.Finite R V] :
    {g : G | weightSpace R G V g ≠ ⊥}.Finite :=
  (iSupIndep_weightSpace R G V).finite_ne_bot_of_fg
    (by rw [iSup_weightSpace_eq_top R G V]; exact Module.Finite.fg_top)

/-- **A comodule over `R[G]` that is finitely generated as a module has only finitely many
weights.**

For a representation of the diagonalizable group `D(G)` this is the finiteness of its set of
weights, and for the adjoint representation of an affine group scheme under a split torus it is
the finiteness of the set of roots. -/
theorem finite_setOf_weightSpace_ne_bot [Module.Finite R V] :
    {g : G | weightSpace R G V g ≠ ⊥}.Finite :=
  finite_setOf_weightSpace_ne_bot_aux R G V

end WeightSpace

/-! ## The action associated to an algebra map out of the monoid algebra -/

section Points

variable [Monoid G] [Comodule R (MonoidAlgebra R G) V]
variable {A : Type*} [CommSemiring A] [Algebra R A]

variable {R G V}

/-- **The endomorphism associated to an algebra map out of `R[G]` acts by a scalar on each
weight submodule.** When `G` is a commutative group, these algebra maps are points of `D(G)`, and
the scalar `f (single g 1)` is the value of the character `g` at the point `f`. -/
theorem endOfPoint_tmul_of_mem_weightSpace (f : MonoidAlgebra R G →ₐ[R] A) (a : A) {g : G} {v : V}
    (hv : v ∈ weightSpace R G V g) :
    endOfPoint V f (a ⊗ₜ[R] v) = (a * f (MonoidAlgebra.single g (1 : R))) ⊗ₜ[R] v := by
  rw [endOfPoint_tmul, mem_weightSpace.mp hv]
  simp [TensorProduct.smul_tmul']

end Points

/-! ## Weights of tensor products and matrix coefficients of weight vectors -/

section Tensor

variable [Monoid G] [Comodule R (MonoidAlgebra R G) V]
variable {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R (MonoidAlgebra R G) W]

attribute [local instance] Comodule.tensor

variable {R G V}

/-- **Weights add in a tensor product.** For the diagonal coaction on `V ⊗ W`, the tensor product
of a vector of weight `g` and a vector of weight `h` has weight `g * h`. -/
theorem tmul_mem_weightSpace_tensor {g h : G} {v : V} {w : W}
    (hv : v ∈ weightSpace R G V g) (hw : w ∈ weightSpace R G W h) :
    v ⊗ₜ[R] w ∈ weightSpace R G (V ⊗[R] W) (g * h) := by
  rw [mem_weightSpace, tensor_coact, tensorCoact_tmul, mem_weightSpace.mp hv, mem_weightSpace.mp hw]
  simp [MonoidAlgebra.single_mul_single]

end Tensor

section MatrixCoefficient

variable [Comodule R (MonoidAlgebra R G) V]

variable {R G V}

/-- The matrix coefficients of a vector of weight `g` are multiples of `g`. -/
theorem matrixCoefficient_of_mem_weightSpace {g : G} {v : V} (hv : v ∈ weightSpace R G V g)
    (φ : Module.Dual R V) :
    matrixCoefficient (C := MonoidAlgebra R G) φ v = MonoidAlgebra.single g (φ v) := by
  rw [matrixCoefficient_def, mem_weightSpace.mp hv]
  simp

end MatrixCoefficient

end Comodule

end TauCeti

/-! ## Bases of weight vectors -/

namespace TauCeti.Comodule

open Module

universe u v w

section WeightBasis

section Semiring

variable {R : Type u} {G : Type v} [CommSemiring R]
variable {V : Type w} [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
variable {ι : Type*} (b : Basis ι R V) (wt : ι → G) (hb : ∀ i, b i ∈ weightSpace R G V (wt i))
include hb

/-- In a basis of weight vectors, the basis vectors of weight `g` span the `g`-weight space. -/
theorem _root_.Module.Basis.comoduleWeightSpace_eq_span (g : G) :
    weightSpace R G V g = Submodule.span R (b '' {i | wt i = g}) := by
  classical
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← weightProj_of_mem hv, ← b.linearCombination_repr v, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi : wt i = g
    · rw [← hi, weightProj_of_mem (hb i)]
      exact Submodule.subset_span ⟨i, rfl, rfl⟩
    · rw [weightProj_of_mem_of_ne (Ne.symm hi) (hb i)]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_ofPred_eq] at hi
    exact hi ▸ hb i

/-- **Weight multiplicities count weight basis vectors.** In a basis of weight vectors, the
dimension of the `g`-weight space is the number of basis vectors of weight `g`. -/
theorem _root_.Module.Basis.finrank_comoduleWeightSpace_eq_card [StrongRankCondition R] (g : G) :
    finrank R (weightSpace R G V g) = Nat.card {i // wt i = g} := by
  rw [b.comoduleWeightSpace_eq_span wt hb g, b.linearIndependent.finrank_span_image,
    ← Nat.card_coe_set_eq]
  rfl

end Semiring

section Comparison

variable {R : Type u} {G : Type v} [CommSemiring R] [StrongRankCondition R]
variable {V : Type w} [AddCommMonoid V] [Module R V] [Module.Finite R V]
  [Comodule R (MonoidAlgebra R G) V]

/-- **Weight bases and symmetries of the weight multiplicities.** Let `σ` be a permutation of `G`
that keeps the dimensions of the weight spaces of `V`. For two bases of weight vectors, with
weights `wt` and `wt'`, the tuple `σ ∘ wt` is a rearrangement of `wt'`. For `σ = 1` this says that
the weights of a basis of weight vectors do not depend on the basis, up to order. -/
theorem _root_.Module.Basis.exists_equiv_comoduleWeight_eq {ι κ : Type*}
    (b : Basis ι R V) {wt : ι → G} (hb : ∀ i, b i ∈ weightSpace R G V (wt i))
    (b' : Basis κ R V) {wt' : κ → G} (hb' : ∀ j, b' j ∈ weightSpace R G V (wt' j))
    (σ : Equiv.Perm G)
    (hσ : ∀ g, finrank R (weightSpace R G V (σ g)) = finrank R (weightSpace R G V g)) :
    ∃ e : ι ≃ κ, ∀ i, wt' (e i) = σ (wt i) := by
  have := Module.Finite.finite_basis b
  have := Module.Finite.finite_basis b'
  have hcard (g : G) : Function.occCount (σ ∘ wt) g = Function.occCount wt' g := by
    rw [Function.occCount_def, Function.occCount_def,
      ← b'.finrank_comoduleWeightSpace_eq_card wt' hb', ← σ.apply_symm_apply g, hσ,
      b.finrank_comoduleWeightSpace_eq_card wt hb]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ σ.injective.eq_iff)
  obtain ⟨e, he⟩ := Function.exists_equiv_of_occCount_eq hcard
  exact ⟨e, congrFun he⟩

end Comparison

variable {k : Type u} {G : Type v} [Field k]
variable {V : Type w} [AddCommGroup V] [Module k V] [Comodule k (MonoidAlgebra k G) V]

variable (k G V) in
/-- **Every finite-dimensional comodule over `k[G]` has a basis of weight vectors.** -/
theorem exists_basis_mem_weightSpace [FiniteDimensional k V] :
    ∃ (ι : Type (max v w)) (_ : Fintype ι) (b : Basis ι k V) (wt : ι → G),
      ∀ i, b i ∈ weightSpace k G V (wt i) := by
  classical
  let b := (isInternal_weightSpace k G V).collectedBasis fun g ↦
    Module.Free.chooseBasis k (weightSpace k G V g)
  exact ⟨_, FiniteDimensional.fintypeBasisIndex b, b, Sigma.fst,
    (isInternal_weightSpace k G V).collectedBasis_mem _⟩

variable (k G V) in
/-- A finite-dimensional comodule over `k[G]` has a basis of weight vectors that is indexed by
`Fin (finrank k V)`. -/
theorem exists_basis_fin_mem_weightSpace [FiniteDimensional k V] :
    ∃ (b : Basis (Fin (finrank k V)) k V) (wt : Fin (finrank k V) → G),
      ∀ i, b i ∈ weightSpace k G V (wt i) := by
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace k G V
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  exact ⟨b.reindex e, wt ∘ e.symm, fun i ↦ by
    simpa only [Basis.reindex_apply, Function.comp_apply] using hb (e.symm i)⟩

end WeightBasis

end TauCeti.Comodule
