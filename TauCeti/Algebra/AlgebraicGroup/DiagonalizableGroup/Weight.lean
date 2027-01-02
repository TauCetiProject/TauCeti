/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Basis.Span.Extend
import TauCeti.Order.SupIndep

/-!
# Weight spaces by corestriction to a monoid algebra

Given a right `C`-comodule `V` and a coalgebra morphism `π : C → R[X]`, corestriction along `π`
makes `V` an `R[X]`-comodule. The resulting comodule decomposes into the weight submodules of
`TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic`. This file names that decomposition:

`TauCeti.DiagonalizableGroup.weightSpace V π x` is the `x`-weight submodule of the corestricted
comodule, and `V` is the internal direct sum of these submodules.

Pulling the coefficient functional of `x` on `R[X]` back along `π` gives an element of the
convolution algebra of `C`; it acts on `V` as the projection onto the `x`-weight submodule.

When `X` is a commutative group, `C` is the coordinate bialgebra of an affine group scheme `G`,
and `π` underlies a bialgebra morphism, it is the coordinate morphism of a homomorphism
`D(X) → G`, and these are the weight spaces of a representation restricted along that
homomorphism. The statement identifying the action of a point of `D(X)` as multiplication by the
value of the character therefore takes a `BialgHom`.

The roots of a split pair `(G, T)` are the nonzero weights of the adjoint representation of `G`
restricted along the split maximal torus `T`. This file supplies that restriction for an
arbitrary homomorphism from a diagonalizable group, carrying no torus, maximality or
closed-immersion hypotheses; `TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace` performs the
specialization to the adjoint representation.

## Main definitions

* `TauCeti.DiagonalizableGroup.weightSpace`: the `x`-weight submodule after corestricting a
  comodule along a coalgebra morphism to `R[X]`.

## Main results

* `TauCeti.DiagonalizableGroup.lTensor_coact_eq_tmul_of_comp_eq`: a linear map that factors through
  `π` acts on the vectors of weight `x` through its value at `x`.
* `TauCeti.DiagonalizableGroup.isInternal_weightSpace`: **the corestricted comodule is the internal
  direct sum of its weight submodules.**
* `TauCeti.DiagonalizableGroup.isCompl_weightSpace`: each weight submodule is a direct summand. It
  is projective or finitely generated when the comodule is
  (`TauCeti.DiagonalizableGroup.projective_weightSpace`,
  `TauCeti.DiagonalizableGroup.finite_weightSpace`).
* `TauCeti.DiagonalizableGroup.finite_setOf_weightSpace_ne_bot`: a comodule that is finitely
  generated as a module has finitely many nonzero weight submodules after corestriction.
* `TauCeti.DiagonalizableGroup.map_finprod_mem_pow_finrank_weightSpace`: a monoid homomorphism out
  of `X` commutes with products of weights, each to the power of the rank of its weight submodule.
* `TauCeti.DiagonalizableGroup.finite_setOf_weightSpace_inf_ne_bot`: in any comodule, a finitely
  generated submodule meets only finitely many weight submodules nontrivially.
* `TauCeti.DiagonalizableGroup.exists_weightSpace_ne_bot`: a nontrivial comodule has a nonzero
  weight submodule after corestriction.
* `TauCeti.DiagonalizableGroup.weightSpace_eq_bot_of_eq_top`: if one weight submodule is all of
  the comodule, then every other weight submodule is zero.
* `TauCeti.DiagonalizableGroup.eq_of_mem_weightSpace`: a nonzero vector has at most one weight.
* `TauCeti.DiagonalizableGroup.weightSpace_le_weightSpace_mapDomainBialgHom_comp`: a vector of
  weight `x` has weight `q x` after pushing the characters forward along `q : X →* Y`.
* `TauCeti.DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp`: pushing the characters forward
  along `q : X →* Y` sums the weight submodules over the fibres of `q`; for injective `q` it
  preserves them (`TauCeti.DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp_of_injective`).
* `TauCeti.DiagonalizableGroup.orthogonalIdempotents_convPrecomp_monoidCoeff`: the coefficient
  functionals of `R[X]`, pulled back along `π`, are orthogonal idempotents for convolution.
* `TauCeti.DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff`: convolution by the
  pulled-back coefficient functional of `x` is the `x`-weight projection, and
  `TauCeti.DiagonalizableGroup.range_convolutionAction_convPrecomp_monoidCoeff`: its image is the
  `x`-weight submodule.
* `TauCeti.DiagonalizableGroup.convolutionAction_convPrecomp_of_mem_weightSpace`: convolution by
  any linear functional on `R[X]`, pulled back along `π`, multiplies an `x`-weight vector by the
  value of the functional at `x`.
* `TauCeti.DiagonalizableGroup.eq_of_forall_rTensor_convolutionAction_eq`: an element of `V ⊗ N`
  is determined by its images under the weight projections of `V`.
* `TauCeti.DiagonalizableGroup.mem_weightSpace_iff_endOfPoint`: the universal point detects
  membership in a weight space, and `TauCeti.DiagonalizableGroup.weightSpace_eq_top_iff_endOfPoint`:
  the comodule has pure weight `x` exactly when the universal point acts by the scalar `x`.
* `TauCeti.DiagonalizableGroup.map_mem_weightSpace`: a comodule morphism preserves weight vectors.
* `TauCeti.DiagonalizableGroup.isStrict_iSup_weightSpace`: a comodule morphism is strict for the
  sums of weight submodules over sets of characters. For single characters this is
  `TauCeti.DiagonalizableGroup.isStrict_weightSpace`.
* `TauCeti.DiagonalizableGroup.weightSpace_eq_comap_of_injective`: an injective comodule morphism
  pulls the weight submodules of its target back to those of its source; for a subcomodule this is
  `TauCeti.DiagonalizableGroup.weightSpace_subcomodule`.
* `TauCeti.DiagonalizableGroup.weightSpace_eq_map_of_surjective`: a surjective comodule morphism
  maps the weight submodules of its source onto those of its target; for a quotient by a
  subcomodule this is `TauCeti.DiagonalizableGroup.weightSpace_quotient`.
* `TauCeti.DiagonalizableGroup.weightSpace_eq_bot_of_exact`: a weight of the middle term of an exact
  sequence of comodules is a weight of one of the outer terms. The versions for injective and
  surjective morphisms are `TauCeti.DiagonalizableGroup.weightSpace_eq_bot_of_injective` and
  `TauCeti.DiagonalizableGroup.weightSpace_eq_bot_of_surjective`.
* `TauCeti.DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace`: a monoid-algebra point acts on
  the `x`-weight submodule by multiplication by its value on `x`; for a commutative group `X`,
  this is the corresponding action of a point of `D(X)`.
* `TauCeti.DiagonalizableGroup.map_matrixCoefficient_of_mem_weightSpace`: the matrix coefficients
  of an `x`-weight vector restrict to multiples of `x`. For the regular comodule this is
  `TauCeti.DiagonalizableGroup.map_eq_counit_smul_single_of_mem_weightSpace`.
* `TauCeti.DiagonalizableGroup.map_matrixCoefficient_mem_span_single`: every matrix coefficient
  restricts into the span of the occurring weights.
* `TauCeti.DiagonalizableGroup.exists_finite_subcomodule_weightSpace_ne_bot`: every weight in the
  image of `π` occurs in a finitely generated comodule.
* `TauCeti.DiagonalizableGroup.map_det_coefficientMatrix_of_forall_mem_weightSpace`: the
  determinant of a comodule with a finite basis of vectors of weights `x i` restricts to `∏ i, x i`.
* `CoalgHom.exists_basis_mem_weightSpace_and_eigenspace`: joint eigenbases of a diagonalizable group
  and a semisimple endomorphism preserving its weight spaces.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §12.c and §21.
-/

public section

open scoped DirectSum TensorProduct

namespace TauCeti

namespace DiagonalizableGroup

attribute [local instance] Classical.decEq

section Decomposition

variable {R : Type*} [CommSemiring R]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- The `x`-weight submodule obtained by corestricting a right `C`-comodule `V` along a coalgebra
morphism `π : C →ₗc[R] R[X]`.

If `X` is a commutative group, `π` underlies the coordinate-bialgebra morphism of a homomorphism
`D(X) → G`, and `V` is a representation of `G`, this is the submodule on which `D(X)` acts
through the character `x`. -/
noncomputable def weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    Submodule R V :=
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  Comodule.weightSpace R X V x

/-- The `x`-weight submodule is the `x`-weight space of the comodule corestricted along `π`. -/
theorem weightSpace_eq_comoduleWeightSpace (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
    weightSpace V π x = Comodule.weightSpace R X V x :=
  (rfl)

variable {V}

/-- Membership in the `x`-weight submodule, in terms of the coaction of the original comodule:
pushing the coaction of `v` through `π` must give `v ⊗ x`. -/
@[simp]
theorem mem_weightSpace {π : C →ₗc[R] MonoidAlgebra R X} {x : X} {v : V} :
    v ∈ weightSpace V π x ↔
      TensorProduct.map LinearMap.id π.toLinearMap
          (Comodule.coact (R := R) (C := C) (M := V) v) =
        v ⊗ₜ[R] MonoidAlgebra.single x (1 : R) :=
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  Comodule.mem_weightSpace

/-- **A linear map that factors through `π` acts on the vectors of weight `x` through its value at
`x`.** If `f = δ ∘ π`, applying `f` to the coalgebra factor of the coaction of a vector `v` of
weight `x` gives `v ⊗ δ x`. The value `δ x` depends neither on `v` nor on the comodule. -/
theorem lTensor_coact_eq_tmul_of_comp_eq {D : Type*} [AddCommMonoid D] [Module R D]
    {π : C →ₗc[R] MonoidAlgebra R X} {δ : MonoidAlgebra R X →ₗ[R] D} {f : C →ₗ[R] D}
    (h : δ ∘ₗ π.toLinearMap = f) {x : X} {v : V} (hv : v ∈ weightSpace V π x) :
    f.lTensor V (Comodule.coact v) = v ⊗ₜ[R] δ (MonoidAlgebra.single x 1) := by
  rw [← h, LinearMap.lTensor_comp_apply, LinearMap.lTensor_def V π.toLinearMap,
    mem_weightSpace.mp hv, LinearMap.lTensor_tmul]

variable (V)

/-- **A comodule corestricted along a coalgebra morphism to `R[X]` is the internal direct sum of
its weight submodules.** -/
theorem isInternal_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) :
    DirectSum.IsInternal (weightSpace V π) :=
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  Comodule.isInternal_weightSpace R X V

/-- Each weight submodule is a direct summand of the comodule, complemented by the sum of the other
weight submodules. -/
theorem isCompl_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    IsCompl (weightSpace V π x) (⨆ (y) (_ : y ≠ x), weightSpace V π y) :=
  have h := isInternal_weightSpace V π
  h.submodule_iSupIndep.isCompl_biSup_ne h.submodule_iSup_eq_top x

/-- The weight submodules of a projective comodule are projective, as ranges of the weight
projections. -/
instance projective_weightSpace [Module.Projective R V] (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    Module.Projective R (weightSpace V π x) := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  rw [weightSpace_eq_comoduleWeightSpace, ← Comodule.range_weightProj]
  exact LinearMap.IsIdempotentElem.projective_range
    (LinearMap.ext (Comodule.weightProj_weightProj_self x))

/-- The weight submodules of a finitely generated comodule are finitely generated, as ranges of the
weight projections. -/
instance finite_weightSpace [Module.Finite R V] (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    Module.Finite R (weightSpace V π x) := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  rw [weightSpace_eq_comoduleWeightSpace, ← Comodule.range_weightProj]
  infer_instance

/-- The weight projections of the comodule corestricted along `π` are contractions of the original
coaction: the projection onto the `x`-weight submodule contracts the coaction against the
functional taking the coefficient of `x` after `π`. -/
theorem coactComponent_monoidCoeff_comp (π : C →ₗc[R] MonoidAlgebra R X) (x : X) (v : V) :
    letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
    Comodule.coactComponent ((Comodule.monoidCoeff R X x).comp π.toLinearMap) v =
      Comodule.weightProj R X V x v := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  rw [Comodule.weightProj_apply, Comodule.corestrict_coact_apply,
    LinearMap.tensorComponent_map, LinearMap.id_apply, Comodule.coactComponent_apply]

/-- **A comodule that is finitely generated as a module has only finitely many nonzero weight
submodules after corestriction.** -/
theorem finite_setOf_weightSpace_ne_bot [Module.Finite R V] (π : C →ₗc[R] MonoidAlgebra R X) :
    {x : X | weightSpace V π x ≠ ⊥}.Finite :=
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  Comodule.finite_setOf_weightSpace_ne_bot R X V

/-- In a family of powers whose exponents are the ranks of the weight submodules, only the members
with a nonzero weight submodule can be nontrivial. -/
theorem mulSupport_pow_finrank_weightSpace_subset [Nontrivial R] {N : Type*} [Monoid N]
    (π : C →ₗc[R] MonoidAlgebra R X) (f : X → N) :
    (Function.mulSupport fun x ↦ f x ^ Module.finrank R (weightSpace V π x)) ⊆
      {x | weightSpace V π x ≠ ⊥} := by
  refine Function.mulSupport_subset_iff.mpr fun x ↦ mt fun h ↦ ?_
  rw [h, finrank_bot, pow_zero]

/-- **Evaluation of a product of weights with multiplicities.** A monoid homomorphism `φ` out of
`X`, for instance the evaluation of characters at a point of `D(X)`, sends the product of the
weights `x`, each to the power of the rank of its weight submodule, over any set to the product of
the corresponding powers of the `φ x`. -/
theorem map_finprod_mem_pow_finrank_weightSpace [Nontrivial R] [Module.Finite R V]
    {X N : Type*} [CommMonoid X] [CommMonoid N] (π : C →ₗc[R] MonoidAlgebra R X) (φ : X →* N)
    (s : Set X) :
    φ (∏ᶠ x ∈ s, x ^ Module.finrank R (weightSpace V π x)) =
      ∏ᶠ x ∈ s, φ x ^ Module.finrank R (weightSpace V π x) := by
  simp only [← map_pow]
  exact φ.map_finprod_mem' (((finite_setOf_weightSpace_ne_bot V π).subset
    (mulSupport_pow_finrank_weightSpace_subset V π fun x ↦ x)).inter_of_right s)

variable {V} in
/-- **A finitely generated submodule meets only finitely many weight submodules nontrivially.** The
comodule need not be finitely generated, and `P` need not be a subcomodule. -/
theorem finite_setOf_weightSpace_inf_ne_bot (π : C →ₗc[R] MonoidAlgebra R X) {P : Submodule R V}
    (hP : P.FG) : {x : X | weightSpace V π x ⊓ P ≠ ⊥}.Finite := by
  have h := isInternal_weightSpace V π
  -- `P` lies in the sum of finitely many weight submodules, and the others are independent of it.
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact P).mp hP).exists_finset_of_le_iSup (weightSpace V π)
    (le_top.trans h.submodule_iSup_eq_top.ge)
  refine s.finite_toSet.subset fun x hx ↦ ?_
  by_contra hxs
  exact hx ((h.submodule_iSupIndep.disjoint_biSup hxs).mono_right hs).eq_bot

/-- **A nontrivial comodule has a nonzero weight submodule after corestriction.** -/
theorem exists_weightSpace_ne_bot [Nontrivial V] (π : C →ₗc[R] MonoidAlgebra R X) :
    ∃ x, weightSpace V π x ≠ ⊥ := by
  by_contra! h
  have htop := (isInternal_weightSpace V π).submodule_iSup_eq_top
  rw [iSup_eq_bot.mpr h] at htop
  exact bot_ne_top htop

variable {V} in
/-- If `V` is the whole `x`-weight submodule after corestriction, then no other weight occurs. -/
theorem weightSpace_eq_bot_of_eq_top {π : C →ₗc[R] MonoidAlgebra R X} {x y : X}
    (h : weightSpace V π x = ⊤) (hy : y ≠ x) : weightSpace V π y = ⊥ :=
  disjoint_top.mp (h ▸ (isInternal_weightSpace V π).submodule_iSupIndep.pairwiseDisjoint hy)

variable {V} in
/-- If a nontrivial `V` is the whole `x`-weight submodule after corestriction, then `x` is the
only weight whose weight submodule is all of `V`. -/
theorem weightSpace_eq_top_iff_of_eq_top [Nontrivial V] {π : C →ₗc[R] MonoidAlgebra R X}
    {x y : X} (h : weightSpace V π x = ⊤) : weightSpace V π y = ⊤ ↔ y = x := by
  refine ⟨fun hy ↦ by_contra fun hyx ↦ ?_, fun hy ↦ hy ▸ h⟩
  exact top_ne_bot (hy.symm.trans (weightSpace_eq_bot_of_eq_top h hyx))

/-- Pushing the characters forward along a monoid homomorphism `q : X →* Y` turns vectors of weight
`x` into vectors of weight `q x`. -/
theorem weightSpace_le_weightSpace_mapDomainBialgHom_comp [Monoid X] {Y : Type*} [Monoid Y]
    (π : C →ₗc[R] MonoidAlgebra R X) (q : X →* Y) (x : X) :
    weightSpace V π x ≤
      weightSpace V ((MonoidAlgebra.mapDomainBialgHom R q).toCoalgHom.comp π) (q x) := fun v hv ↦ by
  rw [mem_weightSpace, ← LinearMap.lTensor_def, CoalgHom.toLinearMap_eq_ofClass] at hv ⊢
  rw [CoalgHom.comp_toLinearMap, LinearMap.lTensor_comp_apply, hv, LinearMap.lTensor_tmul]
  simp

/-- **Pushing the characters forward along a monoid homomorphism collects weight submodules.** For
`q : X →* Y`, the `y`-weight submodule after corestricting along `R[q] ∘ π` is the sum of the
`x`-weight submodules for `π` over the characters `x` with `q x = y`.

For commutative groups this is the restriction of a representation along `D(Y) → D(X) → G`. -/
theorem weightSpace_mapDomainBialgHom_comp [Monoid X] {Y : Type*} [Monoid Y]
    (π : C →ₗc[R] MonoidAlgebra R X) (q : X →* Y) (y : Y) :
    weightSpace V ((MonoidAlgebra.mapDomainBialgHom R q).toCoalgHom.comp π) y =
      ⨆ x ∈ q ⁻¹' {y}, weightSpace V π x := by
  set π' := (MonoidAlgebra.mapDomainBialgHom R q).toCoalgHom.comp π
  refine le_antisymm (fun v hv ↦ ?_) (iSup₂_le fun x hx ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    exact hx ▸ weightSpace_le_weightSpace_mapDomainBialgHom_comp V π q x)
  -- Decompose `v` into its weight components for `π`, then project onto the `y`-weight
  -- component for `π'`: a component of weight `x` survives exactly when `q x = y`. Under the
  -- two corestricted comodule structures, `weightSpace V π` and `weightSpace V π'` are by
  -- definition the weight submodules of `Comodule.weightSpace`.
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π
  let : Comodule R (MonoidAlgebra R Y) V := Comodule.Corestrict π'
  have hcomp (x : X) : Comodule.weightProj R Y V y (Comodule.weightProj R X V x v) ∈
      ⨆ x ∈ q ⁻¹' {y}, weightSpace V π x := by
    have hx : Comodule.weightProj R X V x v ∈ weightSpace V π' (q x) :=
      weightSpace_le_weightSpace_mapDomainBialgHom_comp V π q x
        (Comodule.weightProj_mem_weightSpace x v)
    by_cases hqx : q x = y
    · rw [Comodule.weightProj_of_mem (hqx ▸ hx)]
      exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hqx
        (Comodule.weightProj_mem_weightSpace x v))
    · rw [Comodule.weightProj_of_mem_of_ne (Ne.symm hqx) hx]
      exact zero_mem _
  rw [← Comodule.weightProj_of_mem (R := R) (G := Y) hv,
    ← Comodule.weightDecomposition_sum (R := R) (G := X) v, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun x _ ↦ by
    rw [Comodule.weightDecomposition_apply]
    exact hcomp x

/-- Pushing the characters forward along an injective homomorphism `q` preserves the weight
submodules: the vectors of weight `q x` for `R[q] ∘ π` are the vectors of weight `x` for `π`. -/
theorem weightSpace_mapDomainBialgHom_comp_of_injective [Monoid X] {Y : Type*} [Monoid Y]
    (π : C →ₗc[R] MonoidAlgebra R X) {q : X →* Y} (hq : Function.Injective q) (x : X) :
    weightSpace V ((MonoidAlgebra.mapDomainBialgHom R q).toCoalgHom.comp π) (q x) =
      weightSpace V π x := by
  rw [weightSpace_mapDomainBialgHom_comp, ← Set.image_singleton, Set.preimage_image_eq _ hq,
    iSup_singleton]

end Decomposition

section Convolution

variable {R : Type*} [CommSemiring R]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]

open WithConv

/-- **The pulled-back coefficient functionals are orthogonal idempotents.** Pulling back the
coefficient functional of each `x` along a coalgebra morphism `π : C → R[X]` gives a family of
orthogonal idempotents in the convolution algebra of `C`. -/
theorem orthogonalIdempotents_convPrecomp_monoidCoeff (π : C →ₗc[R] MonoidAlgebra R X) :
    OrthogonalIdempotents fun x : X ↦ π.convPrecomp (toConv (Comodule.monoidCoeff R X x)) :=
  (Comodule.orthogonalIdempotents_toConv_monoidCoeff R X).map π.convPrecomp.toRingHom

variable (V) in
/-- Convolution by the pullback along `π` of the coefficient functional of `x` is the projection
onto the `x`-weight component of the comodule corestricted along `π`. -/
theorem convolutionAction_convPrecomp_monoidCoeff (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
    Comodule.convolutionAction (M := V) (π.convPrecomp (toConv (Comodule.monoidCoeff R X x))) =
      Comodule.weightProj R X V x := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  ext v
  rw [Comodule.convolutionAction_apply, Comodule.weightProj_apply,
    Comodule.corestrict_coact_apply, LinearMap.tensorComponent_map, LinearMap.id_apply]
  simp

/-- Convolution by the pullback along `π` of the coefficient functional of `x` maps into the
`x`-weight submodule. -/
theorem convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace
    (π : C →ₗc[R] MonoidAlgebra R X) (x : X) (v : V) :
    Comodule.convolutionAction (π.convPrecomp (toConv (Comodule.monoidCoeff R X x))) v ∈
      weightSpace V π x := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  rw [convolutionAction_convPrecomp_monoidCoeff, weightSpace_eq_comoduleWeightSpace]
  exact Comodule.weightProj_mem_weightSpace _ _

/-- Convolution by the pullback along `π` of the coefficient functional of `x` fixes the
`x`-weight submodule. -/
theorem convolutionAction_convPrecomp_monoidCoeff_of_mem {π : C →ₗc[R] MonoidAlgebra R X}
    {x : X} {v : V} (hv : v ∈ weightSpace V π x) :
    Comodule.convolutionAction (π.convPrecomp (toConv (Comodule.monoidCoeff R X x))) v = v := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  rw [weightSpace_eq_comoduleWeightSpace] at hv
  rw [convolutionAction_convPrecomp_monoidCoeff]
  exact Comodule.weightProj_of_mem hv

/-- Convolution by the pullback along `π` of the coefficient functional of `x` kills the
`y`-weight submodule when `x ≠ y`. -/
theorem convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne {π : C →ₗc[R] MonoidAlgebra R X}
    {x y : X} (hne : x ≠ y) {v : V} (hv : v ∈ weightSpace V π y) :
    Comodule.convolutionAction (π.convPrecomp (toConv (Comodule.monoidCoeff R X x))) v = 0 := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  rw [weightSpace_eq_comoduleWeightSpace] at hv
  rw [convolutionAction_convPrecomp_monoidCoeff]
  exact Comodule.weightProj_of_mem_of_ne hne hv

/-- **A nonzero vector has at most one weight.** -/
theorem eq_of_mem_weightSpace {π : C →ₗc[R] MonoidAlgebra R X} {x y : X} {v : V} (hv₀ : v ≠ 0)
    (hx : v ∈ weightSpace V π x) (hy : v ∈ weightSpace V π y) : x = y := by
  by_contra hxy
  exact hv₀ ((convolutionAction_convPrecomp_monoidCoeff_of_mem hx).symm.trans
    (convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne hxy hy))

/-- **Convolution by a functional pulled back along `π` multiplies an `x`-weight vector by the
value of the functional at `x`.** For the coefficient functionals this gives the two cases
`convolutionAction_convPrecomp_monoidCoeff_of_mem` and
`convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne`. -/
theorem convolutionAction_convPrecomp_of_mem_weightSpace {π : C →ₗc[R] MonoidAlgebra R X}
    {x : X} {v : V} (hv : v ∈ weightSpace V π x) (ψ : MonoidAlgebra R X →ₗ[R] R) :
    Comodule.convolutionAction (π.convPrecomp (toConv ψ)) v =
      ψ (MonoidAlgebra.single x 1) • v := by
  have h := LinearMap.tensorComponent_map ψ (LinearMap.id : V →ₗ[R] V) π.toLinearMap
    (Comodule.coact (R := R) (C := C) v)
  rw [mem_weightSpace.mp hv, LinearMap.tensorComponent_tmul, LinearMap.id_apply] at h
  rw [Comodule.convolutionAction_apply, h]
  simp

variable (V) in
/-- **The image of convolution by the pullback along `π` of the coefficient functional of `x` is
the `x`-weight submodule.** -/
theorem range_convolutionAction_convPrecomp_monoidCoeff (π : C →ₗc[R] MonoidAlgebra R X)
    (x : X) :
    LinearMap.range (Comodule.convolutionAction (M := V)
        (π.convPrecomp (toConv (Comodule.monoidCoeff R X x)))) =
      weightSpace V π x := by
  refine le_antisymm ?_ fun v hv ↦ ⟨v, convolutionAction_convPrecomp_monoidCoeff_of_mem hv⟩
  rintro _ ⟨v, rfl⟩
  exact convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x v

/-- **A tensor is determined by its weight components.** Two elements of `V ⊗ N` with the same
image under `p ⊗ id`, for every weight projection `p` of `V`, are equal. The projection onto the
`x`-weight submodule is convolution by the pullback along `π` of the coefficient functional of
`x`. -/
theorem eq_of_forall_rTensor_convolutionAction_eq (π : C →ₗc[R] MonoidAlgebra R X)
    {N : Type*} [AddCommMonoid N] [Module R N] {y y' : V ⊗[R] N}
    (h : ∀ x, (Comodule.convolutionAction (M := V)
        (π.convPrecomp (toConv (Comodule.monoidCoeff R X x)))).rTensor N y =
      (Comodule.convolutionAction (M := V)
        (π.convPrecomp (toConv (Comodule.monoidCoeff R X x)))).rTensor N y') : y = y' := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  refine Comodule.eq_of_forall_rTensor_weightProj_eq (G := X) fun x ↦ ?_
  rw [← convolutionAction_convPrecomp_monoidCoeff V π x]
  exact h x

end Convolution

section Points

variable {R : Type*} [CommSemiring R]
variable {C : Type*} [Semiring C] [Bialgebra R C]
variable {X : Type*} [Monoid X]
variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]
variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- Acting through a composite point agrees on pure tensors with first corestricting the coaction
along the bialgebra morphism and then applying the point. -/
theorem endOfPoint_tmul_comp (π : C →ₐc[R] MonoidAlgebra R X)
    (f : MonoidAlgebra R X →ₐ[R] A) (a : A) (v : V) :
    Comodule.endOfPoint V (f.comp (π : C →ₐ[R] MonoidAlgebra R X)) (a ⊗ₜ[R] v) =
      a • TensorProduct.comm R V A
        (LinearMap.lTensor V f.toLinearMap
          (TensorProduct.map LinearMap.id π.toCoalgHom.toLinearMap
            (Comodule.coact (R := R) (C := C) (M := V) v))) := by
  rw [Comodule.endOfPoint_tmul]
  congr 2
  rw [LinearMap.lTensor_map, AlgHom.comp_toLinearMap,
    BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap, LinearMap.lTensor_def]

/-- A monoid-algebra weight is detected by the universal point, even over a nonreduced
base ring. -/
theorem mem_weightSpace_iff_endOfPoint {X' : Type*} [CommMonoid X']
    (π : C →ₐc[R] MonoidAlgebra R X') (x : X') (v : V) :
    v ∈ weightSpace V π.toCoalgHom x ↔
      Comodule.endOfPoint V π.toAlgHom (1 ⊗ₜ[R] v) =
        MonoidAlgebra.single x 1 ⊗ₜ[R] v := by
  rw [mem_weightSpace, Comodule.endOfPoint_tmul, one_smul]
  rw [← BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap, LinearMap.lTensor_def]
  constructor
  · intro h
    rw [h, TensorProduct.comm_tmul]
  · intro h
    apply (TensorProduct.comm R V (MonoidAlgebra R X')).injective
    simpa only [TensorProduct.comm_tmul] using h

/-- **A comodule has pure weight `x` exactly when the universal point acts on it by the scalar
`x`.** -/
theorem weightSpace_eq_top_iff_endOfPoint {X' : Type*} [CommMonoid X']
    (π : C →ₐc[R] MonoidAlgebra R X') (x : X') :
    weightSpace V π.toCoalgHom x = ⊤ ↔
      Comodule.endOfPoint V π.toAlgHom = MonoidAlgebra.single x (1 : R) • LinearMap.id := by
  simp only [Submodule.eq_top_iff', mem_weightSpace_iff_endOfPoint]
  refine ⟨fun h ↦ TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_, fun h v ↦ ?_⟩
  · have ht (b : MonoidAlgebra R X') : b ⊗ₜ[R] v = b • ((1 : MonoidAlgebra R X') ⊗ₜ[R] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht a, map_smul, map_smul, h, ht (MonoidAlgebra.single x 1), LinearMap.smul_apply,
      LinearMap.id_apply]
  · rw [h, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]

/-- **A monoid-algebra point acts on the `x`-weight submodule by its value on `x`.**

When `X` is a commutative group and the bialgebras are coordinate rings, the point of `G` in
question is the composite of the homomorphism `D(X) → G` with the given point of `D(X)`, whose
coordinate morphism is `f ∘ π`. -/
theorem endOfPoint_tmul_of_mem_weightSpace (π : C →ₐc[R] MonoidAlgebra R X)
    (f : MonoidAlgebra R X →ₐ[R] A) (a : A) {x : X} {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) :
    Comodule.endOfPoint V (f.comp (π : C →ₐ[R] MonoidAlgebra R X)) (a ⊗ₜ[R] v) =
      (a * f (MonoidAlgebra.single x (1 : R))) ⊗ₜ[R] v := by
  rw [endOfPoint_tmul_comp, mem_weightSpace.mp hv]
  simp [TensorProduct.smul_tmul']

end Points

section Subcomodule

variable {R : Type*} [CommSemiring R]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]
  [AddCommMonoid W] [Module R W] [Comodule R C W]

/-- A comodule morphism sends the `x`-weight submodule of its source into the `x`-weight submodule
of its target. -/
theorem map_mem_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (f : Comodule.Hom R C V W) {x : X}
    {v : V} (hv : v ∈ weightSpace V π x) : f v ∈ weightSpace W π x := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  let : Comodule R (MonoidAlgebra R X) W := Comodule.Corestrict (M := W) π
  rw [weightSpace_eq_comoduleWeightSpace] at hv ⊢
  exact (Comodule.corestrictHom π f).map_mem_weightSpace hv

/-- A comodule morphism maps the `x`-weight submodule of its source into the `x`-weight submodule
of its target. -/
theorem map_weightSpace_le (π : C →ₗc[R] MonoidAlgebra R X) (f : Comodule.Hom R C V W) (x : X) :
    (weightSpace V π x).map f.toLinearMap ≤ weightSpace W π x := by
  rintro _ ⟨v, hv, rfl⟩
  exact map_mem_weightSpace π f hv

/-- **Comodule morphisms are strict for sums of weight submodules**: for every set `s` of
characters, the image of the sum of the weight submodules in `s` is the intersection of the range
with the corresponding sum in the target. -/
theorem isStrict_iSup_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (f : Comodule.Hom R C V W) :
    f.toLinearMap.IsStrict (fun s : Set X ↦ ⨆ x ∈ s, weightSpace V π x)
      (fun s ↦ ⨆ x ∈ s, weightSpace W π x) := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  let : Comodule R (MonoidAlgebra R X) W := Comodule.Corestrict (M := W) π
  simp only [weightSpace_eq_comoduleWeightSpace]
  rw [← Comodule.corestrictHom_toLinearMap π f]
  exact (Comodule.corestrictHom π f).isStrict_iSup_weightSpace

/-- **Comodule morphisms are strict for the weight grading**: the image of the `x`-weight submodule
of the source is the intersection of the range with the `x`-weight submodule of the target. -/
theorem isStrict_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (f : Comodule.Hom R C V W) :
    f.toLinearMap.IsStrict (weightSpace V π) (weightSpace W π) :=
  LinearMap.isStrict_iff.mpr fun x ↦ by
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using
      LinearMap.isStrict_iff.mp (isStrict_iSup_weightSpace π f) {x}

/-- **An injective comodule morphism identifies the weight submodules of its source with the
preimages of those of its target.** This is strictness for the weight grading when the morphism is
injective. -/
theorem weightSpace_eq_comap_of_injective (π : C →ₗc[R] MonoidAlgebra R X)
    (f : Comodule.Hom R C W V) (hf : Function.Injective f) (x : X) :
    weightSpace W π x = (weightSpace V π x).comap f.toLinearMap :=
  ((isStrict_weightSpace π f).comap_eq_of_injective hf x).symm

/-- **A surjective comodule morphism maps the weight submodules of its source onto those of its
target.** This is strictness for the weight grading when the range is everything. -/
theorem weightSpace_eq_map_of_surjective (π : C →ₗc[R] MonoidAlgebra R X)
    (f : Comodule.Hom R C V W) (hf : Function.Surjective f) (x : X) :
    weightSpace W π x = (weightSpace V π x).map f.toLinearMap :=
  ((isStrict_weightSpace π f).map_eq_of_surjective hf x).symm

/-- A character with zero weight submodule in the target of an injective comodule morphism has zero
weight submodule in its source. -/
theorem weightSpace_eq_bot_of_injective (π : C →ₗc[R] MonoidAlgebra R X)
    {f : Comodule.Hom R C V W} (hf : Function.Injective f) {x : X}
    (hW : weightSpace W π x = ⊥) : weightSpace V π x = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hv ↦ hf <|
    ((Submodule.eq_bot_iff _).mp hW _ (map_mem_weightSpace π f hv)).trans (map_zero f).symm

/-- A character with zero weight submodule in the source of a surjective comodule morphism has zero
weight submodule in its target. -/
theorem weightSpace_eq_bot_of_surjective (π : C →ₗc[R] MonoidAlgebra R X)
    {f : Comodule.Hom R C V W} (hf : Function.Surjective f) {x : X}
    (hV : weightSpace V π x = ⊥) : weightSpace W π x = ⊥ := by
  rw [weightSpace_eq_map_of_surjective π f hf, hV, Submodule.map_bot]

/-- **Weights of an extension.** For an exact sequence `U → V → W` of comodules, a character with
zero weight submodules in `U` and in `W` has zero weight submodule in `V`. -/
theorem weightSpace_eq_bot_of_exact {U : Type*} [AddCommMonoid U] [Module R U] [Comodule R C U]
    (π : C →ₗc[R] MonoidAlgebra R X) {f : Comodule.Hom R C U V} {g : Comodule.Hom R C V W}
    (hfg : Function.Exact f g) {x : X} (hU : weightSpace U π x = ⊥)
    (hW : weightSpace W π x = ⊥) : weightSpace V π x = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  have hr : v ∈ LinearMap.range f.toLinearMap := (hfg v).mp <|
    (Submodule.eq_bot_iff _).mp hW _ <| map_mem_weightSpace π g hv
  -- A vector of weight `x` in the range of `f` is the image of a vector of weight `x`.
  have hv' := (LinearMap.isStrict_iff.mp (isStrict_weightSpace π f) x).ge ⟨hr, hv⟩
  rwa [hU, Submodule.map_bot, Submodule.mem_bot] at hv'

variable [Module.Flat R C]

/-- The weight submodules of a subcomodule, with its inherited coaction, are the traces on it of
the weight submodules of the ambient comodule. -/
@[simp]
theorem weightSpace_subcomodule (N : Subcomodule R C V) (π : C →ₗc[R] MonoidAlgebra R X)
    (x : X) : weightSpace N π x = (weightSpace V π x).comap (SMulMemClass.subtype N) := by
  rw [weightSpace_eq_comap_of_injective π (Subcomodule.subtype N)
    (Subcomodule.subtype_injective N) x, Subcomodule.subtype_toLinearMap]

end Subcomodule

section Quotient

variable {R : Type*} [CommRing R]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable {V : Type*} [AddCommGroup V] [Module R V] [Comodule R C V]

/-- The weight submodules of the quotient by a subcomodule are the images of the weight submodules
of the ambient comodule. -/
@[simp]
theorem weightSpace_quotient (N : Subcomodule R C V) (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    weightSpace (V ⧸ N.toSubmodule) π x = (weightSpace V π x).map N.toSubmodule.mkQ := by
  rw [weightSpace_eq_map_of_surjective π N.mkQ N.mkQ_surjective x, Subcomodule.mkQ_toLinearMap]

end Quotient

section MatrixCoefficient

variable {R C X W : Type*}

/-- Under `π`, a matrix coefficient of an `x`-weight vector `w` becomes the multiple `φ w • x` of
the basis element `x` of `R[X]`. -/
theorem map_matrixCoefficient_of_mem_weightSpace [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid W] [Module R W] [Comodule R C W]
    (π : C →ₗc[R] MonoidAlgebra R X) {x : X} {w : W} (hw : w ∈ weightSpace W π x)
    (φ : Module.Dual R W) :
    π (Comodule.matrixCoefficient (R := R) (C := C) φ w) = φ w • MonoidAlgebra.single x 1 := by
  rw [mem_weightSpace] at hw
  let _ : Comodule R (MonoidAlgebra R X) W := Comodule.Corestrict π
  rw [← CoalgHom.matrixCoefficient_corestrict, Comodule.matrixCoefficient_def,
    Comodule.corestrict_coact_apply, hw]
  simp

/-- Under `π`, a vector `c` of weight `x` in the regular comodule becomes the multiple `ε(c) • x` of
the basis element `x` of `R[X]`, where `ε` is the counit. -/
theorem map_eq_counit_smul_single_of_mem_weightSpace [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] (π : C →ₗc[R] MonoidAlgebra R X) {x : X} {c : C}
    (hc : c ∈ weightSpace C π x) :
    π c = Coalgebra.counit (R := R) c • MonoidAlgebra.single x 1 := by
  simpa only [Comodule.matrixCoefficient_counit_self] using
    map_matrixCoefficient_of_mem_weightSpace π hc Coalgebra.counit

/-- Under `π`, every matrix coefficient lies in the span of the weights whose weight spaces are
nonzero. -/
theorem map_matrixCoefficient_mem_span_single [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid W] [Module R W] [Comodule R C W]
    (π : C →ₗc[R] MonoidAlgebra R X) (φ : Module.Dual R W) (w : W) :
    π (Comodule.matrixCoefficient (R := R) (C := C) φ w) ∈
      Submodule.span R
        ((fun x ↦ MonoidAlgebra.single x (1 : R)) '' {x | weightSpace W π x ≠ ⊥}) := by
  have hw : w ∈ ⨆ x, weightSpace W π x := by
    rw [(isInternal_weightSpace W π).submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction (weightSpace W π)
    (motive := fun w ↦ π (Comodule.matrixCoefficient (R := R) (C := C) φ w) ∈ _) hw
    (fun x w hw ↦ ?_) (by simp [Comodule.matrixCoefficient_def]) (fun w w' hw hw' ↦ ?_)
  · by_cases hx : weightSpace W π x = ⊥
    · have hw0 : w = 0 := by simpa [hx] using hw
      simp [hw0, Comodule.matrixCoefficient_def]
    · rw [map_matrixCoefficient_of_mem_weightSpace π hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hx))
  · rw [Comodule.matrixCoefficient_add, map_add]
    exact add_mem hw hw'

/-- **Every weight in the image of `π` occurs in a finite comodule.** If `x` is the image under
`π : C → R[X]` of an element of a projective coalgebra `C`, then `C` has a finitely generated
subcomodule with a nonzero `x`-weight submodule.

In particular every character of a closed diagonalizable subgroup `D(X)` of an affine group `G` over
a field is a weight of a finite-dimensional representation of `G`. -/
theorem exists_finite_subcomodule_weightSpace_ne_bot [CommSemiring R] [Nontrivial R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Projective R C]
    (π : C →ₗc[R] MonoidAlgebra R X) {x : X} {c : C} (hc : π c = MonoidAlgebra.single x 1) :
    ∃ N : Subcomodule R C C, Module.Finite R N ∧ weightSpace N π x ≠ ⊥ := by
  obtain ⟨N, hN, hcN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := R) (C := C) c
  refine ⟨N, hN, fun hx ↦ ?_⟩
  -- The element `c` is a matrix coefficient of `N`, so `x` is a combination of weights of `N`.
  have hmem := map_matrixCoefficient_mem_span_single π
    (Coalgebra.counit (R := R) (A := C) ∘ₗ SMulMemClass.subtype N) ⟨c, hcN⟩
  rw [Comodule.matrixCoefficient_counit_comp_subtype, hc] at hmem
  have hker : Submodule.span R
      ((fun y ↦ MonoidAlgebra.single y (1 : R)) '' {y | weightSpace N π y ≠ ⊥}) ≤
        LinearMap.ker (Comodule.monoidCoeff R X x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
    simp [hyx]
  simpa using hker hmem

/-- If the vectors of a finite basis of a comodule have weights `x i`, the determinant of its
coefficient matrix restricts to the character `∏ i, x i`. -/
theorem map_det_coefficientMatrix_of_forall_mem_weightSpace [CommRing R] [CommRing C]
    [Bialgebra R C] [CommMonoid X] [AddCommMonoid W] [Module R W] [Comodule R C W] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (π : C →ₐc[R] MonoidAlgebra R X) (b : Module.Basis ι R W)
    {x : ι → X} (hb : ∀ i, b i ∈ weightSpace W π.toCoalgHom (x i)) :
    π (Comodule.coefficientMatrix (C := C) b).det = MonoidAlgebra.single (∏ i, x i) 1 := by
  have hmap : (Comodule.coefficientMatrix (C := C) b).map π.toAlgHom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.single (x i) 1 := Matrix.ext fun i j ↦ by
    have h := map_matrixCoefficient_of_mem_weightSpace π.toCoalgHom (hb j) (b.coord i)
    rw [BialgHom.toCoalgHom_apply] at h
    rw [Matrix.map_apply, Comodule.coefficientMatrix_apply, BialgHom.coe_toAlgHom, h,
      Module.Basis.coord_apply, Module.Basis.repr_self, Matrix.diagonal_apply,
      Finsupp.single_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  rw [← BialgHom.coe_toAlgHom, AlgHom.map_det, AlgHom.mapMatrix_apply, hmap, Matrix.det_diagonal]
  simpa only [MonoidAlgebra.of_apply] using (map_prod (MonoidAlgebra.of R X) x Finset.univ).symm

end MatrixCoefficient

section JointEigenbasis

variable {k A V X : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Bialgebra k A]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k A V]

/-- **Joint eigenbases.** A semisimple endomorphism `f` of a finite-dimensional representation of a
diagonalizable group which preserves every weight space has a basis of eigenvectors which are also
weight vectors. -/
theorem _root_.CoalgHom.exists_basis_mem_weightSpace_and_eigenspace
    (π : A →ₗc[k] MonoidAlgebra k X) {f : Module.End k V} (hf : f.IsSemisimple)
    (hfπ : ∀ x, ∀ v ∈ weightSpace V π x, f v ∈ weightSpace V π x) :
    ∃ (b : Module.Basis (Fin (Module.finrank k V)) k V) (χ : Fin (Module.finrank k V) → X)
      (μ : Fin (Module.finrank k V) → k),
      ∀ i, b i ∈ weightSpace V π (χ i) ∧ f (b i) = μ i • b i := by
  have hfe : ⨆ μ, f.genEigenspace μ 1 = ⊤ := hf.iSup_eigenspace_eq_top
  let s : Set V := {v | (∃ x, v ∈ weightSpace V π x) ∧ ∃ μ : k, f v = μ • v}
  have hs : Submodule.span k s = ⊤ := by
    rw [eq_top_iff, ← (isInternal_weightSpace V π).submodule_iSup_eq_top]
    refine iSup_le fun x ↦ ?_
    rw [Submodule.eq_iSup_inf_genEigenspace 1 (hfπ x) hfe]
    exact iSup_le fun μ v hv ↦ Submodule.subset_span
      ⟨⟨x, hv.1⟩, μ, Module.End.mem_eigenspace_iff.mp hv.2⟩
  obtain ⟨b, hb⟩ := (Module.finBasis k V).exists_forall_mem_of_span_eq_top hs
  choose χ hχ using fun i ↦ (hb i).1
  choose μ hμ using fun i ↦ (hb i).2
  exact ⟨b, χ, μ, fun i ↦ ⟨hχ i, hμ i⟩⟩

end JointEigenbasis

end DiagonalizableGroup

end TauCeti
