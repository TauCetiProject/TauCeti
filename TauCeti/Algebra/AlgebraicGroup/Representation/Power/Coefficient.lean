/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Tensor
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BiInvariant

/-!
# Coefficient functions on the powers of an affine group

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`, and let `K → G` be a
homomorphism of affine groups, given by a morphism `p : H ⟶ D` of coordinate Hopf algebras. For a
finite type `I`, the group `K` maps to `G^I` through the diagonal. Let `V` be a representation of
`G^I` on a finite projective module, let `m` be a vector of `V` and let `φ` be a functional on `V`.
The coefficient function of `(V, m, φ)` is the function `g ↦ φ (g m)` on `G^I`.

This file proves the properties of the coefficient functions that the theory of excursion operators
uses. If `m` and `φ` are invariant under the diagonal copy of `K`, then the coefficient function is
invariant under the left and the right translations by it. Over a Dedekind domain, for projective
`H` and flat `D`, each function with this invariance is such a coefficient function. The pullback of
`V` along a map `f : I → J` corresponds to the pullback of functions along `G^J → G^I`, and the
external tensor product of representations corresponds to the external product of functions.

In the work of Fargues and Scholze, `G` is the semidirect product of the dual group `K` with a
finite quotient `Q` of the Weil group.

## Main definitions

* `TauCeti.PowerRep.diagonalInvariants` and `TauCeti.PowerRep.diagonalInvariantFunctionals`: the
  vectors and the functionals that are invariant under the diagonal copy of `K`.
* `TauCeti.PowerRep.coefficient`: the coefficient function.

The algebra of the functions on `G^I` that are invariant under left and right translation by the
diagonal copy of `K` is `CommHopfAlgCat.diagonalBiInvariants`.

## Main results

* `TauCeti.PowerRep.coefficient_mem_diagonalBiInvariants`: coefficient functions of invariant data
  are bi-invariant.
* `TauCeti.PowerRep.mem_diagonalBiInvariants_iff_exists_coefficient_eq`: over a Dedekind domain, for
  projective `H` and flat `D`, a function is bi-invariant if and only if it is a coefficient
  function of invariant data on a finite projective representation.
* `TauCeti.PowerRep.coefficient_repPullbackProjective` and
  `TauCeti.PowerRep.coefficient_repPullbackProjective_apply`: the coefficient function of a pullback
  along `f : I → J`, as an element of the coordinate ring and at a tuple of points.
* `TauCeti.PowerRep.coefficient_externalTensor` and
  `TauCeti.PowerRep.coefficient_externalTensor_apply`: the coefficient function of an external
  tensor product, as an element of the coordinate ring and at a concatenated tuple of points.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2 and the proof of Theorem VIII.4.1](https://arxiv.org/abs/2102.13459)
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  Section 10
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat
open scoped TensorProduct

universe u v

namespace TauCeti

namespace PowerRep

variable {R : Type u} [CommRing R] {H D : CommHopfAlgCat.{u} R} (p : H ⟶ D)
  {I J : Type*} [Finite I] [Finite J]

/-! ### Invariant vectors and functionals -/

/-- The vectors of `V` that are invariant under the diagonal copy of `K`. -/
noncomputable def diagonalInvariants (V : PowerRep R H I) : Submodule R V.obj :=
  (diagonalHom p I).hom.toLinearMap.semiInvariants 1 V.obj

/-- The functionals on `V` that are invariant under the diagonal copy of `K`. -/
noncomputable def diagonalInvariantFunctionals (V : PowerRep R H I) :
    Submodule R (Module.Dual R V.obj) :=
  (diagonalHom p I).hom.toLinearMap.semiInvariantFunctionals 1 V.obj

/-- The invariant vectors are the semi-invariant vectors of weight `1` along the restriction
`diagonalHom p I` of functions to `K`. -/
theorem diagonalInvariants_eq_semiInvariants (V : PowerRep R H I) :
    V.diagonalInvariants p = (diagonalHom p I).hom.toLinearMap.semiInvariants 1 V.obj :=
  (rfl)

/-- The invariant functionals are the semi-invariant functionals of weight `1` along the restriction
`diagonalHom p I` of functions to `K`. -/
theorem diagonalInvariantFunctionals_eq_semiInvariantFunctionals (V : PowerRep R H I) :
    V.diagonalInvariantFunctionals p =
      (diagonalHom p I).hom.toLinearMap.semiInvariantFunctionals 1 V.obj :=
  (rfl)

/-- A vector is invariant if the restriction of its coaction to `K` is trivial. -/
@[simp]
theorem mem_diagonalInvariants {V : PowerRep R H I} {m : V.obj} :
    m ∈ V.diagonalInvariants p ↔
      (diagonalHom p I).hom.toLinearMap.lTensor V.obj
        (Comodule.coact (R := R) (C := tensorPower R H I) m) = m ⊗ₜ[R] 1 := by
  rw [diagonalInvariants_eq_semiInvariants, LinearMap.mem_semiInvariants]

/-- The coefficient function `g ↦ φ (g m)` on `G^I` of a vector `m` and a functional `φ`, as a
bilinear map in `φ` and `m`. -/
noncomputable def coefficient (V : PowerRep R H I) :
    Module.Dual R V.obj →ₗ[R] V.obj →ₗ[R] tensorPower R H I :=
  Comodule.matrixCoefficientBilinear (R := R) (C := tensorPower R H I) (M := V.obj)

/-- The coefficient function is the matrix coefficient of the comodule. -/
theorem coefficient_def (V : PowerRep R H I) (φ : Module.Dual R V.obj) (m : V.obj) :
    V.coefficient φ m = Comodule.matrixCoefficient (R := R) (C := tensorPower R H I) φ m :=
  (rfl)

/-- A functional is invariant if the restriction of its coefficient functions to `K` is constant. -/
@[simp]
theorem mem_diagonalInvariantFunctionals {V : PowerRep R H I} {φ : Module.Dual R V.obj} :
    φ ∈ V.diagonalInvariantFunctionals p ↔
      ∀ m, (diagonalHom p I).hom (V.coefficient φ m) = φ m • 1 := by
  simp only [diagonalInvariantFunctionals_eq_semiInvariantFunctionals,
    LinearMap.mem_semiInvariantFunctionals, coefficient_def, CoalgHom.coe_toLinearMap,
    BialgHom.coe_toCoalgHom]

/-- A morphism of representations takes invariant vectors to invariant vectors. -/
theorem map_mem_diagonalInvariants {V W : PowerRep R H I} (g : V ⟶ W) {m : V.obj}
    (hm : m ∈ V.diagonalInvariants p) : g.hom m ∈ W.diagonalInvariants p := by
  rw [diagonalInvariants_eq_semiInvariants] at hm ⊢
  -- `g.hom` and the comodule morphism `g.hom.hom` have the same values by definition.
  exact g.hom.hom.map_mem_semiInvariants hm

/-- The pullback of an invariant functional along a morphism of representations is invariant. -/
theorem comp_mem_diagonalInvariantFunctionals {V W : PowerRep R H I} (g : V ⟶ W)
    {φ : Module.Dual R W.obj} (hφ : φ ∈ W.diagonalInvariantFunctionals p) :
    φ ∘ₗ g.hom.hom.toLinearMap ∈ V.diagonalInvariantFunctionals p := by
  rw [diagonalInvariantFunctionals_eq_semiInvariantFunctionals] at hφ ⊢
  exact g.hom.hom.comp_mem_semiInvariantFunctionals hφ

/-- The invariant vectors of the pullback of `V` along `f : I → J` are the invariant vectors of
`V`. -/
@[simp]
theorem diagonalInvariants_repPullbackProjective (f : I → J) (V : PowerRep R H I) :
    diagonalInvariants p ((repPullbackProjective R H f).obj V) = V.diagonalInvariants p := by
  rw [diagonalInvariants_eq_semiInvariants, diagonalInvariants_eq_semiInvariants,
    ← iteratedTensorProductReindex_diagonalHom p f]
  -- By definition, the comodule of the pullback is the corestriction of the comodule of `V`, and
  -- the linear map of a composite is the composite of the linear maps.
  exact (LinearMap.semiInvariants_comp
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom.toCoalgHom _ _ V.obj).symm

/-- The invariant functionals on the pullback of `V` along `f : I → J` are the invariant functionals
on `V`. -/
@[simp]
theorem diagonalInvariantFunctionals_repPullbackProjective (f : I → J) (V : PowerRep R H I) :
    diagonalInvariantFunctionals p ((repPullbackProjective R H f).obj V) =
      V.diagonalInvariantFunctionals p := by
  rw [diagonalInvariantFunctionals_eq_semiInvariantFunctionals,
    diagonalInvariantFunctionals_eq_semiInvariantFunctionals,
    ← iteratedTensorProductReindex_diagonalHom p f]
  -- By definition, the comodule of the pullback is the corestriction of the comodule of `V`, and
  -- the linear map of a composite is the composite of the linear maps.
  exact (LinearMap.semiInvariantFunctionals_comp
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom.toCoalgHom _ _ V.obj).symm

/-- All vectors of the trivial representation are invariant. -/
@[simp]
theorem diagonalInvariants_tensorUnit : diagonalInvariants p (𝟙_ (PowerRep R H I)) = ⊤ :=
  letI : Comodule R (tensorPower R H I) R := Comodule.trivial
  eq_top_iff.mpr fun r _ ↦ (mem_diagonalInvariants p).mpr <| by
    -- The unit is `R` with the coaction `Comodule.trivial`.
    refine (congrArg _ (Comodule.trivial_coact_apply r)).trans ?_
    exact (LinearMap.lTensor_tmul _ _ _ _).trans (congrArg _ (map_one (diagonalHom p I).hom))

/-- All functionals on the trivial representation are invariant. -/
@[simp]
theorem diagonalInvariantFunctionals_tensorUnit :
    diagonalInvariantFunctionals p (𝟙_ (PowerRep R H I)) = ⊤ :=
  letI : Comodule R (tensorPower R H I) R := Comodule.trivial
  eq_top_iff.mpr fun φ _ ↦ (mem_diagonalInvariantFunctionals p).mpr fun r ↦ by
    rw [coefficient_def]
    -- The unit is `R` with the coaction `Comodule.trivial`.
    refine (congrArg _ (Comodule.matrixCoefficient_trivial φ r)).trans ?_
    exact (map_smul (diagonalHom p I).hom _ _).trans
      (congrArg _ (map_one (diagonalHom p I).hom))

/-- The tensor product of two invariant vectors is invariant. -/
theorem tmul_mem_diagonalInvariants {V W : PowerRep R H I} {m : V.obj} {n : W.obj}
    (hm : m ∈ V.diagonalInvariants p) (hn : n ∈ W.diagonalInvariants p) :
    (m ⊗ₜ[R] n : V.obj ⊗[R] W.obj) ∈ (V ⊗ W).diagonalInvariants p := by
  -- The coalgebra map and the algebra map of `diagonalHom p I` have the same underlying linear map.
  rw [diagonalInvariants_eq_semiInvariants, CoalgHom.toLinearMap_eq_ofClass,
    BialgHom.toCoalgHom_toLinearMap, ← BialgHom.toAlgHom_toLinearMap,
    ← AlgHom.toLinearMap_eq_coe] at hm hn ⊢
  have h := LinearMap.tmul_mem_semiInvariants hm hn
  rw [one_mul] at h
  -- The comodule of `V ⊗ W` is the tensor product of the two comodules by definition.
  exact h

/-- The tensor product of two invariant functionals is invariant. -/
theorem dualDistrib_tmul_mem_diagonalInvariantFunctionals {V W : PowerRep R H I}
    {φ : Module.Dual R V.obj} {ψ : Module.Dual R W.obj}
    (hφ : φ ∈ V.diagonalInvariantFunctionals p) (hψ : ψ ∈ W.diagonalInvariantFunctionals p) :
    TensorProduct.dualDistrib R V.obj W.obj (φ ⊗ₜ[R] ψ) ∈
      (V ⊗ W).diagonalInvariantFunctionals p := by
  -- The coalgebra map and the algebra map of `diagonalHom p I` have the same underlying linear map.
  rw [diagonalInvariantFunctionals_eq_semiInvariantFunctionals, CoalgHom.toLinearMap_eq_ofClass,
    BialgHom.toCoalgHom_toLinearMap, ← BialgHom.toAlgHom_toLinearMap,
    ← AlgHom.toLinearMap_eq_coe] at hφ hψ ⊢
  have h := LinearMap.dualDistrib_tmul_mem_semiInvariantFunctionals hφ hψ
  rw [one_mul] at h
  -- The comodule of `V ⊗ W` is the tensor product of the two comodules by definition.
  exact h

/-- The external tensor product of two invariant vectors is invariant. -/
theorem tmul_mem_diagonalInvariants_externalTensor {V : PowerRep R H I} {W : PowerRep R H J}
    {m : V.obj} {n : W.obj} (hm : m ∈ V.diagonalInvariants p) (hn : n ∈ W.diagonalInvariants p) :
    (m ⊗ₜ[R] n : V.obj ⊗[R] W.obj) ∈ (externalTensor V W).diagonalInvariants p :=
  -- `externalTensor V W` is the tensor product of the two pullbacks by definition.
  tmul_mem_diagonalInvariants p ((diagonalInvariants_repPullbackProjective p Sum.inl V).ge hm)
    ((diagonalInvariants_repPullbackProjective p Sum.inr W).ge hn)

/-- The external tensor product of two invariant functionals is invariant. -/
theorem dualDistrib_tmul_mem_diagonalInvariantFunctionals_externalTensor {V : PowerRep R H I}
    {W : PowerRep R H J} {φ : Module.Dual R V.obj} {ψ : Module.Dual R W.obj}
    (hφ : φ ∈ V.diagonalInvariantFunctionals p) (hψ : ψ ∈ W.diagonalInvariantFunctionals p) :
    TensorProduct.dualDistrib R V.obj W.obj (φ ⊗ₜ[R] ψ) ∈
      (externalTensor V W).diagonalInvariantFunctionals p :=
  -- `externalTensor V W` is the tensor product of the two pullbacks by definition.
  dualDistrib_tmul_mem_diagonalInvariantFunctionals p
    ((diagonalInvariantFunctionals_repPullbackProjective p Sum.inl V).ge hφ)
    ((diagonalInvariantFunctionals_repPullbackProjective p Sum.inr W).ge hψ)

/-! ### Coefficient functions -/

/-- **Coefficient functions of invariant data are bi-invariant.** -/
theorem coefficient_mem_diagonalBiInvariants {V : PowerRep R H I} {φ : Module.Dual R V.obj}
    {m : V.obj} (hφ : φ ∈ V.diagonalInvariantFunctionals p) (hm : m ∈ V.diagonalInvariants p) :
    V.coefficient φ m ∈ diagonalBiInvariants p I := by
  rw [diagonalInvariants_eq_semiInvariants] at hm
  rw [diagonalInvariantFunctionals_eq_semiInvariantFunctionals] at hφ
  rw [mem_diagonalBiInvariants, coefficient_def]
  exact ⟨LinearMap.lTensor_comul_matrixCoefficient hm φ,
    LinearMap.rTensor_comul_matrixCoefficient hφ m⟩

/-- A morphism of representations moves from the vector to the functional without a change of the
coefficient function. -/
@[simp]
theorem coefficient_map {V W : PowerRep R H I} (g : V ⟶ W) (φ : Module.Dual R W.obj) (m : V.obj) :
    W.coefficient φ (g.hom m) = V.coefficient (φ ∘ₗ g.hom.hom.toLinearMap) m := by
  rw [coefficient_def, coefficient_def]
  -- `g.hom` and the comodule morphism `g.hom.hom` have the same values by definition.
  exact Comodule.matrixCoefficient_map g.hom.hom φ m

/-- The coefficient functions of the trivial representation are constant. The rule fires before
`simp` rewrites the underlying module of the unit. -/
@[simp↓]
theorem coefficient_tensorUnit (φ : Module.Dual R R) (r : R) :
    (𝟙_ (PowerRep R H I)).coefficient φ r = φ r • 1 := by
  let _ : Comodule R (tensorPower R H I) R := Comodule.trivial
  rw [coefficient_def]
  -- The unit is `R` with the coaction `Comodule.trivial`.
  exact Comodule.matrixCoefficient_trivial φ r

/-- **Reindexing.** The coefficient function of the pullback of `V` along `f : I → J` is the
pullback of the coefficient function along `G^J → G^I`. -/
@[simp]
theorem coefficient_repPullbackProjective (f : I → J) (V : PowerRep R H I)
    (φ : Module.Dual R V.obj) (m : V.obj) :
    coefficient (H := H) (I := J) ((repPullbackProjective R H f).obj V) φ m =
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom (V.coefficient φ m) := by
  refine (coefficient_def ((repPullbackProjective R H f).obj V) φ m).trans ?_
  rw [coefficient_def]
  -- The comodule of the pullback is the corestriction of the comodule of `V` by definition.
  exact CoalgHom.matrixCoefficient_corestrict
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom.toCoalgHom φ m

/-- The value of the coefficient function of the pullback of `V` along `f : I → J` at a tuple `g` of
points is the value of the coefficient function of `V` at `g ∘ f`. -/
theorem coefficient_repPullbackProjective_apply (A : CommAlgCat.{v} R) (f : I → J)
    (V : PowerRep R H I) (φ : Module.Dual R V.obj) (m : V.obj)
    (g : J → HopfAlgebra.points (R := R) (H := H) A) :
    ((iteratedTensorProductPointsMulEquiv R A fun _ : J ↦ H).symm g).ofConv
        (coefficient (H := H) (I := J) ((repPullbackProjective R H f).obj V) φ m) =
      ((iteratedTensorProductPointsMulEquiv R A fun _ : I ↦ H).symm (g ∘ f)).ofConv
        (V.coefficient φ m) :=
  (congrArg _ (coefficient_repPullbackProjective f V φ m)).trans
    (iteratedTensorProductPointsMulEquiv_symm_reindex_apply R A (fun _ : J ↦ H) f g _)

/-- The coefficient function of a tensor product is the product of the coefficient functions. The
rule fires before `simp` rewrites the underlying module of the tensor product. -/
@[simp↓]
theorem coefficient_tensor (V W : PowerRep R H I) (φ : Module.Dual R V.obj)
    (ψ : Module.Dual R W.obj) (m : V.obj) (n : W.obj) :
    (V ⊗ W).coefficient (TensorProduct.dualDistrib R V.obj W.obj (φ ⊗ₜ[R] ψ))
        (m ⊗ₜ[R] n : V.obj ⊗[R] W.obj) = V.coefficient φ m * W.coefficient ψ n := by
  rw [coefficient_def, coefficient_def, coefficient_def]
  -- The comodule of `V ⊗ W` is the tensor product of the two comodules by definition.
  exact Comodule.matrixCoefficient_tensor φ ψ m n

/-- **External tensor products.** The coefficient function of an external tensor product, on the
power for `I ⊕ J`, is the product of the pullbacks of the two coefficient functions along the
projections. The rule fires before `simp` rewrites the underlying module of the external tensor
product. -/
@[simp↓]
theorem coefficient_externalTensor (V : PowerRep R H I) (W : PowerRep R H J)
    (φ : Module.Dual R V.obj) (ψ : Module.Dual R W.obj) (m : V.obj) (n : W.obj) :
    (externalTensor V W).coefficient (TensorProduct.dualDistrib R V.obj W.obj (φ ⊗ₜ[R] ψ))
        (m ⊗ₜ[R] n : V.obj ⊗[R] W.obj) =
      (iteratedTensorProductReindex R (fun _ : I ⊕ J ↦ H) Sum.inl).hom (V.coefficient φ m) *
        (iteratedTensorProductReindex R (fun _ : I ⊕ J ↦ H) Sum.inr).hom (W.coefficient ψ n) :=
  -- `externalTensor V W` is the tensor product of the two pullbacks by definition.
  (coefficient_tensor ((repPullbackProjective R H Sum.inl).obj V)
      ((repPullbackProjective R H Sum.inr).obj W) φ ψ m n).trans
    (congrArg₂ (· * ·) (coefficient_repPullbackProjective Sum.inl V φ m)
      (coefficient_repPullbackProjective Sum.inr W ψ n))

/-- The value of the coefficient function of an external tensor product at a concatenated tuple
`(g, g')` of points is the product of the value of the first coefficient function at `g` and of the
value of the second at `g'`. -/
theorem coefficient_externalTensor_apply (A : CommAlgCat.{v} R) (V : PowerRep R H I)
    (W : PowerRep R H J) (φ : Module.Dual R V.obj) (ψ : Module.Dual R W.obj) (m : V.obj)
    (n : W.obj) (g : I → HopfAlgebra.points (R := R) (H := H) A)
    (g' : J → HopfAlgebra.points (R := R) (H := H) A) :
    ((iteratedTensorProductPointsMulEquiv R A fun _ : I ⊕ J ↦ H).symm (Sum.elim g g')).ofConv
        ((externalTensor V W).coefficient (TensorProduct.dualDistrib R V.obj W.obj (φ ⊗ₜ[R] ψ))
          (m ⊗ₜ[R] n : V.obj ⊗[R] W.obj)) =
      ((iteratedTensorProductPointsMulEquiv R A fun _ : I ↦ H).symm g).ofConv (V.coefficient φ m) *
        ((iteratedTensorProductPointsMulEquiv R A fun _ : J ↦ H).symm g').ofConv
          (W.coefficient ψ n) := by
  rw [coefficient_externalTensor, map_mul,
    iteratedTensorProductPointsMulEquiv_symm_reindex_apply R A (fun _ : I ⊕ J ↦ H) Sum.inl,
    iteratedTensorProductPointsMulEquiv_symm_reindex_apply R A (fun _ : I ⊕ J ↦ H) Sum.inr]
  -- The tuple `Sum.elim g g'` restricts to `g` and to `g'` by definition.
  rfl

/-- **Bi-invariant functions are coefficient functions.** Let `R` be a Dedekind domain, let `H` be
projective and let `D` be flat. A function on `G^I` is invariant under left and right translation by
the diagonal copy of `K` if and only if it is the coefficient function of an invariant vector and an
invariant functional of a representation of `G^I` on a finite projective module. -/
theorem mem_diagonalBiInvariants_iff_exists_coefficient_eq [IsDedekindDomain R]
    [Module.Projective R H] [Module.Flat R D] {c : tensorPower R H I} :
    c ∈ diagonalBiInvariants p I ↔ ∃ V : PowerRep R H I, ∃ φ ∈ V.diagonalInvariantFunctionals p,
      ∃ m ∈ V.diagonalInvariants p, V.coefficient φ m = c := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rw [mem_diagonalBiInvariants] at hc
    obtain ⟨W, m, φ, _, hW, -, -, hm, hφ, h⟩ :=
      Comodule.exists_finite_projective_subcomodule_matrixCoefficient_eq hc.2 hc.1
    refine ⟨⟨FGComoduleCat.of W, (FGComoduleCat.isProjective_iff _).mpr hW⟩, φ, ?_, m, ?_, ?_⟩
    -- The comodule of the representation `FGComoduleCat.of W` is `W` by definition.
    · rw [diagonalInvariantFunctionals_eq_semiInvariantFunctionals]
      exact LinearMap.mem_semiInvariantFunctionals.mpr hφ
    · rw [diagonalInvariants_eq_semiInvariants]
      exact LinearMap.mem_semiInvariants.mpr hm
    · rw [coefficient_def]
      exact h
  · rintro ⟨V, φ, hφ, m, hm, rfl⟩
    exact coefficient_mem_diagonalBiInvariants p hφ hm

end PowerRep

end TauCeti
