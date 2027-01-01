/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp

/-!
# Integral tensor generators

Let `G = Spec C` be an affine group, or monoid, over a commutative ring `R`. An integral tensor
generator for `G` is one finite projective representation `U` of `G` over `R` which generates the
finite projective representations of `G` over every `R`-algebra `A`, in the following sense: each of
them has a left resolution with terms in the thick tensor hull of `A ⊗ U`. The terms are obtained
from the tensor powers of `A ⊗ U` by retracts and by extensions, kernels and cokernels in exact
sequences which split over `A`. We also require that the resolution has bounded weights, in the
form that the matrix coefficients of all its terms lie in one finitely generated submodule of the
coordinate ring. So infinite resolutions are allowed, but only finitely many weights occur in them.

Generation in this sense makes no use of division by integers or of complete reducibility. Consider
a property of finite projective representations which passes from the tensor powers of `A ⊗ U` to
the thick tensor hull of `A ⊗ U`, and from the terms of a left resolution with bounded matrix
coefficients to the representation that it resolves. Such a property can be checked on the tensor
powers of `A ⊗ U`.

## Main definition

* `TauCeti.FGComoduleCat.IsIntegralTensorGenerator`: `U` is an integral tensor generator.

## Main results

* `TauCeti.FGComoduleCat.IsIntegralTensorGenerator.of_tensorThickHull`: a finite projective
  representation whose thick tensor hull contains an integral tensor generator is one.
* `TauCeti.FGComoduleCat.IsIntegralTensorGenerator.corestrict`: transport along an isomorphism of
  coordinate rings.
* `TauCeti.FGComoduleCat.IsIntegralTensorGenerator.baseChange`: stability under change of
  coefficients.
* `TauCeti.FGComoduleCat.IsIntegralTensorGenerator.exists_isLeftResolution_self`: the resolutions
  over the base ring.
* `BialgHom.exists_isLeftResolution_of_comp_eq_id`: the resolutions over one coefficient ring can be
  found after an isomorphism of coordinate rings.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1, for the
  reduction to tensor powers of one representation.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v y

section ChangeOfCoalgebra

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C]
  {D : Type y} [Semiring D] [Bialgebra R D]

/-- **Resolutions after a change of the coordinate ring.** Let `f : C → D` be a morphism of
bialgebras with a retraction `g`, for instance an isomorphism, and let `W` be a `C`-comodule. If
all finite projective `D`-comodules have left resolutions with bounded matrix coefficients and with
terms in the thick tensor hull of `W`, regarded as a `D`-comodule, then the same holds for
`C`-comodules and the thick tensor hull of `W`. -/
theorem _root_.BialgHom.exists_isLeftResolution_of_comp_eq_id (f : C →ₐc[R] D) (g : D →ₐc[R] C)
    (hgf : g.comp f = .id R C) {W : FGComoduleCat.{u, v, u} R C}
    (h : ∀ V : FGComoduleCat.{u, y, u} R D, isProjective R D V →
      ∃ (K : ChainComplex (FGComoduleCat.{u, y, u} R D) ℕ) (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
        (∀ n, tensorThickHull ((corestrict f.toCoalgHom).obj W) (K.X n)) ∧
          ∃ E : Submodule R D, E.FG ∧
            ∀ n, Comodule.matrixCoefficientSubmodule (R := R) (C := D) (M := K.X n) ≤ E)
    (V : FGComoduleCat.{u, v, u} R C) (hV : isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, u} R C) ℕ) (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
      (∀ n, tensorThickHull W (K.X n)) ∧ ∃ E : Submodule R C, E.FG ∧
        ∀ n, Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := K.X n) ≤ E := by
  let F := corestrict.{u, v, y, u} f.toCoalgHom
  let G := corestrict.{u, y, v, u} g.toCoalgHom
  let i : F ⋙ G ≅ 𝟭 _ := f.toCoalgHom.corestrictCompIsoOfCompEqId g.toCoalgHom
    (congrArg BialgHom.toCoalgHom hgf)
  obtain ⟨K, ε, hε, hK, E, hE, hKE⟩ := h (F.obj V)
    ((f.toCoalgHom.isProjective_corestrict_obj_iff V).mpr hV)
  -- By definition, the terms of the image of `K` are the comodules `G.obj (K.X n)`.
  refine ⟨(G.mapHomologicalComplex _).obj K, G.map ε ≫ i.hom.app V,
    (hε.corestrict g.toCoalgHom).comp_iso (i.app V), fun n ↦ ?_,
    E.map g.toCoalgHom.toLinearMap, hE.map _, fun n ↦ ?_⟩
  · exact tensorThickHull_le_iff.mpr
      ((tensorThickHull W).prop_of_iso (i.app W).symm (tensorThickHull_self W)) _
      (tensorThickHull_map G (·.corestrict _) (hK n))
  -- By definition, `G.obj (K.X n)` is the module `K.X n` with the corestricted coaction.
  · exact (g.toCoalgHom.matrixCoefficientSubmodule_corestrict (M := K.X n)).trans_le
      (Submodule.map_mono (hKE n))

end ChangeOfCoalgebra

section Generator

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C]

/-- **Integral tensor generators.** A finite projective comodule `U` over an `R`-bialgebra `C` is an
integral tensor generator if for every `R`-algebra `A` in the universe of `R`, every finite
projective `(A ⊗ C)`-comodule has a left resolution, in general infinite, whose terms lie in the
thick tensor hull of `A ⊗ U` and have all their matrix coefficients in one finitely generated
submodule of `A ⊗ C`. -/
structure IsIntegralTensorGenerator (U : FGComoduleCat.{u, v, u} R C) : Prop where
  /-- The underlying module of `U` is projective. -/
  isProjective : isProjective R C U
  /-- Finite projective representations over `R`-algebras have resolutions with bounded weights by
  comodules generated by `U`. -/
  exists_isLeftResolution (A : Type u) [CommRing A] [Algebra R A]
    (V : FGComoduleCat.{u, max u v, u} A (A ⊗[R] C)) (hV : FGComoduleCat.isProjective A _ V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, max u v, u} A (A ⊗[R] C)) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ (∀ n, tensorThickHull ((baseChange R C A).obj U) (K.X n)) ∧
        ∃ E : Submodule A (A ⊗[R] C), E.FG ∧
          ∀ n, Comodule.matrixCoefficientSubmodule (R := A) (C := A ⊗[R] C) (M := K.X n) ≤ E

namespace IsIntegralTensorGenerator

variable {U U' : FGComoduleCat.{u, v, u} R C}

/-- The resolutions of `exists_isLeftResolution` have their terms in the thick tensor hull of every
comodule which generates `A ⊗ U`. -/
private theorem exists_isLeftResolution_of_tensorThickHull (hU : IsIntegralTensorGenerator U)
    (A : Type u) [CommRing A] [Algebra R A] {W : FGComoduleCat.{u, max u v, u} A (A ⊗[R] C)}
    (hW : tensorThickHull W ((FGComoduleCat.baseChange R C A).obj U))
    (V : FGComoduleCat.{u, max u v, u} A (A ⊗[R] C)) (hV : FGComoduleCat.isProjective A _ V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, max u v, u} A (A ⊗[R] C)) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ (∀ n, tensorThickHull W (K.X n)) ∧
        ∃ E : Submodule A (A ⊗[R] C), E.FG ∧
          ∀ n, Comodule.matrixCoefficientSubmodule (R := A) (C := A ⊗[R] C) (M := K.X n) ≤ E := by
  obtain ⟨K, ε, hε, hK, hE⟩ := hU.exists_isLeftResolution A V hV
  exact ⟨K, ε, hε, fun n ↦ tensorThickHull_le_iff.mpr hW _ (hK n), hE⟩

/-- A finite projective comodule whose thick tensor hull contains an integral tensor generator is an
integral tensor generator. -/
theorem of_tensorThickHull (hU : IsIntegralTensorGenerator U)
    (hU' : FGComoduleCat.isProjective R C U') (h : tensorThickHull U' U) :
    IsIntegralTensorGenerator U' where
  isProjective := hU'
  exists_isLeftResolution A _ _ :=
    hU.exists_isLeftResolution_of_tensorThickHull A (tensorThickHull_baseChange A h)

/-- A comodule isomorphic to an integral tensor generator is an integral tensor generator. -/
theorem of_iso (hU : IsIntegralTensorGenerator U) (e : U ≅ U') : IsIntegralTensorGenerator U' :=
  hU.of_tensorThickHull ((FGComoduleCat.isProjective R C).prop_of_iso e hU.isProjective)
    ((tensorThickHull U').prop_of_iso e.symm (tensorThickHull_self U'))

/-- **Integral tensor generators and isomorphisms of coordinate rings.** Corestriction along an
isomorphism of bialgebras carries integral tensor generators to integral tensor generators. -/
theorem corestrict (hU : IsIntegralTensorGenerator U) {D : Type y} [Semiring D] [Bialgebra R D]
    (e : C ≃ₐc[R] D) :
    IsIntegralTensorGenerator ((FGComoduleCat.corestrict e.toBialgHom.toCoalgHom).obj U) where
  isProjective := (e.toBialgHom.toCoalgHom.isProjective_corestrict_obj_iff U).mpr hU.isProjective
  exists_isLeftResolution A _ _ := by
    refine BialgHom.exists_isLeftResolution_of_comp_eq_id
      (Bialgebra.TensorProduct.map (.id A A) e.symm.toBialgHom)
      (Bialgebra.TensorProduct.map (.id A A) e.toBialgHom) ?_
      (hU.exists_isLeftResolution_of_tensorThickHull A ?_)
    · rw [← TauCeti.Bialgebra.TensorProduct.map_comp, BialgHom.id_comp, e.comp_symm]
      exact BialgHom.ext fun x ↦ by simp
    · rw [Bialgebra.TensorProduct.map_toCoalgHom]
      exact (tensorThickHull _).prop_of_iso
        ((corestrictCompBaseChangeIso A e.symm.toBialgHom.toCoalgHom).symm.app _ ≪≫
          (FGComoduleCat.baseChange R C A).mapIso ((e.toBialgHom.toCoalgHom.corestrictCompIsoOfCompEqId
            e.symm.toBialgHom.toCoalgHom (congrArg BialgHom.toCoalgHom e.symm_comp)).app U))
        (tensorThickHull_self _)

/-- **Resolutions over the base ring.** If `U` is an integral tensor generator, then every finite
projective `C`-comodule has a left resolution with terms in the thick tensor hull of `U` and with
bounded matrix coefficients. -/
theorem exists_isLeftResolution_self (hU : IsIntegralTensorGenerator U)
    (V : FGComoduleCat.{u, v, u} R C) (hV : FGComoduleCat.isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, u} R C) ℕ) (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
      (∀ n, tensorThickHull U (K.X n)) ∧ ∃ E : Submodule R C, E.FG ∧
        ∀ n, Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := K.X n) ≤ E := by
  let l := Bialgebra.TensorProduct.lid R C
  let := Comodule.baseChange (R := R) (H := C) (M := U) R
  have h : TensorProduct.map (TensorProduct.lid R U).toLinearMap .id ∘ₗ
      Comodule.coact (R := R) (C := R ⊗[R] C) (M := R ⊗[R] U) = (TensorProduct.map .id
        l.symm.toBialgHom.toCoalgHom.toLinearMap ∘ₗ Comodule.coact) ∘ₗ
          (TensorProduct.lid R U).toLinearMap := by
    refine TensorProduct.ext' fun r m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
      Comodule.baseChange_coact, Comodule.baseChangeCoact_tmul]
    induction Comodule.coact (R := R) (C := C) m using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | tmul n c => simp [l, TensorProduct.smul_tmul']
  -- By definition, `h` says that `R ⊗ U`, as a comodule over `R ⊗ C`, is `U`.
  let e : (FGComoduleCat.baseChange R C R).obj U ≅
      (FGComoduleCat.corestrict l.symm.toBialgHom.toCoalgHom).obj U :=
    isoOfLinearEquiv (TensorProduct.lid R U) h
  exact BialgHom.exists_isLeftResolution_of_comp_eq_id l.symm.toBialgHom l.toBialgHom l.comp_symm
    (hU.exists_isLeftResolution_of_tensorThickHull R
      ((tensorThickHull _).prop_of_iso e.symm (tensorThickHull_self _))) V hV

/-- **Integral tensor generators and change of coefficients.** The scalar extension to `A` of an
integral tensor generator over `R` is an integral tensor generator over `A`. -/
theorem baseChange (hU : IsIntegralTensorGenerator U) (A : Type u) [CommRing A] [Algebra R A] :
    IsIntegralTensorGenerator ((FGComoduleCat.baseChange R C A).obj U) where
  isProjective := by
    have : Module.Projective R U := (isProjective_iff U).mp hU.isProjective
    -- By definition, the module underlying the scalar extension of `U` is `A ⊗[R] U`.
    exact (isProjective_iff _).mpr (inferInstanceAs (Module.Projective A (A ⊗[R] U)))
  exists_isLeftResolution A' _ _ := by
    let := Algebra.compHom A' (algebraMap R A)
    have : IsScalarTower R A A' := .of_algebraMap_eq' rfl
    let t := TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R A C A'
    let := Comodule.baseChange (R := R) (H := C) (M := U) A
    let := Comodule.baseChange (R := R) (H := C) (M := U) A'
    let := Comodule.baseChange (R := A) (H := A ⊗[R] C) (M := A ⊗[R] U) A'
    let c := (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A' A' U).symm
    have h : TensorProduct.map c.toLinearMap .id ∘ₗ
        Comodule.coact (R := A') (C := A' ⊗[R] C) (M := A' ⊗[R] U) =
        (TensorProduct.map .id t.toBialgHom.toCoalgHom.toLinearMap ∘ₗ
          Comodule.coact (R := A') (C := A' ⊗[A] (A ⊗[R] C))) ∘ₗ c.toLinearMap := by
      refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, c,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        Comodule.baseChangeCoact_tmul, Comodule.baseChange_coact]
      induction Comodule.coact (R := R) (C := C) m using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul n c => simp [t]
    -- By definition, `h` says that the comodules `A' ⊗ U` and `A' ⊗ (A ⊗ U)` over `A' ⊗ C` agree.
    let e : (FGComoduleCat.baseChange R C A').obj U ≅
        (FGComoduleCat.corestrict t.toBialgHom.toCoalgHom).obj
          ((FGComoduleCat.baseChange A (A ⊗[R] C) A').obj ((FGComoduleCat.baseChange R C A).obj U)) :=
      isoOfLinearEquiv c h
    exact BialgHom.exists_isLeftResolution_of_comp_eq_id t.toBialgHom t.symm.toBialgHom t.symm_comp
      (hU.exists_isLeftResolution_of_tensorThickHull A'
        ((tensorThickHull _).prop_of_iso e.symm (tensorThickHull_self _)))

end IsIntegralTensorGenerator

end Generator

end TauCeti.FGComoduleCat
