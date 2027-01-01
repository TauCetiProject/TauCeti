/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.MonoidalComp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
import TauCeti.Algebra.Bialgebra.Tensor.Product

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

/-- Corestriction along a morphism `f` of bialgebras with a retraction `g`, and then along `g`, is the
identity. -/
private noncomputable def corestrictCompIsoOfCompEqId {f : C →ₐc[R] D} {g : D →ₐc[R] C}
    (hgf : g.comp f = .id R C) :
    corestrict.{u, v, y, u} f.toCoalgHom ⋙ corestrict g.toCoalgHom ≅ 𝟭 _ :=
  f.toCoalgHom.corestrictCompIsoOfEq g.toCoalgHom (congrArg BialgHom.toCoalgHom hgf) ≪≫
    corestrictBialgHomId R C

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
  let i : F ⋙ G ≅ 𝟭 _ := corestrictCompIsoOfCompEqId hgf
  obtain ⟨K, ε, hε, hK, E, hE, hKE⟩ := h (F.obj V)
    ((f.toCoalgHom.isProjective_corestrict_obj_iff V).mpr hV)
  refine ⟨(G.mapHomologicalComplex _).obj K, G.map ε ≫ i.hom.app V,
    (hε.corestrict g.toCoalgHom).comp_iso (incl.mapIso (i.app V)), fun n ↦ ?_,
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

/-- A finite projective comodule whose thick tensor hull contains an integral tensor generator is an
integral tensor generator. -/
theorem of_tensorThickHull (hU : IsIntegralTensorGenerator U)
    (hU' : FGComoduleCat.isProjective R C U') (h : tensorThickHull U' U) : IsIntegralTensorGenerator U' where
  isProjective := hU'
  exists_isLeftResolution A _ _ V hV := by
    obtain ⟨K, ε, hε, hK, hE⟩ := hU.exists_isLeftResolution A V hV
    exact ⟨K, ε, hε, fun n ↦
      tensorThickHull_le_iff.mpr (tensorThickHull_baseChange A h) _ (hK n), hE⟩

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
    have hee : e.symm.toBialgHom.comp e.toBialgHom = .id R C := BialgHom.ext e.symm_apply_apply
    refine BialgHom.exists_isLeftResolution_of_comp_eq_id
      (Bialgebra.TensorProduct.map (.id A A) e.symm.toBialgHom)
      (Bialgebra.TensorProduct.map (.id A A) e.toBialgHom) ?_ fun V hV ↦ ?_
    · rw [← TauCeti.Bialgebra.TensorProduct.map_comp, BialgHom.id_comp,
        show e.toBialgHom.comp e.symm.toBialgHom = .id R D from BialgHom.ext e.apply_symm_apply]
      exact BialgHom.ext fun x ↦ by simp
    obtain ⟨K, ε, hε, hK, hE⟩ := hU.exists_isLeftResolution A V hV
    rw [Bialgebra.TensorProduct.map_toCoalgHom]
    exact ⟨K, ε, hε, fun n ↦ tensorThickHull_le_iff.mpr ((tensorThickHull _).prop_of_iso
      ((corestrictCompBaseChangeIso A e.symm.toBialgHom.toCoalgHom).symm.app _ ≪≫
        (baseChange R C A).mapIso ((corestrictCompIsoOfCompEqId hee).app U)) (tensorThickHull_self _)) _ (hK n), hE⟩

end IsIntegralTensorGenerator

end Generator

end TauCeti.FGComoduleCat
