/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.MonoidalComp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic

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

Generation in this sense makes no use of division by integers or of complete reducibility. It is
what allows to check statements about all representations of `G`, over all coefficient rings, on the
tensor powers of one of them.

## Main definition

* `TauCeti.FGComoduleCat.IsIntegralTensorGenerator`: `U` is an integral tensor generator.

## Main results

* `TauCeti.FGComoduleCat.exists_isLeftResolution_of_comp_eq_id`: the resolutions over one
  coefficient ring can be found after an isomorphism of coordinate rings.
* `TauCeti.FGComoduleCat.exists_fg_forall_matrixCoefficientSubmodule_le_of_iso_biproduct`: finite
  direct sums of members of a finite family have bounded matrix coefficients.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1, for the
  reduction to tensor powers of one representation.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w y

section Bounded

variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- Comodules which are finite direct sums of members of one finite family of finite projective
comodules have all their matrix coefficients in one finitely generated submodule. -/
theorem exists_fg_forall_matrixCoefficientSubmodule_le_of_iso_biproduct {κ J : Type*} [Finite κ]
    (T : κ → FGComoduleCat.{u, v, w} R C) [∀ k, Module.Projective R (T k)]
    {K : J → FGComoduleCat.{u, v, w} R C}
    (hK : ∀ j, ∃ (ι : Type) (_ : Finite ι) (d : ι → κ), Nonempty (K j ≅ ⨁ fun x ↦ T (d x))) :
    ∃ E : Submodule R C, E.FG ∧
      ∀ j, Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := K j) ≤ E := by
  refine ⟨⨆ k, Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := T k),
    Submodule.fg_iSup _ fun k ↦ Module.Finite.iff_fg.mp inferInstance, fun j ↦ ?_⟩
  obtain ⟨ι, _, d, ⟨e⟩⟩ := hK j
  rw [matrixCoefficientSubmodule_eq_of_iso e, matrixCoefficientSubmodule_biproduct]
  exact iSup_le fun x ↦ le_iSup
    (fun k ↦ Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := T k)) (d x)

end Bounded

section ChangeOfCoalgebra

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C]
  {D : Type y} [Semiring D] [Bialgebra R D]

/-- **Resolutions after a change of the coordinate ring.** Let `f : C → D` be a morphism of
bialgebras with a retraction `g`, for instance an isomorphism, and let `W` be a `C`-comodule. If
all finite projective `D`-comodules have left resolutions with bounded matrix coefficients and with
terms in the thick tensor hull of `W`, regarded as a `D`-comodule, then the same holds for
`C`-comodules and the thick tensor hull of `W`. -/
theorem exists_isLeftResolution_of_comp_eq_id (f : C →ₐc[R] D) (g : D →ₐc[R] C)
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
  let i : F ⋙ G ≅ 𝟭 _ := (f.corestrictCompIso g).symm ≪≫
    eqToIso (by rw [hgf]) ≪≫ corestrictBialgHomId R C
  obtain ⟨K, ε, hε, hK, E, hE, hKE⟩ := h (F.obj V)
    ((f.toCoalgHom.isProjective_corestrict_obj_iff V).mpr hV)
  -- `G` changes neither the underlying modules nor the underlying maps, so it preserves surjections
  -- and exact sequences.
  refine ⟨(G.mapHomologicalComplex _).obj K, G.map ε ≫ i.hom.app V,
    (hε.map G (fun h ↦ h) (fun h ↦ h)).comp_iso (incl.mapIso (i.app V)), fun n ↦ ?_,
    E.map g.toCoalgHom.toLinearMap, hE.map _, fun n ↦ ?_⟩
  · exact tensorThickHull_le_iff.mpr
      ((tensorThickHull W).prop_of_iso (i.app W).symm (tensorThickHull_self W)) _
      (tensorThickHull_map G (·.corestrict _) (hK n))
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

end Generator

end TauCeti.FGComoduleCat
