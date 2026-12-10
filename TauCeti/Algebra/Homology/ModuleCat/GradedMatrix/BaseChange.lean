/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix

/-!
# Flat base change of the homology of a graded matrix complex

Let `D : Matrix ι ι R` be a square matrix over a commutative ring, raising the degrees
`e : ι → A` of the generators by one and squaring to zero, so that it is the differential of the
complex of free modules `gradedMatrixComplex e D`. For an `R`-algebra `S`, reading the entries of
`D` in `S` gives the complex `gradedMatrixComplex e (D.map (algebraMap R S))` of free `S`-modules on
the same generators. It is the extension of scalars of the complex of `D`
(`TauCeti.gradedMatrixComplexExtendScalarsIso`): the basis vectors `1 ⊗ i` of `S ⊗[R] R^{e⁻¹(a)}`
are matched with the generators `i`, and the differential of `S ⊗[R] -` sends `1 ⊗ i` to
`∑ₖ D i k • (1 ⊗ k)`.

Extension of scalars along a flat algebra is exact, so it commutes with homology. Hence when `S` is
flat over `R` the homology of the complex of `D` over `S` is the extension of scalars of the
homology of the complex of `D` over `R` (`TauCeti.gradedMatrixComplexHomologyTensorIso`):

`S ⊗[R] Hᵃ(gradedMatrixComplex e D) ≅ Hᵃ(gradedMatrixComplex e (D.map (algebraMap R S)))`.

The identification is natural in the chain maps given by graded matrices
(`TauCeti.gradedMatrixComplexHomologyTensorIso_hom_naturality`): the map induced on homology by a
matrix `Φ` read in `S` is the base change of the map induced by `Φ` over `R`.

Without flatness this fails: for `D = (2)` from a generator of degree `0` to one of degree `1`
over `ℤ`, the homology is `ℤ / 2` in degree `1` and zero in degree `0`, while over `S = ℤ / 2` the
matrix vanishes and both degrees have homology `ℤ / 2`, although `ℤ / 2 ⊗[ℤ] 0 = 0`.

In Floer theory `D` is a Morse differential over `R` and `S` is a Novikov ring of `R`, flat over
`R` when `R` is coherent, for instance a field or `ℤ`; this identifies the homology of the Morse
complex with Novikov coefficients with the Novikov extension of Morse homology, which is how the
homology of a Floer complex over the Novikov ring is read off from a chain homotopy equivalence
with the Morse complex.

## Main definitions

* `TauCeti.gradedMatrixComplexExtendScalarsIso`: the extension of scalars of the complex of `D` is
  the complex of `D.map (algebraMap R S)`.
* `TauCeti.gradedMatrixComplexHomologyTensorIso`: for a flat `R`-algebra `S`, the homology of the
  complex of `D.map (algebraMap R S)` is `S ⊗[R]` the homology of the complex of `D`.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §3.2 (flat modules and the exactness of
  `S ⊗[R] -`).
-/

public section

noncomputable section

open CategoryTheory Module TensorProduct

namespace TauCeti

universe u v

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {A : Type*}
  [AddRightCancelSemigroup A] [One A] [DecidableEq A] {ι κ : Type v} [Fintype ι] [Fintype κ]
  {e : ι → A} {D : Matrix ι ι R} {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0}

variable (S e D hD hDD) in
/-- The basis of the extension of scalars of the term of degree `a` of `gradedMatrixComplex e D`
whose vector of index `i` is `1 ⊗ i`. -/
private def extendScalarsGradedMatrixComplexBasis (a : A) :
    Basis {i // e i = a} S ((ModuleCat.extendScalars (algebraMap R S)).obj
      ((gradedMatrixComplex e D hD hDD).X a)) :=
  ((gradedMatrixComplexBasis e D hD hDD a).baseChange S).map
    (ModuleCat.extendScalarsAlgebraMapIso _).symm.toLinearEquiv

private theorem extendScalarsGradedMatrixComplexBasis_apply (a : A) (i : {i // e i = a}) :
    extendScalarsGradedMatrixComplexBasis S e D hD hDD a i =
      (ModuleCat.extendScalarsAlgebraMapIso _).inv
        ((1 : S) ⊗ₜ[R] gradedMatrixComplexBasis e D hD hDD a i) := by
  rw [extendScalarsGradedMatrixComplexBasis, Basis.map_apply, Basis.baseChange_apply,
    Iso.toLinearEquiv_apply, Iso.symm_hom]

/-- If an `R`-linear map sends the basis vector `i` to `∑ₖ m i k • k`, its extension of scalars
sends `1 ⊗ i` to `∑ₖ m i k • (1 ⊗ k)`, with the coefficients read in `S`. -/
private theorem extendScalars_map_inv_one_tmul_basis {M N : ModuleCat.{max u v} R} {α β : Type*}
    [Fintype β] (bM : Basis α R M) (bN : Basis β R N) (f : M ⟶ N) (m : α → β → R)
    (hf : ∀ i, f.hom (bM i) = ∑ k, m i k • bN k) (i : α) :
    ((ModuleCat.extendScalars (algebraMap R S)).map f).hom
        ((ModuleCat.extendScalarsAlgebraMapIso M).inv ((1 : S) ⊗ₜ[R] bM i)) =
      ∑ k, algebraMap R S (m i k) •
        (ModuleCat.extendScalarsAlgebraMapIso N).inv ((1 : S) ⊗ₜ[R] bN k) := by
  have h := congrArg (fun g ↦ g.hom ((1 : S) ⊗ₜ[R] bM i))
    (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := S) f)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.baseChange_tmul] at h
  rw [← h, hf, tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tmul_smul, ← algebraMap_smul S, map_smul]

variable (S e D hD hDD) in
/-- **The extension of scalars of a graded matrix complex.** Extending the scalars of
`gradedMatrixComplex e D` along an `R`-algebra `S` gives the complex of free `S`-modules of the
matrix `D` with its entries read in `S`. The vector `s ⊗ i` goes to `s` times the generator `i`
(`TauCeti.gradedMatrixComplexExtendScalarsIso_hom_f_tmul`). -/
def gradedMatrixComplexExtendScalarsIso :
    ((ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)).mapHomologicalComplex _).obj
        (gradedMatrixComplex e D hD hDD) ≅
      gradedMatrixComplex e (D.map (algebraMap R S)) (gradedMatrix_degree_map hD (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero hDD _) :=
  isoGradedMatrixComplexOfBasis _ _ _ _ (extendScalarsGradedMatrixComplexBasis S e D hD hDD)
    fun a a' i ↦ by
      rw [Functor.mapHomologicalComplex_obj_d, extendScalarsGradedMatrixComplexBasis_apply,
        extendScalars_map_inv_one_tmul_basis (S := S) _ _ _
          (fun (i : {i // e i = a}) (k : {k // e k = a'}) ↦ D i k)
          (gradedMatrixComplex_d_basis (hD := hD) (hDD := hDD) a a') i]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [extendScalarsGradedMatrixComplexBasis_apply, Matrix.map_apply]

/-- The isomorphism `TauCeti.gradedMatrixComplexExtendScalarsIso` sends `s ⊗ i` to `s` times the
generator `i`. -/
theorem gradedMatrixComplexExtendScalarsIso_hom_f_tmul (a : A) (s : S) (i : {i // e i = a}) :
    ((gradedMatrixComplexExtendScalarsIso S e D hD hDD).hom.f a).hom
        ((ModuleCat.extendScalarsAlgebraMapIso _).inv
          (s ⊗ₜ[R] gradedMatrixComplexBasis e D hD hDD a i)) =
      s • gradedMatrixComplexBasis e _ (gradedMatrix_degree_map hD (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero hDD _) a i := by
  have h : (s ⊗ₜ[R] gradedMatrixComplexBasis e D hD hDD a i) =
      s • ((1 : S) ⊗ₜ[R] gradedMatrixComplexBasis e D hD hDD a i) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, ← extendScalarsGradedMatrixComplexBasis_apply,
    gradedMatrixComplexExtendScalarsIso, isoGradedMatrixComplexOfBasis_hom_f_basis]

/-- The inverse of `TauCeti.gradedMatrixComplexExtendScalarsIso` sends the generator `i` to
`1 ⊗ i`. -/
theorem gradedMatrixComplexExtendScalarsIso_inv_f_basis (a : A) (i : {i // e i = a}) :
    ((gradedMatrixComplexExtendScalarsIso S e D hD hDD).inv.f a).hom
        (gradedMatrixComplexBasis e _ (gradedMatrix_degree_map hD (map_zero _))
          (gradedMatrix_map_mul_map_eq_zero hDD _) a i) =
      (ModuleCat.extendScalarsAlgebraMapIso _).inv
        ((1 : S) ⊗ₜ[R] gradedMatrixComplexBasis e D hD hDD a i) := by
  rw [gradedMatrixComplexExtendScalarsIso, isoGradedMatrixComplexOfBasis_inv_f_basis,
    extendScalarsGradedMatrixComplexBasis_apply]

variable {e' : κ → A} {D' : Matrix κ κ R} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1}
  {hDD' : D' * D' = 0} {Φ : Matrix ι κ R} {hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i}
  {hΦD : D * Φ = Φ * D'}

/-- **Naturality of the extension of scalars of a graded matrix complex.** Under
`TauCeti.gradedMatrixComplexExtendScalarsIso`, the extension of scalars of the chain map of a
matrix `Φ` is the chain map of `Φ` with its entries read in `S`. -/
@[reassoc]
theorem gradedMatrixComplexExtendScalarsIso_hom_naturality :
    ((ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)).mapHomologicalComplex _).map
        (gradedMatrixComplexHom (hD' := hD') (hDD' := hDD') Φ hΦ hΦD) ≫
        (gradedMatrixComplexExtendScalarsIso S e' D' hD' hDD').hom =
      (gradedMatrixComplexExtendScalarsIso S e D hD hDD).hom ≫
        gradedMatrixComplexHom (Φ.map (algebraMap R S))
          (fun i k h ↦ hΦ i k fun h' ↦ h (by rw [Matrix.map_apply, h', map_zero]))
          (by rw [← Matrix.map_mul, hΦD, Matrix.map_mul]) := by
  refine HomologicalComplex.hom_ext _ _ fun a ↦ ModuleCat.hom_ext <|
    (extendScalarsGradedMatrixComplexBasis S e D hD hDD a).ext fun i ↦ ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, extendScalarsGradedMatrixComplexBasis_apply]
  rw [extendScalars_map_inv_one_tmul_basis (S := S) _ _ _
    (fun (i : {i // e i = a}) (k : {k // e' k = a}) ↦ Φ i k)
    (gradedMatrixComplexHom_f_basis (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD')
      (hΦ := hΦ) (hΦD := hΦD) a) i]
  rw [map_sum, gradedMatrixComplexExtendScalarsIso_hom_f_tmul, one_smul,
    gradedMatrixComplexHom_f_basis]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, gradedMatrixComplexExtendScalarsIso_hom_f_tmul, one_smul, Matrix.map_apply]

variable (S e D hD hDD) in
/-- **Flat base change of the homology of a graded matrix complex.** For a flat `R`-algebra `S`,
the homology of the complex of the matrix `D` with its entries read in `S` is the extension of
scalars of the homology of the complex of `D`:
`S ⊗[R] Hᵃ(gradedMatrixComplex e D) ≅ Hᵃ(gradedMatrixComplex e (D.map (algebraMap R S)))`. -/
def gradedMatrixComplexHomologyTensorIso [Module.Flat R S] (a : A) :
    ModuleCat.of S (S ⊗[R] (gradedMatrixComplex e D hD hDD).homology a) ≅
      (gradedMatrixComplex e (D.map (algebraMap R S)) (gradedMatrix_degree_map hD (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero hDD _)).homology a :=
  (ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    (((gradedMatrixComplex e D hD hDD).sc a).mapHomologyIso
      (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S))).symm ≪≫
    HomologicalComplex.homologyMapIso (gradedMatrixComplexExtendScalarsIso S e D hD hDD) a

/-- The identification `TauCeti.gradedMatrixComplexHomologyTensorIso` identifies `S ⊗[R] H` with
the extension of scalars of `H`, commutes extension of scalars with homology, and then applies
`TauCeti.gradedMatrixComplexExtendScalarsIso`. -/
theorem gradedMatrixComplexHomologyTensorIso_hom [Module.Flat R S] (a : A) :
    (gradedMatrixComplexHomologyTensorIso S e D hD hDD a).hom =
      (ModuleCat.extendScalarsAlgebraMapIso ((gradedMatrixComplex e D hD hDD).homology a)).inv ≫
        (((gradedMatrixComplex e D hD hDD).sc a).mapHomologyIso
          (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S))).inv ≫
        HomologicalComplex.homologyMap (gradedMatrixComplexExtendScalarsIso S e D hD hDD).hom a :=
  (rfl)

/-- **Naturality of flat base change.** Under `TauCeti.gradedMatrixComplexHomologyTensorIso`, the
map induced on homology by the chain map of a matrix `Φ` with its entries read in `S` is the base
change of the map induced by the chain map of `Φ`. -/
@[reassoc]
theorem gradedMatrixComplexHomologyTensorIso_hom_naturality [Module.Flat R S] (a : A) :
    (gradedMatrixComplexHomologyTensorIso S e D hD hDD a).hom ≫
        HomologicalComplex.homologyMap (gradedMatrixComplexHom (Φ.map (algebraMap R S))
          (fun i k h ↦ hΦ i k fun h' ↦ h (by rw [Matrix.map_apply, h', map_zero]))
          (by rw [← Matrix.map_mul, hΦD, Matrix.map_mul])) a =
      ModuleCat.ofHom ((HomologicalComplex.homologyMap
          (gradedMatrixComplexHom (hD' := hD') (hDD' := hDD') Φ hΦ hΦD) a).hom.baseChange S) ≫
        (gradedMatrixComplexHomologyTensorIso S e' D' hD' hDD' a).hom := by
  let F := ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)
  let f := gradedMatrixComplexHom (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') Φ hΦ hΦD
  -- Extension of scalars commutes with homology naturally in the chain map, and the identification
  -- of extended complexes with complexes of matrices over `S` is natural in matrices.
  have h₁ : F.map (HomologicalComplex.homologyMap f a) ≫
      (((gradedMatrixComplex e' D' hD' hDD').sc a).mapHomologyIso F).inv =
        (((gradedMatrixComplex e D hD hDD).sc a).mapHomologyIso F).inv ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map f) a :=
    -- The homology of a complex in degree `a` is that of its short complex there, so this is the
    -- naturality of `ShortComplex.mapHomologyIso` for the short complex map of `f`.
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ a).map f) F
  have h₂ := ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := S)
    (HomologicalComplex.homologyMap f a)
  rw [gradedMatrixComplexHomologyTensorIso_hom, gradedMatrixComplexHomologyTensorIso_hom]
  simp only [Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp,
    ← gradedMatrixComplexExtendScalarsIso_hom_naturality (hΦ := hΦ) (hΦD := hΦD),
    HomologicalComplex.homologyMap_comp, reassoc_of% h₂, ← reassoc_of% h₁]

end TauCeti
