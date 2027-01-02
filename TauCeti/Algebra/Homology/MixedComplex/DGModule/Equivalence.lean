/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.DGModule.Basic
import TauCeti.Algebra.Module.GradedModule.GradedObject
import TauCeti.Algebra.Module.GradedModule.Reverse

/-!
# Mixed complexes are DG modules over the dual numbers

Let `R[ε]` be the differential graded algebra of dual numbers over a commutative ring `R`, with `ε`
in cohomological degree `-1` and zero differential. This file shows that the functor
`TauCeti.DGRightModuleCat.toMixedComplexFunctor` from right DG modules over `R[ε]` to mixed
complexes of `R`-modules is an equivalence of categories.

The DG module of a mixed complex `K` is the direct sum `⨁ n, K_n` of its terms, with `K_n` in
cohomological degree `-n`. Its differential is `b`, and `x · ε = (-1) ^ |x| B x`; the sign turns
`b B + B b = 0` into the commutation of `b` with the action of `ε`.

## Main definitions

* `TauCeti.DGRightModuleCat.ofMixedComplex`: the right DG module over `R[ε]` of a mixed complex,
  with `TauCeti.DGRightModuleCat.ofMixedComplexIncl` the inclusions of the terms.
* `TauCeti.DGRightModuleCat.toMixedComplexOfMixedComplexIso`: its mixed complex is the given one.
* `TauCeti.MixedComplex.dgModuleEquivalence`: the equivalence of categories.
* `TauCeti.MixedComplex.dgModuleEquivalenceInverseObjIso`: its inverse sends `K` to
  `ofMixedComplex K`.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §2.2.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open CategoryTheory DualNumber MulOpposite
open scoped DirectSum

namespace TauCeti

universe u v

variable {R : Type u} [CommRing R]

namespace DGRightModuleCat

variable (K : MixedComplex (ModuleCat.{v} R))

/-- The differential `b` on the direct sum of the terms of a mixed complex. -/
private noncomputable def totalD : (⨁ n, K.complex.X n) →ₗ[R] ⨁ n, K.complex.X n :=
  DirectSum.toModule R ℤ _ fun n ↦
    DirectSum.lof R ℤ (fun n ↦ K.complex.X n) (n - 1) ∘ₗ (K.complex.d n (n - 1)).hom

private theorem totalD_lof {n m : ℤ} (h : m + 1 = n) (x : K.complex.X n) :
    totalD K (DirectSum.lof R ℤ (fun n ↦ K.complex.X n) n x) =
      DirectSum.lof R ℤ (fun n ↦ K.complex.X n) m ((K.complex.d n m).hom x) := by
  obtain rfl : m = n - 1 := by omega
  simp [totalD]

/-- The operator `x ↦ (-1) ^ |x| B x` on the direct sum of the terms of a mixed complex. -/
private noncomputable def totalEps : (⨁ n, K.complex.X n) →ₗ[R] ⨁ n, K.complex.X n :=
  DirectSum.toModule R ℤ _ fun n ↦
    n.negOnePow • (DirectSum.lof R ℤ (fun n ↦ K.complex.X n) (n + 1) ∘ₗ (K.B n (n + 1)).hom)

private theorem totalEps_lof {n m : ℤ} (h : n + 1 = m) (x : K.complex.X n) :
    totalEps K (DirectSum.lof R ℤ (fun n ↦ K.complex.X n) n x) =
      n.negOnePow • DirectSum.lof R ℤ (fun n ↦ K.complex.X n) m ((K.B n m).hom x) := by
  subst h
  simp [totalEps]

/-- The grading in which the term of degree `n` of a mixed complex has cohomological degree
`-n`. -/
private noncomputable abbrev totalGrading : InternalGrading R (⨁ n, K.complex.X n) ℤ :=
  (InternalGrading.ofGradedObject R K.complex.X).reverse

private theorem mem_totalGrading_iff {n p : ℤ} (h : p = -n) {y : ⨁ n, K.complex.X n} :
    y ∈ (totalGrading K).piece p ↔ ∃ x, DirectSum.lof R ℤ (fun n ↦ K.complex.X n) n x = y := by
  subst h
  rw [InternalGrading.reverse_piece, neg_neg, InternalGrading.mem_ofGradedObject_piece_iff]

private theorem isHomogeneous_totalD :
    LinearMap.IsHomogeneous (totalD K) (totalGrading K).piece (totalGrading K).piece 1 :=
  LinearMap.isHomogeneous_def.2 fun p y hy ↦ by
    obtain ⟨x, rfl⟩ := (mem_totalGrading_iff K (n := -p) (neg_neg p).symm).1 hy
    rw [totalD_lof K (m := -p - 1) (by omega)]
    exact (mem_totalGrading_iff K (by omega)).2 ⟨_, rfl⟩

private theorem isHomogeneous_totalEps :
    LinearMap.IsHomogeneous (totalEps K) (totalGrading K).piece (totalGrading K).piece (-1) :=
  LinearMap.isHomogeneous_def.2 fun p y hy ↦ by
    obtain ⟨x, rfl⟩ := (mem_totalGrading_iff K (n := -p) (neg_neg p).symm).1 hy
    rw [totalEps_lof K rfl]
    exact zsmul_mem ((mem_totalGrading_iff K (by omega)).2 ⟨_, rfl⟩) _

private theorem totalD_totalD (y : ⨁ n, K.complex.X n) : totalD K (totalD K y) = 0 := by
  have h : totalD K ∘ₗ totalD K = 0 := by
    ext n x : 2
    simp [totalD_lof K (sub_add_cancel _ 1), ← ModuleCat.comp_apply]
  exact LinearMap.congr_fun h y

private theorem totalEps_totalEps (y : ⨁ n, K.complex.X n) : totalEps K (totalEps K y) = 0 := by
  have h : totalEps K ∘ₗ totalEps K = 0 := by
    ext n x : 2
    simp [totalEps_lof K rfl]
  exact LinearMap.congr_fun h y

/-- The sign in `totalEps` turns the anticommutation `b B + B b = 0` into commutation. -/
private theorem totalD_totalEps (y : ⨁ n, K.complex.X n) :
    totalD K (totalEps K y) = totalEps K (totalD K y) := by
  have h : totalD K ∘ₗ totalEps K = totalEps K ∘ₗ totalD K := by
    ext n x : 2
    have := congrArg (fun f ↦ f.hom x) (K.neg_B_comp_d (n - 1) n n (n + 1) (by omega) rfl)
    simp only [Preadditive.neg_comp, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply,
      LinearMap.comp_apply] at this ⊢
    rw [totalEps_lof K rfl, totalD_lof K (sub_add_cancel n 1), map_zsmul_unit, totalD_lof K rfl,
      totalEps_lof K (sub_add_cancel n 1), ← this, Int.negOnePow_sub, Int.negOnePow_one]
    simp
  exact LinearMap.congr_fun h y

/-- The **right DG module of a mixed complex** `K` over the dual numbers. Its underlying module is
the direct sum of the terms of `K`, the term of degree `n` having cohomological degree `-n`, its
differential is `b`, and `x · ε = (-1) ^ |x| B x`. -/
noncomputable def ofMixedComplex : DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R) :=
  ofSqZero (totalGrading K).piece (totalD K) (totalEps K) (isHomogeneous_totalD K) (totalD_totalD K)
    (isHomogeneous_totalEps K) (totalEps_totalEps K) (totalD_totalEps K)

/-- The inclusion of the term of degree `n` of a mixed complex into its DG module. -/
noncomputable def ofMixedComplexIncl (n : ℤ) : K.complex.X n →ₗ[R] ofMixedComplex K :=
  (ofSqZeroEquiv _ _ _ _ _ _ _ _).toLinearMap ∘ₗ DirectSum.lof R ℤ (fun n ↦ K.complex.X n) n

/- The next five lemmas characterize `ofMixedComplex` and `ofMixedComplexIncl`. Their proofs unfold
these two definitions, to `ofSqZero` and to the inclusion of a summand followed by `ofSqZeroEquiv`,
and then apply the lemmas on `ofSqZero`. -/

/-- The inclusion of a term of a mixed complex into its DG module is injective. -/
theorem ofMixedComplexIncl_injective (n : ℤ) : Function.Injective (ofMixedComplexIncl K n) :=
  (ofSqZeroEquiv _ _ _ _ _ _ _ _).injective.comp
    (DirectSum.of_injective (β := fun n ↦ K.complex.X n) n)

/-- Linear maps out of `ofMixedComplex K` agree when they agree on the terms of `K`. -/
theorem ofMixedComplex_linearMap_ext {V : Type*} [AddCommMonoid V] [Module R V]
    {f g : ofMixedComplex K →ₗ[R] V}
    (h : ∀ n, f ∘ₗ ofMixedComplexIncl K n = g ∘ₗ ofMixedComplexIncl K n) : f = g :=
  (LinearEquiv.eq_comp_toLinearMap_iff _ _).1 (DirectSum.linearMap_ext R h)

/-- The elements of cohomological degree `-n` of `ofMixedComplex K` are those of the term of degree
`n` of `K`. -/
theorem mem_ofMixedComplex_grading_neg_iff {n : ℤ} {y : ofMixedComplex K} :
    y ∈ (ofMixedComplex K).grading (-n) ↔ ∃ x, ofMixedComplexIncl K n x = y := by
  obtain ⟨y, rfl⟩ := (ofSqZeroEquiv _ _ _ (isHomogeneous_totalD K) (totalD_totalD K)
    (isHomogeneous_totalEps K) (totalEps_totalEps K) (totalD_totalEps K)).surjective y
  refine (ofSqZeroEquiv_mem_grading_iff _ _ _ _ _ _ _ _).trans ((mem_totalGrading_iff K rfl).trans
    (exists_congr fun x ↦ (LinearEquiv.injective _).eq_iff.symm))

/-- The differential of `ofMixedComplex K` is the differential `b` of `K`. This is not a `simp`
lemma: the degree `m` does not occur in its left-hand side. -/
theorem differential_ofMixedComplexIncl {n m : ℤ} (h : m + 1 = n) (x : K.complex.X n) :
    (ofMixedComplex K).differential (ofMixedComplexIncl K n x) =
      ofMixedComplexIncl K m ((K.complex.d n m).hom x) :=
  (differential_ofSqZeroEquiv _ _ _ _ _ _ _ _ _).trans (congrArg _ (totalD_lof K h x))

/-- The element `ε` acts on `ofMixedComplex K` by `x · ε = (-1) ^ |x| B x`. This is not a `simp`
lemma: the degree `m` does not occur in its left-hand side. -/
theorem op_eps_smul_ofMixedComplexIncl {n m : ℤ} (h : n + 1 = m) (x : K.complex.X n) :
    op (ε : R[ε]) • ofMixedComplexIncl K n x =
      n.negOnePow • ofMixedComplexIncl K m ((K.B n m).hom x) :=
  (op_eps_smul_ofSqZeroEquiv _ _ _ _ _ _ _ _ _).trans
    ((congrArg _ (totalEps_lof K h x)).trans (map_zsmul_unit _ _ _))

/-- The term of degree `n` of a mixed complex, as a homogeneous piece of its DG module. -/
private noncomputable def pieceEquiv (n : ℤ) :
    K.complex.X n ≃ₗ[R] (ofMixedComplex K).grading (-n) :=
  LinearEquiv.ofInjective _ (ofMixedComplexIncl_injective K n) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by ext; rw [LinearMap.mem_range, mem_ofMixedComplex_grading_neg_iff])

private theorem coe_pieceEquiv (n : ℤ) (x : K.complex.X n) :
    (pieceEquiv K n x : ofMixedComplex K) = ofMixedComplexIncl K n x :=
  (rfl)

/-- **The mixed complex of the DG module of a mixed complex `K` is `K`.** -/
noncomputable def toMixedComplexOfMixedComplexIso : (ofMixedComplex K).toMixedComplex ≅ K :=
  Iso.symm <| MixedComplex.isoMk
    (HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ (pieceEquiv K n ≪≫ₗ ((ofMixedComplex K).toMixedComplexXEquiv n).symm).toModuleIso)
      fun i j hij ↦ by
        ext x
        refine ((ofMixedComplex K).toMixedComplexXEquiv j).injective (Subtype.ext ?_)
        simp [toMixedComplexXEquiv_d _ hij, coe_pieceEquiv, differential_ofMixedComplexIncl K hij])
    fun i j ↦ by
      by_cases hij : i + 1 = j
      · ext x
        refine ((ofMixedComplex K).toMixedComplexXEquiv j).injective (Subtype.ext ?_)
        simp [toMixedComplexXEquiv_B _ hij, coe_pieceEquiv, op_eps_smul_ofMixedComplexIncl K hij,
          smul_smul]
      · rw [MixedComplex.shape_B _ i j hij, MixedComplex.shape_B _ i j hij, Limits.comp_zero,
          Limits.zero_comp]

/-- On the terms, the inverse of `toMixedComplexOfMixedComplexIso` is the inclusion into the DG
module. -/
@[simp]
theorem toMixedComplexXEquiv_toMixedComplexOfMixedComplexIso_inv (n : ℤ) (x : K.complex.X n) :
    ((ofMixedComplex K).toMixedComplexXEquiv n
      (((toMixedComplexOfMixedComplexIso K).inv.hom.f n).hom x) : ofMixedComplex K) =
        ofMixedComplexIncl K n x := by
  simp [toMixedComplexOfMixedComplexIso, coe_pieceEquiv]

/-- On the terms, `toMixedComplexOfMixedComplexIso` is inverse to the inclusion into the DG
module. -/
@[simp]
theorem ofMixedComplexIncl_toMixedComplexOfMixedComplexIso_hom (n : ℤ)
    (x : (ofMixedComplex K).toMixedComplex.complex.X n) :
    ofMixedComplexIncl K n (((toMixedComplexOfMixedComplexIso K).hom.hom.f n).hom x) =
      (ofMixedComplex K).toMixedComplexXEquiv n x := by
  rw [← toMixedComplexXEquiv_toMixedComplexOfMixedComplexIso_inv, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← MixedComplex.comp_hom, Iso.hom_inv_id]
  simp

instance : (toMixedComplexFunctor.{u, v} R).EssSurj where
  mem_essImage K := ⟨ofMixedComplex K, ⟨toMixedComplexOfMixedComplexIso K⟩⟩

instance : (toMixedComplexFunctor.{u, v} R).IsEquivalence where

end DGRightModuleCat

namespace MixedComplex

variable (R) in
/-- **Mixed complexes of modules over a commutative ring `R` are right DG modules over the dual
numbers `R[ε]`**, with `ε` in cohomological degree `-1` and zero differential. The functor sends a
DG module `M` to the mixed complex `TauCeti.DGRightModuleCat.toMixedComplex M`, whose operator is
`B x = (-1) ^ |x| x · ε`. -/
-- The body is exposed because the statement of
-- `toMixedComplexMap_dgModuleEquivalenceInverseObjIso_hom` composes the counit with a morphism out
-- of `K`, and compares it with a morphism out of `toMixedComplex`: it typechecks only when the
-- functor of this equivalence unfolds to `toMixedComplexFunctor`.
@[expose]
noncomputable def dgModuleEquivalence :
    DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R) ≌ MixedComplex (ModuleCat.{v} R) :=
  (DGRightModuleCat.toMixedComplexFunctor R).asEquivalence

@[simp]
theorem dgModuleEquivalence_functor :
    (dgModuleEquivalence.{u, v} R).functor = DGRightModuleCat.toMixedComplexFunctor R :=
  (rfl)

/-- The inverse of `dgModuleEquivalence` sends a mixed complex to the direct sum of its terms. -/
noncomputable def dgModuleEquivalenceInverseObjIso (K : MixedComplex (ModuleCat.{v} R)) :
    (dgModuleEquivalence R).inverse.obj K ≅ DGRightModuleCat.ofMixedComplex K :=
  (DGRightModuleCat.toMixedComplexFunctor R).preimageIso
    ((dgModuleEquivalence R).counitIso.app K ≪≫
      (DGRightModuleCat.toMixedComplexOfMixedComplexIso K).symm)

/-- On mixed complexes, `dgModuleEquivalenceInverseObjIso` is the counit of the equivalence followed
by the identification of `K` with the mixed complex of `ofMixedComplex K`. -/
@[simp]
theorem toMixedComplexMap_dgModuleEquivalenceInverseObjIso_hom
    (K : MixedComplex (ModuleCat.{v} R)) :
    DGRightModuleCat.toMixedComplexMap (dgModuleEquivalenceInverseObjIso K).hom =
      (dgModuleEquivalence R).counitIso.hom.app K ≫
        (DGRightModuleCat.toMixedComplexOfMixedComplexIso K).inv :=
  (DGRightModuleCat.toMixedComplexFunctor R).map_preimage _

end MixedComplex

end TauCeti
