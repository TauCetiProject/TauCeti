/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import TauCeti.Algebra.Homology.DG.Module.Right.DualNumber
public import TauCeti.Algebra.Homology.MixedComplex.Basic
import TauCeti.Algebra.DirectSum.HomogeneousExtend

/-!
# The mixed complex of a DG module over the dual numbers

Let `R[ε]` be the differential graded algebra of dual numbers over a commutative ring `R`, with `ε`
in cohomological degree `-1`, that is homological degree `1`, and zero differential
(`TauCeti.isDGAlgebra_dualNumber`). A right DG module `M` over `R[ε]` is a complex with an operator
`x ↦ x · ε` of cohomological degree `-1` which squares to zero and commutes with the differential.
Regraded homologically, and with the operator `B x = (-1) ^ |x| x · ε`, it is a mixed complex
`M.toMixedComplex`: the sign turns commutation with the differential into `b B + B b = 0`.

This file defines the resulting functor from right DG modules over `R[ε]` to mixed complexes of
`R`-modules, and shows that it is fully faithful. It is essentially surjective by
`TauCeti.DGRightModuleCat.toMixedComplexOfMixedComplexIso`, hence an equivalence of categories,
`TauCeti.MixedComplex.dgModuleEquivalence`.

## Main definitions

* `TauCeti.DGRightModuleCat.toMixedComplex`: the mixed complex of a right DG module over `R[ε]`.
* `TauCeti.DGRightModuleCat.toMixedComplexXEquiv`: its term of degree `n` is the homogeneous piece
  of cohomological degree `-n`.
* `TauCeti.DGRightModuleCat.toMixedComplexComplexIso`: its underlying complex is the cochain complex
  of the DG module, regraded homologically.
* `TauCeti.DGRightModuleCat.toMixedComplexFunctor`: the functor to mixed complexes.

## Main results

* `TauCeti.DGRightModuleCat.toMixedComplexXEquiv_d`,
  `TauCeti.DGRightModuleCat.toMixedComplexXEquiv_B`: the operators `b` and `B`.
* `TauCeti.DGRightModuleCat.toMixedComplexMap_surjective`: every morphism of mixed complexes
  between the images is the image of a morphism of DG modules.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §2.2.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open CategoryTheory DualNumber MulOpposite

namespace TauCeti.DGRightModuleCat

universe u v

variable {R : Type u} [CommRing R]

section Obj

variable (M : DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R))

/-- The operator `x ↦ (-1) ^ |x| x · ε` on the homogeneous piece of degree `p`, before restricting
its values to the piece of degree `p - 1`. -/
private noncomputable def signedEps (p : ℤ) : M.toCochainComplex.X p →ₗ[R] M :=
  p.negOnePow •
    (M.epsAction ∘ₗ (M.grading p).subtype ∘ₗ (gradedCochainComplexXEquiv p).toLinearMap)

private theorem signedEps_apply (p : ℤ) (x : M.toCochainComplex.X p) :
    signedEps M p x =
      p.negOnePow • (op (ε : R[ε]) • (gradedCochainComplexXEquiv p x : M)) := by
  simp [signedEps]

private theorem signedEps_mem {i j : ℤ} (hij : i + -1 = j) (x : M.toCochainComplex.X i) :
    signedEps M i x ∈ M.grading j := by
  subst hij
  exact zsmul_mem (M.isHomogeneous_epsAction.map_mem (gradedCochainComplexXEquiv i x).property) _

/-- The sign in `signedEps` makes it anticommute with the differential. -/
private theorem signedEps_d {p q : ℤ} (h : p + 1 = q) (x : M.toCochainComplex.X p) :
    signedEps M q ((M.toCochainComplex.d p q).hom x) = -M.differential (signedEps M p x) := by
  rw [signedEps_apply, signedEps_apply, gradedCochainComplexXEquiv_d_of_add_one_eq h, ← h]
  simp [Int.negOnePow_succ, differential_op_eps_smul]

/-- The **mixed complex of a right DG module over the dual numbers**. Its term of degree `n` is the
piece of cohomological degree `-n`, its differential `b` is the differential of the DG module, and
`B x = (-1) ^ |x| x · ε`. The sign turns the operator `x ↦ x · ε`, which commutes with the
differential, into one which anticommutes with it. -/
noncomputable def toMixedComplex : MixedComplex (ModuleCat.{v} R) where
  complex := M.toCochainComplex.restriction ComplexShape.embeddingDownIntUpInt
  B i j := gradedCochainComplexHomOfMem (signedEps M) (signedEps_mem M) (-i) (-j)
  shape_B i j hij := gradedCochainComplexHomOfMem_eq_zero _ _ (by omega)
  B_B i j l := by
    by_cases hij : i + 1 = j
    · by_cases hjl : j + 1 = l
      · ext x
        refine (gradedCochainComplexXEquiv (-l)).injective (Subtype.ext ?_)
        rw [ModuleCat.hom_comp, LinearMap.comp_apply,
          gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem _ _ (by omega), signedEps_apply,
          gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem _ _ (by omega), signedEps_apply,
          smul_comm (op ε), DualNumber.op_eps_smul_op_eps_smul]
        simp
      · rw [gradedCochainComplexHomOfMem_eq_zero (i := -j) _ _ (by omega)]
        exact Limits.comp_zero
    · rw [gradedCochainComplexHomOfMem_eq_zero (i := -i) _ _ (by omega)]
      exact Limits.zero_comp
  d_B_add_B_d i := by
    ext x
    refine (gradedCochainComplexXEquiv (-i)).injective (Subtype.ext ?_)
    simp only [HomologicalComplex.restriction_d, ComplexShape.embeddingDownIntUpInt_f,
      ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, map_add,
      Submodule.coe_add]
    rw [gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem _ _ (by omega),
      gradedCochainComplexXEquiv_d_of_add_one_eq (by omega),
      gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem _ _ (by omega),
      signedEps_d M (by omega)]
    simp

/-- The term of degree `n` of `M.toMixedComplex` is the homogeneous piece of cohomological degree
`-n` of `M`. -/
noncomputable def toMixedComplexXEquiv (n : ℤ) :
    M.toMixedComplex.complex.X n ≃ₗ[R] M.grading (-n) :=
  gradedCochainComplexXEquiv (-n)

/-- The underlying complex of `M.toMixedComplex` is the cochain complex of `M`, regraded
homologically. -/
noncomputable def toMixedComplexComplexIso : M.toMixedComplex.complex ≅
    M.toCochainComplex.restriction ComplexShape.embeddingDownIntUpInt :=
  Iso.refl _

/-- On the terms, `toMixedComplexComplexIso` is the identity of the homogeneous pieces of `M`.
This is not a `simp` lemma: `simp` first rewrites the terms of the restricted complex in the types
of its left-hand side. -/
theorem gradedCochainComplexXEquiv_toMixedComplexComplexIso_hom (n : ℤ)
    (x : M.toMixedComplex.complex.X n) :
    gradedCochainComplexXEquiv (-n) ((M.toMixedComplexComplexIso.hom.f n).hom x) =
      M.toMixedComplexXEquiv n x :=
  (rfl)

/-- The differential `b` of `M.toMixedComplex` is the differential of `M`. -/
@[simp]
theorem toMixedComplexXEquiv_d {i j : ℤ} (hij : j + 1 = i) (x : M.toMixedComplex.complex.X i) :
    (M.toMixedComplexXEquiv j ((M.toMixedComplex.complex.d i j).hom x) : M) =
      M.differential (M.toMixedComplexXEquiv i x) := by
  have h := congrArg (fun φ ↦ (gradedCochainComplexXEquiv (-j) (φ.hom x) : M))
    (M.toMixedComplexComplexIso.hom.comm i j)
  simp only [HomologicalComplex.restriction_d, ComplexShape.embeddingDownIntUpInt_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [gradedCochainComplexXEquiv_d_of_add_one_eq (by omega)] at h
  simpa only [gradedCochainComplexXEquiv_toMixedComplexComplexIso_hom] using h.symm

/-- The `b`-cycles of `M.toMixedComplex` are the homogeneous cycles of `M`. -/
theorem toMixedComplex_d_eq_zero_iff {i j : ℤ} (hij : j + 1 = i)
    (x : M.toMixedComplex.complex.X i) :
    (M.toMixedComplex.complex.d i j).hom x = 0 ↔
      M.differential (M.toMixedComplexXEquiv i x) = 0 := by
  rw [← M.toMixedComplexXEquiv_d hij, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- The operator `B` of `M.toMixedComplex` is `x ↦ (-1) ^ |x| x · ε`. -/
@[simp]
theorem toMixedComplexXEquiv_B {i j : ℤ} (hij : i + 1 = j) (x : M.toMixedComplex.complex.X i) :
    (M.toMixedComplexXEquiv j ((M.toMixedComplex.B i j).hom x) : M) =
      i.negOnePow • (op (ε : R[ε]) • (M.toMixedComplexXEquiv i x : M)) := by
  rw [← Int.negOnePow_neg i]
  -- This lemma unfolds the definition of `toMixedComplex`, whose operator `B` is the map
  -- `gradedCochainComplexHomOfMem` and whose terms are those of the cochain complex of `M`.
  exact (gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem (signedEps M) (signedEps_mem M)
    (show -i + -1 = -j by omega) x).trans (signedEps_apply M (-i) x)

/-- Linear maps out of a right DG module over the dual numbers agree when they agree on the terms of
its mixed complex. -/
theorem linearMap_ext_toMixedComplex {V : Type*} [AddCommMonoid V] [Module R V] {f g : M →ₗ[R] V}
    (h : ∀ n (x : M.toMixedComplex.complex.X n),
      f (M.toMixedComplexXEquiv n x) = g (M.toMixedComplexXEquiv n x)) : f = g :=
  (InternalGrading.ofDecomposition M.grading).linearMap_ext fun p x hx ↦ by
    rw [InternalGrading.ofDecomposition_piece, ← neg_neg p] at hx
    simpa using h (-p) ((M.toMixedComplexXEquiv (-p)).symm ⟨x, hx⟩)

end Obj

section Functor

variable {M N P : DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R)}

/-- The chain map underlying `toMixedComplexMap`. -/
private noncomputable def toMixedComplexMapHom (f : M ⟶ N) :
    M.toMixedComplex.complex ⟶ N.toMixedComplex.complex :=
  M.toMixedComplexComplexIso.hom ≫
    HomologicalComplex.restrictionMap (toCochainMap f) ComplexShape.embeddingDownIntUpInt ≫
      N.toMixedComplexComplexIso.inv

private theorem toMixedComplexMapHom_comp_toMixedComplexComplexIso_hom (f : M ⟶ N) :
    toMixedComplexMapHom f ≫ N.toMixedComplexComplexIso.hom =
      M.toMixedComplexComplexIso.hom ≫
        HomologicalComplex.restrictionMap (toCochainMap f) ComplexShape.embeddingDownIntUpInt := by
  simp [toMixedComplexMapHom]

private theorem toMixedComplexXEquiv_toMixedComplexMapHom (f : M ⟶ N) (n : ℤ)
    (x : M.toMixedComplex.complex.X n) :
    (N.toMixedComplexXEquiv n (((toMixedComplexMapHom f).f n).hom x) : N) =
      f (M.toMixedComplexXEquiv n x) := by
  have h := congrArg (fun φ ↦ (gradedCochainComplexXEquiv (-n) ((φ.f n).hom x) : N))
    (toMixedComplexMapHom_comp_toMixedComplexComplexIso_hom f)
  simp only [HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f,
    ComplexShape.embeddingDownIntUpInt_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [toCochainMap_f_apply] at h
  simpa only [gradedCochainComplexXEquiv_toMixedComplexComplexIso_hom] using h

/-- The morphism of mixed complexes of a morphism of right DG modules over the dual numbers. -/
noncomputable def toMixedComplexMap (f : M ⟶ N) : M.toMixedComplex ⟶ N.toMixedComplex where
  hom := toMixedComplexMapHom f
  comm_B i j := by
    by_cases hij : i + 1 = j
    · ext x
      refine (N.toMixedComplexXEquiv j).injective (Subtype.ext ?_)
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        toMixedComplexXEquiv_B _ hij, toMixedComplexXEquiv_toMixedComplexMapHom,
        toMixedComplexXEquiv_toMixedComplexMapHom, toMixedComplexXEquiv_B _ hij, map_zsmul_unit,
        map_smul]
    · rw [MixedComplex.shape_B _ i j hij, MixedComplex.shape_B _ i j hij, Limits.comp_zero,
        Limits.zero_comp]

/-- The morphism of mixed complexes of `f` is `f` on each term. -/
@[simp]
theorem toMixedComplexXEquiv_toMixedComplexMap (f : M ⟶ N) (n : ℤ)
    (x : M.toMixedComplex.complex.X n) :
    (N.toMixedComplexXEquiv n (((toMixedComplexMap f).hom.f n).hom x) : N) =
      f (M.toMixedComplexXEquiv n x) :=
  toMixedComplexXEquiv_toMixedComplexMapHom f n x

/-- The identification `toMixedComplexComplexIso` of the underlying complex is natural. -/
@[reassoc]
theorem toMixedComplexMap_hom_comp_toMixedComplexComplexIso_hom (f : M ⟶ N) :
    (toMixedComplexMap f).hom ≫ N.toMixedComplexComplexIso.hom =
      M.toMixedComplexComplexIso.hom ≫
        HomologicalComplex.restrictionMap (toCochainMap f) ComplexShape.embeddingDownIntUpInt := by
  simp only [toMixedComplexMap, toMixedComplexMapHom_comp_toMixedComplexComplexIso_hom]

/-- Morphisms into the mixed complex of a right DG module over the dual numbers agree when their
values agree in the DG module. -/
theorem hom_toMixedComplex_ext {K : MixedComplex (ModuleCat.{v} R)} {φ ψ : K ⟶ N.toMixedComplex}
    (h : ∀ n (x : K.complex.X n), (N.toMixedComplexXEquiv n ((φ.hom.f n).hom x) : N) =
      N.toMixedComplexXEquiv n ((ψ.hom.f n).hom x)) : φ = ψ := by
  ext n x
  exact (N.toMixedComplexXEquiv n).injective (Subtype.ext (h n x))

/-- `toMixedComplexMap` is additive. -/
@[simp]
theorem toMixedComplexMap_add (f g : M ⟶ N) :
    toMixedComplexMap (f + g) = toMixedComplexMap f + toMixedComplexMap g :=
  hom_toMixedComplex_ext fun n x ↦ by simp

/-- The linear map assembled from the components of a morphism of mixed complexes. -/
private noncomputable def totalMap (φ : M.toMixedComplex ⟶ N.toMixedComplex) : M →ₗ[R] N :=
  DirectSum.homogeneousExtend M.grading fun p ↦ (N.grading (- -p)).subtype ∘ₗ
    (N.toMixedComplexXEquiv (-p)).toLinearMap ∘ₗ (φ.hom.f (-p)).hom ∘ₗ
      (M.toMixedComplexXEquiv (-p)).symm.toLinearMap ∘ₗ
        (LinearEquiv.ofEq _ _ (by rw [neg_neg])).toLinearMap

private theorem totalMap_toMixedComplexXEquiv (φ : M.toMixedComplex ⟶ N.toMixedComplex) (n : ℤ)
    (x : M.toMixedComplex.complex.X n) :
    totalMap φ (M.toMixedComplexXEquiv n x) = N.toMixedComplexXEquiv n ((φ.hom.f n).hom x) := by
  have key (m : ℤ) (hm : m = n) (hx : (M.toMixedComplexXEquiv n x : M) ∈ M.grading (-m)) :
      (N.toMixedComplexXEquiv m ((φ.hom.f m).hom ((M.toMixedComplexXEquiv m).symm ⟨_, hx⟩)) : N) =
        N.toMixedComplexXEquiv n ((φ.hom.f n).hom x) := by
    subst hm
    simp
  exact (DirectSum.homogeneousExtend_coe _ _ _).trans (key _ (neg_neg n) _)

/-- Every morphism between the mixed complexes of right DG modules over the dual numbers comes from
a morphism of DG modules: commuting with `B` is commuting with the action of `ε`. -/
theorem toMixedComplexMap_surjective :
    Function.Surjective (toMixedComplexMap : (M ⟶ N) → (M.toMixedComplex ⟶ N.toMixedComplex)) := by
  intro φ
  have hd : N.differential ∘ₗ totalMap φ = totalMap φ ∘ₗ M.differential :=
    M.linearMap_ext_toMixedComplex fun n x ↦ by
      have := congrArg (fun f ↦ (N.toMixedComplexXEquiv (n - 1) (f.hom x) : N))
        (φ.hom.comm n (n - 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
      rw [toMixedComplexXEquiv_d _ (by omega)] at this
      rw [LinearMap.comp_apply, LinearMap.comp_apply, totalMap_toMixedComplexXEquiv, this,
        ← toMixedComplexXEquiv_d (j := n - 1) _ (by omega), totalMap_toMixedComplexXEquiv]
  have he : totalMap φ ∘ₗ M.epsAction = N.epsAction ∘ₗ totalMap φ :=
    M.linearMap_ext_toMixedComplex fun n x ↦ by
      have := congrArg (fun f ↦ n.negOnePow • (N.toMixedComplexXEquiv (n + 1) (f.hom x) : N))
        (φ.comm_B n (n + 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
      rw [toMixedComplexXEquiv_B _ rfl, ← totalMap_toMixedComplexXEquiv φ,
        ← totalMap_toMixedComplexXEquiv φ, toMixedComplexXEquiv_B _ rfl, map_zsmul_unit] at this
      simpa [smul_smul] using this.symm
  let f : M ⟶ N :=
    { toLinearMap := (totalMap φ).ofMapOpEpsSMul fun x ↦ by
        simpa using LinearMap.congr_fun he x
      map_mem' := fun {p x} hx ↦ by
        obtain ⟨n, rfl⟩ : ∃ n, p = -n := ⟨-p, (neg_neg p).symm⟩
        obtain ⟨y, hy⟩ := (M.toMixedComplexXEquiv n).surjective ⟨x, hx⟩
        obtain rfl : (M.toMixedComplexXEquiv n y : M) = x := congrArg Subtype.val hy
        rw [LinearMap.ofMapOpEpsSMul_apply, totalMap_toMixedComplexXEquiv]
        exact Subtype.property _
      map_d' := fun x ↦ by simpa using LinearMap.congr_fun hd x }
  have hf (x : M) : f x = totalMap φ x := LinearMap.ofMapOpEpsSMul_apply _ _ x
  exact ⟨f, hom_toMixedComplex_ext fun n x ↦ by
    rw [toMixedComplexXEquiv_toMixedComplexMap, hf, totalMap_toMixedComplexXEquiv]⟩

variable (R) in
/-- The functor from right DG modules over the dual numbers, with `ε` in cohomological degree `-1`,
to mixed complexes. It is an equivalence of categories; see
`TauCeti.MixedComplex.dgModuleEquivalence`. -/
@[expose, simps]
noncomputable def toMixedComplexFunctor :
    DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R) ⥤ MixedComplex (ModuleCat.{v} R) where
  obj M := M.toMixedComplex
  map f := toMixedComplexMap f
  map_id M := hom_toMixedComplex_ext fun n x ↦ by simp
  map_comp f g := hom_toMixedComplex_ext fun n x ↦ by simp

instance : (toMixedComplexFunctor.{u, v} R).Additive where
  map_add := toMixedComplexMap_add _ _

/-- A morphism of right DG modules over the dual numbers is determined by its values on the terms of
the mixed complex. -/
instance : (toMixedComplexFunctor.{u, v} R).Faithful where
  map_injective {M N} f g h := by
    have key : f.toLinearMap.restrictScalars R = g.toLinearMap.restrictScalars R :=
      M.linearMap_ext_toMixedComplex fun n x ↦ by
        have := congrArg (fun φ : M.toMixedComplex ⟶ N.toMixedComplex ↦
          (N.toMixedComplexXEquiv n ((φ.hom.f n).hom x) : N)) h
        simpa using this
    exact hom_ext fun x ↦ LinearMap.congr_fun key x

/-- Morphisms of mixed complexes between the images are morphisms of right DG modules. -/
instance : (toMixedComplexFunctor.{u, v} R).Full where
  map_surjective := toMixedComplexMap_surjective

end Functor

end TauCeti.DGRightModuleCat
