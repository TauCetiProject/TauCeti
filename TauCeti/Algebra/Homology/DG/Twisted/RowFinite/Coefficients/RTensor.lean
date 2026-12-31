/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.RTensor.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Filtration
public import TauCeti.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.Algebra.Homology.GradedCochainComplex.Tensor
-- The coefficient complex and its filtration stages are graded cochain complexes; the cochain
-- maps of this file are built on that description, which stays hidden from consumers.
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Filtration

/-!
# Twisted complexes with coefficients in a tensor product

Let `m` be a row-finite twisting cocycle over a differential graded algebra `(𝒜, d)` over a
commutative ring `R`, let `ℳ` be a DG right module and `N` an `R`-module. The twisted complex of `m`
with coefficients in the DG right module `ℳ ⊗[R] N` (`TauCeti.IsDGRightModule.rTensor`) is the
termwise tensor product with `N` of the twisted complex with coefficients in `ℳ`
(`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexRTensorIso`): a coefficient vector `f`
of `ℳ` and an element `y` of `N` give the vector `x ↦ f x ⊗ y`. If `m` is one-sided, meaning that
`m x y = 0` whenever `ind x ≤ ind y`, the stages `F_p` of the index filtration are subcomplexes.
The same identification then holds for each stage
(`TauCeti.RowFiniteTwistingCocycle.indexCochainComplexRTensorIso`), and the
two identifications are compatible with the inclusion of `F_p`
(`TauCeti.RowFiniteTwistingCocycle.map_indexCochainComplexι_comp_rTensorIso_hom`). No flatness of
`N` is needed, since `F_p` is a direct summand of the twisted complex in each degree.

The identification is natural in `ℳ` and in `N`
(`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexRTensorIso_hom_naturality`).

## Main definitions

* `TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexRTensorIso`: the twisted complex with
  coefficients in `ℳ ⊗[R] N`.
* `TauCeti.RowFiniteTwistingCocycle.indexCochainComplexRTensorIso`: the stages of its index
  filtration.

## Main results

* `TauCeti.RowFiniteTwistingCocycle.map_indexCochainComplexι_comp_rTensorIso_hom`: the
  identifications are compatible with the inclusions of the stages.
* `TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexRTensorIso_hom_naturality`: the
  identification is natural in the coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MulOpposite
open scoped TensorProduct

namespace TauCeti

universe u uA

section Grading

variable {R M P N : Type u} [DecidableEq P] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N]
  [Module R N] {ℳ : ℤ → Submodule R M} {ind : P → ℤ}

/-- Elementary vectors with coefficients in `ℳ ⊗[R] N` are images of vectors with coefficients in
`ℳ`. -/
private theorem single_mem_range_finsuppLeft {S : Submodule R (P →₀ M)} {x : P} {k : ℤ}
    (hS : ∀ α ∈ ℳ k, Finsupp.single x α ∈ S) {t : M ⊗[R] N}
    (ht : t ∈ DirectSum.decomposeTensor ℳ N k) :
    Finsupp.single x t ∈ LinearMap.range
      ((TensorProduct.finsuppLeft R R M N P).toLinearMap ∘ₗ S.subtype.rTensor N) := by
  refine DirectSum.decomposeTensor_le (C := (LinearMap.range
    ((TensorProduct.finsuppLeft R R M N P).toLinearMap ∘ₗ S.subtype.rTensor N)).comap
      (Finsupp.lsingle x))
    (fun α hα y ↦ ?_) ht
  exact ⟨⟨Finsupp.single x α, hS α hα⟩ ⊗ₜ y, TensorProduct.finsuppLeft_single_tmul R R M N P x α y⟩

private theorem mem_range_finsuppLeft_of_single {S : Submodule R (P →₀ M)} {n : ℤ}
    {f : P →₀ M ⊗[R] N} (hf : ∀ x, f x ∈ DirectSum.decomposeTensor ℳ N (n + ind x))
    (hS : ∀ x, f x ≠ 0 → ∀ α ∈ ℳ (n + ind x), Finsupp.single x α ∈ S) :
    f ∈ LinearMap.range ((TensorProduct.finsuppLeft R R M N P).toLinearMap ∘ₗ
      S.subtype.rTensor N) := by
  rw [← Finsupp.sum_single f]
  exact Submodule.finsuppSum_mem _ _ _ _ fun x hx ↦ single_mem_range_finsuppLeft (hS x hx) (hf x)

private theorem rowFiniteTotalGrading_le_range (n : ℤ) :
    rowFiniteTotalGrading (DirectSum.decomposeTensor ℳ N) ind n ≤ LinearMap.range
      ((TensorProduct.finsuppLeft R R M N P).toLinearMap ∘ₗ
        (rowFiniteTotalGrading ℳ ind n).subtype.rTensor N) := by
  classical
  intro f hf
  rw [mem_rowFiniteTotalGrading_iff] at hf
  exact mem_range_finsuppLeft_of_single hf fun _ _ _ hα ↦
    single_mem_rowFiniteTotalGrading ℳ ind hα

private theorem rowFiniteIndexGrading_le_range (p n : ℤ) :
    rowFiniteIndexGrading (DirectSum.decomposeTensor ℳ N) ind p n ≤ LinearMap.range
      ((TensorProduct.finsuppLeft R R M N P).toLinearMap ∘ₗ
        (rowFiniteIndexGrading ℳ ind p n).subtype.rTensor N) := by
  classical
  intro f hf
  obtain ⟨hfp, hf⟩ := mem_rowFiniteIndexGrading_iff.1 hf
  refine mem_range_finsuppLeft_of_single hf fun x hx α hα ↦
    mem_rowFiniteIndexGrading_iff.2 ⟨fun z hz ↦ ?_,
      (mem_rowFiniteTotalGrading_iff _ _).1 (single_mem_rowFiniteTotalGrading ℳ ind hα)⟩
  exact Finsupp.single_eq_of_ne fun h ↦ hx (hfp x (h ▸ hz))

omit [DecidableEq P] in
private theorem injective_rTensor_subtype_rowFiniteIndexGrading [DirectSum.Decomposition ℳ]
    (p n : ℤ) : Function.Injective ((rowFiniteIndexGrading ℳ ind p n).subtype.rTensor N) := by
  obtain ⟨r, hr⟩ := exists_comp_subtype_rowFiniteIndexGrading_eq_id ℳ ind p n
  exact LinearMap.injective_of_comp_eq_id _ (r.rTensor N)
    (by rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id])

private theorem finsuppLeft_tmul_mem_rowFiniteTotalGrading {n : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteTotalGrading ℳ ind n) (y : N) :
    TensorProduct.finsuppLeft R R M N P (f ⊗ₜ y) ∈
      rowFiniteTotalGrading (DirectSum.decomposeTensor ℳ N) ind n :=
  (mem_rowFiniteTotalGrading_iff _ _).2 fun x ↦ by
    rw [TensorProduct.finsuppLeft_apply_tmul_apply]
    exact DirectSum.tmul_mem_decomposeTensor ((mem_rowFiniteTotalGrading_iff _ _).1 hf x) y

private theorem finsuppLeft_tmul_mem_rowFiniteIndexGrading {p n : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteIndexGrading ℳ ind p n) (y : N) :
    TensorProduct.finsuppLeft R R M N P (f ⊗ₜ y) ∈
      rowFiniteIndexGrading (DirectSum.decomposeTensor ℳ N) ind p n :=
  mem_rowFiniteIndexGrading_iff.2 ⟨fun x hx ↦ by
    rw [TensorProduct.finsuppLeft_apply_tmul_apply, (mem_rowFiniteIndexGrading_iff.1 hf).1 x hx,
      TensorProduct.zero_tmul], (mem_rowFiniteTotalGrading_iff _ _).1
      (finsuppLeft_tmul_mem_rowFiniteTotalGrading
        (rowFiniteIndexGrading_le_rowFiniteTotalGrading p n hf) y)⟩

end Grading

variable {R M P : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ind : P → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}

namespace RowFiniteTwistingCocycle

variable (m : RowFiniteTwistingCocycle 𝒜 dA P ind) (hM : IsDGRightModule hA ℳ dM)

private theorem coefficientDifferential_finsuppLeft_tmul [DecidableEq P] {N : Type u}
    [AddCommGroup N]
    [Module R N] (f : P →₀ M) (y : N) :
    m.coefficientDifferential (hM.rTensor N) (TensorProduct.finsuppLeft R R M N P (f ⊗ₜ y)) =
      TensorProduct.finsuppLeft R R M N P (m.coefficientDifferential hM f ⊗ₜ y) := by
  let ι : DGRightModuleHom hM (hM.rTensor N) :=
    { toLinearMap := (TensorProduct.AlgebraTensorModule.mk R Aᵐᵒᵖ M N).flip y
      map_mem' := fun hx ↦ DirectSum.tmul_mem_decomposeTensor hx y
      map_d' := fun x ↦ LinearMap.rTensor_tmul N dM y x }
  have hι (g : P →₀ M) :
      TensorProduct.finsuppLeft R R M N P (g ⊗ₜ y) =
        Finsupp.mapRange.linearMap (ι.toLinearMap.restrictScalars R) g := by
    ext x
    rw [TensorProduct.finsuppLeft_apply_tmul_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_apply]
    -- The restricted scalar map of the flipped tensor constructor evaluates by definition.
    rfl
  rw [hι, hι]
  exact m.coefficientDifferential_mapRange hM (hM.rTensor N) ι f

section Iso

variable (N : ModuleCat.{u} R)

private def coefficientTensorHom :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj (m.coefficientCochainComplex hM) ⟶
      m.coefficientCochainComplex (hM.rTensor N) := by
  classical
  exact gradedCochainComplexTensorHom (TensorProduct.finsuppLeft R R M N P).toLinearMap
      (fun _ _ hf y ↦ finsuppLeft_tmul_mem_rowFiniteTotalGrading hf y)
      fun _ f _ y ↦ (m.coefficientDifferential_finsuppLeft_tmul hM f y).symm

private instance : IsIso (m.coefficientTensorHom hM N) := by
  classical
  exact isIso_gradedCochainComplexTensorHom
      (fun n ↦ (TensorProduct.finsuppLeft R R M N P).injective.comp
        (DirectSum.subtype_rTensor_injective (rowFiniteTotalGrading ℳ ind) N n))
      rowFiniteTotalGrading_le_range

/-- **The twisted complex with coefficients in `ℳ ⊗[R] N`** is the termwise tensor product with `N`
of the twisted complex with coefficients in the DG right module `ℳ`: the coefficient vector `f` of
`ℳ` and the element `y` of `N` correspond to the vector `x ↦ f x ⊗ y`. -/
def coefficientCochainComplexRTensorIso :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj (m.coefficientCochainComplex hM) ≅
      m.coefficientCochainComplex (hM.rTensor N) :=
  asIso (m.coefficientTensorHom hM N)

/-- The value of `TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexRTensorIso` on a pure
tensor. -/
-- No `@[simp]`: `simpNF` reduces the tensor source via `mapHomologicalComplex_obj_X`,
-- `flip_obj_obj` and `curriedTensor_obj_obj` before this rule can match.
theorem coefficientCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply (n : ℤ)
    (f : (m.coefficientCochainComplex hM).X n) (y : N) (x : P) :
    (m.coefficientCochainComplexXEquiv (hM.rTensor N) n
      (((m.coefficientCochainComplexRTensorIso hM N).hom.f n).hom (f ⊗ₜ[R] y)) :
        P →₀ M ⊗[R] N) x =
      (m.coefficientCochainComplexXEquiv hM n f : P →₀ M) x ⊗ₜ y := by
  classical
  exact (congrArg (fun g : P →₀ M ⊗[R] N ↦ g x)
      (gradedCochainComplexXEquiv_gradedCochainComplexTensorHom_f_tmul
        (hφ := fun _ _ hf y ↦ finsuppLeft_tmul_mem_rowFiniteTotalGrading hf y)
        (hd := fun _ f _ y ↦ (m.coefficientDifferential_finsuppLeft_tmul hM f y).symm)
        n f y)).trans
        (TensorProduct.finsuppLeft_apply_tmul_apply _ y x)

variable (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0)

private def indexTensorHom (p : ℤ) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj (m.indexCochainComplex hM hm p) ⟶
      m.indexCochainComplex (hM.rTensor N) hm p := by
  classical
  exact gradedCochainComplexTensorHom (TensorProduct.finsuppLeft R R M N P).toLinearMap
      (fun _ _ hf y ↦ finsuppLeft_tmul_mem_rowFiniteIndexGrading hf y)
      fun _ f _ y ↦ (m.coefficientDifferential_finsuppLeft_tmul hM f y).symm

private instance (p : ℤ) : IsIso (m.indexTensorHom hM N hm p) := by
  classical
  exact isIso_gradedCochainComplexTensorHom
      (fun n ↦ (TensorProduct.finsuppLeft R R M N P).injective.comp
        (injective_rTensor_subtype_rowFiniteIndexGrading p n))
      (rowFiniteIndexGrading_le_range p)

/-- **The index filtration of the twisted complex with coefficients in `ℳ ⊗[R] N`**: its stage `F_p`
is the termwise tensor product with `N` of the stage `F_p` for the coefficients `ℳ`. -/
def indexCochainComplexRTensorIso (p : ℤ) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj (m.indexCochainComplex hM hm p) ≅
      m.indexCochainComplex (hM.rTensor N) hm p :=
  asIso (m.indexTensorHom hM N hm p)

/-- The value of `TauCeti.RowFiniteTwistingCocycle.indexCochainComplexRTensorIso` on a pure
tensor. -/
-- No `@[simp]`: `simpNF` reduces the tensor source via `mapHomologicalComplex_obj_X`,
-- `flip_obj_obj` and `curriedTensor_obj_obj` before this rule can match.
theorem indexCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply (p n : ℤ)
    (f : (m.indexCochainComplex hM hm p).X n) (y : N) (x : P) :
    (m.indexCochainComplexXEquiv (hM.rTensor N) hm p n
      (((m.indexCochainComplexRTensorIso hM N hm p).hom.f n).hom (f ⊗ₜ[R] y)) :
        P →₀ M ⊗[R] N) x =
      (m.indexCochainComplexXEquiv hM hm p n f : P →₀ M) x ⊗ₜ y := by
  classical
  exact (congrArg (fun g : P →₀ M ⊗[R] N ↦ g x)
      (gradedCochainComplexXEquiv_gradedCochainComplexTensorHom_f_tmul
        (hφ := fun _ _ hf y ↦ finsuppLeft_tmul_mem_rowFiniteIndexGrading hf y)
        (hd := fun _ f _ y ↦ (m.coefficientDifferential_finsuppLeft_tmul hM f y).symm)
        n f y)).trans
        (TensorProduct.finsuppLeft_apply_tmul_apply _ y x)

private theorem tensorRight_coefficientCochainComplex_hom_ext
    {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {f g : ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj K ⟶ m.coefficientCochainComplex hM}
    (h : ∀ n (x : K.X n) (y : N),
      (m.coefficientCochainComplexXEquiv hM n ((f.f n).hom (x ⊗ₜ[R] y)) : P →₀ M) =
        m.coefficientCochainComplexXEquiv hM n ((g.f n).hom (x ⊗ₜ[R] y))) : f = g :=
  tensorRight_gradedCochainComplex_hom_ext h

/-- The identifications of the twisted complex with coefficients in `ℳ ⊗[R] N` and of the stages of
its index filtration are compatible with the inclusions of the stages. -/
@[reassoc]
theorem map_indexCochainComplexι_comp_rTensorIso_hom (p : ℤ) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).map (m.indexCochainComplexι hM hm p) ≫
        (m.coefficientCochainComplexRTensorIso hM N).hom =
      (m.indexCochainComplexRTensorIso hM N hm p).hom ≫
        m.indexCochainComplexι (hM.rTensor N) hm p := by
  refine m.tensorRight_coefficientCochainComplex_hom_ext _ _ fun n f y ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp]
  simp only [LinearMap.comp_apply, tensorRight_mapHomologicalComplex_map_f_tmul]
  refine Finsupp.ext fun x ↦ ?_
  refine (m.coefficientCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply hM N n
    (((m.indexCochainComplexι hM hm p).f n).hom f) y x).trans ?_
  rw [m.indexCochainComplexι_apply]
  refine (m.indexCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply hM N hm p n f y x).symm.trans ?_
  exact congrArg (fun g : P →₀ M ⊗[R] N ↦ g x) (m.indexCochainComplexι_apply (hM.rTensor N) hm p n
    (((m.indexCochainComplexRTensorIso hM N hm p).hom.f n).hom (f ⊗ₜ[R] y))).symm

/-- The tensor comparison commutes with transition maps of the index filtration. -/
@[reassoc]
theorem map_indexCochainComplexMap_comp_rTensorIso_hom {p q : ℤ} (hpq : p ≤ q) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).map (m.indexCochainComplexMap hM hm hpq) ≫
        (m.indexCochainComplexRTensorIso hM N hm q).hom =
      (m.indexCochainComplexRTensorIso hM N hm p).hom ≫
        m.indexCochainComplexMap (hM.rTensor N) hm hpq := by
  rw [← cancel_mono (m.indexCochainComplexι (hM.rTensor N) hm q), Category.assoc,
    ← map_indexCochainComplexι_comp_rTensorIso_hom, ← Category.assoc, ← Functor.map_comp,
    indexCochainComplexMap_ι, Category.assoc, indexCochainComplexMap_ι,
    map_indexCochainComplexι_comp_rTensorIso_hom]

end Iso

section Naturality

variable {M' : Type u} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M']
  {ℳ' : ℤ → Submodule R M'} [DirectSum.Decomposition ℳ']
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ']
  {dM' : M' →ₗ[R] M'} (hM' : IsDGRightModule hA ℳ' dM') {N N' : ModuleCat.{u} R}

/-- **Naturality in the coefficients.** For a morphism `f : ℳ ⟶ ℳ'` of DG right modules and a linear
map `ψ : N ⟶ N'`, the map of twisted complexes induced by `f ⊗ ψ` is the tensor product with `ψ` of
the map induced by `f`. -/
@[reassoc]
theorem coefficientCochainComplexRTensorIso_hom_naturality (f : DGRightModuleHom hM hM')
    (ψ : N ⟶ N') :
    (m.coefficientCochainComplexRTensorIso hM N).hom ≫
        m.coefficientCochainComplexMap (hM.rTensor N) (hM'.rTensor N') (f.rTensorMap ψ.hom) =
      ((tensorRight N).mapHomologicalComplex (.up ℤ)).map
          (m.coefficientCochainComplexMap hM hM' f) ≫
        (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.up ℤ)).app _ ≫
          (m.coefficientCochainComplexRTensorIso hM' N').hom := by
  refine m.tensorRight_coefficientCochainComplex_hom_ext _ _ fun n g y ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp]
  simp only [LinearMap.comp_apply, tensorRight_mapHomologicalComplex_map_f_tmul,
    mapHomologicalComplex_tensorRight_app_f_tmul]
  refine Finsupp.ext fun x ↦ ?_
  refine Eq.trans ?_ (m.coefficientCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply hM' N' n
    (((m.coefficientCochainComplexMap hM hM' f).f n).hom g) (ψ.hom y) x).symm
  have h := m.coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply
    (hM.rTensor N) (hM'.rTensor N') (f.rTensorMap ψ.hom) n
      (((m.coefficientCochainComplexRTensorIso hM N).hom.f n).hom (g ⊗ₜ[R] y))
  refine (congrArg (fun g : P →₀ M' ⊗[R] N' ↦ g x) h).trans ?_
  rw [m.coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply]
  refine (congrArg (f.rTensorMap ψ.hom)
    (m.coefficientCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply hM N n g y x)).trans ?_
  exact f.rTensorMap_tmul ψ.hom _ y

end Naturality

end RowFiniteTwistingCocycle

end TauCeti
