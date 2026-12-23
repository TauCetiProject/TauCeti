/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.RTensor.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Coefficients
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
of `ℳ` and an element `y` of `N` give the vector `x ↦ f x ⊗ y`. The same holds for each stage `F_p`
of the index filtration (`TauCeti.RowFiniteTwistingCocycle.indexCochainComplexRTensorIso`), and the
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

variable {R M P N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {ℳ : ℤ → Submodule R M} {ind : P → ℤ}

variable (R M P N) in
/-- The vector `x ↦ f x ⊗ y` of a coefficient vector `f` and an element `y` of `N`, as a linear
equivalence. -/
private def coeffTensorEquiv : (P →₀ M) ⊗[R] N ≃ₗ[R] P →₀ (M ⊗[R] N) :=
  open scoped Classical in TensorProduct.finsuppLeft R R M N P

private theorem coeffTensorEquiv_tmul_apply (f : P →₀ M) (y : N) (x : P) :
    coeffTensorEquiv R M P N (f ⊗ₜ y) x = f x ⊗ₜ y := by
  classical exact TensorProduct.finsuppLeft_apply_tmul_apply f y x

private theorem coeffTensorEquiv_single_tmul (x : P) (α : M) (y : N) :
    coeffTensorEquiv R M P N (Finsupp.single x α ⊗ₜ y) = Finsupp.single x (α ⊗ₜ y) := by
  classical
  ext z
  rw [coeffTensorEquiv_tmul_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- Elementary vectors with coefficients in `ℳ ⊗[R] N` are images of vectors with coefficients in
`ℳ`. -/
private theorem single_mem_range_finsuppLeft {S : Submodule R (P →₀ M)} {x : P} {k : ℤ}
    (hS : ∀ α ∈ ℳ k, Finsupp.single x α ∈ S) {t : M ⊗[R] N}
    (ht : t ∈ DirectSum.decomposeTensor ℳ N k) :
    Finsupp.single x t ∈ LinearMap.range
      ((coeffTensorEquiv R M P N).toLinearMap ∘ₗ S.subtype.rTensor N) := by
  refine DirectSum.decomposeTensor_le (C := (LinearMap.range
    ((coeffTensorEquiv R M P N).toLinearMap ∘ₗ S.subtype.rTensor N)).comap (Finsupp.lsingle x))
    (fun α hα y ↦ ?_) ht
  exact ⟨⟨Finsupp.single x α, hS α hα⟩ ⊗ₜ y, coeffTensorEquiv_single_tmul x α y⟩

private theorem rowFiniteTotalGrading_le_range (n : ℤ) :
    rowFiniteTotalGrading (DirectSum.decomposeTensor ℳ N) ind n ≤ LinearMap.range
      ((coeffTensorEquiv R M P N).toLinearMap ∘ₗ
        (rowFiniteTotalGrading ℳ ind n).subtype.rTensor N) := by
  classical
  intro f hf
  rw [mem_rowFiniteTotalGrading_iff] at hf
  rw [← Finsupp.sum_single f]
  refine Submodule.finsuppSum_mem _ _ _ _ fun x _ ↦ single_mem_range_finsuppLeft
    (fun α hα ↦ (mem_rowFiniteTotalGrading_iff _ _).2 fun z ↦ ?_) (hf x)
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hα
  · exact zero_mem _

private theorem rowFiniteIndexGrading_le_range (p n : ℤ) :
    rowFiniteIndexGrading (DirectSum.decomposeTensor ℳ N) ind p n ≤ LinearMap.range
      ((coeffTensorEquiv R M P N).toLinearMap ∘ₗ
        (rowFiniteIndexGrading ℳ ind p n).subtype.rTensor N) := by
  classical
  intro f hf
  obtain ⟨hfp, hf⟩ := mem_rowFiniteIndexGrading_iff.1 hf
  rw [← Finsupp.sum_single f]
  refine Submodule.finsuppSum_mem _ _ _ _ fun x hx ↦ single_mem_range_finsuppLeft
    (fun α hα ↦ mem_rowFiniteIndexGrading_iff.2 ⟨fun z hz ↦ ?_, fun z ↦ ?_⟩) (hf x)
  · exact Finsupp.single_eq_of_ne fun h ↦ hx (hfp x (h ▸ hz))
  · rw [Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hα
    · exact zero_mem _

private theorem injective_rTensor_subtype_rowFiniteIndexGrading [DirectSum.Decomposition ℳ]
    (p n : ℤ) : Function.Injective ((rowFiniteIndexGrading ℳ ind p n).subtype.rTensor N) := by
  obtain ⟨r, hr⟩ := exists_comp_subtype_rowFiniteIndexGrading_eq_id ℳ ind p n
  refine Function.LeftInverse.injective (g := r.rTensor N) fun z ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id,
    LinearMap.id_apply]

private theorem coeffTensorEquiv_tmul_mem_rowFiniteTotalGrading {n : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteTotalGrading ℳ ind n) (y : N) :
    coeffTensorEquiv R M P N (f ⊗ₜ y) ∈
      rowFiniteTotalGrading (DirectSum.decomposeTensor ℳ N) ind n :=
  (mem_rowFiniteTotalGrading_iff _ _).2 fun x ↦ by
    rw [coeffTensorEquiv_tmul_apply]
    exact DirectSum.tmul_mem_decomposeTensor ((mem_rowFiniteTotalGrading_iff _ _).1 hf x) y

private theorem coeffTensorEquiv_tmul_mem_rowFiniteIndexGrading {p n : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteIndexGrading ℳ ind p n) (y : N) :
    coeffTensorEquiv R M P N (f ⊗ₜ y) ∈
      rowFiniteIndexGrading (DirectSum.decomposeTensor ℳ N) ind p n :=
  mem_rowFiniteIndexGrading_iff.2 ⟨fun x hx ↦ by
    rw [coeffTensorEquiv_tmul_apply, (mem_rowFiniteIndexGrading_iff.1 hf).1 x hx,
      TensorProduct.zero_tmul], fun x ↦ by
    rw [coeffTensorEquiv_tmul_apply]
    exact DirectSum.tmul_mem_decomposeTensor ((mem_rowFiniteIndexGrading_iff.1 hf).2 x) y⟩

end Grading

variable {R M P : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ind : P → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}

namespace RowFiniteTwistingCocycle

variable (m : RowFiniteTwistingCocycle 𝒜 dA P ind) (hM : IsDGRightModule hA ℳ dM)

private theorem coefficientDifferential_coeffTensorEquiv_tmul {N : Type u} [AddCommGroup N]
    [Module R N] (f : P →₀ M) (y : N) :
    m.coefficientDifferential (hM.rTensor N) (coeffTensorEquiv R M P N (f ⊗ₜ y)) =
      coeffTensorEquiv R M P N (m.coefficientDifferential hM f ⊗ₜ y) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [TensorProduct.add_tmul, map_add, hf, hg]
  | single x α =>
    induction α using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | add α β hα hβ => simp only [Finsupp.single_add, TensorProduct.add_tmul, map_add, hα, hβ]
    | @homogeneous q α =>
      rw [coeffTensorEquiv_single_tmul,
        m.coefficientDifferential_single _ x (DirectSum.tmul_mem_decomposeTensor α.property y),
        m.coefficientDifferential_single hM x α.property, TensorProduct.add_tmul, map_add,
        LinearMap.rTensor_tmul, coeffTensorEquiv_single_tmul, Units.smul_def, Units.smul_def,
        ← TensorProduct.smul_tmul', map_zsmul, Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul,
        map_sum]
      simp only [coeffTensorEquiv_single_tmul, TensorProduct.smul_tmul']

section Iso

variable (N : ModuleCat.{u} R)

private def coefficientTensorHom :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj (m.coefficientCochainComplex hM) ⟶
      m.coefficientCochainComplex (hM.rTensor N) :=
  gradedCochainComplexTensorHom (coeffTensorEquiv R M P N).toLinearMap
    (fun _ _ hf y ↦ coeffTensorEquiv_tmul_mem_rowFiniteTotalGrading hf y)
    fun _ f _ y ↦ (m.coefficientDifferential_coeffTensorEquiv_tmul hM f y).symm

private instance : IsIso (m.coefficientTensorHom hM N) :=
  isIso_gradedCochainComplexTensorHom
    (fun n ↦ (coeffTensorEquiv R M P N).injective.comp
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
theorem coefficientCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply (n : ℤ)
    (f : (m.coefficientCochainComplex hM).X n) (y : N) (x : P) :
    (m.coefficientCochainComplexXEquiv (hM.rTensor N) n
      (((m.coefficientCochainComplexRTensorIso hM N).hom.f n).hom (f ⊗ₜ[R] y)) :
        P →₀ M ⊗[R] N) x =
      (m.coefficientCochainComplexXEquiv hM n f : P →₀ M) x ⊗ₜ y :=
  (congrArg (fun g : P →₀ M ⊗[R] N ↦ g x)
    (gradedCochainComplexXEquiv_gradedCochainComplexTensorHom_f_tmul
      (hφ := fun _ _ hf y ↦ coeffTensorEquiv_tmul_mem_rowFiniteTotalGrading hf y)
      (hd := fun _ f _ y ↦ (m.coefficientDifferential_coeffTensorEquiv_tmul hM f y).symm)
      n f y)).trans
      (coeffTensorEquiv_tmul_apply _ y x)

variable (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0)

private def indexTensorHom (p : ℤ) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj (m.indexCochainComplex hM hm p) ⟶
      m.indexCochainComplex (hM.rTensor N) hm p :=
  gradedCochainComplexTensorHom (coeffTensorEquiv R M P N).toLinearMap
    (fun _ _ hf y ↦ coeffTensorEquiv_tmul_mem_rowFiniteIndexGrading hf y)
    fun _ f _ y ↦ (m.coefficientDifferential_coeffTensorEquiv_tmul hM f y).symm

private instance (p : ℤ) : IsIso (m.indexTensorHom hM N hm p) :=
  isIso_gradedCochainComplexTensorHom
    (fun n ↦ (coeffTensorEquiv R M P N).injective.comp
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
theorem indexCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply (p n : ℤ)
    (f : (m.indexCochainComplex hM hm p).X n) (y : N) (x : P) :
    (m.indexCochainComplexXEquiv (hM.rTensor N) hm p n
      (((m.indexCochainComplexRTensorIso hM N hm p).hom.f n).hom (f ⊗ₜ[R] y)) :
        P →₀ M ⊗[R] N) x =
      (m.indexCochainComplexXEquiv hM hm p n f : P →₀ M) x ⊗ₜ y :=
  (congrArg (fun g : P →₀ M ⊗[R] N ↦ g x)
    (gradedCochainComplexXEquiv_gradedCochainComplexTensorHom_f_tmul
      (hφ := fun _ _ hf y ↦ coeffTensorEquiv_tmul_mem_rowFiniteIndexGrading hf y)
      (hd := fun _ f _ y ↦ (m.coefficientDifferential_coeffTensorEquiv_tmul hM f y).symm)
      n f y)).trans
      (coeffTensorEquiv_tmul_apply _ y x)

/-- The identifications of the twisted complex with coefficients in `ℳ ⊗[R] N` and of the stages of
its index filtration are compatible with the inclusions of the stages. -/
@[reassoc]
theorem map_indexCochainComplexι_comp_rTensorIso_hom (p : ℤ) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).map (m.indexCochainComplexι hM hm p) ≫
        (m.coefficientCochainComplexRTensorIso hM N).hom =
      (m.indexCochainComplexRTensorIso hM N hm p).hom ≫
        m.indexCochainComplexι (hM.rTensor N) hm p := by
  refine tensorRight_gradedCochainComplex_hom_ext fun n f y ↦ Finsupp.ext fun x ↦ ?_
  refine (m.coefficientCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply hM N n
    (((m.indexCochainComplexι hM hm p).f n).hom f) y x).trans ?_
  rw [m.indexCochainComplexι_apply]
  refine (m.indexCochainComplexXEquiv_rTensorIso_hom_f_tmul_apply hM N hm p n f y x).symm.trans ?_
  exact congrArg (fun g : P →₀ M ⊗[R] N ↦ g x) (m.indexCochainComplexι_apply (hM.rTensor N) hm p n
    (((m.indexCochainComplexRTensorIso hM N hm p).hom.f n).hom (f ⊗ₜ[R] y))).symm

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
  refine tensorRight_gradedCochainComplex_hom_ext fun n g y ↦ Finsupp.ext fun x ↦ ?_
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
