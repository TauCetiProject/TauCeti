/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.GradedObject
public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Grading.Basic
public import TauCeti.Algebra.Module.GradedModule.Opposite
import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp

/-!
# Bigraded `Tor` of graded modules

Let `A` be a graded algebra over a commutative ring `k`, and let `K` be a right `A`-module
concentrated in degree zero: the homogeneous elements of nonzero degree act on it by zero. For a
graded left `A`-module `M`, the tensor product `K ⊗_A M` is graded by the degree in `M`, and the
derived functors of `K ⊗_A -` on graded modules give the bigraded groups `Tor_{s,t}^A(K, M)`, the
degree-`t` piece of the `s`-th derived functor. This file compares them with the groups `Tor_s^A`
of the underlying modules: forgetting the internal grading of `Tor_s` gives `Tor_s` of the
underlying module (`TauCeti.GradedModuleCat.gradedTorCompToModuleCatIso`). Consequently, a graded
map induces isomorphisms `Tor_{s,t}^A(K, L) ≅ Tor_{s,t}^A(K, M)` for all `t` if and only if it
induces an isomorphism `Tor_s^A(K, L) ≅ Tor_s^A(K, M)` of ungraded modules
(`TauCeti.GradedModuleCat.isIso_gradedTor_map_iff`).

The main example is `K = 𝔽_p` over the mod `p` Steenrod algebra, where `Tor_{s,t}` is the
`E₂`-term of the Adams spectral sequence in homology.

## Main definitions

* `TauCeti.GradedModuleCat.gradedTensor`: the functor `K ⊗_A -` from graded `A`-modules to
  graded `k`-modules.
* `TauCeti.GradedModuleCat.gradedTor`: its left derived functors, the bigraded `Tor`.

## Main results

* `TauCeti.GradedModuleCat.gradedTorCompToModuleCatIso`: forgetting the internal grading of the
  bigraded `Tor` gives `Tor` of the underlying modules.
* `TauCeti.GradedModuleCat.isIso_gradedTor_map_iff`: a graded map induces an isomorphism on the
  bigraded `Tor_s` if and only if it does so on `Tor_s` of the underlying modules.
* `TauCeti.GradedModuleCat.forall_isIso_toGradedObjectFunctor_map_gradedTor_map_iff`: the same
  holds in each internal degree `t`.

## Implementation notes

As `K` lies in degree zero, the internal grading of `K ⊗_A M` is the total-degree grading of the
balanced tensor product (`TauCeti.BalancedTensorProduct.grading`), with `K` trivially graded. The
comparison with the ungraded groups holds because forgetting the grading is exact and carries
projective graded modules to projective modules
(`TauCeti.GradedModuleCat.preservesProjectiveObjects_toModuleCat`), so that it carries projective
resolutions to projective resolutions.

The bimodule action `TauCeti.GradedModuleCat.bimoduleModuleTensor` would also give `K ⊗_A M`, but
it needs `K` as a graded module over an enveloping algebra. Here `K` is an object of
`ModuleCat Aᵐᵒᵖ`, as in `TauCeti.BalancedTor`, so that the underlying module of `K ⊗_A M` is the
value of `TauCeti.BalancedTensorProduct.functor`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 2.7.2, p. 58, for `Tor` as the
  derived functor of the tensor product.
* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Section 1, for the bigraded groups `Tor_{s,t}`.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite

universe v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (K : ModuleCat.{max uA v} Aᵐᵒᵖ)
  (hK : ∀ i ≠ 0, ∀ a ∈ 𝒜 i, ∀ x : K, op a • x = 0)

attribute [local instance] BalancedTensorProduct.moduleRight
  BalancedTensorProduct.isScalarTower_moduleRight

include hK in
/-- A right `A`-module on which the homogeneous elements of nonzero degree act by zero is a graded
right module when placed in degree zero. Here `k` acts on `K` through `A`. -/
theorem gradedSMul_trivialGrading_of_smul_eq_zero :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (InternalGrading.ofDecomposition (trivialGrading k K)).piece where
  smul_mem {i j} a x ha hx := by
    simp only [InternalGrading.ofDecomposition_piece, mem_trivialGrading_iff] at hx ⊢
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece] at ha
    rcases hx with rfl | rfl
    · by_cases hi : i = 0
      · exact Or.inl (by simp [hi])
      · exact Or.inr (by simpa using hK i hi _ ha x)
    · exact Or.inr (smul_zero a)

/-- The balanced tensor product `K ⊗_A M` of `K` and a graded module `M`, graded by the degree
in `M`. -/
abbrev gradedTensorObj (M : GradedModuleCat.{max uA v} 𝒜) :
    GradedModuleCat.{max uA v} (trivialGrading k k) :=
  haveI := gradedSMul_trivialGrading_of_smul_eq_zero K hK
  ofInternalGrading (BalancedTensorProduct.grading (𝒜 := 𝒜)
    (InternalGrading.ofDecomposition (trivialGrading k K)) M.grading)

/-- The map `K ⊗_A M ⟶ K ⊗_A N` induced by a graded map `M ⟶ N`. -/
def gradedTensorMap {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) :
    gradedTensorObj K hK M ⟶ gradedTensorObj K hK N :=
  haveI := gradedSMul_trivialGrading_of_smul_eq_zero K hK
  ofHom (BalancedTensorProduct.map LinearMap.id (f.hom.restrictScalars k) (fun _ _ ↦ rfl)
      fun a m ↦ f.hom.map_smul a m) <| by
    simpa using BalancedTensorProduct.isHomogeneous_map (𝒜 := 𝒜)
      (InternalGrading.ofDecomposition (trivialGrading k K)) M.grading
      (InternalGrading.ofDecomposition (trivialGrading k K)) N.grading LinearMap.id
      (f.hom.restrictScalars k) (fun _ _ ↦ rfl) (fun a m ↦ f.hom.map_smul a m) (r := 0) (s := 0)
      (LinearMap.isHomogeneous_id _)
      (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by simpa using map_mem f hx)

/-- The map induced by `f` sends `x ⊗ m` to `x ⊗ f m`. -/
@[simp]
theorem gradedTensorMap_tmul {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) (x : K)
    (m : M) :
    (gradedTensorMap K hK f).hom (BalancedTensorProduct.tmul k A x m) =
      BalancedTensorProduct.tmul k A x (f.hom m) :=
  BalancedTensorProduct.map_tmul _ _ _ _ x m

/-- **The graded tensor product `K ⊗_A -`.** For a right `A`-module `K` concentrated in degree
zero, the functor sending a graded `A`-module `M` to `K ⊗_A M`, graded by the degree in `M`. -/
def gradedTensor :
    GradedModuleCat.{max uA v} 𝒜 ⥤ GradedModuleCat.{max uA v} (trivialGrading k k) where
  obj := gradedTensorObj K hK
  map := gradedTensorMap K hK
  map_id _ := hom_ext <| BalancedTensorProduct.hom_ext fun x m ↦ gradedTensorMap_tmul K hK _ x m
  map_comp f g := hom_ext <| BalancedTensorProduct.hom_ext fun x m ↦
    (gradedTensorMap_tmul K hK (f ≫ g) x m).trans <|
      ((congrArg (gradedTensorMap K hK g).hom (gradedTensorMap_tmul K hK f x m)).trans
        (gradedTensorMap_tmul K hK g x _)).symm

instance : (gradedTensor K hK).Additive where
  map_add {_ _ f g} := hom_ext <| BalancedTensorProduct.hom_ext fun x m ↦
    (gradedTensorMap_tmul K hK (f + g) x m).trans <|
      (BalancedTensorProduct.tmul_add k A x (f.hom m) (g.hom m)).trans <|
        congrArg₂ (· + ·) (gradedTensorMap_tmul K hK f x m).symm
          (gradedTensorMap_tmul K hK g x m).symm

/-- **The bigraded `Tor`.** For a right `A`-module `K` concentrated in degree zero, the `n`-th left
derived functor of `K ⊗_A -` on graded `A`-modules. Its degree-`t` piece at `M` is
`Tor_{n,t}^A(K, M)`. -/
def gradedTor (n : ℕ) :
    GradedModuleCat.{max uA v} 𝒜 ⥤ GradedModuleCat.{max uA v} (trivialGrading k k) :=
  (gradedTensor K hK).leftDerived n

/-- Forgetting the grading of `K ⊗_A M` gives the balanced tensor product of `K` and the
underlying module of `M`. -/
def gradedTensorCompToModuleCatIso :
    gradedTensor K hK ⋙ toModuleCat ≅
      toModuleCat ⋙ (BalancedTensorProduct.functor k A).obj K :=
  (NatIso.ofComponents (fun M ↦ BalancedTensorProduct.tensorObjIsoOfLinearEquiv k
      (LinearEquiv.refl _ K) (LinearEquiv.refl A M : toModuleCat.obj M ≃ₗ[A] M))
    fun {M N} (f : M ⟶ N) ↦
      BalancedTensorProduct.tensorObjIsoOfLinearEquiv_hom_naturality k _ _ _ _
        (f := LinearMap.id) (f' := f.hom) (fun _ ↦ rfl) fun _ ↦ rfl).symm

/-- **Bigraded `Tor` and ungraded `Tor`.** Forgetting the internal grading of the bigraded
`Tor_n^A(K, M)` gives `Tor_n^A(K, M)` of the underlying module of `M`. -/
def gradedTorCompToModuleCatIso (n : ℕ) :
    gradedTor K hK n ⋙ toModuleCat ≅ toModuleCat ⋙ (BalancedTor.{max uA v} k A n).obj K :=
  Functor.leftDerivedCompIso _ toModuleCat _ (gradedTensorCompToModuleCatIso K hK) n ≪≫
    (Functor.leftDerivedPrecompIso toModuleCat (Iso.refl _) n).symm

/-- **Isomorphisms on bigraded `Tor`.** A graded map induces an isomorphism on the bigraded
`Tor_n^A(K, -)` if and only if it induces an isomorphism on `Tor_n^A(K, -)` of the underlying
modules. -/
theorem isIso_gradedTor_map_iff {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) (n : ℕ) :
    IsIso ((gradedTor K hK n).map f) ↔
      IsIso (((BalancedTor.{max uA v} k A n).obj K).map (toModuleCat.map f)) :=
  (isIso_iff_of_reflects_iso _ toModuleCat).symm.trans
    (NatIso.isIso_map_iff (gradedTorCompToModuleCatIso K hK n) f)

/-- **Isomorphisms on `Tor_{n,t}`.** A graded map induces isomorphisms
`Tor_{n,t}^A(K, M) ≅ Tor_{n,t}^A(K, N)` in every internal degree `t` if and only if it induces an
isomorphism on `Tor_n^A(K, -)` of the underlying modules. -/
theorem forall_isIso_toGradedObjectFunctor_map_gradedTor_map_iff
    {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) (n : ℕ) :
    (∀ t, IsIso ((toGradedObjectFunctor.map ((gradedTor K hK n).map f)) t)) ↔
      IsIso (((BalancedTor.{max uA v} k A n).obj K).map (toModuleCat.map f)) := by
  rw [← isIso_gradedTor_map_iff K hK]
  refine ⟨fun h ↦ ?_, fun _ _ ↦ inferInstance⟩
  have := GradedObject.isIso_of_isIso_apply _ (hf := h)
  exact isIso_of_reflects_iso _ toGradedObjectFunctor

end TauCeti.GradedModuleCat
