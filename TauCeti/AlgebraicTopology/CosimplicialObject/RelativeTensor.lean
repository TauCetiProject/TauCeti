/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.AlgebraicTopology.CosimplicialObject.CofaceSplitting
import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# Relative tensor products of cosimplicial modules

For two cosimplicial modules over a cosimplicial commutative algebra, take the tensor product
over that algebra in each degree. If the second factor has a basis indexed by words, with
cofaces acting by insertion of zero, the map tensoring with the zero word is a homotopy
equivalence on unnormalized cochains. This applies to arbitrary coefficients in
Bhatt–Scholze, *Prisms and prismatic cohomology*, Lemma 5.4.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial TensorProduct

universe u v

namespace CategoryTheory.CosimplicialObject

variable {k : Type u} [CommRing k] (A : CosimplicialObject (CommAlgCat.{v} k))
  (X : CosimplicialObject (ModuleCat.{v} k)) [∀ i, Module (A.obj i) (X.obj i)]

/-- The structure maps of a cosimplicial module are semilinear over the corresponding
maps of the cosimplicial algebra. -/
@[expose] def IsSemilinearOver : Prop :=
  ∀ ⦃i j : SimplexCategory⦄ (f : i ⟶ j) (r : A.obj i) (x : X.obj i),
    (X.map f).hom (r • x) = (A.map f).hom r • (X.map f).hom x

namespace IsSemilinearOver

variable {A X} (hX : IsSemilinearOver A X)

/-- The structure map with its semilinearity over the varying rings. -/
def map {i j : SimplexCategory} (f : i ⟶ j) :
    X.obj i →ₛₗ[(A.map f).hom.toRingHom] X.obj j where
  toFun := (X.map f).hom
  map_add' := map_add _
  map_smul' := hX f

variable {T : CosimplicialObject (ModuleCat.{v} k)} [∀ i, Module (A.obj i) (T.obj i)]
  [∀ i, IsScalarTower k (A.obj i) (X.obj i)] (hT : IsSemilinearOver A T)

/-- Tensor the semilinear maps and view the result as a map over the fixed base ring. -/
@[expose] def tensorMap {i j : SimplexCategory} (f : i ⟶ j) :
    X.obj i ⊗[A.obj i] T.obj i →ₗ[k] X.obj j ⊗[A.obj j] T.obj j where
  toFun := TensorProduct.map (hX.map f) (hT.map f)
  map_add' := map_add _
  map_smul' r x := by
    rw [RingHom.id_apply]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul x y =>
      rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.smul_tmul']
      exact congrArg (fun z ↦ z ⊗ₜ[A.obj j] (T.map f).hom y) (map_smul (X.map f).hom r x)

private lemma tensorMap_tmul {i j : SimplexCategory} (f : i ⟶ j) (x : X.obj i) (y : T.obj i) :
    hX.tensorMap hT f (x ⊗ₜ[A.obj i] y) = (X.map f).hom x ⊗ₜ[A.obj j] (T.map f).hom y :=
  TensorProduct.map_tmul (hX.map f) (hT.map f) x y

/-- The diagonal tensor product over the algebra in each degree. -/
@[expose] def tensor : CosimplicialObject (ModuleCat.{v} k) where
  obj i := ModuleCat.of k (X.obj i ⊗[A.obj i] T.obj i)
  map f := ModuleCat.ofHom (hX.tensorMap hT f)
  map_id i := by
    apply ModuleCat.hom_ext
    ext x
    change hX.tensorMap hT (𝟙 i) x = x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul x y => rw [tensorMap_tmul, X.map_id, T.map_id]; rfl
  map_comp {i j l} f g := by
    apply ModuleCat.hom_ext
    ext x
    change hX.tensorMap hT (f ≫ g) x = hX.tensorMap hT g (hX.tensorMap hT f x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
    | tmul x y =>
      rw [tensorMap_tmul, tensorMap_tmul, tensorMap_tmul, X.map_comp, T.map_comp]
      rfl

/-- The tensor product maps act factor by factor on pure tensors. -/
lemma tensor_map_tmul {i j : SimplexCategory} (f : i ⟶ j) (x : X.obj i) (y : T.obj i) :
    ((hX.tensor hT).map f).hom (x ⊗ₜ[A.obj i] y) =
      (X.map f).hom x ⊗ₜ[A.obj j] (T.map f).hom y :=
  hX.tensorMap_tmul hT f x y

/-- Tensoring with a compatible family of elements of the second factor. -/
@[expose] def tensorSection (t : ∀ i, T.obj i)
    (ht : ∀ ⦃i j⦄ (f : i ⟶ j), (T.map f).hom (t i) = t j) : X ⟶ hX.tensor hT where
  app i := ModuleCat.ofHom
    (((TensorProduct.mk (A.obj i) (X.obj i) (T.obj i)).flip (t i)).restrictScalars k)
  naturality i j f := by
    apply ModuleCat.hom_ext
    ext x
    change (X.map f).hom x ⊗ₜ[A.obj j] t j = hX.tensorMap hT f (x ⊗ₜ[A.obj i] t i)
    rw [tensorMap_tmul, ht]

/-- Evaluate the map obtained by tensoring with a section. -/
lemma tensorSection_app (t : ∀ i, T.obj i)
    (ht : ∀ ⦃i j⦄ (f : i ⟶ j), (T.map f).hom (t i) = t j)
    (i : SimplexCategory) (x : X.obj i) :
    ((hX.tensorSection hT t ht).app i).hom x = x ⊗ₜ[A.obj i] t i := rfl

variable {S : Type*} [Zero S]
  (b : ∀ n : ℕ, Module.Basis (Fin (n + 1) → S) (A.obj ⦋n⦌) (T.obj ⦋n⦌))
  (hb : ∀ (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1) → S),
    (T.δ i).hom (b n a) = b (n + 1) (i.insertNth 0 a))

/-- The degreewise direct sum decomposition obtained from a basis of the second factor. -/
def tensorEquiv (n : ℕ) :
    ((Fin (n + 1) → S) →₀ X.obj ⦋n⦌) ≃ₗ[k] (hX.tensor hT).obj ⦋n⦌ := by
  classical
  exact (TensorProduct.equivFinsuppOfBasisRight (M := X.obj ⦋n⦌) (b n)).symm.restrictScalars k

omit [Zero S] in
lemma tensorEquiv_single (n : ℕ) (a : Fin (n + 1) → S) (x : X.obj ⦋n⦌) :
    hX.tensorEquiv hT b n (.single a x) = x ⊗ₜ[A.obj ⦋n⦌] b n a := by
  classical
  change (TensorProduct.equivFinsuppOfBasisRight (b n)).symm (.single a x) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_single_index]
  exact TensorProduct.zero_tmul _ _

/-- A coface-compatible basis gives a coface splitting after tensoring with any coefficients. -/
def tensorSplitting :
    X.CofaceSplitting ((alternatingCofaceMapComplex _).obj (hX.tensor hT)) S where
  equiv := hX.tensorEquiv hT b
  d_single n a x := by
    rw [AlternatingCofaceMapComplex.obj_d_eq]
    change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (hX.tensor hT).δ i).hom
      (hX.tensorEquiv hT b n (.single a x)) = _
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    erw [tensorEquiv_single, tensorEquiv_single]
    congr 1
    exact (hX.tensorMap_tmul hT (SimplexCategory.δ i) x (b n a)).trans
      (congrArg (fun z ↦ (X.δ i).hom x ⊗ₜ[A.obj ⦋n + 1⦌] z) (hb n i a))

include hb in
/-- A section given by the zero word in a coface-compatible basis induces a
quasi-isomorphism on unnormalized cochains after tensoring with any coefficients. -/
theorem quasiIso_tensorSection (t : ∀ i, T.obj i)
    (ht : ∀ ⦃i j⦄ (f : i ⟶ j), (T.map f).hom (t i) = t j)
    (hzero : ∀ n, b n 0 = t ⦋n⦌) :
    QuasiIso ((alternatingCofaceMapComplex _).map (hX.tensorSection hT t ht)) := by
  have he : (alternatingCofaceMapComplex _).map (hX.tensorSection hT t ht) =
      (hX.tensorSplitting hT b hb).inclusion := by
    ext n x
    change X.obj ⦋n⦌ at x
    rw [CofaceSplitting.inclusion_f_apply]
    change x ⊗ₜ[A.obj ⦋n⦌] t ⦋n⦌ = hX.tensorEquiv hT b n (.single 0 x)
    rw [tensorEquiv_single, hzero]
  rw [he]
  infer_instance

end IsSemilinearOver

end CategoryTheory.CosimplicialObject
