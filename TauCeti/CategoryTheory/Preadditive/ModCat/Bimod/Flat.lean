/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.CategoryTheory.Linear.DeligneProduct.EssentiallySmall
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Restriction
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Tor
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Restriction
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Flat left slices of bimodules

Fixing an object `e` of `E` sends flat `R`-central bimodules over `(C, E)` to flat left
`C`-modules provided each `Hom_E(t, e)` is flat over `R`. This also applies to projective
bimodules over essentially small categories. For `R = ℤ` it gives the flat terms needed
when evaluating a projective bimodule resolution to compute Tor over `C`. In particular,
positive bimodule Tor vanishes on these projectives.

We use the equational criterion of Oberst and Röhrl, *Flat and coherent functors*,
Theorem 3.2 (4). A trivialization over the tensor category has rows of tensors.
Flatness of the second factor allows each such row to be decomposed into pure tensors
whose first factors already annihilate the original relation.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct

namespace TauCeti.ModCat.LinearBimod

universe w v₁ v₂ u₁ u₂

variable {R : Type*} [CommRing R]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear R E]
  {X : C} {n : ℕ} {Y : Fin n → C}

/-- A row of tensors killed by precomposition with `β ⊗ 1` is a sum of rows
`a ⊗ b` with `a` killed by precomposition with `β`. -/
private theorem decompose_row {e t : E} {Z : C} [Module.Flat R (op e ⟶ op t)]
    (β : ∀ j, X ⟶ Y j)
    (γ : ∀ j, (⟨Y j, op e⟩ : LinearTensor R C Eᵒᵖ) ⟶ ⟨Z, op t⟩)
    (h : ∑ j, LinearTensor.tmul (β j) (𝟙 (op e)) ≫ γ j = 0) :
    ∃ (m : ℕ) (a : ∀ _ : Fin m, ∀ j, Y j ⟶ Z) (b : Fin m → (op e ⟶ op t)),
      (∀ j, γ j = ∑ i, LinearTensor.tmul (a i j) (b i)) ∧ ∀ i, ∑ j, β j ≫ a i j = 0 := by
  let B := op e ⟶ op t
  let A (j : Fin n) := Y j ⟶ Z
  let f : (∀ j, A j) →ₗ[R] (X ⟶ Z) :=
    ∑ j, (Linear.leftComp R Z (β j)).comp (LinearMap.proj j)
  have hf (a : ∀ j, A j) : f a = ∑ j, β j ≫ a j := by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Linear.leftComp_apply]
  -- Under finite distributivity, tensoring the row map is composition by β ⊗ 1.
  let row (x : (∀ j, A j) ⊗[R] B) (j : Fin n) :=
    (LinearTensor.homEquiv (k := R) ⟨Y j, op e⟩ ⟨Z, op t⟩).symm
      (TensorProduct.piLeft R B A x j)
  have hrow (x : (∀ j, A j) ⊗[R] B) :
      (LinearTensor.homEquiv (k := R) ⟨X, op e⟩ ⟨Z, op t⟩).symm (f.rTensor B x) =
        ∑ j, LinearTensor.tmul (β j) (𝟙 (op e)) ≫ row x j := by
    induction x with
    | tmul a b =>
      simp only [row, LinearMap.rTensor_tmul, hf, TensorProduct.piLeft_tmul]
      rw [LinearTensor.homEquiv_symm_tmul, LinearTensor.sum_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearTensor.homEquiv_symm_tmul, LinearTensor.tmul_comp_tmul, Category.id_comp]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      simp only [row, map_add, Pi.add_apply, Preadditive.comp_add, Finset.sum_add_distrib]
  obtain ⟨x, hx⟩ := (TensorProduct.piLeft R B A).surjective
    (fun j ↦ LinearTensor.homEquiv _ _ (γ j))
  have hx' (j) : row x j = γ j := by simp only [row, hx, LinearEquiv.symm_apply_apply]
  have hker : f.rTensor B x = 0 := by
    apply (LinearTensor.homEquiv (k := R) ⟨X, op e⟩ ⟨Z, op t⟩).symm.injective
    simp only [hrow, hx', h, map_zero]
  -- Lift to the tensor product with the kernel before expanding into pure tensors.
  obtain ⟨z, rfl⟩ := (Module.Flat.rTensor_exact B f.exact_subtype_ker_map x).mp hker
  obtain ⟨m, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  refine ⟨m, fun i ↦ (a i).val, b, fun j ↦ ?_, fun i ↦ (hf _).symm.trans (a i).property⟩
  rw [← hx' j]
  simp only [row, map_sum, Finset.sum_apply, LinearMap.rTensor_tmul, TensorProduct.piLeft_tmul,
    Submodule.subtype_apply]
  exact Finset.sum_congr rfl fun i _ ↦ LinearTensor.homEquiv_symm_tmul _ _

private theorem trivial_of_row (M : LinearBimod.{w} R C E) {e t : E} {Z : C}
    [Module.Flat R (op e ⟶ op t)] (β : ∀ j, X ⟶ Y j)
    (γ : ∀ j, (⟨Y j, op e⟩ : LinearTensor R C Eᵒᵖ) ⟶ ⟨Z, op t⟩)
    (h : ∑ j, LinearTensor.tmul (β j) (𝟙 (op e)) ≫ γ j = 0) (z : M.eval Z t) :
    (M.sliceLeft e).IsTrivialRelation β (fun j ↦ M.obj.map (γ j).op z) := by
  obtain ⟨m, a, b, hγ, ha⟩ := decompose_row β γ h
  refine isTrivialRelation_def.mpr ⟨m, fun _ ↦ Z,
    fun i ↦ M.obj.map (LinearTensor.tmul (𝟙 Z) (b i)).op z, a, fun j ↦ ?_, ha⟩
  have := (additiveFunctor_iff M.obj).mp M.property
  rw [hγ j, op_sum, Functor.map_sum, AddCommGrpCat.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sliceLeft_obj_map, Quiver.Hom.unop_op, LinearTensor.tmul_eq_comp (a i j) (b i),
    op_comp, M.obj.map_comp]
  exact ConcreteCategory.comp_apply (M.obj.map (LinearTensor.tmul (𝟙 Z) (b i)).op)
    (M.obj.map (LinearTensor.tmul (a i j) (𝟙 (op e))).op) z

/-- The left slice of a flat bimodule at `e` is flat if the morphism modules into `e`
are flat over the base ring. No smallness assumption on either category is needed. -/
theorem flat_sliceLeft_of_flat (M : LinearBimod.{w} R C E) [M.Flat] (e : E)
    [∀ t : E, Module.Flat R (t ⟶ e)] : (M.sliceLeft e).Flat where
  isTrivialRelation {X n Y} β y h := by
    let β' (j : Fin n) : (⟨X, op e⟩ : LinearTensor R C Eᵒᵖ) ⟶ ⟨Y j, op e⟩ :=
      LinearTensor.tmul (β j) (𝟙 (op e))
    have h' : ∑ j, M.obj.map (β' j).op (y j) = 0 := by
      simp only [sliceLeft_obj_map, Quiver.Hom.unop_op] at h
      exact h
    obtain ⟨m, Z, z, γ, hy, hγ⟩ :=
      isTrivialRelation_def.mp (Flat.isTrivialRelation (F := M) β' y h')
    let u (i : Fin m) : ∀ j, (M.sliceLeft e).obj.obj (op (Y j)) :=
      fun j ↦ M.obj.map (γ i j).op (z i)
    have hy' : y = ∑ i, u i := funext fun j ↦ (hy j).trans (Finset.sum_apply j Finset.univ u).symm
    rw [hy']
    refine Finset.sum_induction _ ((M.sliceLeft e).IsTrivialRelation β)
      (fun _ _ ↦ IsTrivialRelation.add) ?_ fun i _ ↦ ?_
    · exact isTrivialRelation_def.mpr
        ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩
    · let t := (Z i).snd.unop
      let l : (t ⟶ e) ≃ₗ[R] (op e ⟶ op t) :=
        { (opEquiv (op e) (op t)).symm with
          map_add' := fun _ _ ↦ op_add _ _ _
          map_smul' := fun _ _ ↦ Linear.op_smul _ _ }
      have : Module.Flat R (op e ⟶ op t) := Module.Flat.of_linearEquiv l.symm
      exact trivial_of_row M (t := t) (Z := (Z i).fst) β (γ i) (hγ i) (z i)

open scoped SmallModel

/-- For an essentially small tensor category, evaluation at `e` sends projective bimodules to
flat left modules whenever all morphism modules into `e` are flat. -/
theorem flat_sliceLeft_of_projective [EssentiallySmall.{w} (LinearTensor R C Eᵒᵖ)]
    (P : LinearBimod.{w} R C E) [Projective P] (e : E) [∀ t : E, Module.Flat R (t ⟶ e)] :
    (P.sliceLeft e).Flat := by
  -- On the small model, representables live in the same universe as the module values.
  let T := LinearTensor R C Eᵒᵖ
  let F := (equivSmallModel.{w} T).symm
  have : Projective (F.restrictModCat.functor.obj P) :=
    (F.restrictModCat.map_projective_iff P).mpr inferInstance
  have : P.Flat := (F.flat_restrictModCat_functor_iff P).mp (flat_of_projective _)
  exact flat_sliceLeft_of_flat P e

end TauCeti.ModCat.LinearBimod

namespace TauCeti.ModCat.Bimod

open CategoryTheory.Limits
open scoped SmallModel

variable {D C E : Type*} [Category* D] [Preadditive D] [Category* C] [Preadditive C]
  [Category* E] [Preadditive E] [EssentiallySmall.{w} C]

/-- Positive bimodule Tor vanishes if each left slice of the second argument is flat.
The outer categories need not be essentially small. -/
theorem isZero_tor_succ_of_flat_sliceLeft (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    (hN : ∀ e, (N.sliceLeft e).Flat) (n : ℕ) : IsZero (((tor (n + 1)).obj M).obj N) := by
  refine isZero_of_isZero_eval _ fun d e ↦ ?_
  rw [tor_eval]
  let F := (equivSmallModel.{w} C).symm
  have : Flat (F.restrictModCat.functor.obj (N.sliceLeft e)) :=
    (F.flat_restrictModCat_functor_iff _).mpr (hN e)
  exact (F.isZero_tor_restrictModCat_iff _ _ _).mp (Flat.isZero_tor_succ n _)

/-- If the Hom groups of `E` are flat over the integers, a projective `(C, E)`-bimodule
is acyclic for slice-wise Tor over `C` against any `(D, C)`-bimodule. -/
theorem isZero_tor_succ_of_projective_of_flat_hom
    [EssentiallySmall.{w} (LinearTensor ℤ C Eᵒᵖ)]
    [∀ t e : E, Module.Flat ℤ (t ⟶ e)] (M : Bimod.{w} D C) (P : Bimod.{w} C E)
    [Projective P] (n : ℕ) : IsZero (((tor (n + 1)).obj M).obj P) :=
  isZero_tor_succ_of_flat_sliceLeft M P (fun e ↦ LinearBimod.flat_sliceLeft_of_projective P e) n

end TauCeti.ModCat.Bimod
