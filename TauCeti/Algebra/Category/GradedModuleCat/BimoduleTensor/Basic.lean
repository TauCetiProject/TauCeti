/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import TauCeti.RingTheory.GradedAlgebra.TensorProduct

/-!
# Balanced tensor composition of graded bimodules

For graded algebras `A`, `B`, and `C`, this file constructs the composition

`(A,B)-bimodules × (B,C)-bimodules → (A,C)-bimodules`,

balanced over `B`. Each bimodule is an object of `GradedModuleCat` over its
enveloping algebra, with the tensor-product internal grading. Restricting the
enveloping action supplies the actions used to balance. The quotient has the sum
internal grading and the two outer actions.

The internal grading introduces no Koszul sign. Cohomological tensor signs come
from Mathlib's totalization when this bifunctor is applied to cochain complexes.
Taking all three algebras and gradings equal gives tensor composition of
endobimodules; heterogeneous composition also supplies the tensors needed for
transfer through a supplied Morita equivalence.

`bimoduleModuleTensor` gives the corresponding action on graded left modules:
an `(A,B)`-bimodule tensored over `B` with a left `B`-module is a left `A`-module.
Both constructions are linear in each variable.

`GradedBimoduleCat` is the category of graded bimodules of a graded algebra with an
internal grading, and `GradedModuleCat.bimoduleTensor` is the balanced bimodule tensor of
that setting.

## References

* B. Keller, *Deriving DG categories*, Section 6.1.
-/

public section

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace TauCeti.GradedModuleCat

universe v vM vN uk uA uB uC

variable {k : Type uk} {A : Type uA} {B : Type uB}
  [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (Γ : InternalGrading k A ℤ) (Δ : InternalGrading k B ℤ)

/-- The left action obtained by restricting the envelope action to its first factor. -/
local instance (M : GradedModuleCat.{v} (Γ.tensorProduct Δ.opposite).piece) : Module A M :=
  TauCeti.Algebra.TensorProduct.moduleLeft (k := k) (A := A) (B := Bᵐᵒᵖ) M

/-- The right action obtained by restricting the envelope action to its second factor. -/
local instance (M : GradedModuleCat.{v} (Γ.tensorProduct Δ.opposite).piece) : Module Bᵐᵒᵖ M :=
  TauCeti.Algebra.TensorProduct.moduleRight (k := k) (A := A) (B := Bᵐᵒᵖ) M

local instance (M : GradedModuleCat.{v} (Γ.tensorProduct Δ.opposite).piece) : IsScalarTower k A M :=
  TauCeti.Algebra.TensorProduct.moduleLeftIsScalarTower (k := k) (A := A) (B := Bᵐᵒᵖ) M

local instance (M : GradedModuleCat.{v} (Γ.tensorProduct Δ.opposite).piece) :
    IsScalarTower k Bᵐᵒᵖ M :=
  TauCeti.Algebra.TensorProduct.moduleRightIsScalarTower (k := k) (A := A) (B := Bᵐᵒᵖ) M

local instance (M : GradedModuleCat.{v} (Γ.tensorProduct Δ.opposite).piece) :
    SMulCommClass A Bᵐᵒᵖ M :=
  TauCeti.Algebra.TensorProduct.moduleSMulCommClass (k := k) (A := A) (B := Bᵐᵒᵖ) M

local instance leftGradedSMul [SetLike.GradedOne Δ.piece]
    (M : GradedModuleCat.{v} (Γ.tensorProduct Δ.opposite).piece) :
    SetLike.GradedSMul Γ.piece M.grading.piece := by
  have : SetLike.GradedOne Δ.opposite.piece :=
    ⟨(Δ.mem_opposite_piece_iff 0 1).2 (SetLike.one_mem_graded Δ.piece)⟩
  exact Γ.gradedSMul_moduleLeft Δ.opposite M.grading.piece

local instance rightGradedSMul [DirectSum.Decomposition Δ.piece]
    [SetLike.GradedOne Γ.piece] (M : GradedModuleCat.{v} (Γ.tensorProduct Δ.opposite).piece) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition Δ.piece).opposite.piece
      M.grading.piece := by
  rw [Δ.ofDecomposition_piece_eq]
  exact Γ.gradedSMul_moduleRight Δ.opposite M.grading.piece

section ModuleTensor

variable [GradedAlgebra Γ.piece] [GradedAlgebra Δ.piece]
  (M : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece)
  (N : GradedModuleCat.{vN} Δ.piece)

local notation "T" => BalancedTensorProduct k B M N

/-- The output left action is induced from the bimodule's first factor. -/
local instance : Module A T := BalancedTensorProduct.leftModule A
local instance : IsScalarTower k A T := BalancedTensorProduct.leftIsScalarTower A
local instance : SetLike.GradedSMul Γ.piece
    (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece :=
  BalancedTensorProduct.gradedSMul_left (𝒜 := Δ.piece) M.grading N.grading A Γ.piece

/-- An internally graded bimodule acts on a graded left module by balanced tensor product. -/
noncomputable def bimoduleModuleTensorObj : GradedModuleCat.{max vM vN} Γ.piece where
  carrier := T
  grading := BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading

/-- The pure tensor of a bimodule element and a left-module element. -/
def bimoduleModuleTensorTmul (m : M) (n : N) : bimoduleModuleTensorObj Γ Δ M N :=
  BalancedTensorProduct.tmul k B m n

/-- The pure tensor as a bilinear map over the ground ring. -/
noncomputable def bimoduleModuleTensorMk :
    M →ₗ[k] N →ₗ[k] bimoduleModuleTensorObj Γ Δ M N :=
  BalancedTensorProduct.mk k B

/-- The balanced pairing `bimoduleModuleTensorMk` of `m` and `n` is the pure tensor
`bimoduleModuleTensorTmul Γ Δ M N m n`. -/
@[simp]
theorem bimoduleModuleTensorMk_apply (m : M) (n : N) :
    bimoduleModuleTensorMk Γ Δ M N m n = bimoduleModuleTensorTmul Γ Δ M N m n :=
  BalancedTensorProduct.mk_apply k B m n

/-- Forgetting the output grading identifies the left-module tensor carrier with the
balanced quotient. -/
noncomputable def bimoduleModuleTensorUnderlyingEquiv :
    bimoduleModuleTensorObj Γ Δ M N ≃ₗ[k] BalancedTensorProduct k B M N :=
  LinearEquiv.refl k T

/-- The underlying-module identification sends the pure tensor of `m` and `n` to the balanced
pure tensor `BalancedTensorProduct.tmul k B m n`. -/
@[simp]
theorem bimoduleModuleTensorUnderlyingEquiv_tmul (m : M) (n : N) :
    bimoduleModuleTensorUnderlyingEquiv Γ Δ M N (bimoduleModuleTensorTmul Γ Δ M N m n) =
      BalancedTensorProduct.tmul k B m n := (rfl)

/-- The inverse of the underlying-module identification sends the balanced pure tensor of `m`
and `n` to the pure tensor `bimoduleModuleTensorTmul Γ Δ M N m n`. -/
@[simp]
theorem bimoduleModuleTensorUnderlyingEquiv_symm_tmul (m : M) (n : N) :
    (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).symm (BalancedTensorProduct.tmul k B m n) =
      bimoduleModuleTensorTmul Γ Δ M N m n := (rfl)

/-- The carrier identification preserves the output left action. -/
theorem bimoduleModuleTensorUnderlyingEquiv_smul (a : A)
    (z : bimoduleModuleTensorObj Γ Δ M N) :
    bimoduleModuleTensorUnderlyingEquiv Γ Δ M N (a • z) =
      a • bimoduleModuleTensorUnderlyingEquiv Γ Δ M N z := (rfl)

/-- The carrier identification preserves membership in each internal degree piece. -/
theorem bimoduleModuleTensorUnderlyingEquiv_mem_iff {p : ℤ}
    {z : bimoduleModuleTensorObj Γ Δ M N} :
    bimoduleModuleTensorUnderlyingEquiv Γ Δ M N z ∈
        (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece p ↔
      z ∈ (bimoduleModuleTensorObj Γ Δ M N).grading.piece p := Iff.rfl

/-- The left-module tensor carrier identification is homogeneous of degree zero. -/
theorem bimoduleModuleTensorUnderlyingEquiv_isHomogeneous :
    LinearMap.IsHomogeneous (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).toLinearMap
      (bimoduleModuleTensorObj Γ Δ M N).grading.piece
      (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun r x hx ↦ by
    rw [add_zero]
    exact (bimoduleModuleTensorUnderlyingEquiv_mem_iff Γ Δ M N).2 hx

/-- Balancing transfers the right action on the bimodule to the left module. -/
theorem bimoduleModuleTensorTmul_balance (b : B) (m : M) (n : N) :
    bimoduleModuleTensorTmul Γ Δ M N (((1 : A) ⊗ₜ[k] op b) • m) n =
      bimoduleModuleTensorTmul Γ Δ M N m (b • n) :=
  BalancedTensorProduct.balance k B b m n

/-- The output left action acts on the first tensor factor. -/
@[simp]
theorem smul_bimoduleModuleTensorTmul (a : A) (m : M) (n : N) :
    a • bimoduleModuleTensorTmul Γ Δ M N m n =
      bimoduleModuleTensorTmul Γ Δ M N ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • m) n :=
  BalancedTensorProduct.smul_tmul_left A a m n

/-- The internal degrees of the two factors add. -/
theorem bimoduleModuleTensorTmul_mem {p q : ℤ} {m : M} {n : N}
    (hm : m ∈ M.grading.piece p) (hn : n ∈ N.grading.piece q) :
    bimoduleModuleTensorTmul Γ Δ M N m n ∈
      (bimoduleModuleTensorObj Γ Δ M N).grading.piece (p + q) :=
  BalancedTensorProduct.tmul_mem_grading (𝒜 := Δ.piece) M.grading N.grading hm hn

/-- The pure left-module tensor is additive in the first slot. -/
@[simp]
theorem bimoduleModuleTensorTmul_add_left (m m' : M) (n : N) :
    bimoduleModuleTensorTmul Γ Δ M N (m + m') n =
      bimoduleModuleTensorTmul Γ Δ M N m n + bimoduleModuleTensorTmul Γ Δ M N m' n :=
  BalancedTensorProduct.add_tmul k B m m' n

/-- The pure left-module tensor is additive in the second slot. -/
@[simp]
theorem bimoduleModuleTensorTmul_add_right (m : M) (n n' : N) :
    bimoduleModuleTensorTmul Γ Δ M N m (n + n') =
      bimoduleModuleTensorTmul Γ Δ M N m n + bimoduleModuleTensorTmul Γ Δ M N m n' :=
  BalancedTensorProduct.tmul_add k B m n n'

/-- The pure left-module tensor is homogeneous in the first slot for the scalars `k`. -/
@[simp]
theorem bimoduleModuleTensorTmul_smul_left (r : k) (m : M) (n : N) :
    bimoduleModuleTensorTmul Γ Δ M N (r • m) n = r • bimoduleModuleTensorTmul Γ Δ M N m n :=
  BalancedTensorProduct.smul_tmul k B r m n

/-- The pure left-module tensor is homogeneous in the second slot for the scalars `k`. -/
@[simp]
theorem bimoduleModuleTensorTmul_smul_right (r : k) (m : M) (n : N) :
    bimoduleModuleTensorTmul Γ Δ M N m (r • n) = r • bimoduleModuleTensorTmul Γ Δ M N m n :=
  BalancedTensorProduct.tmul_smul k B r m n

/-- The quotient map from the ground-ring tensor product to the left-module tensor product. -/
noncomputable def bimoduleModuleTensorMkQ : M ⊗[k] N →ₗ[k] bimoduleModuleTensorObj Γ Δ M N :=
  BalancedTensorProduct.mkQ k B

/-- The quotient map of the left-module tensor sends `m ⊗ₜ[k] n` to the pure tensor
`bimoduleModuleTensorTmul Γ Δ M N m n`. -/
@[simp]
theorem bimoduleModuleTensorMkQ_tmul (m : M) (n : N) :
    bimoduleModuleTensorMkQ Γ Δ M N (m ⊗ₜ[k] n) =
      bimoduleModuleTensorTmul Γ Δ M N m n :=
  BalancedTensorProduct.mkQ_tmul k B m n

/-- The internal degree piece is the image of the ground-ring tensor degree piece. -/
theorem bimoduleModuleTensorObj_grading_piece (p : ℤ) :
    (bimoduleModuleTensorObj Γ Δ M N).grading.piece p =
      ((M.grading.tensorProduct N.grading).piece p).map (bimoduleModuleTensorMkQ Γ Δ M N) :=
  BalancedTensorProduct.grading_piece M.grading N.grading p

/-- Membership in a degree piece has a homogeneous ground-ring tensor representative. -/
theorem mem_bimoduleModuleTensorObj_piece_iff {p : ℤ} {z : bimoduleModuleTensorObj Γ Δ M N} :
    z ∈ (bimoduleModuleTensorObj Γ Δ M N).grading.piece p ↔
      ∃ x ∈ (M.grading.tensorProduct N.grading).piece p, bimoduleModuleTensorMkQ Γ Δ M N x = z :=
  BalancedTensorProduct.mem_grading_piece_iff M.grading N.grading

/-- A linear map shifts internal degrees if it does so on homogeneous pure left-module tensors. -/
theorem bimoduleModuleTensorObj_map_mem_of_tmul {Q : Type*} [AddCommGroup Q] [Module k Q]
    (H : InternalGrading k Q ℤ) (f : bimoduleModuleTensorObj Γ Δ M N →ₗ[k] Q) (s : ℤ)
    (hf : ∀ {p q : ℤ} {m : M} {n : N},
      m ∈ M.grading.piece p → n ∈ N.grading.piece q →
        f (bimoduleModuleTensorTmul Γ Δ M N m n) ∈ H.piece (p + q + s))
    {p : ℤ} {z : bimoduleModuleTensorObj Γ Δ M N}
    (hz : z ∈ (bimoduleModuleTensorObj Γ Δ M N).grading.piece p) : f z ∈ H.piece (p + s) :=
  BalancedTensorProduct.map_mem_of_tmul (𝒜 := Δ.piece) M.grading N.grading H.piece f s hf hz

variable {M N}
  {M' M'' : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece}
  {N' N'' : GradedModuleCat.{vN} Δ.piece}

private def moduleTensorMapBase (f : M ⟶ M') (g : N ⟶ N') :
    BalancedTensorProduct k B M N →ₗ[k] BalancedTensorProduct k B M' N' :=
  BalancedTensorProduct.map (f.hom.restrictScalars k) (g.hom.restrictScalars k)
    (fun b m ↦ f.hom.map_smul ((1 : A) ⊗ₜ[k] op b) m) (fun b n ↦ g.hom.map_smul b n)

private def moduleTensorMapLinear (f : M ⟶ M') (g : N ⟶ N') :
    BalancedTensorProduct k B M N →ₗ[A] BalancedTensorProduct k B M' N' where
  toAddHom := (moduleTensorMapBase Γ Δ f g).toAddHom
  map_smul' a z := BalancedTensorProduct.map_smul_left A
    (f.hom.restrictScalars k) (g.hom.restrictScalars k)
    (fun b m ↦ f.hom.map_smul ((1 : A) ⊗ₜ[k] op b) m) (fun b n ↦ g.hom.map_smul b n)
    (fun a m ↦ f.hom.map_smul (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) m) a z

/-- Tensor a graded bimodule map with a graded left-module map. -/
noncomputable def bimoduleModuleTensorMap (f : M ⟶ M') (g : N ⟶ N') :
    bimoduleModuleTensorObj Γ Δ M N ⟶ bimoduleModuleTensorObj Γ Δ M' N' :=
  ofHom (moduleTensorMapLinear Γ Δ f g) (LinearMap.isHomogeneous_def.2 fun _ _ hz ↦
    bimoduleModuleTensorObj_map_mem_of_tmul Γ Δ M N
      (bimoduleModuleTensorObj Γ Δ M' N').grading
      ((moduleTensorMapLinear Γ Δ f g).restrictScalars k) 0
      (fun {p q} {m n} hm hn ↦ by
        -- Normalize the object carriers before computing the raw balanced tensor map.
        change moduleTensorMapLinear Γ Δ f g (BalancedTensorProduct.tmul k B m n) ∈
          (BalancedTensorProduct.grading (𝒜 := Δ.piece) M'.grading N'.grading).piece (p + q + 0)
        have hmap : moduleTensorMapLinear Γ Δ f g (BalancedTensorProduct.tmul k B m n) =
            BalancedTensorProduct.tmul k B (f.hom m) (g.hom n) :=
          BalancedTensorProduct.map_tmul _ _ _ _ _ _
        rw [hmap]
        simpa only [add_zero] using
          BalancedTensorProduct.tmul_mem_grading (𝒜 := Δ.piece) M'.grading N'.grading
            (map_mem f hm) (map_mem g hn)) hz)

/-- The tensor of two morphisms acts on a pure tensor factorwise. -/
@[simp]
theorem bimoduleModuleTensorMap_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    (bimoduleModuleTensorMap Γ Δ f g).hom (bimoduleModuleTensorTmul Γ Δ M N m n) =
      bimoduleModuleTensorTmul Γ Δ M' N' (f.hom m) (g.hom n) :=
  BalancedTensorProduct.map_tmul _ _ _ _ _ _

/-- Maps from a bimodule-module tensor are determined by their values on pure tensors. -/
@[ext]
theorem bimoduleModuleTensor_hom_ext {P : GradedModuleCat.{max vM vN} Γ.piece}
    {f g : bimoduleModuleTensorObj Γ Δ M N ⟶ P}
    (h : ∀ m n, f.hom (bimoduleModuleTensorTmul Γ Δ M N m n) =
      g.hom (bimoduleModuleTensorTmul Γ Δ M N m n)) : f = g := by
  apply hom_ext
  apply LinearMap.restrictScalars_injective k
  exact BalancedTensorProduct.hom_ext h

section Lift

variable {P : GradedModuleCat.{max vM vN} Γ.piece}
  (f : M →ₗ[k] N →ₗ[k] P)
  (hbalance : ∀ (b : B) (m : M) (n : N),
    f (((1 : A) ⊗ₜ[k] op b) • m) n = f m (b • n))
  (hleft : ∀ (a : A) (m : M) (n : N),
    f ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • m) n = a • f m n)

private noncomputable def moduleTensorLiftLinear :
    bimoduleModuleTensorObj Γ Δ M N →ₗ[A] P where
  toAddHom := (BalancedTensorProduct.lift f hbalance).toAddHom
  map_smul' a z := BalancedTensorProduct.lift_smul_left A f hbalance hleft a z

private theorem moduleTensorLiftLinear_tmul (m : M) (n : N) :
    moduleTensorLiftLinear Γ Δ f hbalance hleft (bimoduleModuleTensorTmul Γ Δ M N m n) =
      f m n :=
  BalancedTensorProduct.lift_tmul f hbalance m n

variable (hdegree : ∀ {p q : ℤ} {m : M} {n : N},
  m ∈ M.grading.piece p → n ∈ N.grading.piece q → f m n ∈ P.grading.piece (p + q))

/-- Lift a balanced bilinear map respecting the left action and total internal degree. -/
noncomputable def bimoduleModuleTensorLift : bimoduleModuleTensorObj Γ Δ M N ⟶ P :=
  ofHom (moduleTensorLiftLinear Γ Δ f hbalance hleft)
    (LinearMap.isHomogeneous_def.2 fun _ _ hz ↦
      bimoduleModuleTensorObj_map_mem_of_tmul Γ Δ M N P.grading
        ((moduleTensorLiftLinear Γ Δ f hbalance hleft).restrictScalars k) 0
        (fun {p q} {m n} hm hn ↦ by
          rw [LinearMap.restrictScalars_apply, moduleTensorLiftLinear_tmul, add_zero]
          exact hdegree hm hn) hz)

/-- The balanced lift evaluates on a pure tensor as the bilinear map it lifts. -/
@[simp]
theorem bimoduleModuleTensorLift_tmul (m : M) (n : N) :
    (bimoduleModuleTensorLift Γ Δ f hbalance hleft hdegree).hom
      (bimoduleModuleTensorTmul Γ Δ M N m n) = f m n := by
  simp only [bimoduleModuleTensorLift, hom_ofHom, moduleTensorLiftLinear_tmul]

/-- A homogeneous balanced left-module lift is determined by its pure-tensor values. -/
theorem bimoduleModuleTensorLift_unique (g : bimoduleModuleTensorObj Γ Δ M N ⟶ P)
    (h : ∀ m n, g.hom (bimoduleModuleTensorTmul Γ Δ M N m n) = f m n) :
    g = bimoduleModuleTensorLift Γ Δ f hbalance hleft hdegree := by
  apply bimoduleModuleTensor_hom_ext Γ Δ
  intro m n
  rw [bimoduleModuleTensorLift_tmul]
  exact h m n

end Lift

/-- Tensoring identity morphisms gives the identity of the left-module tensor. -/
@[simp]
theorem bimoduleModuleTensorMap_id :
    bimoduleModuleTensorMap Γ Δ (𝟙 M) (𝟙 N) = 𝟙 (bimoduleModuleTensorObj Γ Δ M N) := by
  apply bimoduleModuleTensor_hom_ext Γ Δ
  intro m n
  simp

/-- Tensoring morphisms respects composition. -/
@[simp]
theorem bimoduleModuleTensorMap_comp (f : M ⟶ M') (g : N ⟶ N')
    (f' : M' ⟶ M'') (g' : N' ⟶ N'') :
    bimoduleModuleTensorMap Γ Δ (f ≫ f') (g ≫ g') =
      bimoduleModuleTensorMap Γ Δ f g ≫ bimoduleModuleTensorMap Γ Δ f' g' := by
  apply bimoduleModuleTensor_hom_ext Γ Δ
  intro m n
  simp

/-- The left-module tensor of morphisms is additive in the first morphism. -/
@[simp]
theorem bimoduleModuleTensorMap_add_left (f f' : M ⟶ M') (g : N ⟶ N') :
    bimoduleModuleTensorMap Γ Δ (f + f') g =
      bimoduleModuleTensorMap Γ Δ f g + bimoduleModuleTensorMap Γ Δ f' g := by
  apply bimoduleModuleTensor_hom_ext Γ Δ
  intro m n
  simp

/-- The left-module tensor of morphisms is additive in the second morphism. -/
@[simp]
theorem bimoduleModuleTensorMap_add_right (f : M ⟶ M') (g g' : N ⟶ N') :
    bimoduleModuleTensorMap Γ Δ f (g + g') =
      bimoduleModuleTensorMap Γ Δ f g + bimoduleModuleTensorMap Γ Δ f g' := by
  apply bimoduleModuleTensor_hom_ext Γ Δ
  intro m n
  simp

/-- The left-module tensor of morphisms is homogeneous in the first morphism for the scalars `k`. -/
@[simp]
theorem bimoduleModuleTensorMap_smul_left (c : k) (f : M ⟶ M') (g : N ⟶ N') :
    bimoduleModuleTensorMap Γ Δ (c • f) g = c • bimoduleModuleTensorMap Γ Δ f g := by
  apply bimoduleModuleTensor_hom_ext Γ Δ
  intro m n
  simp

/-- The left-module tensor of morphisms is homogeneous in the second morphism for the scalars
`k`. -/
@[simp]
theorem bimoduleModuleTensorMap_smul_right (c : k) (f : M ⟶ M') (g : N ⟶ N') :
    bimoduleModuleTensorMap Γ Δ f (c • g) = c • bimoduleModuleTensorMap Γ Δ f g := by
  apply bimoduleModuleTensor_hom_ext Γ Δ
  intro m n
  simp

/-- Balanced tensor action of graded bimodules on graded left modules. -/
-- Expose the object assignment so action maps and associator components have computed types.
@[expose, implicit_reducible]
noncomputable def bimoduleModuleTensor :
    GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece ⥤
      GradedModuleCat.{vN} Δ.piece ⥤ GradedModuleCat.{max vM vN} Γ.piece where
  obj M :=
    { obj N := bimoduleModuleTensorObj Γ Δ M N
      map g := bimoduleModuleTensorMap Γ Δ (𝟙 M) g
      map_id N := bimoduleModuleTensorMap_id Γ Δ
      map_comp g g' := by rw [← bimoduleModuleTensorMap_comp, Category.id_comp] }
  map f :=
    { app N := bimoduleModuleTensorMap Γ Δ f (𝟙 N)
      naturality N N' g := by
        dsimp only
        simp only [← bimoduleModuleTensorMap_comp, Category.id_comp, Category.comp_id] }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact bimoduleModuleTensorMap_id Γ Δ
  map_comp f f' := by
    apply NatTrans.ext
    funext N
    simp only [NatTrans.comp_app]
    rw [← bimoduleModuleTensorMap_comp, Category.id_comp]

/-- On objects, the left-module tensor bifunctor is `bimoduleModuleTensorObj`. -/
@[simp]
theorem bimoduleModuleTensor_obj_obj : ((bimoduleModuleTensor Γ Δ).obj M).obj N =
    bimoduleModuleTensorObj Γ Δ M N := (rfl)

/-- The action of the left-module tensor bifunctor on a morphism in the second variable is the
tensor of the identity of the first variable with it. -/
@[simp, reassoc]
theorem bimoduleModuleTensor_obj_map (g : N ⟶ N') :
    ((bimoduleModuleTensor Γ Δ).obj M).map g = bimoduleModuleTensorMap Γ Δ (𝟙 M) g := (rfl)

/-- The underlying-module identification is natural in the graded left module: it carries the
tensor functor on a morphism to `BalancedTensorProduct.lTensor`. -/
theorem bimoduleModuleTensorUnderlyingEquiv_naturality (f : N ⟶ N') :
    (BalancedTensorProduct.lTensor k M f.hom).comp
        (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).toLinearMap =
      (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N').toLinearMap.comp
        ((((bimoduleModuleTensor Γ Δ).obj M).map f).hom.restrictScalars k) := by
  apply (LinearMap.cancel_right
    (g := (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).symm.toLinearMap)
    (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).symm.surjective).mp
  refine BalancedTensorProduct.hom_ext fun m n ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    bimoduleModuleTensorUnderlyingEquiv_symm_tmul, bimoduleModuleTensorUnderlyingEquiv_tmul,
    BalancedTensorProduct.lTensor_tmul]
  rw [LinearMap.restrictScalars_apply, bimoduleModuleTensor_obj_map,
    bimoduleModuleTensorMap_tmul, hom_id, LinearMap.id_apply,
    bimoduleModuleTensorUnderlyingEquiv_tmul]

/-- The component at `N` of the left-module tensor of a morphism in the first variable is the tensor
of that morphism with the identity of `N`. -/
@[simp, reassoc]
theorem bimoduleModuleTensor_map_app (f : M ⟶ M') :
    ((bimoduleModuleTensor Γ Δ).map f).app N = bimoduleModuleTensorMap Γ Δ f (𝟙 N) := (rfl)

-- Grading projections may compute for concrete gradings, so do not index on them.
instance : Functor.Additive
    (C := GradedModuleCat.{vN} (no_index Δ.piece))
    (D := GradedModuleCat.{max vM vN} (no_index Γ.piece))
    ((bimoduleModuleTensor.{vM, vN} Γ Δ).obj M) where
  map_add := bimoduleModuleTensorMap_add_right Γ Δ (𝟙 M) _ _

-- Grading-dependent flipped functors must also stay out of the instance index.
instance : Functor.Additive
    (C := GradedModuleCat.{vM} (no_index (Γ.tensorProduct Δ.opposite).piece))
    (D := GradedModuleCat.{max vM vN} (no_index Γ.piece))
    ((no_index (bimoduleModuleTensor.{vM, vN} Γ Δ).flip).obj N) where
  map_add := bimoduleModuleTensorMap_add_left Γ Δ _ _ (𝟙 N)

instance : Functor.Additive
    (C := GradedModuleCat.{vM} (no_index (Γ.tensorProduct Δ.opposite).piece))
    (D := GradedModuleCat.{vN} (no_index Δ.piece) ⥤
      GradedModuleCat.{max vM vN} (no_index Γ.piece))
    (bimoduleModuleTensor.{vM, vN} Γ Δ) where
  map_add {X Y f g} := by
    apply NatTrans.ext
    funext N
    exact bimoduleModuleTensorMap_add_left Γ Δ f g (𝟙 N)

instance : Functor.Additive
    (C := GradedModuleCat.{vN} (no_index Δ.piece))
    (D := GradedModuleCat.{vM} (no_index (Γ.tensorProduct Δ.opposite).piece) ⥤
      GradedModuleCat.{max vM vN} (no_index Γ.piece))
    (no_index (bimoduleModuleTensor.{vM, vN} Γ Δ).flip) where
  map_add {X Y f g} := by
    apply NatTrans.ext
    funext M
    exact bimoduleModuleTensorMap_add_right Γ Δ (𝟙 M) f g

instance : Functor.Linear k
    (C := GradedModuleCat.{vN} (no_index Δ.piece))
    (D := GradedModuleCat.{max vM vN} (no_index Γ.piece))
    ((bimoduleModuleTensor.{vM, vN} Γ Δ).obj M) where
  map_smul f c := bimoduleModuleTensorMap_smul_right Γ Δ c (𝟙 M) f

instance : Functor.Linear k
    (C := GradedModuleCat.{vM} (no_index (Γ.tensorProduct Δ.opposite).piece))
    (D := GradedModuleCat.{max vM vN} (no_index Γ.piece))
    ((no_index (bimoduleModuleTensor.{vM, vN} Γ Δ).flip).obj N) where
  map_smul f c := bimoduleModuleTensorMap_smul_left Γ Δ c f (𝟙 N)

instance : Functor.Linear k
    (C := GradedModuleCat.{vM} (no_index (Γ.tensorProduct Δ.opposite).piece))
    (D := GradedModuleCat.{vN} (no_index Δ.piece) ⥤
      GradedModuleCat.{max vM vN} (no_index Γ.piece))
    (bimoduleModuleTensor.{vM, vN} Γ Δ) where
  map_smul f c := by
    apply NatTrans.ext
    funext N
    exact bimoduleModuleTensorMap_smul_left Γ Δ c f (𝟙 N)

instance : Functor.Linear k
    (C := GradedModuleCat.{vN} (no_index Δ.piece))
    (D := GradedModuleCat.{vM} (no_index (Γ.tensorProduct Δ.opposite).piece) ⥤
      GradedModuleCat.{max vM vN} (no_index Γ.piece))
    (no_index (bimoduleModuleTensor.{vM, vN} Γ Δ).flip) where
  map_smul f c := by
    apply NatTrans.ext
    funext M
    exact bimoduleModuleTensorMap_smul_right Γ Δ c (𝟙 M) f

end ModuleTensor

variable {C : Type uC} [Ring C] [Algebra k C] (Θ : InternalGrading k C ℤ)

local notation "E" => A ⊗[k] Cᵐᵒᵖ

section Tensor

variable [GradedAlgebra Γ.piece] [GradedAlgebra Δ.piece] [GradedAlgebra Θ.piece]

variable (M : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece)
  (N : GradedModuleCat.{vN} (Δ.tensorProduct Θ.opposite).piece)

local notation "T" => BalancedTensorProduct k B M N

/-- The left outer action on the balanced tensor quotient. -/
local instance : Module A T := BalancedTensorProduct.leftModule A
/-- The right outer action on the balanced tensor quotient. -/
local instance : Module Cᵐᵒᵖ T := BalancedTensorProduct.rightModule Cᵐᵒᵖ
local instance : IsScalarTower k A T := BalancedTensorProduct.leftIsScalarTower A
local instance : IsScalarTower k Cᵐᵒᵖ T := BalancedTensorProduct.rightIsScalarTower Cᵐᵒᵖ
local instance : SMulCommClass A Cᵐᵒᵖ T :=
  BalancedTensorProduct.outerSMulCommClass A Cᵐᵒᵖ
/-- The commuting outer actions combine into an action of the output envelope. -/
local instance : Module E T := TensorProduct.Algebra.module

local instance : IsScalarTower k E T :=
  IsScalarTower.of_algebraMap_smul fun r z ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply (R := k) (S := k) (A := A) (B := Cᵐᵒᵖ),
      TensorProduct.Algebra.smul_def (R := k) (A := A) (B := Cᵐᵒᵖ) (M := T), one_smul]
    exact IsScalarTower.algebraMap_smul A r z

local instance : SetLike.GradedSMul Γ.piece
    (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece :=
  BalancedTensorProduct.gradedSMul_left (𝒜 := Δ.piece) M.grading N.grading A Γ.piece

local instance : SetLike.GradedSMul (InternalGrading.ofDecomposition Θ.piece).opposite.piece
    (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece :=
  BalancedTensorProduct.gradedSMul_right (𝒜 := Δ.piece) M.grading N.grading Cᵐᵒᵖ
    (InternalGrading.ofDecomposition Θ.piece).opposite.piece

/-- The graded `(A,C)`-bimodule obtained by balancing over `B`. -/
noncomputable def bimoduleTensorObj :
    GradedModuleCat.{max vM vN} (Γ.tensorProduct Θ.opposite).piece where
  carrier := T
  grading := BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading
  gradedSMul := ⟨fun {p q} {a z} ha hz ↦ by
    rw [InternalGrading.tensorProduct_piece_eq_iSup] at ha
    refine (iSup_le fun r ↦ Submodule.map₂_le.mpr fun x hx y hy ↦ ?_ :
      _ ≤ ((BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece
        (p + q)).comap (LinearMap.applyₗ (R := k) z ∘ₗ
          (Algebra.lsmul k k T (A := E)).toLinearMap)) ha
    simp only [Submodule.mem_comap, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_apply,
      TensorProduct.Algebra.smul_def]
    have hy' : y ∈ (InternalGrading.ofDecomposition Θ.piece).opposite.piece (p - r) := by
      simpa only [InternalGrading.mem_opposite_piece_iff,
        InternalGrading.ofDecomposition_piece] using hy
    have h := SetLike.GradedSMul.smul_mem hx (SetLike.GradedSMul.smul_mem hy' hz)
    -- The envelope degrees are r and p - r, whose sum is p.
    simpa only [vadd_eq_add, show r + (p - r + q) = p + q by omega] using h⟩

/-- The pure tensor in the graded bimodule tensor product. -/
def bimoduleTensorTmul (m : M) (n : N) : bimoduleTensorObj Γ Δ Θ M N :=
  BalancedTensorProduct.tmul k B m n

/-- Forgetting the output grading identifies the tensor carrier with the balanced quotient.
The factor actions in this quotient are the restrictions of the enveloping actions. -/
noncomputable def bimoduleTensorUnderlyingEquiv :
    bimoduleTensorObj Γ Δ Θ M N ≃ₗ[k] BalancedTensorProduct k B M N :=
  LinearEquiv.refl k T

/-- The underlying-module identification sends the pure bimodule tensor of `m` and `n` to the
balanced pure tensor `BalancedTensorProduct.tmul k B m n`. -/
@[simp]
theorem bimoduleTensorUnderlyingEquiv_tmul (m : M) (n : N) :
    bimoduleTensorUnderlyingEquiv Γ Δ Θ M N (bimoduleTensorTmul Γ Δ Θ M N m n) =
      BalancedTensorProduct.tmul k B m n := (rfl)

/-- The inverse of the underlying-module identification sends the balanced pure tensor of `m`
and `n` to the pure bimodule tensor `bimoduleTensorTmul Γ Δ Θ M N m n`. -/
@[simp]
theorem bimoduleTensorUnderlyingEquiv_symm_tmul (m : M) (n : N) :
    (bimoduleTensorUnderlyingEquiv Γ Δ Θ M N).symm (BalancedTensorProduct.tmul k B m n) =
      bimoduleTensorTmul Γ Δ Θ M N m n := (rfl)

/-- The bimodule carrier identification preserves every internal degree piece. -/
theorem bimoduleTensorUnderlyingEquiv_mem_iff {p : ℤ}
    {z : bimoduleTensorObj Γ Δ Θ M N} :
    bimoduleTensorUnderlyingEquiv Γ Δ Θ M N z ∈
        (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece p ↔
      z ∈ (bimoduleTensorObj Γ Δ Θ M N).grading.piece p := Iff.rfl

/-- The bimodule tensor carrier identification is homogeneous of degree zero. -/
theorem bimoduleTensorUnderlyingEquiv_isHomogeneous :
    LinearMap.IsHomogeneous (bimoduleTensorUnderlyingEquiv Γ Δ Θ M N).toLinearMap
      (bimoduleTensorObj Γ Δ Θ M N).grading.piece
      (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun r x hx ↦ by
    rw [add_zero]
    exact (bimoduleTensorUnderlyingEquiv_mem_iff Γ Δ Θ M N).2 hx

/-- The pure bimodule tensor with zero in the first slot is zero. -/
@[simp]
theorem bimoduleTensorTmul_zero_left (n : N) :
    bimoduleTensorTmul Γ Δ Θ M N 0 n = 0 :=
  BalancedTensorProduct.zero_tmul k B n

/-- The pure bimodule tensor with zero in the second slot is zero. -/
@[simp]
theorem bimoduleTensorTmul_zero_right (m : M) :
    bimoduleTensorTmul Γ Δ Θ M N m 0 = 0 :=
  BalancedTensorProduct.tmul_zero k B m

/-- The pure bimodule tensor is additive in the first slot. -/
@[simp]
theorem bimoduleTensorTmul_add_left (m m' : M) (n : N) :
    bimoduleTensorTmul Γ Δ Θ M N (m + m') n =
      bimoduleTensorTmul Γ Δ Θ M N m n + bimoduleTensorTmul Γ Δ Θ M N m' n :=
  BalancedTensorProduct.add_tmul k B m m' n

/-- The pure bimodule tensor is additive in the second slot. -/
@[simp]
theorem bimoduleTensorTmul_add_right (m : M) (n n' : N) :
    bimoduleTensorTmul Γ Δ Θ M N m (n + n') =
      bimoduleTensorTmul Γ Δ Θ M N m n + bimoduleTensorTmul Γ Δ Θ M N m n' :=
  BalancedTensorProduct.tmul_add k B m n n'

/-- The pure bimodule tensor is homogeneous in the first slot for the scalars `k`. -/
@[simp]
theorem bimoduleTensorTmul_smul_left (r : k) (m : M) (n : N) :
    bimoduleTensorTmul Γ Δ Θ M N (r • m) n = r • bimoduleTensorTmul Γ Δ Θ M N m n :=
  BalancedTensorProduct.smul_tmul k B r m n

/-- The pure bimodule tensor is homogeneous in the second slot for the scalars `k`. -/
@[simp]
theorem bimoduleTensorTmul_smul_right (r : k) (m : M) (n : N) :
    bimoduleTensorTmul Γ Δ Θ M N m (r • n) = r • bimoduleTensorTmul Γ Δ Θ M N m n :=
  BalancedTensorProduct.tmul_smul k B r m n

/-- Internal degrees add on pure bimodule tensors. -/
theorem bimoduleTensorTmul_mem {p q : ℤ} {m : M} {n : N}
    (hm : m ∈ M.grading.piece p) (hn : n ∈ N.grading.piece q) :
    bimoduleTensorTmul Γ Δ Θ M N m n ∈ (bimoduleTensorObj Γ Δ Θ M N).grading.piece (p + q) :=
  BalancedTensorProduct.tmul_mem_grading (𝒜 := Δ.piece) M.grading N.grading hm hn

/-- Every bimodule tensor is a sum of pure tensors. -/
@[elab_as_elim]
theorem bimoduleTensor_induction_on {P : bimoduleTensorObj Γ Δ Θ M N → Prop}
    (z : bimoduleTensorObj Γ Δ Θ M N)
    (ht : ∀ m n, P (bimoduleTensorTmul Γ Δ Θ M N m n))
    (ha : ∀ x y, P x → P y → P (x + y)) : P z :=
  BalancedTensorProduct.induction_on k B z ht ha

/-- The quotient map from the ground-ring tensor product. -/
noncomputable def bimoduleTensorMkQ : M ⊗[k] N →ₗ[k] bimoduleTensorObj Γ Δ Θ M N :=
  BalancedTensorProduct.mkQ k B

/-- The quotient map of the bimodule tensor sends `m ⊗ₜ[k] n` to the pure bimodule tensor
`bimoduleTensorTmul Γ Δ Θ M N m n`. -/
@[simp]
theorem bimoduleTensorMkQ_tmul (m : M) (n : N) :
    bimoduleTensorMkQ Γ Δ Θ M N (m ⊗ₜ[k] n) = bimoduleTensorTmul Γ Δ Θ M N m n :=
  BalancedTensorProduct.mkQ_tmul k B m n

/-- The internal degree piece is the image of the ground-ring tensor degree piece. -/
theorem bimoduleTensorObj_grading_piece (p : ℤ) :
    (bimoduleTensorObj Γ Δ Θ M N).grading.piece p =
      ((M.grading.tensorProduct N.grading).piece p).map (bimoduleTensorMkQ Γ Δ Θ M N) :=
  BalancedTensorProduct.grading_piece M.grading N.grading p

/-- A homogeneous balanced tensor has a homogeneous ground-ring representative. -/
theorem mem_bimoduleTensorObj_piece_iff {p : ℤ} {z : bimoduleTensorObj Γ Δ Θ M N} :
    z ∈ (bimoduleTensorObj Γ Δ Θ M N).grading.piece p ↔
      ∃ x ∈ (M.grading.tensorProduct N.grading).piece p, bimoduleTensorMkQ Γ Δ Θ M N x = z :=
  BalancedTensorProduct.mem_grading_piece_iff M.grading N.grading

/-- A linear map shifts the degree of every tensor if it does so on homogeneous pure tensors. -/
theorem bimoduleTensorObj_map_mem_of_tmul {Q : Type*} [AddCommGroup Q] [Module k Q]
    (H : InternalGrading k Q ℤ) (f : bimoduleTensorObj Γ Δ Θ M N →ₗ[k] Q) (s : ℤ)
    (hf : ∀ {p q : ℤ} {m : M} {n : N},
      m ∈ M.grading.piece p → n ∈ N.grading.piece q →
        f (bimoduleTensorTmul Γ Δ Θ M N m n) ∈ H.piece (p + q + s))
    {p : ℤ} {z : bimoduleTensorObj Γ Δ Θ M N}
    (hz : z ∈ (bimoduleTensorObj Γ Δ Θ M N).grading.piece p) : f z ∈ H.piece (p + s) :=
  BalancedTensorProduct.map_mem_of_tmul (𝒜 := Δ.piece) M.grading N.grading H.piece f s hf hz

/-- Balancing moves the right `B`-action to the left `B`-action. -/
theorem bimoduleTensorTmul_balance (b : B) (m : M) (n : N) :
    bimoduleTensorTmul Γ Δ Θ M N (((1 : A) ⊗ₜ[k] op b) • m) n =
      bimoduleTensorTmul Γ Δ Θ M N m ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • n) :=
  BalancedTensorProduct.balance k B b m n

/-- A pure output enveloping scalar acts on the two outer factors. -/
@[simp]
theorem tmul_smul_bimoduleTensorTmul (a : A) (c : Cᵐᵒᵖ) (m : M) (n : N) :
    (a ⊗ₜ[k] c) • bimoduleTensorTmul Γ Δ Θ M N m n =
      bimoduleTensorTmul Γ Δ Θ M N ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • m)
        (((1 : B) ⊗ₜ[k] c) • n) := by
  -- Compute the envelope action on the quotient using the two outer actions.
  change (a ⊗ₜ[k] c) • BalancedTensorProduct.tmul k B m n =
    BalancedTensorProduct.tmul k B (a • m) (c • n)
  rw [TensorProduct.Algebra.smul_def (R := k) (A := A) (B := Cᵐᵒᵖ)
    (M := BalancedTensorProduct k B M N)]
  simp only [BalancedTensorProduct.smul_tmul_right, BalancedTensorProduct.smul_tmul_left]

/-- The underlying carrier identification preserves the restricted left outer action. -/
theorem bimoduleTensorUnderlyingEquiv_smul_left (a : A)
    (x : bimoduleTensorObj Γ Δ Θ M N) :
    bimoduleTensorUnderlyingEquiv Γ Δ Θ M N (a • x) =
      a • bimoduleTensorUnderlyingEquiv Γ Δ Θ M N x := by
  induction x using bimoduleTensor_induction_on Γ Δ Θ M N with
  | ht m n =>
    rw [TauCeti.Algebra.TensorProduct.smul_moduleLeft,
      tmul_smul_bimoduleTensorTmul, bimoduleTensorUnderlyingEquiv_tmul]
    simp only [← Algebra.TensorProduct.one_def, one_smul, bimoduleTensorUnderlyingEquiv_tmul,
      BalancedTensorProduct.smul_tmul_left,
      TauCeti.Algebra.TensorProduct.smul_moduleLeft]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The underlying carrier identification preserves the restricted right outer action. -/
theorem bimoduleTensorUnderlyingEquiv_smul_right (c : Cᵐᵒᵖ)
    (x : bimoduleTensorObj Γ Δ Θ M N) :
    bimoduleTensorUnderlyingEquiv Γ Δ Θ M N (c • x) =
      c • bimoduleTensorUnderlyingEquiv Γ Δ Θ M N x := by
  induction x using bimoduleTensor_induction_on Γ Δ Θ M N with
  | ht m n =>
    rw [TauCeti.Algebra.TensorProduct.smul_moduleRight,
      tmul_smul_bimoduleTensorTmul, bimoduleTensorUnderlyingEquiv_tmul]
    simp only [← Algebra.TensorProduct.one_def, one_smul, bimoduleTensorUnderlyingEquiv_tmul,
      BalancedTensorProduct.smul_tmul_right,
      TauCeti.Algebra.TensorProduct.smul_moduleRight]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

variable {M N}
  {M' M'' : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece}
  {N' N'' : GradedModuleCat.{vN} (Δ.tensorProduct Θ.opposite).piece}

private def tensorMapBase (f : M ⟶ M') (g : N ⟶ N') :
    BalancedTensorProduct k B M N →ₗ[k] BalancedTensorProduct k B M' N' :=
  BalancedTensorProduct.map (f.hom.restrictScalars k) (g.hom.restrictScalars k)
    (fun b m ↦ f.hom.map_smul ((1 : A) ⊗ₜ[k] op b) m)
    (fun b n ↦ g.hom.map_smul (b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) n)

private noncomputable def tensorMapLinear (f : M ⟶ M') (g : N ⟶ N') :
    BalancedTensorProduct k B M N →ₗ[E] BalancedTensorProduct k B M' N' :=
  TauCeti.Algebra.TensorProduct.linearMapOfFactors (BalancedTensorProduct k B M N)
    (tensorMapBase Γ Δ Θ f g)
    (fun a z ↦ by
      have h : tensorMapBase Γ Δ Θ f g (a • z) = a • tensorMapBase Γ Δ Θ f g z :=
        BalancedTensorProduct.map_smul_left A
          (f.hom.restrictScalars k) (g.hom.restrictScalars k)
          (fun b m ↦ f.hom.map_smul ((1 : A) ⊗ₜ[k] op b) m)
          (fun b n ↦ g.hom.map_smul (b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) n)
          (fun a m ↦ f.hom.map_smul (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) m) a z
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using h)
    (fun c z ↦ by
      have h : tensorMapBase Γ Δ Θ f g (c • z) = c • tensorMapBase Γ Δ Θ f g z :=
        BalancedTensorProduct.map_smul_right Cᵐᵒᵖ
          (f.hom.restrictScalars k) (g.hom.restrictScalars k)
          (fun b m ↦ f.hom.map_smul ((1 : A) ⊗ₜ[k] op b) m)
          (fun b n ↦ g.hom.map_smul (b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) n)
          (fun c n ↦ g.hom.map_smul ((1 : B) ⊗ₜ[k] c) n) c z
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using h)

omit [GradedAlgebra Γ.piece] [GradedAlgebra Δ.piece] [GradedAlgebra Θ.piece] in
private theorem tensorMapLinear_apply (f : M ⟶ M') (g : N ⟶ N')
    (z : BalancedTensorProduct k B M N) :
    tensorMapLinear Γ Δ Θ f g z = tensorMapBase Γ Δ Θ f g z := by
  simp only [tensorMapLinear, TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply]

omit [GradedAlgebra Δ.piece] in
private theorem tensorMapBase_mem (f : M ⟶ M') (g : N ⟶ N') {p : ℤ}
    {z : BalancedTensorProduct k B M N}
    (hz : z ∈ (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece p) :
    tensorMapBase Γ Δ Θ f g z ∈
      (BalancedTensorProduct.grading (𝒜 := Δ.piece) M'.grading N'.grading).piece p := by
  have hf : LinearMap.IsHomogeneous (f.hom.restrictScalars k)
      M.grading.piece M'.grading.piece 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by simpa using map_mem f hx
  have hg : LinearMap.IsHomogeneous (g.hom.restrictScalars k)
      N.grading.piece N'.grading.piece 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by simpa using map_mem g hx
  have h := BalancedTensorProduct.isHomogeneous_map (𝒜 := Δ.piece)
    M.grading N.grading M'.grading N'.grading
    (f.hom.restrictScalars k) (g.hom.restrictScalars k)
    (fun a m ↦ f.hom.map_smul ((1 : A) ⊗ₜ[k] op a) m)
    (fun a n ↦ g.hom.map_smul (a ⊗ₜ[k] (1 : Cᵐᵒᵖ)) n) hf hg
  simpa only [tensorMapBase, add_zero] using h.map_mem hz

/-- Tensor the degree-zero bimodule maps in both factors. -/
noncomputable def bimoduleTensorMap (f : M ⟶ M') (g : N ⟶ N') :
    bimoduleTensorObj Γ Δ Θ M N ⟶ bimoduleTensorObj Γ Δ Θ M' N' :=
  ofHom (tensorMapLinear Γ Δ Θ f g) (LinearMap.isHomogeneous_def.2
    -- Specify the quotient carrier before elaborating the degree-preservation proof.
    (show ∀ (p : ℤ) (z : BalancedTensorProduct k B M N),
      z ∈ (BalancedTensorProduct.grading (𝒜 := Δ.piece) M.grading N.grading).piece p →
      tensorMapLinear Γ Δ Θ f g z ∈
        (BalancedTensorProduct.grading (𝒜 := Δ.piece) M'.grading N'.grading).piece (p + 0) from
      fun p z hz ↦ by
        rw [tensorMapLinear_apply, add_zero]
        exact tensorMapBase_mem Γ Δ Θ f g hz))

/-- The tensor of two bimodule morphisms acts on a pure tensor factorwise. -/
@[simp]
theorem bimoduleTensorMap_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    (bimoduleTensorMap Γ Δ Θ f g).hom (bimoduleTensorTmul Γ Δ Θ M N m n) =
      bimoduleTensorTmul Γ Δ Θ M' N' (f.hom m) (g.hom n) := by
  -- Compute the bundled map on the quotient's pure-tensor constructor.
  change tensorMapLinear Γ Δ Θ f g (BalancedTensorProduct.tmul k B m n) = _
  rw [tensorMapLinear_apply]
  exact BalancedTensorProduct.map_tmul _ _ _ _ _ _

/-- Morphisms out of a bimodule tensor product agree if they agree on pure tensors. -/
@[ext]
theorem bimoduleTensor_hom_ext {P : GradedModuleCat.{max vM vN} (Γ.tensorProduct Θ.opposite).piece}
    {f g : bimoduleTensorObj Γ Δ Θ M N ⟶ P}
    (h : ∀ m n, f.hom (bimoduleTensorTmul Γ Δ Θ M N m n) =
      g.hom (bimoduleTensorTmul Γ Δ Θ M N m n)) : f = g := by
  apply hom_ext
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensorProduct.hom_ext
  exact h

section Lift

variable {P : GradedModuleCat.{max vM vN} (Γ.tensorProduct Θ.opposite).piece}
  (f : M →ₗ[k] N →ₗ[k] P)
  (hbalance : ∀ (b : B) (m : M) (n : N),
    f (((1 : A) ⊗ₜ[k] op b) • m) n = f m ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • n))
  (hleft : ∀ (a : A) (m : M) (n : N),
    f ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • m) n = (a ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • f m n)
  (hright : ∀ (c : Cᵐᵒᵖ) (m : M) (n : N),
    f m (((1 : B) ⊗ₜ[k] c) • n) = ((1 : A) ⊗ₜ[k] c) • f m n)

private noncomputable def tensorLiftLinear :
    BalancedTensorProduct k B M N →ₗ[E] P :=
  TauCeti.Algebra.TensorProduct.linearMapOfFactors (BalancedTensorProduct k B M N)
    (BalancedTensorProduct.lift f hbalance)
    (fun a z ↦ by
      have h := BalancedTensorProduct.lift_smul_left A f hbalance hleft a z
      rw [TauCeti.Algebra.TensorProduct.smul_moduleLeft
        (k := k) (A := A) (B := Cᵐᵒᵖ) P] at h
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using h)
    (fun c z ↦ by
      have h := BalancedTensorProduct.lift_smul_right Cᵐᵒᵖ f hbalance hright c z
      rw [TauCeti.Algebra.TensorProduct.smul_moduleRight
        (k := k) (A := A) (B := Cᵐᵒᵖ) P] at h
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using h)

omit [GradedAlgebra Γ.piece] [GradedAlgebra Δ.piece] [GradedAlgebra Θ.piece] in
private theorem tensorLiftLinear_tmul (m : M) (n : N) :
    tensorLiftLinear Γ Δ Θ f hbalance hleft hright
      (BalancedTensorProduct.tmul k B m n) = f m n := by
  rw [tensorLiftLinear, TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply]
  exact BalancedTensorProduct.lift_tmul f hbalance m n

variable (hdegree : ∀ {p q : ℤ} {m : M} {n : N},
  m ∈ M.grading.piece p → n ∈ N.grading.piece q → f m n ∈ P.grading.piece (p + q))

/-- Lift a balanced bilinear map that respects the two outer actions and internal degrees. -/
noncomputable def bimoduleTensorLift : bimoduleTensorObj Γ Δ Θ M N ⟶ P :=
  ofHom (tensorLiftLinear Γ Δ Θ f hbalance hleft hright)
    (LinearMap.isHomogeneous_def.2 fun _ _ hz ↦
      (BalancedTensorProduct.isHomogeneous_of_tmul (𝒜 := Δ.piece) M.grading N.grading
        P.grading.piece ((tensorLiftLinear Γ Δ Θ f hbalance hleft hright).restrictScalars k) 0
        (fun hm hn ↦ by
          rw [LinearMap.restrictScalars_apply, tensorLiftLinear_tmul]
          simpa only [add_zero] using hdegree hm hn)).map_mem hz)

/-- The homogeneous balanced lift evaluates on a pure tensor as the bilinear map it lifts. -/
@[simp]
theorem bimoduleTensorLift_tmul (m : M) (n : N) :
    (bimoduleTensorLift Γ Δ Θ f hbalance hleft hright hdegree).hom
      (bimoduleTensorTmul Γ Δ Θ M N m n) = f m n :=
  tensorLiftLinear_tmul Γ Δ Θ f hbalance hleft hright m n

/-- The homogeneous balanced lift is uniquely determined by its pure-tensor values. -/
theorem bimoduleTensorLift_unique (g : bimoduleTensorObj Γ Δ Θ M N ⟶ P)
    (h : ∀ m n, g.hom (bimoduleTensorTmul Γ Δ Θ M N m n) = f m n) :
    g = bimoduleTensorLift Γ Δ Θ f hbalance hleft hright hdegree := by
  apply bimoduleTensor_hom_ext Γ Δ Θ
  intro m n
  rw [bimoduleTensorLift_tmul]
  exact h m n

end Lift

/-- Tensoring identity morphisms gives the identity of the bimodule tensor. -/
@[simp]
theorem bimoduleTensorMap_id :
    bimoduleTensorMap Γ Δ Θ (𝟙 M) (𝟙 N) = 𝟙 (bimoduleTensorObj Γ Δ Θ M N) := by
  apply bimoduleTensor_hom_ext Γ Δ Θ
  intro m n
  simp

/-- Tensoring bimodule maps respects composition. -/
@[simp]
theorem bimoduleTensorMap_comp (f : M ⟶ M') (g : N ⟶ N')
    (f' : M' ⟶ M'') (g' : N' ⟶ N'') :
    bimoduleTensorMap Γ Δ Θ (f ≫ f') (g ≫ g') =
      bimoduleTensorMap Γ Δ Θ f g ≫ bimoduleTensorMap Γ Δ Θ f' g' := by
  apply bimoduleTensor_hom_ext Γ Δ Θ
  intro m n
  simp

/-- The bimodule tensor of morphisms is additive in the first morphism. -/
@[simp]
theorem bimoduleTensorMap_add_left (f f' : M ⟶ M') (g : N ⟶ N') :
    bimoduleTensorMap Γ Δ Θ (f + f') g =
      bimoduleTensorMap Γ Δ Θ f g + bimoduleTensorMap Γ Δ Θ f' g := by
  apply bimoduleTensor_hom_ext Γ Δ Θ
  intro m n
  simp

/-- The bimodule tensor of morphisms is additive in the second morphism. -/
@[simp]
theorem bimoduleTensorMap_add_right (f : M ⟶ M') (g g' : N ⟶ N') :
    bimoduleTensorMap Γ Δ Θ f (g + g') =
      bimoduleTensorMap Γ Δ Θ f g + bimoduleTensorMap Γ Δ Θ f g' := by
  apply bimoduleTensor_hom_ext Γ Δ Θ
  intro m n
  simp

/-- The bimodule tensor of morphisms is homogeneous in the first morphism for the scalars `k`. -/
@[simp]
theorem bimoduleTensorMap_smul_left (c : k) (f : M ⟶ M') (g : N ⟶ N') :
    bimoduleTensorMap Γ Δ Θ (c • f) g = c • bimoduleTensorMap Γ Δ Θ f g := by
  apply bimoduleTensor_hom_ext Γ Δ Θ
  intro m n
  simp

/-- The bimodule tensor of morphisms is homogeneous in the second morphism for the scalars `k`. -/
@[simp]
theorem bimoduleTensorMap_smul_right (c : k) (f : M ⟶ M') (g : N ⟶ N') :
    bimoduleTensorMap Γ Δ Θ f (c • g) = c • bimoduleTensorMap Γ Δ Θ f g := by
  apply bimoduleTensor_hom_ext Γ Δ Θ
  intro m n
  simp

/-- Balanced tensor composition of internally graded bimodules. -/
-- Expose the object assignment so the tensor maps have the computed source and target types.
@[expose, implicit_reducible]
noncomputable def bimoduleTensor :
    GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece ⥤
      GradedModuleCat.{vN} (Δ.tensorProduct Θ.opposite).piece ⥤
        GradedModuleCat.{max vM vN} (Γ.tensorProduct Θ.opposite).piece where
  obj M :=
    { obj N := bimoduleTensorObj Γ Δ Θ M N
      map g := bimoduleTensorMap Γ Δ Θ (𝟙 M) g
      map_id N := bimoduleTensorMap_id Γ Δ Θ
      map_comp g g' := by
        rw [← bimoduleTensorMap_comp, Category.id_comp] }
  map f :=
    { app N := bimoduleTensorMap Γ Δ Θ f (𝟙 N)
      naturality N N' g := by
        -- Compute the components of the two curried tensor maps.
        change bimoduleTensorMap Γ Δ Θ (𝟙 _) g ≫ bimoduleTensorMap Γ Δ Θ f (𝟙 _) =
          bimoduleTensorMap Γ Δ Θ f (𝟙 _) ≫ bimoduleTensorMap Γ Δ Θ (𝟙 _) g
        simp only [← bimoduleTensorMap_comp, Category.id_comp, Category.comp_id] }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact bimoduleTensorMap_id Γ Δ Θ
  map_comp f f' := by
    apply NatTrans.ext
    funext N
    -- Compute composition componentwise in the functor category.
    change bimoduleTensorMap Γ Δ Θ (f ≫ f') (𝟙 N) =
      bimoduleTensorMap Γ Δ Θ f (𝟙 N) ≫ bimoduleTensorMap Γ Δ Θ f' (𝟙 N)
    rw [← bimoduleTensorMap_comp, Category.id_comp]

/-- On objects, the bimodule tensor bifunctor is `bimoduleTensorObj`. -/
@[simp]
theorem bimoduleTensor_obj_obj : ((bimoduleTensor Γ Δ Θ).obj M).obj N =
    bimoduleTensorObj Γ Δ Θ M N := rfl

/-- The action of the bimodule tensor bifunctor on a morphism in the second variable is the
tensor of the identity of the first variable with it. -/
@[simp]
theorem bimoduleTensor_obj_map (g : N ⟶ N') :
    ((bimoduleTensor Γ Δ Θ).obj M).map g = bimoduleTensorMap Γ Δ Θ (𝟙 M) g := rfl

/-- The component at `N` of the bimodule tensor of a morphism in the first variable is the tensor
of that morphism with the identity of `N`. -/
@[simp]
theorem bimoduleTensor_map_app (f : M ⟶ M') :
    ((bimoduleTensor Γ Δ Θ).map f).app N = bimoduleTensorMap Γ Δ Θ f (𝟙 N) := rfl

instance : ((bimoduleTensor Γ Δ Θ).obj M).Additive where
  map_add := bimoduleTensorMap_add_right Γ Δ Θ (𝟙 M) _ _

instance : ((bimoduleTensor Γ Δ Θ).flip.obj N).Additive where
  map_add := bimoduleTensorMap_add_left Γ Δ Θ _ _ (𝟙 N)

instance : (bimoduleTensor Γ Δ Θ).Additive where
  map_add {X Y f g} := by
    apply NatTrans.ext
    funext N
    exact bimoduleTensorMap_add_left Γ Δ Θ f g (𝟙 N)

instance : (bimoduleTensor Γ Δ Θ).flip.Additive where
  map_add {X Y f g} := by
    apply NatTrans.ext
    funext M
    exact bimoduleTensorMap_add_right Γ Δ Θ (𝟙 M) f g

instance : ((bimoduleTensor Γ Δ Θ).obj M).Linear k where
  map_smul f c := bimoduleTensorMap_smul_right Γ Δ Θ c (𝟙 M) f

instance : ((bimoduleTensor Γ Δ Θ).flip.obj N).Linear k where
  map_smul f c := bimoduleTensorMap_smul_left Γ Δ Θ c f (𝟙 N)

instance : (bimoduleTensor Γ Δ Θ).Linear k where
  map_smul f c := by
    apply NatTrans.ext
    funext N
    exact bimoduleTensorMap_smul_left Γ Δ Θ c f (𝟙 N)

instance : (bimoduleTensor Γ Δ Θ).flip.Linear k where
  map_smul f c := by
    apply NatTrans.ext
    funext M
    exact bimoduleTensorMap_smul_right Γ Δ Θ c (𝟙 M) f

end Tensor

end TauCeti.GradedModuleCat

namespace TauCeti

universe w uA

/-- The category of graded bimodules over the graded algebra `A` with internal grading `Ξ`:
the graded modules over the enveloping grading `Ξ.tensorProduct Ξ.opposite`. -/
abbrev GradedBimoduleCat (k : Type w) [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
    (Ξ : InternalGrading k A ℤ) :=
  GradedModuleCat.{max uA w} (Ξ.tensorProduct Ξ.opposite).piece

end TauCeti
