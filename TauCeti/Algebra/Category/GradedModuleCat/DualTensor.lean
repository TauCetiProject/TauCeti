/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Retract
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.HomRight
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Adjunction

/-!
# Graded maps and the tensor product with the dual module

Let `A` be a graded algebra over a commutative ring `k`. For a graded left `A`-module `N` the linear
forms `Hom_k(N, k)` are a right `A`-module `N^∨`, with `(ξ · a)(n) = ξ (a n)`. This file compares,
for graded modules `M`, the graded maps `M ⟶ N` with the linear forms on `N^∨ ⊗_A M`.

A graded map `g : M ⟶ N` gives the linear form `ξ ⊗ m ↦ ξ (g m)`. Conversely, if every homogeneous
piece `N_p` is a reflexive `k`-module, for instance a finite-dimensional vector space, then a linear
form `φ` on `N^∨ ⊗_A M` gives the graded map sending `m` in `M_p` to the element `y` of `N_p` with
`ξ y = φ (ξ ⊗ m)` for all functionals `ξ` on `N_p`, extended by zero to `N`. So `Hom(-, N)` is a
natural direct summand of `Hom_k(N^∨ ⊗_A -, k)`. By the duality between left derived functors and
`Ext` this makes `Extⁿ(-, N)` a direct summand of `Hom_k(Torₙ^A(N^∨, -), k)`, when `k` is a field.

## Main definitions

* `TauCeti.GradedModuleCat.dualModule`: the right `A`-module `N^∨ = Hom_k(N, k)`.
* `TauCeti.GradedModuleCat.dualTensor`: the functor `N^∨ ⊗_A -` on graded modules.
* `TauCeti.GradedModuleCat.dualTmul`: the pure tensors `ξ ⊗ m` in `N^∨ ⊗_A M`, as a bilinear map.
* `TauCeti.GradedModuleCat.dualTensorDesc`: the map out of `N^∨ ⊗_A M` given by a balanced bilinear
  map.
* `TauCeti.GradedModuleCat.dualEval`: the evaluation `N^∨ ⊗_A N ⟶ k`.
* `TauCeti.GradedModuleCat.linearYonedaRetractDualTensor`: `Hom(-, N)` as a retract of
  `Hom_k(N^∨ ⊗_A -, k)`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Ch. VI, §5, for
  the duality between `Tor` and `Ext`.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite

universe v uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

section DualTensor

variable (N : GradedModuleCat.{max uk v} 𝒜)

/-- The right `A`-module `N^∨ = Hom_k(N, k)`, on which `a` acts by `(ξ · a)(n) = ξ (a n)`. -/
abbrev dualModule : ModuleCat.{max uk v} Aᵐᵒᵖ :=
  (BalancedTensorProduct.homRight k A (toModuleCat.obj N)).obj (ModuleCat.of k (ULift.{v} k))

/-- The functor `N^∨ ⊗_A -` from graded `A`-modules to `k`-modules, for `N^∨ = Hom_k(N, k)`. -/
def dualTensor : GradedModuleCat.{max uk v} 𝒜 ⥤ ModuleCat.{max uk v} k :=
  toModuleCat ⋙ (BalancedTensorProduct.functor k A).obj (dualModule N)

/-- `dualTensor N` is the balanced tensor product with `dualModule N` on underlying modules. -/
def dualTensorIso :
    toModuleCat ⋙ (BalancedTensorProduct.functor k A).obj (dualModule N) ≅ dualTensor N :=
  Iso.refl _

variable {N} {M M' : GradedModuleCat.{max uk v} 𝒜}

/-- The action of `k` on `dualModule N` through `A`, which is the one used by `dualTensor N`. -/
private local instance moduleDualModule : Module k (dualModule N) :=
  BalancedTensorProduct.moduleRight k (dualModule N)

/-- The action of `k` on the underlying `A`-module of `M` through `A`, which is the one used by
`dualTensor N`. -/
private local instance moduleToModuleCatObj : Module k (toModuleCat.obj M) :=
  BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)

/-- The identity of `M`, from the given action of `k` on `M` to the action of `k` through `A` on the
underlying `A`-module. -/
private def toObj (M : GradedModuleCat.{max uk v} 𝒜) : M ≃ₗ[k] toModuleCat.obj M :=
  -- `toModuleCat` keeps the additive group by definition, so only the actions are compared.
  { AddEquiv.refl M with
    map_smul' c m := ((BalancedTensorProduct.moduleLeft_smul k (toModuleCat.obj M) c m).trans
      (algebraMap_smul (M := M) A c m)).symm }

-- `toObj` is the identity, and `toModuleCat` keeps the action of `A` and the maps by definition.
private theorem toObj_smul (a : A) (m : M) : toObj M (a • m) = a • toObj M m := rfl

private theorem toObj_hom (f : M ⟶ M') (m : M) :
    toObj M' (f.hom m) = toModuleCat.map f (toObj M m) := rfl

/-- The linear forms on `N` are the elements of `dualModule N`. -/
private def toDualAddEquiv (N : GradedModuleCat.{max uk v} 𝒜) :
    Module.Dual k N ≃+ dualModule N :=
  (LinearEquiv.arrowCongr (toObj N) ULift.moduleEquiv.symm).toAddEquiv.trans
    (BalancedTensorProduct.homRightObjAddEquiv k (toModuleCat.obj N)
      (ModuleCat.of k (ULift.{v} k))).symm

private theorem toDualAddEquiv_apply (ξ : Module.Dual k N) (n : N) :
    toDualAddEquiv N ξ (toObj N n) = ULift.up (ξ n) := by
  simp [toDualAddEquiv]

private theorem toDualAddEquiv_comp_lsmul (a : A) (ξ : Module.Dual k N) :
    toDualAddEquiv N (ξ ∘ₗ Algebra.lsmul k k N a) = op a • toDualAddEquiv N ξ :=
  BalancedTensorProduct.homRight_obj_ext k fun n ↦ by
    obtain ⟨n, rfl⟩ := (toObj N).surjective n
    rw [BalancedTensorProduct.homRight_obj_smul_apply, unop_op, ← toObj_smul, toDualAddEquiv_apply,
      toDualAddEquiv_apply, LinearMap.comp_apply, Algebra.lsmul_coe]

/-- The linear forms on `N` are the elements of `dualModule N`, with the action of `k` through
`A`. -/
private def toDual (N : GradedModuleCat.{max uk v} 𝒜) : Module.Dual k N ≃ₗ[k] dualModule N :=
  { toDualAddEquiv N with
    map_smul' c ξ := by
      have h : c • ξ = ξ ∘ₗ Algebra.lsmul k k N (algebraMap k A c) := by ext; simp
      exact (congrArg _ h).trans ((toDualAddEquiv_comp_lsmul _ ξ).trans
        (BalancedTensorProduct.moduleRight_smul k (dualModule N) c _).symm) }

-- `toDual N` is `toDualAddEquiv N` as a map, by definition; hence the next two lemmas.
private theorem toDual_apply (ξ : Module.Dual k N) (n : N) :
    toDual N ξ (toObj N n) = ULift.up (ξ n) := toDualAddEquiv_apply ξ n

private theorem toDual_comp_lsmul (a : A) (ξ : Module.Dual k N) :
    toDual N (ξ ∘ₗ Algebra.lsmul k k N a) = op a • toDual N ξ := toDualAddEquiv_comp_lsmul a ξ

/-- The pure tensors `ξ ⊗ m` in `N^∨ ⊗_A M`, for linear forms `ξ` on `N` and `m` in `M`, as a
`k`-bilinear map. -/
def dualTmul : Module.Dual k N →ₗ[k] M →ₗ[k] (dualTensor N).obj M :=
  (BalancedTensorProduct.mk k A).compl₁₂ (toDual N).toLinearMap (toObj M).toLinearMap

private theorem dualTmul_apply (ξ : Module.Dual k N) (m : M) :
    dualTmul ξ m = BalancedTensorProduct.tmul k A (toDual N ξ) (toObj M m) :=
  BalancedTensorProduct.mk_apply (M := dualModule N) (N := toModuleCat.obj M) k A _ _

/-- Under `dualTensorIso N`, the pure tensors of `dualModule N` and `M` are the pure tensors
`dualTmul ξ m`, where `ξ` is the linear form on `N` with the same values as `x`. -/
theorem dualTensorIso_hom_app_tmul (x : dualModule N) (ξ : Module.Dual k N)
    (h : ∀ n : N, x n = ULift.up (ξ n)) (m : M) :
    letI := BalancedTensorProduct.moduleRight k (dualModule N)
    letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
    (dualTensorIso N).hom.app M (BalancedTensorProduct.tmul k A x (m : toModuleCat.obj M)) =
      dualTmul ξ m := by
  have hx : x = toDual N ξ := BalancedTensorProduct.homRight_obj_ext k fun n ↦ by
    obtain ⟨n, rfl⟩ := (toObj N).surjective n
    -- `toObj N` is the identity.
    exact (h n).trans (toDual_apply ξ n).symm
  rw [hx, dualTmul_apply]
  -- `dualTensorIso N` is the identity, and so is `toObj M`.
  rfl

/-- The tensor product `N^∨ ⊗_A M` is balanced: `(ξ · a) ⊗ m = ξ ⊗ a m`. -/
theorem dualTmul_comp_lsmul (a : A) (ξ : Module.Dual k N) (m : M) :
    dualTmul (ξ ∘ₗ Algebra.lsmul k k N a) m = dualTmul ξ (a • m) := by
  rw [dualTmul_apply, dualTmul_apply, toObj_smul, toDual_comp_lsmul]
  -- `(dualTensor N).obj M` is the balanced tensor product, by definition.
  exact BalancedTensorProduct.balance ..

/-- The functor `N^∨ ⊗_A -` sends `f` to the map `ξ ⊗ m ↦ ξ ⊗ f m`. -/
@[simp]
theorem dualTensor_map_dualTmul (f : M ⟶ M') (ξ : Module.Dual k N) (m : M) :
    (dualTensor N).map f (dualTmul ξ m) = dualTmul ξ (f.hom m) := by
  rw [dualTmul_apply, dualTmul_apply, toObj_hom]
  -- `(dualTensor N).map f` is `tensorHom k (𝟙 _) (toModuleCat.map f)` by definition; `rw` cannot
  -- unfold it here, as the pure tensor is an element of `(dualTensor N).obj M`.
  exact BalancedTensorProduct.tensorHom_tmul k (𝟙 (dualModule N)) (toModuleCat.map f) _ _

/-- Maps out of `N^∨ ⊗_A M` are determined by their values on pure tensors. -/
@[ext]
theorem dualTensor_hom_ext {P : ModuleCat.{max uk v} k} {φ ψ : (dualTensor N).obj M ⟶ P}
    (h : ∀ (ξ : Module.Dual k N) (m : M), φ (dualTmul ξ m) = ψ (dualTmul ξ m)) : φ = ψ :=
  -- `(dualTensor N).obj M` is `tensorObj k (dualModule N) (toModuleCat.obj M)`, by definition.
  BalancedTensorProduct.tensorObj_hom_ext k fun x m ↦ by
    obtain ⟨ξ, rfl⟩ := (toDual N).surjective x
    obtain ⟨m, rfl⟩ := (toObj M).surjective m
    have h := h ξ m
    rw [dualTmul_apply] at h
    exact h

/-- The map out of `N^∨ ⊗_A M` given by a balanced bilinear map `b`. -/
def dualTensorDesc {P : ModuleCat.{max uk v} k} (b : Module.Dual k N →ₗ[k] M →ₗ[k] P)
    (hb : ∀ (a : A) (ξ : Module.Dual k N) (m : M),
      b (ξ ∘ₗ Algebra.lsmul k k N a) m = b ξ (a • m)) : (dualTensor N).obj M ⟶ P :=
  ModuleCat.ofHom <| BalancedTensorProduct.lift
    (b.compl₁₂ (toDual N).symm.toLinearMap (toObj M).symm.toLinearMap) fun a x m ↦ by
    obtain ⟨ξ, rfl⟩ := (toDual N).surjective x
    obtain ⟨m, rfl⟩ := (toObj M).surjective m
    simp [← toDual_comp_lsmul, hb, ← toObj_smul]

/-- `dualTensorDesc b hb` sends `ξ ⊗ m` to `b ξ m`. -/
@[simp]
theorem dualTensorDesc_dualTmul {P : ModuleCat.{max uk v} k}
    (b : Module.Dual k N →ₗ[k] M →ₗ[k] P) (hb : ∀ (a : A) (ξ : Module.Dual k N) (m : M),
      b (ξ ∘ₗ Algebra.lsmul k k N a) m = b ξ (a • m)) (ξ : Module.Dual k N) (m : M) :
    dualTensorDesc b hb (dualTmul ξ m) = b ξ m := by
  rw [dualTmul_apply]
  -- `dualTensorDesc` is `ModuleCat.ofHom` of a `BalancedTensorProduct.lift`, by definition; `rw`
  -- cannot unfold it here, as the pure tensor is an element of `(dualTensor N).obj M`.
  refine (BalancedTensorProduct.lift_tmul _ _ _ _).trans ?_
  simp

instance : (dualTensor N).Additive :=
  inferInstanceAs
    (toModuleCat ⋙ (BalancedTensorProduct.functor k A).obj (dualModule N)).Additive

/-- The functor `N^∨ ⊗_A -` is `k`-linear. -/
instance : (dualTensor N).Linear k where
  map_smul f c := dualTensor_hom_ext fun ξ m ↦ by
    rw [dualTensor_map_dualTmul, hom_smul, LinearMap.smul_apply, map_smul,
      ← dualTensor_map_dualTmul]
    exact (LinearMap.congr_fun (ModuleCat.hom_smul c ((dualTensor N).map f)) _).symm

variable (N) in
/-- The evaluation `N^∨ ⊗_A N ⟶ k`, sending `ξ ⊗ n` to `ξ n`. -/
def dualEval : (dualTensor N).obj N ⟶ ModuleCat.of k (ULift.{v} k) :=
  (BalancedTensorProduct.homRightAdjunction k (toModuleCat.obj N)).counit.app _

@[simp]
theorem dualEval_dualTmul (ξ : Module.Dual k N) (n : N) :
    dualEval N (dualTmul ξ n) = ULift.up (ξ n) := by
  rw [dualTmul_apply]
  -- `dualEval N` is the counit, by definition.
  exact (BalancedTensorProduct.homRightAdjunction_counit_app_hom_tmul k (toModuleCat.obj N) _
    (toDual N ξ) (toObj N n)).trans (toDual_apply ξ n)

end DualTensor

section Retract

variable {N M M' : GradedModuleCat.{max uk v} 𝒜} [∀ p, Module.IsReflexive k (N.grading.piece p)]

/-- The degree-`p` part of the map `M ⟶ N` given by a linear form `φ` on `N^∨ ⊗_A M`: it sends `m`
to the element `y` of `N_p` with `ξ y = φ (ξ ⊗ m)` for all functionals `ξ` on `N_p`. -/
private def component (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) (p : ℤ) :
    M →ₗ[k] N.grading.piece p :=
  (Module.evalEquiv k (N.grading.piece p)).symm.toLinearMap ∘ₗ
    ((dualTmul.compl₁₂ ((homogeneousProj N.grading.piece p).lcomp k k) LinearMap.id).compr₂
      (ULift.moduleEquiv.toLinearMap ∘ₗ φ.hom)).flip

private theorem apply_component (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) (p : ℤ)
    (ξ : Module.Dual k (N.grading.piece p)) (m : M) :
    ξ (component φ p m) = (φ (dualTmul (ξ ∘ₗ homogeneousProj N.grading.piece p) m)).down := by
  rw [component, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.apply_evalEquiv_symm_apply]
  simp [LinearMap.lcomp_apply']

/-- `component φ p m` is characterised by the values of the functionals on `N_p`. -/
private theorem component_eq_iff (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) (p : ℤ)
    (m : M) (y : N.grading.piece p) : component φ p m = y ↔ ∀ ξ : Module.Dual k (N.grading.piece p),
      (φ (dualTmul (ξ ∘ₗ homogeneousProj N.grading.piece p) m)).down = ξ y := by
  refine ⟨fun h ξ ↦ by rw [← apply_component, h], fun h ↦ (Module.evalEquiv k _).injective ?_⟩
  ext ξ
  simp [apply_component, h]

private theorem coe_component_smul (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k))
    {i p q : ℤ} (h : p + i = q) {a : A} (ha : a ∈ 𝒜 i) (m : M) :
    (component φ q (a • m) : N) = a • (component φ p m : N) := by
  -- the action of `a` on `N`, as a homogeneous map of degree `i`
  have hl : LinearMap.IsHomogeneous (Algebra.lsmul k k N a) N.grading.piece N.grading.piece i :=
    LinearMap.isHomogeneous_def.2 fun j y hy ↦ by
      simpa [add_comm] using SetLike.GradedSMul.smul_mem ha hy
  subst h
  let l : N.grading.piece p →ₗ[k] N.grading.piece (p + i) :=
    (Algebra.lsmul k k N a).restrict fun y hy ↦ hl.map_mem hy
  have hproj : homogeneousProj N.grading.piece (p + i) ∘ₗ Algebra.lsmul k k N a =
      l ∘ₗ homogeneousProj N.grading.piece p := by
    ext n
    simpa [l] using (hl.map_decompose p n).symm
  refine congrArg Subtype.val ((component_eq_iff φ (p + i) _ (l (component φ p m))).2 fun ξ ↦ ?_)
  rw [← LinearMap.comp_apply ξ l, apply_component, ← dualTmul_comp_lsmul, LinearMap.comp_assoc,
    LinearMap.comp_assoc, hproj]

/-- The `k`-linear map `M ⟶ N` with components `component φ p`. -/
private def toLinearMap (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) : M →ₗ[k] N :=
  DirectSum.homogeneousExtend M.grading.piece fun p ↦
    (N.grading.piece p).subtype ∘ₗ component φ p ∘ₗ (M.grading.piece p).subtype

private theorem toLinearMap_apply (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) {p : ℤ}
    {m : M} (hm : m ∈ M.grading.piece p) : toLinearMap φ m = component φ p m := by
  rw [toLinearMap, DirectSum.homogeneousExtend_of_mem M.grading.piece _ hm]
  simp

private theorem toLinearMap_smul [DirectSum.Decomposition 𝒜]
    (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) (a : A) (m : M) :
    toLinearMap φ (a • m) = a • toLinearMap φ m := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp [add_smul, ha, hb]
  | @homogeneous i a =>
    induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
    | zero => simp
    | add m m' hm hm' => simp [smul_add, hm, hm']
    | @homogeneous p m =>
      have hm : (a : A) • (m : M) ∈ M.grading.piece (i + p) :=
        SetLike.GradedSMul.smul_mem a.property m.property
      rw [toLinearMap_apply φ hm, toLinearMap_apply φ m.property,
        coe_component_smul φ (add_comm p i) a.property]

variable [DirectSum.Decomposition 𝒜]

/-- The graded map `M ⟶ N` with components `component φ p`, for a linear form `φ` on
`N^∨ ⊗_A M`. -/
private def toHom (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) : M ⟶ N :=
  ofHom { toLinearMap φ with map_smul' := toLinearMap_smul φ }
    (LinearMap.isHomogeneous_def.2 fun p m hm ↦ by
      rw [add_zero]
      exact (toLinearMap_apply φ hm).symm ▸ SetLike.coe_mem _)

private theorem toHom_hom_apply (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) {p : ℤ}
    {m : M} (hm : m ∈ M.grading.piece p) : (toHom φ).hom m = component φ p m :=
  toLinearMap_apply φ hm

/-- For `m` in `M_p`, the functionals `ξ` on `N_p` take the value `φ (ξ ⊗ m)` at `toHom φ m`. -/
private theorem apply_toHom (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) {p : ℤ}
    (ξ : Module.Dual k (N.grading.piece p)) {m : M} (hm : m ∈ M.grading.piece p) :
    ξ (homogeneousProj N.grading.piece p ((toHom φ).hom m)) =
      (φ (dualTmul (ξ ∘ₗ homogeneousProj N.grading.piece p) m)).down := by
  rw [toHom_hom_apply φ hm, homogeneousProj_apply_of_mem _ (SetLike.coe_mem _), apply_component]

/-- A graded map is `toHom φ` if the functionals on the pieces of `N` take the same values on it. -/
private theorem toHom_eq {φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)} {f : M ⟶ N}
    (h : ∀ (p : ℤ) (ξ : Module.Dual k (N.grading.piece p)), ∀ m ∈ M.grading.piece p,
      (φ (dualTmul (ξ ∘ₗ homogeneousProj N.grading.piece p) m)).down =
        ξ (homogeneousProj N.grading.piece p (f.hom m))) : toHom φ = f :=
  hom_ext <| M.grading.linearMap_ext fun p m hm ↦ by
    rw [toHom_hom_apply φ hm, (component_eq_iff φ p m _).2 fun ξ ↦ h p ξ m hm,
      homogeneousProj_apply_of_mem _ (map_mem f hm)]

private theorem toHom_add (φ ψ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) :
    toHom (φ + ψ) = toHom φ + toHom ψ :=
  toHom_eq fun p ξ m hm ↦ by
    simp only [hom_add, LinearMap.add_apply, map_add, apply_toHom _ ξ hm, ModuleCat.hom_add,
      ULift.add_down]

private theorem toHom_smul (c : k) (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) :
    toHom (c • φ) = c • toHom φ :=
  toHom_eq fun p ξ m hm ↦ by
    simp only [hom_smul, LinearMap.smul_apply, map_smul, apply_toHom _ ξ hm, ModuleCat.hom_smul,
      ULift.smul_down]

private theorem toHom_map_comp (f : M' ⟶ M)
    (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) :
    toHom ((dualTensor N).map f ≫ φ) = f ≫ toHom φ :=
  toHom_eq fun p ξ m hm ↦ by
    rw [ModuleCat.comp_apply, dualTensor_map_dualTmul, hom_comp, LinearMap.comp_apply,
      apply_toHom φ ξ (map_mem f hm)]

private theorem toHom_dualEval : toHom (dualEval N) = 𝟙 N :=
  toHom_eq fun p ξ m _ ↦ by
    rw [dualEval_dualTmul, LinearMap.comp_apply, hom_id, LinearMap.id_apply]

variable (N) in
/-- If the homogeneous pieces of `N` are reflexive `k`-modules, for instance finite-dimensional
vector spaces, then the functor `Hom(-, N)` on graded modules is a retract of
`Hom_k(N^∨ ⊗_A -, k)`, for `N^∨ = Hom_k(N, k)`. -/
def linearYonedaRetractDualTensor : Retract ((linearYoneda k (GradedModuleCat.{max uk v} 𝒜)).obj N)
    ((dualTensor N).op ⋙
      (linearYoneda k (ModuleCat.{max uk v} k)).obj (ModuleCat.of k (ULift.{v} k))) where
  i :=
    { app P := ModuleCat.ofHom
        { toFun g := (dualTensor N).map g ≫ dualEval N
          map_add' g g' := by rw [Functor.map_add, Preadditive.add_comp]
          map_smul' c g := by rw [Functor.map_smul, Linear.smul_comp, RingHom.id_apply] }
      naturality P Q f := by
        ext g
        -- `Hom(-, N)` and `Hom_k(-, k)` act on maps by precomposition, by definition.
        exact ((dualTensor N).map_comp_assoc f.unop g (dualEval N)) }
  r :=
    { app P := ModuleCat.ofHom
        { toFun := toHom
          map_add' := toHom_add
          map_smul' := toHom_smul }
      naturality P Q f := by
        ext φ
        -- As above, both functors act on maps by precomposition.
        exact toHom_map_comp f.unop φ }
  retract := by
    ext P g
    rw [NatTrans.id_app, ModuleCat.id_apply]
    -- The composite sends `g` to `toHom ((dualTensor N).map g ≫ dualEval N)`, by definition.
    exact (toHom_map_comp g (dualEval N)).trans (by rw [toHom_dualEval, Category.comp_id])

/-- The inclusion of `linearYonedaRetractDualTensor` sends a graded map `g : M ⟶ N` to the linear
form `ξ ⊗ m ↦ ξ (g m)`. -/
@[simp↓]
theorem linearYonedaRetractDualTensor_i_app_apply (g : M ⟶ N) :
    (linearYonedaRetractDualTensor N).i.app (.op M) g = (dualTensor N).map g ≫ dualEval N :=
  (rfl)

/-- The projection of `linearYonedaRetractDualTensor` sends a linear form `φ` to the graded map
whose value at `m` in `M_p` is the element `y` of `N_p` with `ξ y = φ (ξ ⊗ m)` for all functionals
`ξ` on `N_p`. -/
theorem apply_linearYonedaRetractDualTensor_r_app
    (φ : (dualTensor N).obj M ⟶ ModuleCat.of k (ULift.{v} k)) {p : ℤ}
    (ξ : Module.Dual k (N.grading.piece p)) {m : M} (hm : m ∈ M.grading.piece p) :
    ξ (homogeneousProj N.grading.piece p
        (((linearYonedaRetractDualTensor N).r.app (.op M) φ : M ⟶ N).hom m)) =
      (φ (dualTmul (ξ ∘ₗ homogeneousProj N.grading.piece p) m)).down :=
  -- The projection sends `φ` to `toHom φ`, by definition.
  apply_toHom φ ξ hm

end Retract

end TauCeti.GradedModuleCat
