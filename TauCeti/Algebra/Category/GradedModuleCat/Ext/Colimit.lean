/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Basic

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
import TauCeti.Algebra.Category.GradedModuleCat.LocallyFinite
import TauCeti.Algebra.Homology.BalancedTor.Colimits
import TauCeti.Algebra.Homology.Ext.LeftDerived
import TauCeti.LinearAlgebra.TensorProduct.Balanced.HomRight

/-!
# Ext of graded modules turns filtered colimits into limits

Let `A` be a graded algebra over a field `k` and `N` a graded left `A`-module whose homogeneous
pieces are finite-dimensional. This file proves that for every filtered diagram of graded
`A`-modules `Mᵢ` the canonical map

`Extⁿ(colim Mᵢ, N) ⟶ lim Extⁿ(Mᵢ, N)`

is an isomorphism, for all `n`. Nothing is assumed of the modules `Mᵢ` or of the pieces of `A`. For
a sequence of modules and a general `N` this map is surjective, and its kernel is the derived limit
of the groups `Extⁿ⁻¹(Mᵢ, N)`.

The shifts `N{j}` of a degreewise finite module are degreewise finite, so the statement covers the
bigraded groups `Extⁿ(M, N{j})`.

If `Y₀ ← Y₁ ← ⋯` is a tower of spectra with mod `p` cohomology `Mᵢ = H^*(Yᵢ)`, then `colim Mᵢ` is
the continuous cohomology of the tower. For `A` the Steenrod algebra and `N = 𝔽_p` the theorem
identifies the `Ext` groups of the continuous cohomology with the limit of the `Ext` groups of the
terms, which is the algebraic part of the construction of an Adams spectral sequence for the
homotopy limit of the tower.

That `N` is degreewise finite cannot be dropped. Let `A = k[x]` with `x` in degree one and let `Mᵢ`
be the submodule `x⁻ⁱ k[x]` of `k[x, x⁻¹]`. The `Mᵢ` are free, so `Ext¹(Mᵢ, N) = 0` for all `N`. For
`N = ⨁ⱼ x⁻ʲ k[x]`, however, `Ext¹(k[x, x⁻¹], N)` is the derived limit of the system of the pieces
`N₋ᵢ = ⨁_{j ≥ i} k`, which is the nonzero space `(∏ k) / (⨁ k)`.

## Main results

* `TauCeti.GradedModuleCat.preservesCofilteredLimits_linearExtFunctor_flip_obj`: for `N`
  degreewise finite, the functor `Extⁿ(-, N)` on the opposite of the category of graded modules
  preserves cofiltered limits.
* `TauCeti.GradedModuleCat.existsUnique_mk₀_comp_eq_of_isColimit`: a compatible family of classes
  in `Extⁿ(Mᵢ, N)` comes from a unique class in `Extⁿ(colim Mᵢ, N)`.
* `TauCeti.GradedModuleCat.existsUnique_mk₀_comp_gradedExt_eq_of_isColimit`: the bigraded form, with
  the shifts of the coefficient module.

## Implementation notes

Let `K` be the right `A`-module `Hom_k(N, k)`. A graded map `g : M ⟶ N` gives the linear form
`ξ ⊗ m ↦ ξ (g m)` on `K ⊗_A M`. Conversely, as `N_p` is finite-dimensional, a linear form `φ` on
`K ⊗_A M` gives the graded map sending `m` in `M_p` to the element `y` of `N_p` with
`ξ y = φ (ξ ⊗ m)` for all functionals `ξ` on `N_p`, extended by zero to `N`. So `Hom(-, N)` is a
natural direct summand of `Hom_k(K ⊗_A -, k)`, and therefore `Extⁿ(-, N)` is a natural direct
summand of `Hom_k(Torₙ^A(K, -), k)` (`CategoryTheory.Abelian.Ext.retractHomLeftDerived`). As `Tor`
commutes with filtered colimits, the latter functor turns them into limits.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Doc. Math. 17 (2012),
  861–909, Proposition 2.2, for the Adams spectral sequence of a tower of spectra whose cohomology
  groups are bounded below and of finite type, with `N = 𝔽_p`.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Ch. VI, §5, for
  the duality between `Tor` and `Ext`.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Abelian Limits MulOpposite

universe a b t v u

section Retract

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} (N : GradedModuleCat.{max u v} 𝒜)

/-- The field `k` as an object of `ModuleCat k`, in the universe of the graded modules. -/
private abbrev base (k : Type u) [Field k] : ModuleCat.{max u v} k :=
  ModuleCat.of k (ULift.{v} k)

/-- The right `A`-module `Hom_k(N, k)`. -/
private abbrev dualModule : ModuleCat.{max u v} Aᵐᵒᵖ :=
  (BalancedTensorProduct.homRight k A (toModuleCat.obj N)).obj (base.{v} k)

/-- The functor `Hom_k(N, k) ⊗_A -` on graded modules. -/
private abbrev dualTensor : GradedModuleCat.{max u v} 𝒜 ⥤ ModuleCat.{max u v} k :=
  toModuleCat ⋙ (BalancedTensorProduct.functor k A).obj (dualModule N)

variable {N} {M M' : GradedModuleCat.{max u v} 𝒜}

/-- The value `φ (x ⊗ m)` of a map `φ : Hom_k(N, k) ⊗_A M ⟶ k` on a pure tensor. -/
private def pair (φ : (dualTensor N).obj M ⟶ base.{v} k) (x : dualModule N) (m : M) : k :=
  letI := BalancedTensorProduct.moduleRight k (dualModule N)
  letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
  (φ (BalancedTensorProduct.tmul k A x (show toModuleCat.obj M from m)) : ULift.{v} k).down

private theorem pair_add_left (φ : (dualTensor N).obj M ⟶ base.{v} k)
    (x y : dualModule N) (m : M) : pair φ (x + y) m = pair φ x m + pair φ y m := by
  let := BalancedTensorProduct.moduleRight k (dualModule N)
  let := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
  exact congrArg ULift.down
    ((congrArg φ (BalancedTensorProduct.add_tmul ..)).trans (map_add φ.hom _ _))

private theorem pair_add_right (φ : (dualTensor N).obj M ⟶ base.{v} k)
    (x : dualModule N) (m m' : M) : pair φ x (m + m') = pair φ x m + pair φ x m' := by
  let := BalancedTensorProduct.moduleRight k (dualModule N)
  let := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
  exact congrArg ULift.down
    ((congrArg φ (BalancedTensorProduct.tmul_add ..)).trans (map_add φ.hom _ _))

private theorem pair_op_smul (φ : (dualTensor N).obj M ⟶ base.{v} k)
    (a : A) (x : dualModule N) (m : M) : pair φ (op a • x) m = pair φ x (a • m) := by
  let := BalancedTensorProduct.moduleRight k (dualModule N)
  let := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
  exact congrArg (fun z ↦ ULift.down (φ z)) (BalancedTensorProduct.balance ..)

private theorem pair_smul_right (φ : (dualTensor N).obj M ⟶ base.{v} k)
    (c : k) (x : dualModule N) (m : M) : pair φ x (c • m) = c * pair φ x m := by
  let := BalancedTensorProduct.moduleRight k (dualModule N)
  let := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
  have h : (c • (show toModuleCat.obj M from m)) = (show toModuleCat.obj M from c • m) :=
    (BalancedTensorProduct.moduleLeft_smul k (toModuleCat.obj M) c m).trans
      (algebraMap_smul (M := M) A c m)
  exact congrArg ULift.down
    (((congrArg (fun z ↦ φ (BalancedTensorProduct.tmul k A x z)) h.symm).trans
      (congrArg φ (BalancedTensorProduct.tmul_smul ..))).trans (map_smul φ.hom c _))

private theorem pair_smul_left (φ : (dualTensor N).obj M ⟶ base.{v} k)
    (c : k) (x : dualModule N) (m : M) : pair φ (op (algebraMap k A c) • x) m = c * pair φ x m := by
  rw [pair_op_smul, algebraMap_smul, pair_smul_right]

private theorem pair_add (φ ψ : (dualTensor N).obj M ⟶ base.{v} k) (x : dualModule N) (m : M) :
    pair (φ + ψ) x m = pair φ x m + pair ψ x m :=
  congrArg ULift.down (LinearMap.congr_fun (ModuleCat.hom_add φ ψ) _)

private theorem pair_smul (φ : (dualTensor N).obj M ⟶ base.{v} k)
    (c : k) (x : dualModule N) (m : M) : pair (c • φ) x m = c * pair φ x m :=
  congrArg ULift.down (LinearMap.congr_fun (ModuleCat.hom_smul c φ) _)

private theorem pair_map_comp (φ : (dualTensor N).obj M ⟶ base.{v} k)
    (f : M' ⟶ M) (x : dualModule N) (m : M') :
    pair ((dualTensor N).map f ≫ φ) x m = pair φ x (f.hom m) :=
  congrArg (fun z ↦ ULift.down (φ z))
    (BalancedTensorProduct.tensorHom_tmul k (𝟙 (dualModule N)) (toModuleCat.map f) x m)

/-- The functional on `N` which is `ξ` on `N_p` and zero on the other pieces. -/
private def extend (p : ℤ) (ξ : Module.Dual k (N.grading.piece p)) : dualModule N :=
  letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj N)
  (BalancedTensorProduct.homRightObjAddEquiv k (toModuleCat.obj N) (base.{v} k)).symm
    { toFun n := ULift.up (ξ (DirectSum.decompose N.grading.piece (show N from n) p))
      map_add' n n' := congrArg ULift.up <| by
        rw [← map_add, ← DirectSum.add_apply]
        exact congrArg (fun z ↦ ξ (z p))
          (DirectSum.decompose_add N.grading.piece (show N from n) (show N from n'))
      map_smul' c n := congrArg ULift.up <| by
        have h : (show N from c • n) = c • (show N from n) :=
          (BalancedTensorProduct.moduleLeft_smul k (toModuleCat.obj N) c n).trans
            (algebraMap_smul (M := N) A c n)
        rw [h, DirectSum.decompose_smul]
        exact map_smul ξ c _ }

private theorem extend_apply (p : ℤ) (ξ : Module.Dual k (N.grading.piece p)) (n : N) :
    extend.{v} p ξ (show toModuleCat.obj N from n) =
      ULift.up (ξ (DirectSum.decompose N.grading.piece n p)) := by
  rw [extend, AddEquiv.apply_symm_apply]
  rfl

private theorem extend_add (p : ℤ) (ξ η : Module.Dual k (N.grading.piece p)) :
    extend.{v} p (ξ + η) = extend p ξ + extend p η := by
  refine BalancedTensorProduct.homRight_obj_ext k fun n ↦ ?_
  rw [BalancedTensorProduct.homRight_obj_add_apply]
  exact (extend_apply p _ n).trans
    (congrArg₂ (· + ·) (extend_apply p ξ n) (extend_apply p η n)).symm

/-- Acting by `a ∈ 𝒜 i` on the functional `ξ` in degree `p + i` gives `y ↦ ξ (a • y)` in degree
`p`. -/
private theorem op_smul_extend {i p q : ℤ} (h : p + i = q) {a : A}
    (ha : ∀ j, ∀ y ∈ N.grading.piece j, a • y ∈ N.grading.piece (j + i))
    (ξ : Module.Dual k (N.grading.piece q)) (η : Module.Dual k (N.grading.piece p))
    (hη : ∀ y, η y = ξ (DirectSum.decompose N.grading.piece (a • (y : N)) q)) :
    op a • extend.{v} q ξ = extend p η := by
  subst h
  -- the action of `a` on `N`, as a homogeneous `k`-linear map of degree `i`
  let l : N →ₗ[k] N := Module.toModuleEnd k N a
  have hl : LinearMap.IsHomogeneous l N.grading.piece N.grading.piece i :=
    LinearMap.isHomogeneous_def.2 ha
  refine BalancedTensorProduct.homRight_obj_ext k fun n ↦ ?_
  rw [BalancedTensorProduct.homRight_obj_smul_apply]
  refine (extend_apply (p + i) ξ (a • n)).trans ((extend_apply p η n).trans ?_).symm
  rw [hη]
  refine congrArg (fun z ↦ ULift.up (ξ z)) (Subtype.ext ?_)
  rw [DirectSum.decompose_of_mem_same _ (ha p _ (SetLike.coe_mem _))]
  exact hl.map_decompose p (n : N)

private theorem extend_smul (p : ℤ) (c : k) (ξ : Module.Dual k (N.grading.piece p)) :
    extend.{v} p (c • ξ) = op (algebraMap k A c) • extend p ξ :=
  (op_smul_extend (add_zero p) (fun j y hy ↦ by
    simpa [algebraMap_smul] using Submodule.smul_mem _ c hy) ξ (c • ξ) fun y ↦ by
      rw [algebraMap_smul, ← Submodule.coe_smul, DirectSum.decompose_coe, DirectSum.of_eq_same,
        map_smul, LinearMap.smul_apply]).symm

section Finite

variable [∀ p, Module.Finite k (N.grading.piece p)]

/-- The degree-`p` part of the map `M ⟶ N` given by `φ : Hom_k(N, k) ⊗_A M ⟶ k`: it sends `m` to
the element `y` of `N_p` with `ξ y = φ (ξ ⊗ m)` for all functionals `ξ` on `N_p`. -/
private def component (φ : (dualTensor N).obj M ⟶ base.{v} k) (p : ℤ) :
    M →ₗ[k] N.grading.piece p :=
  (Module.evalEquiv k (N.grading.piece p)).symm.toLinearMap ∘ₗ
    LinearMap.mk₂ k (fun m ξ ↦ pair φ (extend p ξ) m)
      (fun m m' ξ ↦ pair_add_right φ _ m m')
      (fun c m ξ ↦ pair_smul_right φ c _ m)
      (fun m ξ η ↦ by rw [extend_add, pair_add_left])
      (fun c m ξ ↦ by rw [extend_smul, pair_smul_left, smul_eq_mul])

private theorem apply_component (φ : (dualTensor N).obj M ⟶ base.{v} k) (p : ℤ)
    (ξ : Module.Dual k (N.grading.piece p)) (m : M) :
    ξ (component φ p m) = pair φ (extend p ξ) m :=
  Module.apply_evalEquiv_symm_apply k _ ξ _

/-- `component φ p m` is characterised by its pairings with the functionals on `N_p`. -/
private theorem component_eq_iff (φ : (dualTensor N).obj M ⟶ base.{v} k) (p : ℤ) (m : M)
    (y : N.grading.piece p) :
    component φ p m = y ↔ ∀ ξ : Module.Dual k (N.grading.piece p), pair φ (extend p ξ) m = ξ y := by
  simp_rw [← apply_component]
  exact ⟨fun h ξ ↦ by rw [h], fun h ↦ (Module.evalEquiv k _).injective (LinearMap.ext h)⟩

private theorem coe_component_smul (φ : (dualTensor N).obj M ⟶ base.{v} k) {i p q : ℤ}
    (h : p + i = q) {a : A} (ha : a ∈ 𝒜 i) (m : M) :
    (component φ q (a • m) : N) = a • (component φ p m : N) := by
  have hN (j : ℤ) (y : N) (hy : y ∈ N.grading.piece j) : a • y ∈ N.grading.piece (j + i) := by
    simpa [add_comm] using SetLike.GradedSMul.smul_mem ha hy
  have hy : a • (component φ p m : N) ∈ N.grading.piece q := h ▸ hN p _ (SetLike.coe_mem _)
  refine congrArg Subtype.val ((component_eq_iff φ q _ ⟨_, hy⟩).2 fun ξ ↦ ?_)
  -- the functional `y ↦ ξ (a • y)` on `N_p`
  let η : Module.Dual k (N.grading.piece p) :=
    ξ ∘ₗ ((Module.toModuleEnd k N a).restrict (fun y hy ↦ h ▸ hN p y hy) :
      N.grading.piece p →ₗ[k] N.grading.piece q)
  rw [← pair_op_smul, op_smul_extend h hN ξ η fun y ↦ ?_, ← apply_component]
  · rfl
  · refine congrArg ξ (Subtype.ext ?_)
    exact (DirectSum.decompose_of_mem_same _ (h ▸ hN p _ (SetLike.coe_mem y))).symm

/-- The `k`-linear map `M ⟶ N` with components `component φ p`. -/
private def toLinearMap (φ : (dualTensor N).obj M ⟶ base.{v} k) : M →ₗ[k] N :=
  DirectSum.toModule k ℤ N (fun p ↦ (N.grading.piece p).subtype ∘ₗ component φ p ∘ₗ
    (M.grading.piece p).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv M.grading.piece).toLinearMap

private theorem toLinearMap_apply (φ : (dualTensor N).obj M ⟶ base.{v} k) {p : ℤ} {m : M}
    (hm : m ∈ M.grading.piece p) : toLinearMap φ m = component φ p m := by
  rw [toLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply_coe M.grading.piece p ⟨m, hm⟩, DirectSum.toModule_lof]
  rfl

private theorem toLinearMap_smul [GradedAlgebra 𝒜] (φ : (dualTensor N).obj M ⟶ base.{v} k) (a : A)
    (m : M) : toLinearMap φ (a • m) = a • toLinearMap φ m := by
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

/-- The graded map `M ⟶ N` with components `component φ p`, for `φ : Hom_k(N, k) ⊗_A M ⟶ k`. -/
private def toHom [GradedAlgebra 𝒜] (φ : (dualTensor N).obj M ⟶ base.{v} k) : M ⟶ N :=
  ofHom { toLinearMap φ with map_smul' := toLinearMap_smul φ }
    (LinearMap.isHomogeneous_def.2 fun p m hm ↦ by
      rw [add_zero]
      exact (toLinearMap_apply φ hm).symm ▸ SetLike.coe_mem _)

variable [GradedAlgebra 𝒜]

/-- A graded map is `toHom φ` if it pairs with functionals on the pieces of `N` as `φ` does. -/
private theorem toHom_eq (φ : (dualTensor N).obj M ⟶ base.{v} k) (f : M ⟶ N)
    (h : ∀ (p : ℤ) (ξ : Module.Dual k (N.grading.piece p)) (m : M) (hm : m ∈ M.grading.piece p),
      pair φ (extend p ξ) m = ξ ⟨f.hom m, map_mem f hm⟩) : toHom φ = f :=
  hom_ext <| M.grading.linearMap_ext fun p m hm ↦ (toLinearMap_apply φ hm).trans <|
    congrArg Subtype.val ((component_eq_iff φ p m ⟨f.hom m, map_mem f hm⟩).2 fun ξ ↦ h p ξ m hm)

private theorem pair_extend (φ : (dualTensor N).obj M ⟶ base.{v} k) {p : ℤ}
    (ξ : Module.Dual k (N.grading.piece p)) {m : M} (hm : m ∈ M.grading.piece p) :
    pair φ (extend p ξ) m = ξ ⟨(toHom φ).hom m, map_mem _ hm⟩ := by
  rw [← apply_component]
  exact congrArg ξ (Subtype.ext (toLinearMap_apply φ hm).symm)

private theorem toHom_add (φ ψ : (dualTensor N).obj M ⟶ base.{v} k) :
    toHom (φ + ψ) = toHom φ + toHom ψ :=
  toHom_eq _ _ fun p ξ m hm ↦ by
    rw [pair_add, pair_extend φ ξ hm, pair_extend ψ ξ hm, ← map_add]
    rfl

private theorem toHom_smul (c : k) (φ : (dualTensor N).obj M ⟶ base.{v} k) :
    toHom (c • φ) = c • toHom φ :=
  toHom_eq _ _ fun p ξ m hm ↦ by
    rw [pair_smul, pair_extend φ ξ hm, ← smul_eq_mul, ← map_smul]
    rfl

private theorem toHom_map_comp (f : M' ⟶ M) (φ : (dualTensor N).obj M ⟶ base.{v} k) :
    toHom ((dualTensor N).map f ≫ φ) = f ≫ toHom φ :=
  toHom_eq _ _ fun p ξ m hm ↦ by
    rw [pair_map_comp, pair_extend φ ξ (map_mem f hm)]
    rfl

end Finite

/-- The evaluation `Hom_k(N, k) ⊗_A N ⟶ k`. -/
private def ev : (dualTensor N).obj N ⟶ base.{v} k :=
  letI := BalancedTensorProduct.moduleRight k (dualModule N)
  letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj N)
  ModuleCat.ofHom <| BalancedTensorProduct.lift
    { toFun x := BalancedTensorProduct.homRightObjAddEquiv k (toModuleCat.obj N) (base.{v} k) x
      map_add' x y := map_add _ x y
      map_smul' c x := LinearMap.ext fun n ↦
        (congrArg (fun y : dualModule N ↦ y n)
          (BalancedTensorProduct.moduleRight_smul k (dualModule N) c x)).trans <|
        (BalancedTensorProduct.homRight_obj_smul_apply k (toModuleCat.obj N) (base.{v} k)
          (op (algebraMap k A c)) x n).trans <|
          (congrArg _ (BalancedTensorProduct.moduleLeft_smul k (toModuleCat.obj N) c n).symm).trans
            (map_smul (BalancedTensorProduct.homRightObjAddEquiv k (toModuleCat.obj N)
              (base.{v} k) x) c n) }
    fun a x n ↦ BalancedTensorProduct.homRight_obj_smul_apply k (toModuleCat.obj N) (base.{v} k)
      (op a) x n

private theorem pair_ev (x : dualModule N) (n : N) :
    pair ev x n = (x (show toModuleCat.obj N from n) : ULift.{v} k).down :=
  letI := BalancedTensorProduct.moduleRight k (dualModule N)
  letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj N)
  congrArg ULift.down (BalancedTensorProduct.lift_tmul _ _ x _)

/-- Maps out of `Hom_k(N, k) ⊗_A M` are determined by their values on pure tensors. -/
private theorem hom_eq_of_pair {φ ψ : (dualTensor N).obj M ⟶ base.{v} k}
    (h : ∀ x m, pair φ x m = pair ψ x m) : φ = ψ :=
  BalancedTensorProduct.tensorObj_hom_ext k fun x m ↦ ULift.down_injective (h x m)

variable (N) in
/-- For `N` degreewise finite, the functor `Hom(-, N)` on graded modules is a retract of
`Hom_k(Hom_k(N, k) ⊗_A -, k)`. -/
private def linearYonedaRetract [GradedAlgebra 𝒜] [∀ p, Module.Finite k (N.grading.piece p)] :
    Retract ((linearYoneda k (GradedModuleCat.{max u v} 𝒜)).obj N)
      ((dualTensor N).op ⋙ (linearYoneda k (ModuleCat.{max u v} k)).obj (base.{v} k)) where
  i :=
    { app P := ModuleCat.ofHom
        { toFun g := (dualTensor N).map g ≫ ev
          map_add' g g' := hom_eq_of_pair fun x m ↦ by
            rw [pair_add, pair_map_comp, pair_map_comp, pair_map_comp, ← pair_add_right]
            rfl
          map_smul' c g := hom_eq_of_pair fun x m ↦ by
            rw [RingHom.id_apply, pair_smul, pair_map_comp, pair_map_comp, ← pair_smul_right]
            rfl }
      naturality P Q f := by
        ext g
        exact (congrArg (· ≫ ev) ((dualTensor N).map_comp f.unop g)).trans (Category.assoc _ _ _) }
  r :=
    { app P := ModuleCat.ofHom
        { toFun := toHom
          map_add' := toHom_add
          map_smul' := toHom_smul }
      naturality P Q f := by
        ext φ
        exact toHom_map_comp f.unop φ }
  retract := by
    ext P g
    refine (toHom_map_comp g ev).trans ((congrArg (g ≫ ·) ?_).trans (Category.comp_id g))
    refine toHom_eq _ _ fun p ξ n hn ↦ ?_
    rw [pair_ev, extend_apply, DirectSum.decompose_of_mem _ hn, DirectSum.of_eq_same]
    rfl

end Retract

section Main

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] [HasExt.{t} (GradedModuleCat.{max u v} 𝒜)]
  (N : GradedModuleCat.{max u v} 𝒜) [∀ p, Module.Finite k (N.grading.piece p)] (n : ℕ)

/-- **`Ext` turns filtered colimits into limits.** Let `N` be a graded module over a graded algebra
over a field `k`, with finite-dimensional homogeneous pieces. Then the functor `Extⁿ(-, N)`, from
the opposite of the category of graded modules to `k`-modules, preserves cofiltered limits, which
are the filtered colimits of graded modules. -/
instance preservesCofilteredLimits_linearExtFunctor_flip_obj :
    PreservesCofilteredLimitsOfSize.{max u v, max u v}
      ((linearExtFunctor.{t} k (GradedModuleCat.{max u v} 𝒜) n).flip.obj N) where
  preserves_cofiltered_limits J _ _ := by
    have : Injective (base.{v} k) :=
      have := Module.injective_of_isSemisimpleRing k (ULift.{v} k)
      Module.injective_object_of_injective_module k _
    -- the left derived functors of `Hom_k(N, k) ⊗_A -` on graded modules are `Torₙ`
    have : PreservesColimitsOfShape Jᵒᵖ
        (toModuleCat (𝒜 := 𝒜) ⋙ (BalancedTor k A n).obj (dualModule.{v} N)) := inferInstance
    have : PreservesColimitsOfShape Jᵒᵖ ((dualTensor.{v} N).leftDerived n) :=
      @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
        (Functor.leftDerivedPrecompIso toModuleCat (Iso.refl _) n) this
    exact Ext.preservesLimitsOfShape_linearExtFunctor_flip_obj (linearYonedaRetract.{v} N) n

variable {J : Type b} [Category.{a} J] [IsFiltered J] [UnivLE.{a, max u v}]
  [UnivLE.{b, max u v}] [UnivLE.{b, t}] {D : J ⥤ GradedModuleCat.{max u v} 𝒜} {c : Cocone D}

/-- **Classes in the `Ext` of a filtered colimit.** Let `N` be a graded module with
finite-dimensional homogeneous pieces, and `c` a colimit of a filtered diagram `D` of graded
modules. Every family of classes in `Extⁿ(D j, N)` compatible with the maps of the diagram is the
restriction of a unique class in `Extⁿ(c.pt, N)`. -/
theorem existsUnique_mk₀_comp_eq_of_isColimit (hc : IsColimit c) (x : ∀ j, Ext.{t} (D.obj j) N n)
    (hx : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (D.map f)).comp (x j) (zero_add n) = x i) :
    ∃! y : Ext.{t} c.pt N n, ∀ j, (Ext.mk₀ (c.ι.app j)).comp y (zero_add n) = x j := by
  let F := (linearExtFunctor.{t} k (GradedModuleCat.{max u v} 𝒜) n).flip.obj N
  have : PreservesCofilteredLimitsOfSize.{a, b} F :=
    preservesCofilteredLimitsOfSize_of_univLE.{max u v, max u v, a, b} F
  have h := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves (F ⋙ forget _) hc.op⟩
  obtain ⟨y, hy, hy'⟩ := h (fun j ↦ x j.unop) fun f ↦ hx f.unop
  exact ⟨y, fun j ↦ hy (.op j), fun z hz ↦ hy' z fun j ↦ hz j.unop⟩

/-- **Classes in the bigraded `Ext` of a filtered colimit.** Let `N` be a graded module with
finite-dimensional homogeneous pieces, and `c` a colimit of a filtered diagram `D` of graded
modules. Every family of classes in `Extⁿ(D i, N{j})` compatible with the maps of the diagram is the
restriction of a unique class in `Extⁿ(c.pt, N{j})`. -/
theorem existsUnique_mk₀_comp_gradedExt_eq_of_isColimit (hc : IsColimit c) (j : ℤ)
    (x : ∀ i, GradedExt.{t} (shift 𝒜) (D.obj i) N n j)
    (hx : ∀ {i i' : J} (f : i ⟶ i'), (Ext.mk₀ (D.map f)).comp (x i') (zero_add n) = x i) :
    ∃! y : GradedExt.{t} (shift 𝒜) c.pt N n j,
      ∀ i, (Ext.mk₀ (c.ι.app i)).comp y (zero_add n) = x i :=
  existsUnique_mk₀_comp_eq_of_isColimit.{a, b, t, v, u} _ n hc x hx

end Main

end TauCeti.GradedModuleCat
