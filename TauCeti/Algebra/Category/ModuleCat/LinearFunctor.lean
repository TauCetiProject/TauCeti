/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.CategoryTheory.Linear.BalancedEvaluation
import TauCeti.LinearAlgebra.Pi.Retract

/-!
# Linear functors on finitely generated projective modules

Let `k` be a commutative ring and `F` a `k`-linear functor from `k`-modules to `k`-modules. An
element `v` of a module `V` is a linear map `k → V`, `1 ↦ v`, so it induces a map `F(k) → F(V)`.
Together these form the natural `k`-linear map

`F(k) ⊗[k] V → F(V)`,  `c ⊗ v ↦ F(1 ↦ v)(c)`

(`CategoryTheory.Functor.tensorMap`). It is natural in `V`
(`CategoryTheory.Functor.tensorMap_naturality`) and in `F`
(`CategoryTheory.NatTrans.app_tensorMap`). It is bijective when `V` is finitely generated and
projective (`CategoryTheory.Functor.tensorMap_bijective`): the identity of `V` is a finite sum of
maps `V → k → V`, and `F` preserves finite sums. No exactness of `F` is needed.

For `F = Hom(M, -)` this is the map `dualTensorHom`, whose bijectivity for finitely generated
projective `V` is Mathlib's `dualTensorHom_bijective_of_finite_projective_right`; for `F` the
cohomology of a space with varying coefficients it is a universal coefficient theorem, see
`TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Tensor`.

The evaluation map `CategoryTheory.Functor.balancedEvaluation` of a linear functor on any linear
category is, at the source object `k`, a map `Hom(k, V) ⊗ F(k) → F(V)` with the tensor product
balanced over `End(k)`. Since the endomorphisms of `k` are scalars, that tensor product is
`F(k) ⊗[k] V`, and bijectivity of the tensor map is deduced from
`CategoryTheory.Functor.balancedEvaluation_bijective_of_sum_id`.

## References

* N. Bourbaki, *Algebra I*, Chapter II, §4, No. 2 (the canonical homomorphism
  `Hom(E, F) ⊗ G → Hom(E, F ⊗ G)` for finitely generated projective `G`).
-/

public section

noncomputable section

open CategoryTheory TensorProduct TauCeti

universe v w

namespace CategoryTheory

variable {k : Type w} [CommRing k]

namespace Functor

variable (F G : ModuleCat.{w} k ⥤ ModuleCat.{v} k) [F.Additive] [F.Linear k]
  [G.Additive] [G.Linear k]

/-- **The tensor map of a linear functor**: for a `k`-linear functor `F` between categories of
`k`-modules, the `k`-linear map `F(k) ⊗[k] V → F(V)` sending `c ⊗ v` to the image of `c` under `F`
applied to `k → V`, `1 ↦ v` (`CategoryTheory.Functor.tensorMap_tmul`). -/
def tensorMap (V : ModuleCat.{w} k) : F.obj (ModuleCat.of k k) ⊗[k] V →ₗ[k] F.obj V :=
  TensorProduct.lift <| LinearMap.flip <|
    (ModuleCat.homLinearEquiv (S := k)).toLinearMap ∘ₗ F.mapLinearMap k ∘ₗ
      (ModuleCat.homSelfLinearEquiv k V).symm.toLinearMap

/-- The tensor map sends `c ⊗ v` to the image of `c` under `F` applied to `k → V`, `1 ↦ v`. -/
@[simp]
theorem tensorMap_tmul (V : ModuleCat.{w} k) (c : F.obj (ModuleCat.of k k)) (v : V) :
    F.tensorMap V (c ⊗ₜ v) = F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)) c :=
  congrArg (fun h : ModuleCat.of k k ⟶ V ↦ F.map h c)
    (ModuleCat.homSelfLinearEquiv_symm_apply (S := k) v)

/-- The tensor map `F(k) ⊗[k] V → F(V)` is natural in the module `V`. -/
theorem tensorMap_naturality {V W : ModuleCat.{w} k} (g : V ⟶ W)
    (x : F.obj (ModuleCat.of k k) ⊗[k] V) :
    F.tensorMap W (g.hom.lTensor _ x) = F.map g (F.tensorMap V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.map_add, hx, hy]
  | tmul c v =>
    simp [← ModuleCat.ofHom_toSpanSingleton_comp]

variable {F G} in
/-- The tensor map `F(k) ⊗[k] V → F(V)` is natural in the linear functor `F`. -/
theorem _root_.CategoryTheory.NatTrans.app_tensorMap (α : F ⟶ G) (V : ModuleCat.{w} k)
    (x : F.obj (ModuleCat.of k k) ⊗[k] V) :
    α.app V (F.tensorMap V x) = G.tensorMap V ((α.app (ModuleCat.of k k)).hom.rTensor V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.map_add, hx, hy]
  | tmul c v =>
    rw [LinearMap.rTensor_tmul, tensorMap_tmul, tensorMap_tmul]
    exact ConcreteCategory.congr_hom (α.naturality _) c

attribute [local instance] endModule in
/-- **A linear functor on a finitely generated projective module is determined by its value on the
ring**: the tensor map `F(k) ⊗[k] V → F(V)` is bijective. The identity of `V` is a finite sum
`∑ᵢ φᵢ(-) vᵢ` with `φᵢ : V → k` and `vᵢ ∈ V`, and the inverse sends `x` to `∑ᵢ F(φᵢ)(x) ⊗ vᵢ`. -/
theorem tensorMap_bijective (V : ModuleCat.{w} k) [Module.Finite k V] [Module.Projective k V] :
    Function.Bijective (F.tensorMap V) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective k V
  have hsum : ∑ i : Fin n, ModuleCat.ofHom (LinearMap.proj i ∘ₗ g) ≫
      ModuleCat.ofHom (f ∘ₗ LinearMap.single k (fun _ ↦ k) i) = 𝟙 V := by
    apply ModuleCat.hom_ext
    simpa [LinearMap.comp_assoc] using LinearMap.sum_comp_eq_id_of_comp_eq_id hfg
  -- `h ⊗ c ↦ c ⊗ h 1` is onto; followed by the tensor map it is the balanced evaluation at `k`.
  let ψ : BalancedTensorProduct k (End (ModuleCat.of k k)) (ModuleCat.of k k ⟶ V)
      (F.obj (ModuleCat.of k k)) →ₗ[k] F.obj (ModuleCat.of k k) ⊗[k] V :=
    BalancedTensorProduct.lift
      ((TensorProduct.mk k _ V).flip ∘ₗ (ModuleCat.homSelfLinearEquiv k V).toLinearMap)
        fun a h c ↦ by
      -- An endomorphism of `k` is a scalar.
      obtain ⟨r, ha⟩ : ∃ r : k, a.asHom = r • 𝟙 _ := ⟨a.asHom.hom 1, by ext; simp⟩
      simp [End.smul_left, ha]
  have hψt (h : ModuleCat.of k k ⟶ V) (c : F.obj (ModuleCat.of k k)) :
      ψ (.tmul k _ h c) = c ⊗ₜ h.hom 1 := by
    rw [show ψ (.tmul k _ h c) = c ⊗ₜ ModuleCat.homSelfLinearEquiv k V h from
      BalancedTensorProduct.lift_tmul _ _ h c, ModuleCat.homSelfLinearEquiv_apply]
  have hψ : F.tensorMap V ∘ₗ ψ = F.balancedEvaluation (ModuleCat.of k k) V :=
    BalancedTensorProduct.hom_ext fun h c ↦ by
      have hh : ModuleCat.ofHom (LinearMap.toSpanSingleton k V (h.hom 1)) = h := by
        simpa using (ModuleCat.homSelfLinearEquiv k V).symm_apply_apply h
      simp [hψt, hh]
  have hs : Function.Surjective ψ := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact (LinearMap.range ψ).add_mem hx hy
    | tmul c v =>
      exact ⟨.tmul k _ (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)) c, by simp [hψt]⟩
  have hb := F.balancedEvaluation_bijective_of_sum_id _ _ hsum
  rw [← hψ, LinearMap.coe_comp] at hb
  exact ⟨.of_comp_right hb.1 hs, .of_comp hb.2⟩

/-- The tensor map of a linear functor on a finitely generated projective module, as a `k`-linear
equivalence `F(k) ⊗[k] V ≃ₗ[k] F(V)`. -/
def tensorEquiv (V : ModuleCat.{w} k) [Module.Finite k V] [Module.Projective k V] :
    F.obj (ModuleCat.of k k) ⊗[k] V ≃ₗ[k] F.obj V :=
  .ofBijective _ (F.tensorMap_bijective V)

/-- The equivalence `CategoryTheory.Functor.tensorEquiv` is the tensor map. -/
@[simp]
theorem tensorEquiv_apply (V : ModuleCat.{w} k) [Module.Finite k V] [Module.Projective k V]
    (x : F.obj (ModuleCat.of k k) ⊗[k] V) : F.tensorEquiv V x = F.tensorMap V x :=
  (rfl)

end Functor

end CategoryTheory
