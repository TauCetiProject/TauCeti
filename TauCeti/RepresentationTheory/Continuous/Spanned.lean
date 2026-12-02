/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Topology.Algebra.Module.DualContinuity

/-!
# Continuity of representations spanned by an equivariant family

Let `K` and `L` be semirings with `L` a `K`-module, `Γ` a monoid with a topology and `ρ i`
representations of `Γ` on finite projective `K`-modules `V i`, with continuous matrix
coefficients `g ↦ f (ρ i g x)` for every `K`-linear form `f`. Suppose that addition on `L` is
continuous and that every map `a ↦ a • b` from `K` to `L` is continuous. Let `Q` be an `L`-module
with a `K`-module structure commuting with the `L`-action, and `r` a representation of `Γ` on `Q`.
If the images of a `Γ`-equivariant family of `K`-linear maps `F i : V i → Q` span `Q` over `L`,
then every `g ↦ l (r g y)`, with `l : Q →ₗ[K] L` any `K`-linear map, is continuous; in
particular every matrix coefficient of `r` is. No topology on the `V i` or on `Q` is used. The
step from `K`-valued to `L`-valued coefficients is `LinearMap.continuous_comp_of_forall_dual`.

## Main results

* `TauCeti.continuous_matrixCoeff_of_span_eq_top`: if addition on `L` and the maps `a ↦ a • b`
  are continuous, the matrix coefficients of a representation spanned by an equivariant family
  out of finite projective representations with continuous matrix coefficients are continuous.
-/

public section

namespace TauCeti

variable {K L Γ ι : Type*} {V : ι → Type*} [Semiring K] [Semiring L] [Module K L]
  [Monoid Γ] [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
  [TopologicalSpace Γ] [TopologicalSpace K] [TopologicalSpace L] [ContinuousAdd L]
  [∀ i, Module.Projective K (V i)] [∀ i, Module.Finite K (V i)]
  {ρ : ∀ i, Representation K Γ (V i)} {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q]
  [SMulCommClass K L Q] {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q}

/-- **Continuity of spanned representations.** Suppose that addition on `L` is continuous and that
every map `a ↦ a • b` from `K` to `L` is continuous, and that the `K`- and `L`-actions on `Q`
commute. If every `V i` is finite projective over `K` with continuous matrix coefficients
`g ↦ f (ρ i g x)`, and the images of a `Γ`-equivariant family of `K`-linear maps `F i : V i → Q`
span `Q` over `L`, then `g ↦ l (r g y)` is continuous for every `K`-linear `l : Q → L`. -/
theorem continuous_matrixCoeff_of_span_eq_top (hsmul : ∀ b : L, Continuous fun a : K => a • b)
    (hF : ∀ i g x, F i (ρ i g x) = r g (F i x))
    (hspan : Submodule.span L (⋃ i, Set.range (F i)) = ⊤)
    (hρ : ∀ i (f : Module.Dual K (V i)) (x : V i), Continuous fun g => f (ρ i g x))
    (l : Q →ₗ[K] L) (y : Q) : Continuous fun g => l (r g y) := by
  have hy : y ∈ Submodule.span L (⋃ i, Set.range (F i)) := hspan ▸ Submodule.mem_top
  induction hy using Submodule.span_induction generalizing l with
  | mem y hy =>
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hy
    simp only [← hF]
    exact (l ∘ₗ F i).continuous_comp_of_forall_dual hsmul fun f => hρ i f x
  | zero => simpa using continuous_const
  | add y z _ _ hy hz =>
    simp only [map_add]
    exact (hy l).add (hz l)
  | smul c y _ hy =>
    -- The scalar `c` is absorbed into the `K`-linear map: `l (c • v) = (l ∘ (c • id)) v`.
    refine (hy (l ∘ₗ (c • LinearMap.id))).congr fun g => ?_
    rw [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]

end TauCeti
