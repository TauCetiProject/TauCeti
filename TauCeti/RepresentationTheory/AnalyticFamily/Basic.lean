/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Analysis.Analytic.WeakJet.Section
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Constituents of the fibres of an analytic family of modules

Let `A` be an algebra acting on a vector space `V` through a family of actions `T x` depending
analytically on a parameter `x`, and let `W` be a fixed `A`-module. The example to have in mind is
parabolic induction from a cuspidal representation twisted by `x`, realized on a space `V`
independent of `x`, and the space `W` of automorphic forms.

An Eisenstein series defines intertwining maps from `V` to `W` that are only meromorphic in `x`. On
a finite-dimensional subspace `F` of `V`, the vectors of a given level and type, one scalar function
clears the poles near `a`, but its order of vanishing at `a` may have to grow with `F`, so there
need not be one function for all of `V`. Therefore the maps considered here are only defined on `F`:
an analytic family `E x : F → W` such that `E x (T x r v) = r • E x v` whenever `r : A` takes
`v ∈ F` to a vector of `F`.

At a parameter `a` where `E a` is not injective, its image may miss constituents of the fibre at
`a`. They nevertheless occur in `W`: if `E b` is injective for one parameter `b`, then a constituent
of the fibre at `a` that `F` meets is a quotient of a submodule of `W`. The derivatives of `E x` at
`a` supply the missing vectors: finitely many of them detect the value at `a` of a section with
values in `F` (`TauCeti.exists_forall_weakJet_eq_zero_imp_apply_eq_zero`).

It is also needed that any finite set of vectors is mapped to `F`, for all parameters near `a`, by
an element of `A` that acts as the identity on `F` at `a`. If `F` is the space of vectors of a given
level and a given type for a compact group whose action does not depend on `x`, such elements are
the projections onto `F`; if `V` is finite-dimensional then `F = V` and the element `1` do.

## Main definitions

* `TauCeti.IsAnalyticIntertwiningFamily L T E a`: the maps `E x : F → W` intertwine the actions
  `T x` with the module `W` as far as these preserve `F`, and `T` and `E` are analytic at `a`, the
  latter tested on the functionals in `L`.

## Main results

* `TauCeti.IsAnalyticIntertwiningFamily.exists_surjective`: a simple constituent of the fibre at `a`
  that `F` meets is a quotient of a submodule of `W`.
* `TauCeti.IsAnalyticIntertwiningFamily.of_adjoin_eq_top`: it is enough to check that the actions
  are analytic, and that `L` is stable, on elements generating `A`.

## References

* R. P. Langlands, *On the notion of an automorphic representation*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 203–207.
-/

public section

open Filter Topology Module
open Submodule (comp_mem_weakJetFamilies)

namespace TauCeti

variable {𝕜 P A V W D : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [Ring A] [Algebra 𝕜 A] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [Module A W] [IsScalarTower 𝕜 A W]

/-- An **analytic family of intertwining maps** at `a` on a subspace `F` of `V`: actions `T x` of
the algebra `A` on `V` and linear maps `E x` from `F` to the `A`-module `W`, for `x` in a normed
space, such that the vectors `T x r v` form analytic sections, the vectors `E x v` form families
with weak jets relative to a space `L` of functionals on `W` that is stable under `A`, and `E x`
intertwines `T x` with the action on `W` for `x` near `a`, as far as the vectors stay in `F`. -/
structure IsAnalyticIntertwiningFamily (L : Submodule 𝕜 (Dual 𝕜 W))
    (T : P → A →ₐ[𝕜] Module.End 𝕜 V) {F : Submodule 𝕜 V} (E : P → F →ₗ[𝕜] W) (a : P) : Prop where
  /-- The space of functionals is stable under the action of `A` on `W`. -/
  comp_lsmul_mem (r : A) : ∀ ℓ ∈ L, ℓ ∘ₗ Algebra.lsmul 𝕜 𝕜 W r ∈ L
  /-- The actions on `V` are analytic at `a`. -/
  action_mem (r : A) (v : V) : (fun x ↦ T x r v) ∈ analyticSections 𝕜 V a
  /-- The maps to `W` are analytic at `a`, with derivatives in `W`. -/
  apply_mem (v : F) : (fun x ↦ E x v) ∈ L.weakJetFamilies a
  /-- If `r` takes `v ∈ F` to vectors of `F` for all parameters near `a`, then the maps to `W`
  intertwine the actions of `r` on `v` for parameters near `a`. -/
  eventually_apply_action (r : A) (v : F) (hr : ∀ᶠ x in 𝓝 a, T x r v ∈ F) :
    ∀ᶠ x in 𝓝 a, ∀ h : T x r v ∈ F, E x ⟨T x r v, h⟩ = r • E x v

namespace IsAnalyticIntertwiningFamily

variable {L : Submodule 𝕜 (Dual 𝕜 W)} {T : P → A →ₐ[𝕜] Module.End 𝕜 V} {F : Submodule 𝕜 V}
  {E : P → F →ₗ[𝕜] W} {a : P}

/-- **Jets are intertwining maps.** If `r` takes `v ∈ F` to vectors `s x` of `F` for `x` near `a`,
then the jet at `a` of the image of the section `s` is `r` times the jet of the image of `v`. -/
theorem weakJet_action (h : IsAnalyticIntertwiningFamily L T E a) (hL : L.dualCoannihilator = ⊥)
    (y : P) (n : ℕ) (r : A) {v : F} {s : P → F} (hs : s ∈ analyticSections 𝕜 F a)
    (hsv : ∀ᶠ x in 𝓝 a, (s x : V) = T x r v) :
    weakJet hL a y n ⟨_, apply_mem_weakJetFamilies h.apply_mem hs⟩ =
      r • weakJet hL a y n ⟨_, h.apply_mem v⟩ := by
  refine (weakJet_congr hL y n (ψ := ⟨_, comp_mem_weakJetFamilies (h.comp_lsmul_mem r)
    (h.apply_mem v)⟩) ?_).trans (weakJet_comp hL hL y n (h.comp_lsmul_mem r) ⟨_, h.apply_mem v⟩)
  filter_upwards [hsv, h.eventually_apply_action r v (hsv.mono fun x hx ↦ hx ▸ (s x).property)]
    with x hx hx'
  have hmem : T x r v ∈ F := hx ▸ (s x).property
  simp only [Algebra.lsmul_coe, ← hx' hmem]
  exact congrArg (E x) (Subtype.ext hx)

/-- **It is enough to check generators.** The stability of `L` and the analyticity of the actions,
which are part of the definition of an analytic family of intertwining maps, hold for the
algebra `A` if they hold for the elements of a set generating it. -/
theorem of_adjoin_eq_top {G : Set A} (hG : Algebra.adjoin 𝕜 G = ⊤)
    (hL : ∀ r ∈ G, ∀ ℓ ∈ L, ℓ ∘ₗ Algebra.lsmul 𝕜 𝕜 W r ∈ L)
    (hT : ∀ r ∈ G, ∀ v, (fun x ↦ T x r v) ∈ analyticSections 𝕜 V a)
    (hE : ∀ v, (fun x ↦ E x v) ∈ L.weakJetFamilies a)
    (hET : ∀ (r : A) (v : F), (∀ᶠ x in 𝓝 a, T x r v ∈ F) →
      ∀ᶠ x in 𝓝 a, ∀ h : T x r v ∈ F, E x ⟨T x r v, h⟩ = r • E x v) :
    IsAnalyticIntertwiningFamily L T E a := by
  suffices H : ∀ r : A, (∀ ℓ ∈ L, ℓ ∘ₗ Algebra.lsmul 𝕜 𝕜 W r ∈ L) ∧
      ∀ v, (fun x ↦ T x r v) ∈ analyticSections 𝕜 V a from
    ⟨fun r ↦ (H r).1, fun r ↦ (H r).2, hE, hET⟩
  intro r
  induction hG ▸ Algebra.mem_top (R := 𝕜) (x := r) using Algebra.adjoin_induction with
  | mem r hr => exact ⟨hL r hr, hT r hr⟩
  | algebraMap c =>
    refine ⟨fun ℓ hℓ ↦ ?_, fun v ↦ by simpa using const_mem_analyticSections (c • v)⟩
    rw [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul, LinearMap.comp_id]
    exact L.smul_mem c hℓ
  | add r r' _ _ h h' =>
    refine ⟨fun ℓ hℓ ↦ ?_, fun v ↦ by simpa [Pi.add_def] using add_mem (h.2 v) (h'.2 v)⟩
    rw [map_add, LinearMap.comp_add]
    exact L.add_mem (h.1 ℓ hℓ) (h'.1 ℓ hℓ)
  | mul r r' _ _ h h' =>
    refine ⟨fun ℓ hℓ ↦ ?_, fun v ↦ ?_⟩
    · rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
      exact h'.1 _ (h.1 ℓ hℓ)
    · simpa using apply_mem_of_mem_analyticSections
        (fun _ hf _ ↦ smul_mem_analyticSections hf) h.2 (h'.2 v)

variable [CharZero 𝕜] [AddCommGroup D] [Module 𝕜 D] [Module A D] [IsSimpleModule A D]

/-- **Constituents of a fibre of an analytic family occur in the target.** Let `F` be a
finite-dimensional subspace of `V` and `E x : F → W` an analytic family of intertwining maps at `a`,
analytic on a preconnected set `S` containing `a` when tested on the separating space `L` of
functionals, and injective at one parameter `b ∈ S`. Suppose that for every finite set of vectors
some `r : A` maps them into `F` for all parameters near `a` and acts as the identity on `F` at `a`.
Let `U` be a subspace of `V` stable under the action at `a`, and `q` an equivariant map from `U` to
a simple module `D` that does not vanish on `U ∩ F`. Then `D` is a quotient of a submodule
of `W`. -/
theorem exists_surjective [FiniteDimensional 𝕜 F] (h : IsAnalyticIntertwiningFamily L T E a)
    (hL : L.dualCoannihilator = ⊥) {S : Set P} (hS : IsPreconnected S) (ha : a ∈ S) {b : P}
    (hb : b ∈ S) (hE : ∀ v, ∀ ℓ ∈ L, AnalyticOnNhd 𝕜 (fun x ↦ ℓ (E x v)) S)
    (hEb : Function.Injective (E b))
    (hFr : ∀ t : Finset V, ∃ r : A, (∀ v ∈ t, ∀ᶠ x in 𝓝 a, T x r v ∈ F) ∧ ∀ v ∈ F, T a r v = v)
    {U : Submodule 𝕜 V} (hU : ∀ r, ∀ u ∈ U, T a r u ∈ U) {q : U →ₗ[𝕜] D}
    (hq : ∀ r (u : U), q ⟨T a r u, hU r u u.property⟩ = r • q u) {u₀ : U} (hu₀ : (u₀ : V) ∈ F)
    (hqu₀ : q u₀ ≠ 0) :
    ∃ (N : Submodule A W) (f : N →ₗ[A] D), Function.Surjective f := by
  obtain ⟨y, n, hyn⟩ :=
    exists_forall_weakJet_eq_zero_imp_apply_eq_zero hL hS ha hb hE h.apply_mem hEb
  -- It is enough that an element `r` of `A` killing the first `n` jets of `E x u₀` kills `q u₀`.
  refine LinearMap.exists_surjective_of_iInf_ker_le_ker (q := LinearMap.toSpanSingleton A D (q u₀))
    (fun h0 ↦ hqu₀ (by simpa using LinearMap.congr_fun h0 1))
    (fun i ↦ LinearMap.toSpanSingleton A W (weakJet hL a y i ⟨_, h.apply_mem ⟨u₀, hu₀⟩⟩))
    (Finset.range n) fun r hr ↦ ?_
  simp only [Submodule.mem_iInf, Finset.mem_range, LinearMap.mem_ker,
    LinearMap.toSpanSingleton_apply] at hr ⊢
  by_contra hr0
  -- Otherwise some `r₂ * r₁ * r` maps `u₀` into `F` near `a` and fixes `q u₀`.
  obtain ⟨r₁, hr₁⟩ := IsSimpleModule.toSpanSingleton_surjective A hr0 (q u₀)
  rw [LinearMap.toSpanSingleton_apply] at hr₁
  obtain ⟨t, ht⟩ := exists_finset_forall_mem_span_of_mem_analyticSections
    (h.action_mem (r₁ * r) u₀)
  obtain ⟨r₂, hr₂, hr₂F⟩ := hFr t
  have hF : ∀ᶠ x in 𝓝 a, T x (r₂ * (r₁ * r)) u₀ ∈ F := by
    filter_upwards [(eventually_all_finset t).2 hr₂] with x hx
    rw [map_mul, mul_apply_eq_comp, ← Submodule.mem_comap]
    exact Submodule.span_le.2 (fun v hv ↦ Submodule.mem_comap.2 (hx v hv)) (ht x)
  -- The image of `u₀` is an analytic section with values in `F`, whose jets vanish.
  obtain ⟨p, hp⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  have hpF {u : V} (hu : u ∈ F) : (p u : V) = u := by
    simpa using congrArg Subtype.val (LinearMap.congr_fun hp ⟨u, hu⟩)
  have hs : (fun x ↦ p (T x (r₂ * (r₁ * r)) u₀)) ∈ analyticSections 𝕜 F a :=
    apply_mem_of_mem_analyticSections (E := fun _ ↦ p) (fun _ hf _ ↦ smul_mem_analyticSections hf)
      (fun v ↦ const_mem_analyticSections (p v)) (h.action_mem _ _)
  have hzero := hyn _ hs fun i hi ↦ by
    rw [h.weakJet_action hL y i (r₂ * (r₁ * r)) (v := ⟨u₀, hu₀⟩) hs (hF.mono fun x hx ↦ hpF hx),
      mul_smul, mul_smul, hr i hi, smul_zero, smul_zero]
  have hT0 : T a (r₂ * (r₁ * r)) u₀ = 0 := by
    rw [← hpF hF.self_of_nhds, hzero, Submodule.coe_zero]
  have hu : (⟨T a r₂ u₀, hU r₂ u₀ u₀.property⟩ : U) = u₀ := Subtype.ext (hr₂F _ hu₀)
  refine hqu₀ ?_
  rw [← hu, hq, ← hr₁, ← mul_smul r₁, ← mul_smul r₂, ← hq]
  exact (congrArg q (Subtype.ext hT0)).trans (map_zero q)

end IsAnalyticIntertwiningFamily

end TauCeti
