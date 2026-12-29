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
analytically on a parameter `x`, and let `E x : V → W` be an analytic family of intertwining maps to
a fixed `A`-module `W`. The example to have in mind is parabolic induction from a cuspidal
representation twisted by `x`, realized on a space `V` independent of `x`, and the map given by an
Eisenstein series, multiplied by a scalar function to clear its poles, with values in the space of
automorphic forms.

At a parameter `a` where `E a` is not injective, the image of `E a` misses some constituents of the
fibre at `a`. They nevertheless occur in `W`: if `E b` is injective for one parameter `b`, on a
finite-dimensional subspace `F` that the constituent meets, then the constituent is a quotient of a
submodule of `W`. The derivatives of `E x` at `a` supply the missing vectors: they are intertwining
maps on the module of analytic sections of the family, and finitely many of them detect the value of
a section at `a`
(`TauCeti.exists_forall_weakJet_eq_zero_imp_apply_eq_zero`).

The space `V` can be infinite-dimensional. What is needed is that `F` can be reached from any
finite set of vectors by an element of `A` that acts as the identity on `F` at `a`. If `F` is the
space of vectors of a given level and a given type for a compact group whose action does not depend
on `x`, such elements are the projections onto `F`; if `V` is finite-dimensional then `F = V` and
the element `1` do.

## Main definitions

* `TauCeti.IsAnalyticIntertwiningFamily L T E a`: the maps `E x` intertwine the actions `T x` with
  the module `W`, and `T` and `E` are analytic at `a`, the latter tested on the functionals in `L`.

## Main results

* `TauCeti.IsAnalyticIntertwiningFamily.exists_surjective`: a simple constituent of the fibre at `a`
  is a quotient of a submodule of `W`.
* `TauCeti.IsAnalyticIntertwiningFamily.exists_surjective_of_finiteDimensional`: the case of a
  finite-dimensional `V`.
* `TauCeti.IsAnalyticIntertwiningFamily.of_adjoin_eq_top`: it is enough to check the conditions on
  elements generating `A`.

## References

* R. P. Langlands, *On the notion of an automorphic representation*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 203–207.
-/

public section

open Filter Topology Module

namespace TauCeti

variable {𝕜 P A V W D : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- An intertwining relation between operators `R x` on `V` and `B` on `W` that holds for each
vector of `V` near `a` holds along analytic sections. -/
private theorem eventually_apply_section {a : P} {E : P → V →ₗ[𝕜] W} {R : P → V →ₗ[𝕜] V}
    {B : W →ₗ[𝕜] W} (h : ∀ v, ∀ᶠ x in 𝓝 a, E x (R x v) = B (E x v)) {s : P → V}
    (hs : s ∈ analyticSections 𝕜 V a) : ∀ᶠ x in 𝓝 a, E x (R x (s x)) = B (E x (s x)) := by
  obtain ⟨t, ht⟩ := exists_finset_forall_mem_span_of_mem_analyticSections hs
  filter_upwards [(eventually_all_finset t).2 fun v _ ↦ h v] with x hx
  exact LinearMap.eqOn_span (f := E x ∘ₗ R x) (g := B ∘ₗ E x) hx (ht x)

variable [CompleteSpace 𝕜] [Ring A] [Algebra 𝕜 A] [Module A W] [IsScalarTower 𝕜 A W]

/-- An **analytic family of intertwining maps** at `a`: actions `T x` of the algebra `A` on `V` and
linear maps `E x` from `V` to the `A`-module `W`, for `x` in a normed space, such that `E x`
intertwines `T x` with the action on `W` for `x` near `a`, the vectors `T x r v` form analytic
sections, and the vectors `E x v` form families with weak jets relative to a space `L` of
functionals on `W` that is stable under `A`. -/
structure IsAnalyticIntertwiningFamily (L : Submodule 𝕜 (Dual 𝕜 W))
    (T : P → A →ₐ[𝕜] Module.End 𝕜 V) (E : P → V →ₗ[𝕜] W) (a : P) : Prop where
  /-- The space of functionals is stable under the action of `A` on `W`. -/
  comp_lsmul_mem (r : A) : ∀ ℓ ∈ L, ℓ ∘ₗ Algebra.lsmul 𝕜 𝕜 W r ∈ L
  /-- The actions on `V` are analytic at `a`. -/
  action_mem (r : A) (v : V) : (fun x ↦ T x r v) ∈ analyticSections 𝕜 V a
  /-- The maps to `W` are analytic at `a`, with derivatives in `W`. -/
  apply_mem (v : V) : (fun x ↦ E x v) ∈ weakJetFamilies L a
  /-- The maps to `W` are intertwining maps for parameters near `a`. -/
  eventually_apply_action (r : A) (v : V) : ∀ᶠ x in 𝓝 a, E x (T x r v) = r • E x v

namespace IsAnalyticIntertwiningFamily

variable {L : Submodule 𝕜 (Dual 𝕜 W)} {T : P → A →ₐ[𝕜] Module.End 𝕜 V} {E : P → V →ₗ[𝕜] W} {a : P}

/-- The action of `A` preserves analytic sections. -/
theorem action_mem_analyticSections (h : IsAnalyticIntertwiningFamily L T E a) (r : A) {s : P → V}
    (hs : s ∈ analyticSections 𝕜 V a) : (fun x ↦ T x r (s x)) ∈ analyticSections 𝕜 V a :=
  apply_mem_of_mem_analyticSections (fun _ hf _ ↦ smul_mem_analyticSections hf) (h.action_mem r) hs

/-- The intertwining relation holds along analytic sections. -/
theorem eventually_apply_action_section (h : IsAnalyticIntertwiningFamily L T E a) (r : A)
    {s : P → V} (hs : s ∈ analyticSections 𝕜 V a) :
    ∀ᶠ x in 𝓝 a, E x (T x r (s x)) = r • E x (s x) :=
  eventually_apply_section (B := Algebra.lsmul 𝕜 𝕜 W r) (h.eventually_apply_action r) hs

/-- **Jets are intertwining maps.** The jet at `a` of the image of the section `x ↦ T x r (s x)` is
`r` times the jet of the image of `s`. -/
theorem weakJet_action (h : IsAnalyticIntertwiningFamily L T E a) (hL : L.dualCoannihilator = ⊥)
    (y : P) (n : ℕ) (r : A) {s : P → V} (hs : s ∈ analyticSections 𝕜 V a) :
    weakJet hL a y n
        ⟨_, apply_mem_weakJetFamilies h.apply_mem (h.action_mem_analyticSections r hs)⟩ =
      r • weakJet hL a y n ⟨_, apply_mem_weakJetFamilies h.apply_mem hs⟩ :=
  (weakJet_congr hL y n
    (φ := ⟨_, apply_mem_weakJetFamilies h.apply_mem (h.action_mem_analyticSections r hs)⟩)
    (ψ := ⟨_, comp_mem_weakJetFamilies (h.comp_lsmul_mem r)
    (apply_mem_weakJetFamilies h.apply_mem hs)⟩) (h.eventually_apply_action_section r hs)).trans
    (weakJet_comp hL hL y n (h.comp_lsmul_mem r) ⟨_, apply_mem_weakJetFamilies h.apply_mem hs⟩)

/-- **It is enough to check generators.** If the conditions defining an analytic family of
intertwining maps hold for the elements of a set generating the algebra `A`, then they hold
for `A`. -/
theorem of_adjoin_eq_top {G : Set A} (hG : Algebra.adjoin 𝕜 G = ⊤)
    (hL : ∀ r ∈ G, ∀ ℓ ∈ L, ℓ ∘ₗ Algebra.lsmul 𝕜 𝕜 W r ∈ L)
    (hT : ∀ r ∈ G, ∀ v, (fun x ↦ T x r v) ∈ analyticSections 𝕜 V a)
    (hE : ∀ v, (fun x ↦ E x v) ∈ weakJetFamilies L a)
    (hET : ∀ r ∈ G, ∀ v, ∀ᶠ x in 𝓝 a, E x (T x r v) = r • E x v) :
    IsAnalyticIntertwiningFamily L T E a := by
  suffices H : ∀ r : A, (∀ ℓ ∈ L, ℓ ∘ₗ Algebra.lsmul 𝕜 𝕜 W r ∈ L) ∧
      (∀ v, (fun x ↦ T x r v) ∈ analyticSections 𝕜 V a) ∧
      ∀ v, ∀ᶠ x in 𝓝 a, E x (T x r v) = r • E x v from
    ⟨fun r ↦ (H r).1, fun r ↦ (H r).2.1, hE, fun r ↦ (H r).2.2⟩
  intro r
  induction hG ▸ Algebra.mem_top (R := 𝕜) (x := r) using Algebra.adjoin_induction with
  | mem r hr => exact ⟨hL r hr, hT r hr, hET r hr⟩
  | algebraMap c =>
    refine ⟨fun ℓ hℓ ↦ ?_, fun v ↦ ?_, fun v ↦ .of_forall fun x ↦ ?_⟩
    · rw [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul,
        LinearMap.comp_id]
      exact L.smul_mem c hℓ
    · simpa using const_mem_analyticSections (c • v)
    · simp
  | add r r' _ _ h h' =>
    refine ⟨fun ℓ hℓ ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [map_add, LinearMap.comp_add]
      exact L.add_mem (h.1 ℓ hℓ) (h'.1 ℓ hℓ)
    · simpa [Pi.add_def] using add_mem (h.2.1 v) (h'.2.1 v)
    · filter_upwards [h.2.2 v, h'.2.2 v] with x hx hx'
      simp [add_smul, hx, hx']
  | mul r r' _ _ h h' =>
    refine ⟨fun ℓ hℓ ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
      exact h'.1 _ (h.1 ℓ hℓ)
    · simpa using apply_mem_of_mem_analyticSections
        (fun _ hf _ ↦ smul_mem_analyticSections hf) h.2.1 (h'.2.1 v)
    · filter_upwards [h'.2.2 v, eventually_apply_section (B := Algebra.lsmul 𝕜 𝕜 W r) h.2.2
        (h'.2.1 v)] with x hx hx'
      simpa [hx, mul_smul] using hx'

variable [CharZero 𝕜] [AddCommGroup D] [Module 𝕜 D] [Module A D] [IsSimpleModule A D]

/-- **Constituents of a fibre of an analytic family occur in the target.** Let `E` be an analytic
family of intertwining maps at `a`, analytic on a preconnected set `S` containing `a` when tested on
the separating space `L` of functionals, and injective on a finite-dimensional subspace `F` of `V`
at one parameter `b ∈ S`. Suppose that for every finite set of vectors some `r : A` maps them into
`F` for all parameters near `a` and acts as the identity on `F` at `a`. Let `U` be a subspace of `V`
stable under the action at `a`, and `q` an equivariant map from `U` to a simple module `D` that does
not vanish on `U ∩ F`. Then `D` is a quotient of a submodule of `W`. -/
theorem exists_surjective (h : IsAnalyticIntertwiningFamily L T E a)
    (hL : L.dualCoannihilator = ⊥) {S : Set P} (hS : IsPreconnected S) (ha : a ∈ S) {b : P}
    (hb : b ∈ S) (hE : ∀ v, ∀ ℓ ∈ L, AnalyticOnNhd 𝕜 (fun x ↦ ℓ (E x v)) S)
    {F : Submodule 𝕜 V} [FiniteDimensional 𝕜 F] (hF : Disjoint F (E b).ker)
    (hFr : ∀ t : Finset V, ∃ r : A, (∀ v ∈ t, ∀ᶠ x in 𝓝 a, T x r v ∈ F) ∧ ∀ v ∈ F, T a r v = v)
    {U : Submodule 𝕜 V} (hU : ∀ r, ∀ u ∈ U, T a r u ∈ U) {q : U →ₗ[𝕜] D}
    (hq : ∀ r (u : U), q ⟨T a r u, hU r u u.property⟩ = r • q u) {u₀ : U} (hu₀ : (u₀ : V) ∈ F)
    (hqu₀ : q u₀ ≠ 0) :
    ∃ (N : Submodule A W) (f : N →ₗ[A] D), Function.Surjective f := by
  obtain ⟨y, n, hyn⟩ :=
    exists_forall_weakJet_eq_zero_imp_apply_eq_zero hL hS ha hb hE h.apply_mem hF
  -- `A` acts on functions `s : P → V` by `(r • s) x = T x r (s x)`.
  let : ∀ _ : P, Module A V := fun x ↦ Module.compHom V (T x).toRingHom
  let : Module A (P → V) := @Pi.module P (fun _ ↦ V) A _ _ this
  -- The module of analytic sections with value in `U` at `a`, its evaluation in `D`, and its jets.
  let Q : Submodule A (P → V) :=
    { carrier := {s | s ∈ analyticSections 𝕜 V a ∧ s a ∈ U}
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      add_mem' := fun hs ht ↦ ⟨add_mem hs.1 ht.1, add_mem hs.2 ht.2⟩
      smul_mem' := fun r _ hs ↦ ⟨h.action_mem_analyticSections r hs.1, hU r _ hs.2⟩ }
  let ev : Q →ₗ[A] D :=
    { toFun := fun s ↦ q ⟨_, s.property.2⟩
      map_add' := fun s t ↦ map_add q ⟨_, s.property.2⟩ ⟨_, t.property.2⟩
      map_smul' := fun r s ↦ hq r ⟨_, s.property.2⟩ }
  let jet (i : ℕ) : Q →ₗ[A] W :=
    { toFun := fun s ↦ weakJet hL a y i ⟨_, apply_mem_weakJetFamilies h.apply_mem s.property.1⟩
      map_add' := fun s t ↦ by
        rw [← map_add]
        congr 1
        ext x
        exact map_add (E x) _ _
      map_smul' := fun r s ↦ h.weakJet_action hL y i r s.property.1 }
  have hev : ev ≠ 0 := fun h0 ↦ hqu₀
    (LinearMap.congr_fun h0 ⟨fun _ ↦ u₀, const_mem_analyticSections _, u₀.property⟩)
  refine LinearMap.exists_surjective_of_iInf_ker_le_ker hev jet (Finset.range n) fun s hs ↦ ?_
  by_contra hs0
  -- Move `s` to a section with values in `F` whose value at `a` has the image `q u₀ ≠ 0`.
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective A hs0 (q u₀)
  obtain ⟨t, ht⟩ := exists_finset_forall_mem_span_of_mem_analyticSections (r • s).property.1
  obtain ⟨r', hr', hr'F⟩ := hFr t
  have hjet : r' • r • s ∈ ⨅ i ∈ Finset.range n, (jet i).ker :=
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hs)
  simp only [Submodule.mem_iInf, Finset.mem_range, LinearMap.mem_ker] at hjet
  have hsF : ∀ᶠ x in 𝓝 a, ((r' • r • s : Q) : P → V) x ∈ F := by
    filter_upwards [(eventually_all_finset t).2 hr'] with x hx
    have : Submodule.span 𝕜 (t : Set V) ≤ F.comap (T x r') := Submodule.span_le.2 hx
    exact this (ht x)
  have hzero := hyn _ (r' • r • s).property.1 hsF hjet
  have hq0 : ev (r' • r • s) = 0 := by
    have : (⟨_, (r' • r • s).property.2⟩ : U) = 0 := Subtype.ext hzero
    exact (congrArg q this).trans (map_zero q)
  refine hqu₀ ?_
  have hu : (⟨T a r' u₀, hU r' u₀ u₀.property⟩ : U) = u₀ := Subtype.ext (hr'F _ hu₀)
  rw [← hu, hq, ← hr, LinearMap.toSpanSingleton_apply, ← map_smul, ← map_smul, hq0]

/-- **Constituents of a fibre of an analytic family of finite-dimensional modules.** The case of
`TauCeti.IsAnalyticIntertwiningFamily.exists_surjective` in which `V` is finite-dimensional and
`E b` is injective on all of `V`. -/
theorem exists_surjective_of_finiteDimensional [FiniteDimensional 𝕜 V]
    (h : IsAnalyticIntertwiningFamily L T E a) (hL : L.dualCoannihilator = ⊥) {S : Set P}
    (hS : IsPreconnected S) (ha : a ∈ S) {b : P} (hb : b ∈ S)
    (hE : ∀ v, ∀ ℓ ∈ L, AnalyticOnNhd 𝕜 (fun x ↦ ℓ (E x v)) S) (hEb : Function.Injective (E b))
    {U : Submodule 𝕜 V} (hU : ∀ r, ∀ u ∈ U, T a r u ∈ U) {q : U →ₗ[𝕜] D}
    (hq : ∀ r (u : U), q ⟨T a r u, hU r u u.property⟩ = r • q u) (hq₀ : q ≠ 0) :
    ∃ (N : Submodule A W) (f : N →ₗ[A] D), Function.Surjective f := by
  obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.1 hq₀
  exact h.exists_surjective hL hS ha hb hE (F := ⊤) (by simp [LinearMap.ker_eq_bot.2 hEb])
    (fun _ ↦ ⟨1, by simp⟩) hU hq Submodule.mem_top hu₀

end IsAnalyticIntertwiningFamily

end TauCeti
