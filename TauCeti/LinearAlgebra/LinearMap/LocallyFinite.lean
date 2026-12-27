/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.LinearAlgebra.End.AdicLocallyFinite

/-!
# Locally finite semilinear endomorphisms

A semilinear endomorphism `f` of a module `M` is *locally finite* if `M` is the union of its
finitely generated `f`-stable submodules. Then statements about semilinear endomorphisms of finitely
generated modules apply to `f`. This file defines the notion and shows that over a noetherian ring
it passes to submodules, quotients and extensions.

For linear endomorphisms over a noetherian ring this is the case of the zero ideal of
`Module.End.IsLocallyFinite`, which is local finiteness modulo the powers of an ideal, by
`Module.End.isLocallyFinite_bot_iff_linearMapIsLocallyFinite`. That notion is stated for elements of
the endomorphism ring and polynomials in them. The iterates of a `σ`-semilinear `f` are semilinear
over the different maps `σ ^ n`, so they do not lie in one endomorphism ring, and the semilinear
notion is separate.

## Main definitions

* `LinearMap.IsLocallyFinite f`: every vector lies in a finitely generated `f`-stable submodule.

## Main results

* `LinearMap.isLocallyFinite_iff_forall_fg_span_range_iterate`: over a noetherian ring, `f` is
  locally finite exactly when the iterates of every vector span a finitely generated submodule.
* `LinearMap.IsLocallyFinite.of_surjective`, `LinearMap.IsLocallyFinite.of_injective`,
  `LinearMap.IsLocallyFinite.of_exact`: quotients, submodules and extensions.
* `Module.End.isLocallyFinite_bot_iff_linearMapIsLocallyFinite`: comparison with
  `Module.End.IsLocallyFinite`.
-/

public section

open Submodule Function

namespace LinearMap

section Semiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- A `σ`-semilinear endomorphism `f` of a module is *locally finite* if every vector lies in a
finitely generated submodule that is stable under `f`. -/
def IsLocallyFinite (f : M →ₛₗ[σ] M) : Prop :=
  ∀ v, ∃ W : Submodule R M, W.FG ∧ W ≤ W.comap f ∧ v ∈ W

variable {f : M →ₛₗ[σ] M}

/-- Unfolding lemma for `LinearMap.IsLocallyFinite`. -/
theorem isLocallyFinite_iff :
    f.IsLocallyFinite ↔ ∀ v, ∃ W : Submodule R M, W.FG ∧ W ≤ W.comap f ∧ v ∈ W :=
  (Iff.rfl)

/-- Every semilinear endomorphism of a finitely generated module is locally finite. -/
@[simp]
theorem isLocallyFinite_of_finite [Module.Finite R M] : f.IsLocallyFinite :=
  fun _ ↦ ⟨⊤, Module.Finite.fg_top, le_top, mem_top⟩

/-- If the iterates of every vector span a finitely generated submodule, then `f` is locally
finite. -/
theorem isLocallyFinite_of_forall_fg_span_range_iterate
    (h : ∀ v, (span R (Set.range fun n : ℕ ↦ f^[n] v)).FG) : f.IsLocallyFinite := fun v ↦ by
  refine ⟨_, h v, span_le.2 ?_, subset_span ⟨0, rfl⟩⟩
  rintro _ ⟨n, rfl⟩
  exact subset_span ⟨n + 1, iterate_succ_apply' f n v⟩

/-- Under a locally finite endomorphism every finitely generated submodule lies in a finitely
generated stable submodule. -/
theorem IsLocallyFinite.exists_fg_le_comap (hf : f.IsLocallyFinite) {N : Submodule R M}
    (hN : N.FG) : ∃ W : Submodule R M, W.FG ∧ W ≤ W.comap f ∧ N ≤ W := by
  induction N, hN using Submodule.fg_induction with
  | singleton v =>
    obtain ⟨W, hW, hWf, hv⟩ := hf v
    exact ⟨W, hW, hWf, (span_singleton_le_iff_mem _ _).2 hv⟩
  | sup N₁ N₂ _ _ ih₁ ih₂ =>
    obtain ⟨W₁, hW₁, hWf₁, h₁⟩ := ih₁
    obtain ⟨W₂, hW₂, hWf₂, h₂⟩ := ih₂
    exact ⟨W₁ ⊔ W₂, hW₁.sup hW₂, sup_le (hWf₁.trans (comap_mono le_sup_left))
      (hWf₂.trans (comap_mono le_sup_right)), sup_le_sup h₁ h₂⟩

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] {f' : M' →ₛₗ[σ] M'} {g : M →ₗ[R] M'}

/-- Local finiteness passes to quotients. -/
theorem IsLocallyFinite.of_surjective (hf : f.IsLocallyFinite) (hg : Surjective g)
    (h : ∀ x, g (f x) = f' (g x)) : f'.IsLocallyFinite := fun w ↦ by
  obtain ⟨v, rfl⟩ := hg w
  obtain ⟨W, hW, hWf, hv⟩ := hf v
  refine ⟨W.map g, hW.map g, ?_, mem_map_of_mem hv⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, hWf hx, h x⟩

end Semiring

section Ring
variable {R M₁ M₂ M₃ : Type*} [Ring R] [IsNoetherianRing R] {σ : R →+* R}
  [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {f₁ : M₁ →ₛₗ[σ] M₁} {f₂ : M₂ →ₛₗ[σ] M₂} {f₃ : M₃ →ₛₗ[σ] M₃}

/-- Over a noetherian ring, `f` is locally finite exactly when the iterates of every vector span a
finitely generated submodule. -/
theorem isLocallyFinite_iff_forall_fg_span_range_iterate :
    f₁.IsLocallyFinite ↔ ∀ v, (span R (Set.range fun n : ℕ ↦ f₁^[n] v)).FG := by
  refine ⟨fun h v ↦ ?_, isLocallyFinite_of_forall_fg_span_range_iterate⟩
  obtain ⟨W, hW, hWf, hv⟩ := h v
  have := isNoetherian_of_fg_of_noetherian W hW
  refine FG.of_le_of_isNoetherian (T := W) (span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  exact Set.MapsTo.iterate (s := (W : Set M₁)) (fun x hx ↦ hWf hx) n hv

/-- Over a noetherian ring, local finiteness passes to submodules. -/
theorem IsLocallyFinite.of_injective {g : M₁ →ₗ[R] M₂} (hf : f₂.IsLocallyFinite)
    (hg : Injective g) (h : ∀ x, g (f₁ x) = f₂ (g x)) : f₁.IsLocallyFinite := fun v ↦ by
  obtain ⟨W, hW, hWf, hv⟩ := hf (g v)
  have := isNoetherian_of_fg_of_noetherian W hW
  refine ⟨W.comap g, fg_of_fg_map_injective g hg
    (FG.of_le_of_isNoetherian (T := W) (map_comap_le _ _)), fun x hx ↦ ?_, hv⟩
  rw [mem_comap, mem_comap, h]
  exact hWf hx

/-- Over a noetherian ring, local finiteness passes to extensions: in an exact sequence
`M₁ → M₂ → M₃` compatible with the endomorphisms, `f₂` is locally finite if `f₁` and `f₃` are. -/
theorem IsLocallyFinite.of_exact {g : M₁ →ₗ[R] M₂} {g' : M₂ →ₗ[R] M₃} (h₁ : f₁.IsLocallyFinite)
    (h₃ : f₃.IsLocallyFinite) (hgg' : Exact g g') (hg : ∀ x, g (f₁ x) = f₂ (g x))
    (hg' : ∀ x, g' (f₂ x) = f₃ (g' x)) : f₂.IsLocallyFinite := fun v ↦ by
  obtain ⟨W₃, hW₃, hWf₃, hv₃⟩ := h₃ (g' v)
  have := isNoetherian_of_fg_of_noetherian W₃ hW₃
  -- `U` is a finitely generated lift of `W₃ ⊓ range g'`, so it covers the preimage of `W₃` modulo
  -- the image of `g`
  obtain ⟨U, hU, hUW⟩ := (FG.of_le_of_isNoetherian (T := W₃) (S := W₃ ⊓ range g')
    inf_le_left).exists_fg_map_eq_of_le_range inf_le_right
  have hlift (x : M₂) (hx : g' x ∈ W₃) : ∃ u ∈ U, ∃ y, g y = x - u := by
    obtain ⟨u, hu, hux⟩ := hUW.ge ⟨hx, mem_range_self g' x⟩
    exact ⟨u, hu, (hgg' _).1 (by rw [map_sub, hux, sub_self])⟩
  have hU₃ {u : M₂} (hu : u ∈ U) : g' u ∈ W₃ := (hUW.le (mem_map_of_mem hu)).1
  obtain ⟨s, hs⟩ := hU
  have hsU {u : M₂} (hu : u ∈ s) : u ∈ U := hs ▸ subset_span hu
  choose! a ha b hb using hlift
  -- `f₂` maps the generators of `U` into `U` up to elements of a stable submodule `W₁` of `M₁`
  obtain ⟨W₁, hW₁, hWf₁, hsW₁⟩ := h₁.exists_fg_le_comap
    (N := span R (b '' insert v (f₂ '' s))) (fg_span (((s.finite_toSet.image _).insert v).image b))
  have hb₁ {x : M₂} (hx : x ∈ insert v (f₂ '' s)) : g (b x) ∈ W₁.map g :=
    mem_map_of_mem (hsW₁ (subset_span (Set.mem_image_of_mem b hx)))
  have hmem {x : M₂} (hx : x ∈ insert v (f₂ '' s)) (hx₃ : g' x ∈ W₃) : x ∈ U ⊔ W₁.map g := by
    rw [← sub_add_cancel x (a x), ← hb x hx₃]
    exact add_mem (Submodule.mem_sup_right (hb₁ hx)) (Submodule.mem_sup_left (ha x hx₃))
  refine ⟨U ⊔ W₁.map g, .sup ⟨s, hs⟩ (hW₁.map g), sup_le ?_ ?_, hmem (Set.mem_insert _ _) hv₃⟩
  · rw [← hs, span_le, hs]
    intro u hu
    refine hmem (.inr ⟨u, hu, rfl⟩) ?_
    rw [hg']
    exact hWf₃ (hU₃ (hsU hu))
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_sup_right ⟨f₁ x, hWf₁ hx, hg x⟩

end Ring

/-- Over a noetherian ring, a linear endomorphism `T` is locally finite for the zero ideal in the
sense of `Module.End.IsLocallyFinite` exactly when it is locally finite in the sense of
`LinearMap.IsLocallyFinite`. -/
theorem _root_.Module.End.isLocallyFinite_bot_iff_linearMapIsLocallyFinite {R M : Type*}
    [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] {T : Module.End R M} :
    T.IsLocallyFinite ⊥ ↔ LinearMap.IsLocallyFinite T := by
  rw [Module.End.isLocallyFinite_bot_iff, isLocallyFinite_iff]
  refine forall_congr' fun v ↦ exists_congr fun W ↦ ?_
  rw [Module.End.mem_invtSubmodule]
  exact and_left_comm

end LinearMap
