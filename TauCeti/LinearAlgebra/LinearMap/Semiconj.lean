/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Restrictions and induced quotient maps as semiconjugacies

Let `f : M →ₛₗ[σ] M` be a semilinear endomorphism and `p` a submodule stable under `f`. The
inclusion `p → M` semiconjugates the restriction `f.restrict hp` to `f`
(`LinearMap.semiconj_subtype_restrict`), and the quotient map `M → M ⧸ p` semiconjugates `f` to
the induced map `p.mapQ p f hp` (`Submodule.semiconj_mkQ_mapQ`). In the form of
`Function.Semiconj`, these facts pass to iterates through `Function.Semiconj.iterate_right` and
transport fixed points, periodic points and invariant subsets.

If a linear map `g : M → N` semiconjugates `f` to `f'`, then `p ⊓ g⁻¹(q)` and `q ⊔ g(p)` are stable
for all stable submodules `p` of `M` and `q` of `N` (`LinearMap.mem_inf_comap_of_semiconj`,
`LinearMap.mem_sup_map_of_semiconj`). For the identity `g` this says that the stable submodules are
a sublattice, `LinearMap.invtSubmodule f`. For linear `f` it is Mathlib's `Module.End.invtSubmodule`
(`LinearMap.invtSubmodule_eq_end_invtSubmodule`).
-/

public section

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- The inclusion of an `f`-stable submodule intertwines the restriction of `f` with `f`. -/
theorem semiconj_subtype_restrict {f : M →ₛₗ[σ] M} {p : Submodule R M}
    (hp : ∀ x ∈ p, f x ∈ p) : Function.Semiconj p.subtype (f.restrict hp) f :=
  fun x ↦ coe_restrict_apply hp x

section Semiconj

variable {N : Type*} [AddCommMonoid N] [Module R N] {f : M →ₛₗ[σ] M} {f' : N →ₛₗ[σ] N}
  {g : M →ₗ[R] N} (hg : Function.Semiconj g f f') {p : Submodule R M} {q : Submodule R N}
  (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ y ∈ q, f' y ∈ q)
include hg hp hq

/-- If `g` intertwines `f` and `f'`, and `p` and `q` are stable submodules of its source and target,
then the part of `p` that `g` maps into `q` is stable. -/
theorem mem_inf_comap_of_semiconj : ∀ x ∈ p ⊓ q.comap g, f x ∈ p ⊓ q.comap g := fun x hx ↦
  ⟨hp x hx.1, by simpa only [Submodule.mem_comap, SetLike.mem_coe, hg x] using hq _ hx.2⟩

/-- If `g` intertwines `f` and `f'`, and `p` and `q` are stable submodules of its source and target,
then the sum of `q` and the image of `p` is stable. -/
theorem mem_sup_map_of_semiconj : ∀ y ∈ q ⊔ p.map g, f' y ∈ q ⊔ p.map g := fun y hy ↦ by
  obtain ⟨z, hz, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add, ← hg x]
  exact Submodule.add_mem_sup (hq z hz) (Submodule.mem_map_of_mem (hp x hx))

end Semiconj

/-- The lattice of submodules stable under a semilinear endomorphism `f`. This extends Mathlib's
`Module.End.invtSubmodule` to semilinear maps. -/
def invtSubmodule (f : M →ₛₗ[σ] M) : Sublattice (Submodule R M) where
  carrier := {p | ∀ x ∈ p, f x ∈ p}
  supClosed' p hp q hq := by
    simpa [sup_comm] using mem_sup_map_of_semiconj (g := .id) (f' := f) (fun _ ↦ rfl) hp hq
  infClosed' p hp q hq := by
    simpa using mem_inf_comap_of_semiconj (g := .id) (f' := f) (fun _ ↦ rfl) hp hq

@[simp]
theorem mem_invtSubmodule {f : M →ₛₗ[σ] M} {p : Submodule R M} :
    p ∈ f.invtSubmodule ↔ ∀ x ∈ p, f x ∈ p :=
  Iff.rfl

namespace invtSubmodule

variable (f : M →ₛₗ[σ] M)

@[simp]
protected theorem bot_mem : ⊥ ∈ f.invtSubmodule := by simp

@[simp]
protected theorem top_mem : ⊤ ∈ f.invtSubmodule := by simp

/-- The least and the greatest stable submodule are `⊥` and `⊤`. -/
instance : BoundedOrder f.invtSubmodule where
  bot := ⟨⊥, invtSubmodule.bot_mem f⟩
  top := ⟨⊤, invtSubmodule.top_mem f⟩
  bot_le p := bot_le (a := p.val)
  le_top p := le_top (a := p.val)

@[simp]
theorem coe_bot : ((⊥ : f.invtSubmodule) : Submodule R M) = ⊥ := (rfl)

@[simp]
theorem coe_top : ((⊤ : f.invtSubmodule) : Submodule R M) = ⊤ := (rfl)

end invtSubmodule

/-- For a linear endomorphism, `LinearMap.invtSubmodule` is Mathlib's lattice of invariant
submodules. -/
theorem invtSubmodule_eq_end_invtSubmodule (f : Module.End R M) :
    LinearMap.invtSubmodule f = Module.End.invtSubmodule f :=
  SetLike.ext fun _ ↦ mem_invtSubmodule.trans f.mem_invtSubmodule_iff_forall_mem_of_mem.symm

end LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {σ : R →+* R}

/-- The quotient map by an `f`-stable submodule intertwines `f` with the induced map. -/
theorem semiconj_mkQ_mapQ (p : Submodule R M) (f : M →ₛₗ[σ] M) (hp : p ≤ p.comap f) :
    Function.Semiconj p.mkQ f (p.mapQ p f hp) :=
  fun x ↦ (p.mapQ_apply p f x).symm

end Submodule
