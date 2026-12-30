/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.End.RangePow

/-!
# The two parts of the Fitting decomposition

For an endomorphism `f` of a module of finite length, Mathlib's Fitting decomposition
(`LinearMap.isCompl_iSup_ker_pow_iInf_range_pow`) splits the module as the direct sum of the
generalized kernel `⨆ n, ker (f ^ n)` and the stable range `⨅ n, range (f ^ n)`. Both summands are
`f`-invariant (`LinearMap.mapsTo_iSup_ker_pow`, `LinearMap.mapsTo_iInf_range_pow`, for every
module), and more generally a linear map intertwining two endomorphisms maps each summand of the
first into the corresponding summand of the second (`Module.End.map_iSup_ker_pow_le`,
`Module.End.map_iInf_range_pow_le`). If the ranges of the powers of the first endomorphism become
constant and the second is injective, then such a map is surjective as soon as some power of the
second carries any given element into its range
(`Module.End.surjective_of_forall_exists_pow_apply_mem_range`). On a Noetherian module, `f`
restricts to a nilpotent endomorphism of the first (`LinearMap.isNilpotent_restrict_iSup_ker_pow`),
which applies to every finite-dimensional vector space. That `f` restricts to a bijection of the
second holds more generally for every stable endomorphism, in particular on every module of finite
length (`Module.End.IsStable.bijective_restrict_iInf_range_pow`,
`Module.End.isStable_of_isArtinian_of_isNoetherian`, in `TauCeti.LinearAlgebra.End.Stable`).

The same statements at a fixed power `n` at which both chains have stopped, without any finiteness
assumption, are in `TauCeti.LinearAlgebra.End.RangePow`.
-/

public section

namespace LinearMap

section Module

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (f : M →ₗ[R] M)

/-- The generalized kernel `⨆ n, ker (f ^ n)` of an endomorphism `f` is `f`-invariant. -/
theorem mapsTo_iSup_ker_pow :
    Set.MapsTo f ↑(⨆ n, ker (f ^ n) : Submodule R M) ↑(⨆ n, ker (f ^ n) : Submodule R M) :=
  fun _ hx ↦ by
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ f.iterateKer.monotone.directed_le).1 hx
  exact Submodule.mem_iSup_of_mem n (mapsTo_ker_pow f n hn)

/-- The stable range `⨅ n, range (f ^ n)` of an endomorphism `f` is `f`-invariant. -/
theorem mapsTo_iInf_range_pow :
    Set.MapsTo f ↑(⨅ n, range (f ^ n) : Submodule R M) ↑(⨅ n, range (f ^ n) : Submodule R M) :=
  fun _ hx ↦ Submodule.mem_iInf _ |>.2 fun n ↦
    mapsTo_range_pow f n (Submodule.mem_iInf _ |>.1 hx n)

/-- **An endomorphism is nilpotent on its generalized kernel.** On a Noetherian module, the
restriction of `f` to `⨆ n, ker (f ^ n)` is nilpotent: the nilpotent part of the Fitting
decomposition. -/
theorem isNilpotent_restrict_iSup_ker_pow [IsNoetherian R M]
    (h : ∀ x ∈ ⨆ n, ker (f ^ n), f x ∈ ⨆ n, ker (f ^ n) := f.mapsTo_iSup_ker_pow) :
    IsNilpotent (f.restrict h) := by
  obtain ⟨n, hn⟩ := f.eventually_iSup_ker_pow_eq.exists
  exact Module.End.isNilpotent_restrict_of_le hn.le ⟨n, f.pow_restrict_ker_pow_eq_zero n⟩

end Module

end LinearMap

namespace Module.End

open LinearMap

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {T : Module.End R M} {S : Module.End R N} {f : M →ₗ[R] N}

/-- A linear map intertwining `T` and `S` maps the generalized kernel of `T` into that of `S`. -/
theorem map_iSup_ker_pow_le (hf : S ∘ₗ f = f ∘ₗ T) :
    (⨆ n, ker (T ^ n)).map f ≤ ⨆ n, ker (S ^ n) := by
  rw [Submodule.map_iSup]
  refine iSup_mono fun n x ⟨y, hy, hx⟩ ↦ ?_
  rw [mem_ker, ← hx, ← comp_apply, commute_pow_left_of_commute hf, comp_apply, mem_ker.1 hy,
    map_zero]

/-- A linear map intertwining `T` and `S` maps the stable range of `T` into that of `S`. -/
theorem map_iInf_range_pow_le (hf : S ∘ₗ f = f ∘ₗ T) :
    (⨅ n, range (T ^ n)).map f ≤ ⨅ n, range (S ^ n) := by
  refine le_iInf fun n ↦ (Submodule.map_mono (iInf_le _ n)).trans ?_
  rw [← range_comp, ← commute_pow_left_of_commute hf, range_comp]
  exact map_le_range

/-- Let `f : M →ₗ[R] N` intertwine an endomorphism `T` of `M` with an injective endomorphism `S` of
`N`, and suppose that the decreasing chain of the ranges of the powers of `T` stops. If every
element of `N` is carried into the range of `f` by some power of `S`, then `f` is surjective. -/
theorem surjective_of_forall_exists_pow_apply_mem_range
    (hT : ∃ n, range (T ^ (n + 1)) = range (T ^ n)) (hf : S ∘ₗ f = f ∘ₗ T)
    (hS : Function.Injective S) (hsurj : ∀ y, ∃ k : ℕ, (S ^ k) y ∈ range f) :
    Function.Surjective f := by
  intro y
  obtain ⟨n, hn⟩ := hT
  obtain ⟨k, x, hx⟩ := hsurj y
  have hpow (m : ℕ) (z : M) : (S ^ m) (f z) = f ((T ^ m) z) :=
    LinearMap.congr_fun (commute_pow_left_of_commute hf m) z
  obtain ⟨z, hz⟩ : (T ^ n) x ∈ range (T ^ (n + k)) :=
    range_pow_add_eq_of_range_pow_succ_eq hn k ▸ mem_range_self _ x
  exact ⟨z, iterate_injective hS (n + k)
    (by rw [hpow, hz, ← hpow, hx, pow_add, mul_apply_eq_comp])⟩

end Module.End
