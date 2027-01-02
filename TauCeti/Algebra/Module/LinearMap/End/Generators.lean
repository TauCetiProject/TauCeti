/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

import Mathlib.Algebra.Module.Submodule.Equiv
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Actions of an algebra from its generators

Let `S` be a submodule of a module `N`, and let `A` be an algebra with generators `a k`. A linear
family of maps `L u : S → N`, for `u` in `A`, is an action of `A` on `S` as soon as `L 1` is the
inclusion and `L (u * a k)` is `L u` after an endomorphism of `S`, for every `u` and `k`.

## Main results

* `TauCeti.exists_algHom_end_of_mul_right`: the statement above.
-/

public section

namespace TauCeti

/-- Let `A` be an algebra with generators `a k`. A linear family of maps `L u : S → N`, for `u` in
`A`, such that `L 1` is the inclusion and `L (u * a k) = L u ∘ σ k` for endomorphisms `σ k` of `S`,
is an action of `A` on `S`. -/
theorem exists_algHom_end_of_mul_right {R N A I : Type*} [CommSemiring R] [AddCommMonoid N]
    [Module R N] [Semiring A] [Algebra R A] {a : I → A}
    (ha : Algebra.adjoin R (Set.range a) = ⊤) {S : Submodule R N} (L : A →ₗ[R] S →ₗ[R] N)
    (σ : I → S →ₗ[R] S) (hone : L 1 = S.subtype)
    (hmul : ∀ u k, L (u * a k) = (L u).comp (σ k)) :
    ∃ ρ : A →ₐ[R] Module.End R S, ∀ u x, (ρ u x : N) = L u x := by
  have hadjoin (u : A) : u ∈ Algebra.adjoin R (Set.range a) := ha ▸ Algebra.mem_top
  have hmem (u : A) : ∀ x, L u x ∈ S := by
    induction hadjoin u using Algebra.adjoin_induction_right with
    | one => rw [hone]; exact fun x => x.property
    | mul_right u _ y hy h =>
      obtain ⟨k, rfl⟩ := hy
      rw [hmul]
      exact fun x => h (σ k x)
    | add u w _ _ h h' => rw [map_add]; exact fun x => add_mem (h x) (h' x)
    | smul r u _ h => rw [map_smul]; exact fun x => Submodule.smul_mem _ _ (h x)
  let ρ : A →ₗ[R] Module.End R S :=
    L.codRestrict₂ S.subtype S.subtype_injective fun u x => ⟨⟨L u x, hmem u x⟩, rfl⟩
  have hρ (u : A) (x : S) : (ρ u x : N) = L u x :=
    (S.subtype_apply (ρ u x)).symm.trans (LinearMap.codRestrict₂_apply L S.subtype _ _ u x)
  have hρ_one : ρ 1 = 1 := LinearMap.ext fun x => Subtype.ext <| by
    rw [hρ, hone, Submodule.subtype_apply, one_apply_eq_self]
  have hρ_gen (u : A) (k : I) (x : S) : ρ (u * a k) x = ρ u (σ k x) := Subtype.ext <| by
    rw [hρ, hρ, hmul, LinearMap.comp_apply]
  have hρ_mul (w : A) : ∀ u x, ρ (u * w) x = ρ u (ρ w x) := by
    induction hadjoin w using Algebra.adjoin_induction_right with
    | one => intro u x; rw [mul_one, hρ_one, one_apply_eq_self]
    | mul_right w _ y hy h =>
      obtain ⟨k, rfl⟩ := hy
      intro u x
      rw [← mul_assoc, hρ_gen, h, hρ_gen]
    | add w w' _ _ h h' =>
      intro u x
      rw [mul_add, map_add, map_add, LinearMap.add_apply, h, h', LinearMap.add_apply, map_add]
    | smul r w _ h =>
      intro u x
      rw [mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply, h, LinearMap.smul_apply,
        map_smul]
  refine ⟨AlgHom.ofLinearMap ρ hρ_one fun u w => LinearMap.ext fun x => ?_, hρ⟩
  rw [hρ_mul, mul_apply_eq_comp]

end TauCeti
