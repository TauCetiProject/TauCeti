/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Basic identities for Lie algebra base change and scalar restriction

The additive identification between a scalar-restricted Lie ring and its original carrier
preserves brackets, and iterating the action of a pure tensor `a ⊗ₜ[R] u` on `A ⊗[R] M` multiplies
the scalar factor by `a ^ m` while iterating the action of `u` on `M`. Bracket bounds between
submodules that need not be Lie submodules also pass to the base change.

## Main results

* `RestrictScalars.addEquiv_lie`: the additive identification for scalar restriction preserves the
  Lie bracket.
* `LieAlgebra.ExtendScalars.map_smulₛₗ`: the extension of a Lie homomorphism along a homomorphism of
  coefficient algebras is semilinear.
* `LieAlgebra.ExtendScalars.toEnd_pow_tmul` and `LieAlgebra.ExtendScalars.ad_pow_tmul`: iterated
  action and adjoint powers of a pure tensor `a ⊗ₜ[R] u` on `b ⊗ₜ[R] v`.
* `LieAlgebra.ExtendScalars.mem_baseChange_ker_toEnd_iff`: over a flat extension of scalars the
  kernel of the action of `1 ⊗ₜ x` is the extension of the kernel of the action of `x`.
* `Submodule.lie_mem_baseChange`: a bound `⁅p, q⁆ ⊆ r` on brackets of plain submodules survives
  base change, the submodule counterpart of `LieSubmodule.lie_baseChange`.
* `Submodule.exists_mem_baseChange_add_lie_mem`: transversality of a submodule to the vectors
  `⁅x, m⁆` survives base change.
* `Submodule.eq_zero_of_mem_baseChange_of_lie_mem`: injectivity of `x ↦ ⁅x, m⁆` modulo a submodule
  survives flat base change.

## References

* `Mathlib.Algebra.Lie.BaseChange`, for the inherited Lie-ring structure on `RestrictScalars` and
  `LieAlgebra.ExtendScalars.bracket_tmul`.
-/

public section

/-- The additive identification for scalar restriction preserves the Lie bracket. -/
@[simp]
theorem RestrictScalars.addEquiv_lie {R A L : Type*} [LieRing L]
    (x y : RestrictScalars R A L) :
    RestrictScalars.addEquiv R A L ⁅x, y⁆ =
      ⁅RestrictScalars.addEquiv R A L x, RestrictScalars.addEquiv R A L y⁆ := rfl

namespace LieAlgebra.ExtendScalars

open scoped TensorProduct

/-- The Lie homomorphism on scalar extensions acts by the tensor product of its linear maps. -/
theorem map_apply {R A B L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (f : A →ₐ[R] B) (g : L →ₗ⁅R⁆ L') (z : A ⊗[R] L) :
    map f g z = TensorProduct.map f.toLinearMap g.toLinearMap z := rfl

/-- The extension `f ⊗ g` of a Lie homomorphism `g` along a homomorphism `f : A → B` of coefficient
algebras is semilinear over `f`. -/
@[simp]
protected theorem map_smulₛₗ {R A B L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (f : A →ₐ[R] B) (g : L →ₗ⁅R⁆ L') (a : A) (z : A ⊗[R] L) :
    map f g (a • z) = f a • map f g z := by
  rw [map_apply, map_apply, AlgHom.tensorProduct_map_smul]

/-- Iterating the `S`-linear action of a pure tensor `a ⊗ₜ[R] u` on `b ⊗ₜ[R] v` in the extended
Lie module `A ⊗[R] M` raises `a` to the `m`-th power and iterates the action of `u` on `v`.

Quantifying over `S` lets the same identity serve both the `A`-linear action on `A ⊗[R] M` and,
when `M = L`, the `R`-linear adjoint action on `A ⊗[R] L`. -/
theorem toEnd_pow_tmul {S R A L M : Type*} [CommRing S] [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] [LieAlgebra S (A ⊗[R] L)] [Module S (A ⊗[R] M)]
    [LieModule S (A ⊗[R] L) (A ⊗[R] M)] (a b : A) (u : L) (v : M) (m : ℕ) :
    (LieModule.toEnd S (A ⊗[R] L) (A ⊗[R] M) (a ⊗ₜ[R] u) ^ m) (b ⊗ₜ[R] v) =
      (a ^ m * b) ⊗ₜ[R] ((LieModule.toEnd R L M u ^ m) v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply, ih,
      LieAlgebra.ExtendScalars.bracket_tmul, pow_succ', mul_assoc,
      pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply]

/-- Iterating the `S`-linear adjoint action of a pure tensor `a ⊗ₜ[R] u` on `b ⊗ₜ[R] v` in the
extended Lie algebra `A ⊗[R] L` raises `a` to the `m`-th power and iterates `ad R L u` on `v`. -/
theorem ad_pow_tmul {S R A L : Type*} [CommRing S] [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [LieAlgebra S (A ⊗[R] L)] (a b : A) (u v : L) (m : ℕ) :
    (LieAlgebra.ad S (A ⊗[R] L) (a ⊗ₜ[R] u) ^ m) (b ⊗ₜ[R] v) =
      (a ^ m * b) ⊗ₜ[R] ((LieAlgebra.ad R L u ^ m) v) :=
  toEnd_pow_tmul a b u v m

/-- **The kernel of `1 ⊗ x` after a flat extension of scalars.** The elements of `A ⊗ M` that are
annihilated by `1 ⊗ x` are those of the extension of the kernel of `x` on `M`. For `M = L` they form
the centralizer of `1 ⊗ x`. -/
theorem mem_baseChange_ker_toEnd_iff {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] {x : L} {z : A ⊗[R] M} :
    z ∈ (LieModule.toEnd R L M x).ker.baseChange A ↔ ⁅(1 : A) ⊗ₜ[R] x, z⁆ = 0 := by
  rw [← LinearMap.ker_baseChange_of_flat, ← LieModule.toEnd_baseChange, LinearMap.mem_ker,
    LieModule.toEnd_apply_apply]

end LieAlgebra.ExtendScalars

namespace Submodule

open scoped TensorProduct

variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Base change respects a bracket bound between submodules: if `⁅x, m⁆ ∈ r` whenever `x ∈ p`
and `m ∈ q`, then the same holds for `p.baseChange A`, `q.baseChange A` and `r.baseChange A`.
Unlike `LieSubmodule.lie_baseChange`, none of `p`, `q`, `r` need be a Lie submodule. -/
theorem lie_mem_baseChange {p : Submodule R L} {q r : Submodule R M}
    (h : ∀ {x : L} {m : M}, x ∈ p → m ∈ q → ⁅x, m⁆ ∈ r) {x : A ⊗[R] L} {m : A ⊗[R] M}
    (hx : x ∈ p.baseChange A) (hm : m ∈ q.baseChange A) : ⁅x, m⁆ ∈ r.baseChange A := by
  rw [baseChange_eq_span] at hx hm
  induction hx, hm using span_induction₂ with
  | mem_mem x m hx hm =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hm
    simpa using tmul_mem_baseChange_of_mem 1 (h ha hb)
  | zero_left m _ => simpa only [zero_lie (L := A ⊗[R] L) m] using zero_mem _
  | zero_right x _ => simpa only [lie_zero] using zero_mem _
  | add_left x₁ x₂ m _ _ _ h₁ h₂ =>
    simpa only [add_lie (L := A ⊗[R] L) x₁ x₂ m] using add_mem h₁ h₂
  | add_right x m₁ m₂ _ _ _ h₁ h₂ => simpa only [lie_add] using add_mem h₁ h₂
  | smul_left a x m _ _ hxm => simpa only [smul_lie (L := A ⊗[R] L) a x m] using smul_mem _ a hxm
  | smul_right a x m _ _ hxm => simpa only [lie_smul] using smul_mem _ a hxm

/-- If every `v ∈ p` can be moved into `r` by adding `⁅x, m⁆` for some `x ∈ q`, then every vector of
`p.baseChange A` can be moved into `r.baseChange A` by adding `⁅x, 1 ⊗ₜ m⁆` for some
`x ∈ q.baseChange A`. -/
theorem exists_mem_baseChange_add_lie_mem {m : M} {p r : Submodule R M} {q : Submodule R L}
    (h : ∀ v ∈ p, ∃ x ∈ q, v + ⁅x, m⁆ ∈ r) {v : A ⊗[R] M} (hv : v ∈ p.baseChange A) :
    ∃ x ∈ q.baseChange A, v + ⁅x, (1 : A) ⊗ₜ[R] m⁆ ∈ r.baseChange A := by
  rw [baseChange_eq_span] at hv
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨x, hx, hxv⟩ := h v hv
    exact ⟨1 ⊗ₜ x, tmul_mem_baseChange_of_mem 1 hx, by
      simpa [TensorProduct.tmul_add] using tmul_mem_baseChange_of_mem (1 : A) hxv⟩
  | zero => exact ⟨0, zero_mem _, by
      rw [zero_lie (L := A ⊗[R] L) ((1 : A) ⊗ₜ[R] m), add_zero]; exact zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨x, hx, hxv⟩ := hv
    obtain ⟨y, hy, hyw⟩ := hw
    refine ⟨x + y, add_mem hx hy, ?_⟩
    rw [add_lie (L := A ⊗[R] L) x y ((1 : A) ⊗ₜ[R] m), add_add_add_comm]
    exact add_mem hxv hyw
  | smul a v _ hv =>
    obtain ⟨x, hx, hxv⟩ := hv
    refine ⟨a • x, smul_mem _ a hx, ?_⟩
    rw [smul_lie (L := A ⊗[R] L) a x ((1 : A) ⊗ₜ[R] m), ← smul_add]
    exact smul_mem _ a hxv

/-- If `x ↦ ⁅x, m⁆` is injective from `q` to `M ⧸ r`, then `x ↦ ⁅x, 1 ⊗ₜ m⁆` is injective from
`q.baseChange A` to the quotient by `r.baseChange A`, for a flat algebra `A`. -/
theorem eq_zero_of_mem_baseChange_of_lie_mem [Module.Flat R A] {m : M} {r : Submodule R M}
    {q : Submodule R L} (h : ∀ x ∈ q, ⁅x, m⁆ ∈ r → x = 0) {x : A ⊗[R] L}
    (hx : x ∈ q.baseChange A) (hxr : ⁅x, (1 : A) ⊗ₜ[R] m⁆ ∈ r.baseChange A) : x = 0 := by
  let g : L →ₗ[R] M := (LieModule.toEnd R L M : L →ₗ[R] Module.End R M).flip m
  have hg (z : A ⊗[R] L) : g.baseChange A z = ⁅z, (1 : A) ⊗ₜ[R] m⁆ := by
    induction z with
    | tmul a z => simp [g]
    | add y z hy hz => rw [map_add, hy, hz, add_lie (L := A ⊗[R] L) y z ((1 : A) ⊗ₜ[R] m)]
  have hbot : q ⊓ r.comap g = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz ↦ h z hz.1 hz.2
  rw [← mem_bot A, ← baseChange_bot, ← hbot, baseChange_inf_of_flat, baseChange_comap_of_flat,
    mem_inf, mem_comap, hg]
  exact ⟨hx, hxr⟩

end Submodule
