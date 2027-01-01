/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Pi.Iterate

/-!
# Polynomials in a translation operator on functions

A self-map `T` of a set `α` acts on functions `f : α → M` to a `k`-module by `f ↦ f ∘ T`, the linear
map `LinearMap.funLeft k M T`. This file is about functions `f` that satisfy `P(T) f = 0` for a
monic polynomial `P`, or satisfy it eventually along a filter of `α` that is stable under `T`.

Such functions with values in `k` are closed under products: if `P` and `P'` are monic, then there
is one monic `Q` such that `P(T) f = 0` and `P'(T) f' = 0` imply `Q(T) (f f') = 0`. This is the case
of `Polynomial.exists_monic_forall_aeval_mul_mem` for the algebra endomorphism `f ↦ f ∘ T` and the
ideal of the functions that are eventually zero.

## Main results

* `Polynomial.eventually_aeval_funLeft_eq_zero`: `P(T)` preserves the functions that are eventually
  zero.
* `Polynomial.aeval_funLeft_mul_left_apply_mul_of_mem_normalizer`: for the left translation `T` by
  an element of the normalizer of a subgroup `H`, `P(T)` preserves the left `H`-invariant functions.
* `Polynomial.exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero`: products.
-/

public section

open Filter
open scoped Polynomial

namespace Polynomial

section Semiring

variable {k M α : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M]

/-- If the filter `l` is stable under `T`, then polynomials in `f ↦ f ∘ T` preserve the functions
that vanish eventually along `l`. -/
theorem eventually_aeval_funLeft_eq_zero {T : α → α} {l : Filter α} (hT : Tendsto T l l) (p : k[X])
    {f : α → M} (hf : ∀ᶠ x in l, f x = 0) :
    ∀ᶠ x in l, aeval (LinearMap.funLeft k M T) p f x = 0 := by
  induction p using Polynomial.induction_on with
  | C a => filter_upwards [hf] with x hx; simp [hx]
  | add p q hp hq => filter_upwards [hp, hq] with x h₁ h₂; simp [h₁, h₂]
  | monomial n a ih =>
    filter_upwards [hT.eventually ih] with x hx
    rw [pow_succ, ← mul_assoc, aeval_funLeft_mul_X_apply, hx]

/-- If `a` normalizes the subgroup `H` of `G`, then polynomials in the left translation by `a`
preserve the functions on `G` that are left invariant under `H`. -/
theorem aeval_funLeft_mul_left_apply_mul_of_mem_normalizer {G : Type*} [Group G] {H : Subgroup G}
    {a : G} (ha : a ∈ Subgroup.normalizer (H : Set G)) (p : k[X]) {f : G → M}
    (hf : ∀ (h : H) (g : G), f (h * g) = f g) (h : H) (g : G) :
    aeval (LinearMap.funLeft k M (a * ·)) p f (h * g) =
      aeval (LinearMap.funLeft k M (a * ·)) p f g := by
  induction p using Polynomial.induction_on generalizing h g with
  | C c => simp [hf h g]
  | add p q hp hq => simp [hp h g, hq h g]
  | monomial n c ih =>
    have := ih ⟨a * h * a⁻¹, (Subgroup.mem_normalizer_iff.1 ha h).1 h.property⟩ (a * g)
    simpa only [pow_succ, ← mul_assoc, aeval_funLeft_mul_X_apply, inv_mul_cancel_right] using this

end Semiring

universe w

variable {k : Type*} [CommRing k]

/-- **Products of functions annihilated by monic polynomials in a translation.** For monic
polynomials `P` and `P'` there is a monic `Q` such that, for every self-map `T` of a set and every
`T`-stable filter `l`, if `P(T) f` and `P'(T) f'` vanish eventually along `l`, then so does
`Q(T) (f f')`. -/
theorem exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero {P P' : k[X]} (hP : P.Monic)
    (hP' : P'.Monic) :
    ∃ Q : k[X], Q.Monic ∧ ∀ {α : Type w} {T : α → α} {l : Filter α}, Tendsto T l l →
      ∀ {f f' : α → k}, (∀ᶠ x in l, aeval (LinearMap.funLeft k k T) P f x = 0) →
        (∀ᶠ x in l, aeval (LinearMap.funLeft k k T) P' f' x = 0) →
          ∀ᶠ x in l, aeval (LinearMap.funLeft k k T) Q (f * f') x = 0 := by
  obtain ⟨Q, hQ, h⟩ := exists_monic_forall_aeval_mul_mem hP hP'
  refine ⟨Q, hQ, fun {α T l} hT f f' hf hf' ↦ ?_⟩
  -- The functions that vanish eventually along `l` form the kernel of the map to germs.
  have hI (f : α → k) : f ∈ RingHom.ker (Germ.coeRingHom (R := k) l) ↔ ∀ᶠ x in l, f x = 0 := by
    rw [RingHom.mem_ker, Germ.coe_coeRingHom, ← Germ.coe_zero, Germ.coe_eq, EventuallyEq]
    simp only [Pi.zero_apply]
  let σ : (α → k) →ₐ[k] (α → k) := TauCeti.AlgHom.funLeft k (fun _ ↦ k) T
  have hσ : σ.toLinearMap = LinearMap.funLeft k k T := by
    refine LinearMap.ext fun f ↦ ?_
    ext x
    rw [AlgHom.toLinearMap_apply, TauCeti.AlgHom.funLeft_apply, LinearMap.funLeft_apply]
  rw [← hσ] at hf hf' ⊢
  refine (hI _).1 (h σ (fun f hf ↦ ?_) ((hI _).2 hf) ((hI _).2 hf'))
  rw [Ideal.mem_comap, hI, RingHom.coe_coe, ← AlgHom.toLinearMap_apply, hσ]
  simpa only [LinearMap.funLeft_apply] using hT.eventually ((hI f).1 hf)

end Polynomial
