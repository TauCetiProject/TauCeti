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
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Pi.Iterate

/-!
# Polynomials in a translation operator on functions

A self-map `T` of a set `α` acts on functions `f : α → M` to a `k`-module by `f ↦ f ∘ T`, the linear
map `LinearMap.funLeft k M T`. This file is about functions `f` that satisfy `P(T) f = 0` for a
monic polynomial `P`, or satisfy it eventually along a filter of `α` that is stable under `T`.

Such functions with values in `k` are closed under products: if `P` and `P'` are monic, then there
is one monic `Q` such that `P(T) f = 0` and `P'(T) f' = 0` imply `Q(T) (f f') = 0`. This holds for
every algebra endomorphism of a commutative algebra in place of `f ↦ f ∘ T`, and modulo every stable
ideal, here the ideal of the functions that are eventually zero. The proof applies the universal
case, multiplication by `X ⊗ X` on `k[X] ⊗ k[X]` modulo `P ⊗ 1` and `1 ⊗ P'`, where `X ⊗ 1` and
`1 ⊗ X` are integral, hence so is their product.

## Main results

* `Polynomial.eventually_aeval_funLeft_eq_zero`: `P(T)` preserves the functions that are eventually
  zero.
* `Polynomial.aeval_funLeft_mul_left_apply_mul_of_mem_normalizer`: for the left translation `T` by
  an element of the normalizer of a subgroup `H`, `P(T)` preserves the left `H`-invariant functions.
* `Polynomial.exists_monic_forall_aeval_mul_mem`,
  `Polynomial.exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero`: products.
-/

public section

open Filter
open scoped Polynomial TensorProduct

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

/-- **Products of elements annihilated by monic polynomials in an endomorphism.** For monic
polynomials `P` and `P'` there is a monic `Q` such that, for every endomorphism `σ` of a commutative
algebra and every `σ`-stable ideal `I`, if `P(σ) x ∈ I` and `P'(σ) y ∈ I`, then
`Q(σ) (x y) ∈ I`. -/
theorem exists_monic_forall_aeval_mul_mem {P P' : k[X]} (hP : P.Monic) (hP' : P'.Monic) :
    ∃ Q : k[X], Q.Monic ∧ ∀ {R : Type w} [CommRing R] [Algebra k R] (σ : R →ₐ[k] R) {I : Ideal R},
      I ≤ I.comap σ → ∀ {x y : R}, aeval σ.toLinearMap P x ∈ I → aeval σ.toLinearMap P' y ∈ I →
        aeval σ.toLinearMap Q (x * y) ∈ I := by
  -- Modulo `J = (P ⊗ 1, 1 ⊗ P')` the elements `a` and `b` are integral, hence so is `a * b`.
  let a : k[X] ⊗[k] k[X] := X ⊗ₜ 1
  let b : k[X] ⊗[k] k[X] := 1 ⊗ₜ X
  have ha (p : k[X]) : aeval a p = p ⊗ₜ 1 := by
    simpa using
      aeval_algHom_apply (Algebra.TensorProduct.includeLeft : k[X] →ₐ[k] k[X] ⊗[k] k[X]) X p
  have hb (p : k[X]) : aeval b p = 1 ⊗ₜ p := by
    simpa using
      aeval_algHom_apply (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] k[X] ⊗[k] k[X]) X p
  let J : Ideal (k[X] ⊗[k] k[X]) := Ideal.span {P ⊗ₜ 1, 1 ⊗ₜ P'}
  have hPa : IsIntegral k (Ideal.Quotient.mkₐ k J a) := ⟨P, hP, by
    rw [← aeval_def, aeval_algHom_apply, ha]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))⟩
  have hPb : IsIntegral k (Ideal.Quotient.mkₐ k J b) := ⟨P', hP', by
    rw [← aeval_def, aeval_algHom_apply, hb]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))⟩
  obtain ⟨Q, hQ, hQJ⟩ := IsIntegral.mul (A := (k[X] ⊗[k] k[X]) ⧸ J) hPa hPb
  rw [← aeval_def, ← map_mul, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hQJ
  refine ⟨Q, hQ, fun {R} _ _ σ {I} hI {x y} hx hy ↦ ?_⟩
  -- The linear map `Θ`, `p ⊗ q ↦ p(σ) x * q(σ) y`, carries multiplication by `a * b` to `σ` and `J`
  -- into `I`, and it maps `Q(a * b) ∈ J` to `Q(σ) (x * y)`.
  let ev (z : R) : k[X] →ₗ[k] R := LinearMap.applyₗ z ∘ₗ (aeval σ.toLinearMap).toLinearMap
  let Θ : k[X] ⊗[k] k[X] →ₗ[k] R := TensorProduct.lift ((LinearMap.mul k R).compl₁₂ (ev x) (ev y))
  have hΘ (p q : k[X]) : Θ (p ⊗ₜ q) = aeval σ.toLinearMap p x * aeval σ.toLinearMap q y := by
    simp [Θ, ev]
  have hmul : Θ ∘ₗ Algebra.lmul k _ (a * b) = σ.toLinearMap ∘ₗ Θ :=
    TensorProduct.ext' fun p q ↦ by simp [a, b, hΘ]
  have hstable (p : k[X]) {z : R} (hz : z ∈ I) : aeval σ.toLinearMap p z ∈ I := by
    rw [← Submodule.restrictScalars_mem k] at hz ⊢
    refine aeval_apply_smul_mem_of_le_comap hz p _ fun w hw ↦ ?_
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, Submodule.restrictScalars_mem]
    exact Ideal.mem_comap.1 (hI ((Submodule.restrictScalars_mem k I w).1 hw))
  have hJ : ∀ t ∈ J, Θ t ∈ I := by
    have hgen (u : k[X] ⊗[k] k[X]) (hu : ∀ p q, Θ (p ⊗ₜ q * u) ∈ I) (c) : Θ (c * u) ∈ I := by
      induction c with
      | add c₁ c₂ h₁ h₂ => rw [add_mul, map_add]; exact I.add_mem h₁ h₂
      | tmul p q => exact hu p q
    intro t ht
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 ht
    refine map_add Θ _ _ ▸ I.add_mem (hgen _ (fun p q ↦ ?_) c) (hgen _ (fun p q ↦ ?_) d) <;>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hΘ, map_mul, map_mul, mul_apply_eq_comp,
        mul_apply_eq_comp]
    · exact I.mul_mem_right _ (hstable p hx)
    · exact I.mul_mem_left _ (hstable q hy)
  have := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq hmul.symm Q) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, aeval_algHom_apply] at this
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one] at this
  rw [Algebra.TensorProduct.one_def, hΘ, map_one] at this
  exact this ▸ hJ _ hQJ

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
