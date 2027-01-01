/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Center
public import TauCeti.Algebra.Vertex.Hom
public import Mathlib.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Polar products on the center of a specialized vertex algebra

Let `B` be a formal vertex algebra on `W` with an injective endomorphism `h` which commutes with
all modes and with translation, and let `π : B → A` be a surjective morphism of formal vertex
algebras whose kernel is `h W`. So `B` is a one-parameter family of vertex algebras with parameter
`h`, and `A` is its *specialization* at `h = 0` (`TauCeti.FormalVertexAxioms.Hom.IsSpecialization`).

If `a` and `b` are central states of `A`, with lifts `u` and `v` to `W`, then the products `u₍ₙ₎ v`
with `n ≥ 0` map to `a₍ₙ₎ b = 0`, so they are divisible by `h`. The **polar products**

`a₍ₙ₎ᴾ b = π (h⁻¹ (u₍ₙ₎ v))`, for `n ≥ 0`,

do not depend on the lifts, and are again central
(`TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct`). They make the center of `A`, a
commutative differential algebra for the product `a₍₋₁₎ b` and the translation `∂`, into a *vertex
Poisson algebra*:

* `a₍ₙ₎ᴾ b = 0` for `n` large;
* `(∂a)₍ₙ₎ᴾ b = -n a₍ₙ₋₁₎ᴾ b` and `∂(a₍ₙ₎ᴾ b) = (∂a)₍ₙ₎ᴾ b + a₍ₙ₎ᴾ (∂b)`;
* **skew symmetry** `a₍ₙ₎ᴾ b = ∑ₛ (-1)^{n+s+1} ∂ˢ (b₍ₙ₊ₛ₎ᴾ a) / s!`;
* the **commutator formula**
  `a₍ₘ₎ᴾ (b₍ₙ₎ᴾ c) - b₍ₙ₎ᴾ (a₍ₘ₎ᴾ c) = ∑_{j ≤ m} (m choose j) (a₍ⱼ₎ᴾ b)₍ₘ₊ₙ₋ⱼ₎ᴾ c`;
* the **Leibniz rule** `a₍ₙ₎ᴾ (b c) = (a₍ₙ₎ᴾ b) c + b (a₍ₙ₎ᴾ c)`.

In terms of the λ-bracket `{a_λ b} = ∑ₙ λⁿ a₍ₙ₎ᴾ b / n!` these are the axioms of a Poisson vertex
algebra. The products are the vertex algebra form of the Poisson bracket
`AlgHom.centerDividedCommutator` on the center of a specialization of associative algebras.

## Main definitions

* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization`: a morphism is the specialization at `h = 0`.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct`: the polar products on the center
  of a specialization.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarDerivation`: the derivation `a₍ₙ₎ᴾ` of the
  center.

## Main results

* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.coe_polarProduct_eq`: the polar products are
  computed by any lifts, and `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.eq_polarProduct`:
  they are determined by this.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.exists_forall_polarProduct_eq_zero`: finiteness.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct_succ_centerDerivation_left` and
  `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.centerDerivation_polarProduct`:
  sesquilinearity.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.coe_polarProduct_eq_sum` and
  `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.coe_polarProduct_eq_sum_translation_pow`: skew
  symmetry.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct_polarProduct_sub`: the commutator
  formula.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct_mul_right`: the Leibniz rule.
* `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.coe_polarProduct_map`: naturality.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §8.1.4, for the vertex Poisson structure
  on the center of a specialization.
* V. Kac, *Introduction to vertex algebras, Poisson vertex algebras, and integrable Hamiltonian
  PDE*, in *Perspectives in Lie theory*, Springer INdAM Ser. 19 (2017), §4.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.FormalVertexAxioms.Hom

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {B : FormalVertexAxioms R W} {A : FormalVertexAxioms R V}

/-- A morphism `π : B → A` of formal vertex algebras is the **specialization at `h = 0`**, for an
endomorphism `h` of the underlying module of `B`, if `h` commutes with the modes and the
translation of `B`, and `0 → W --h--> W --π--> V → 0` is exact. -/
structure IsSpecialization (π : B.Hom A) (h : Module.End R W) : Prop where
  /-- The parameter commutes with every mode. -/
  commute_ncoeff_field : ∀ (u : W) (n : ℤ), Commute h ((B.field u)[[n]])
  /-- The parameter commutes with translation. -/
  commute_translation : Commute h B.translation
  /-- The parameter is regular. -/
  injective : Function.Injective h
  /-- The kernel of the specialization consists of the multiples of the parameter. -/
  exact : Function.Exact h π
  /-- The specialization is surjective. -/
  surjective : Function.Surjective π

namespace IsSpecialization

variable {π : B.Hom A} {h : Module.End R W}

section Lifts

variable (H : IsSpecialization π h)
include H

/-- The parameter vanishes in the specialization. -/
theorem map_apply_eq_zero (w : W) : π (h w) = 0 :=
  H.exact.apply_apply_eq_zero w

/-- The parameter can be moved out of the second argument of a product. -/
theorem ncoeff_field_apply_map (u v : W) (n : ℤ) :
    ((B.field u)[[n]]) (h v) = h (((B.field u)[[n]]) v) :=
  (LinearMap.congr_fun (H.commute_ncoeff_field u n).eq v).symm

/-- The parameter can be moved out of the first argument of a product. -/
theorem ncoeff_field_map_apply [HasUniqueDiv W] (u v : W) (n : ℤ) :
    ((B.field (h u))[[n]]) v = h (((B.field u)[[n]]) v) :=
  LinearMap.congr_fun
    (B.ncoeff_field_map_eq_mul H.commute_translation H.commute_ncoeff_field u n) v

/-- The nonnegative products with a lift of a central state on the right are divisible by the
parameter. -/
theorem exists_apply_eq_of_map_mem_center_right {v : W} (hv : π v ∈ A.center) (u : W) {n : ℤ}
    (hn : 0 ≤ n) : ∃ q, h q = ((B.field u)[[n]]) v :=
  (H.exact _).1 <| by rw [map_ncoeff_field_apply, (A.mem_center _).1 hv _ n hn]

variable [HasUniqueDiv V]

/-- The nonnegative products with a lift of a central state on the left are divisible by the
parameter. -/
theorem exists_apply_eq_of_map_mem_center_left {u : W} (hu : π u ∈ A.center) (v : W) {n : ℤ}
    (hn : 0 ≤ n) : ∃ q, h q = ((B.field u)[[n]]) v :=
  (H.exact _).1 <| by
    rw [map_ncoeff_field_apply, A.ncoeff_field_eq_zero_of_mem_center hu n hn, LinearMap.zero_apply]

variable [HasUniqueDiv W]

/-- Dividing a nonnegative product of lifts of central states by the parameter gives a lift of a
central state. -/
theorem map_mem_center_of_apply_eq {u v q : W} (hu : π u ∈ A.center) (hv : π v ∈ A.center) {n : ℤ}
    (hn : 0 ≤ n) (hq : h q = ((B.field u)[[n]]) v) : π q ∈ A.center := by
  rw [mem_center]
  intro a m hm
  lift m to ℕ using hm
  obtain ⟨x, rfl⟩ := H.surjective a
  -- By the commutator formula `h (x₍ₘ₎ q) = x₍ₘ₎ u₍ₙ₎ v` lies in `h² W`.
  rw [← map_ncoeff_field_apply]
  refine (H.exact _).2 ?_
  obtain ⟨z, hz⟩ := H.exists_apply_eq_of_map_mem_center_right hv x m.cast_nonneg
  obtain ⟨t, ht⟩ := H.exists_apply_eq_of_map_mem_center_left hu z hn
  choose y hy using fun j : ℕ ↦ H.exists_apply_eq_of_map_mem_center_right hu x j.cast_nonneg
  have hr (j : ℕ) : ∃ r, j ∈ range (m + 1) → h r = ((B.field (y j))[[m + n - j]]) v := by
    by_cases hj : j ∈ range (m + 1)
    · obtain ⟨r, hr⟩ := H.exists_apply_eq_of_map_mem_center_right hv (y j)
        (n := m + n - j) (by rw [mem_range] at hj; omega)
      exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose r hr using hr
  refine ⟨∑ j ∈ range (m + 1), m.choose j • r j + t, H.injective ?_⟩
  have hcomm := LinearMap.congr_fun (B.lie_ncoeff_natCast_field x u m n) v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ← hq, ← hz,
    H.ncoeff_field_apply_map, H.ncoeff_field_apply_map, ← ht, sub_eq_iff_eq_add] at hcomm
  rw [hcomm, map_add, map_add, map_sum, map_sum, LinearMap.sum_apply]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [map_nsmul, map_nsmul, hr j hj, ← hy, LinearMap.smul_apply, H.ncoeff_field_map_apply]

/-- Dividing a nonnegative product of lifts of central states, one of them a lift of zero, by the
parameter gives a lift of zero. -/
private theorem map_eq_zero_of_apply_eq {u v q : W} (hu : π u ∈ A.center) (hv : π v ∈ A.center)
    (h₀ : π u = 0 ∨ π v = 0) {n : ℤ} (hn : 0 ≤ n) (hq : h q = ((B.field u)[[n]]) v) :
    π q = 0 := by
  rcases h₀ with h₀ | h₀ <;> obtain ⟨x, rfl⟩ := (H.exact _).1 h₀
  · rw [H.ncoeff_field_map_apply] at hq
    rw [H.injective hq, map_ncoeff_field_apply, (A.mem_center _).1 hv _ n hn]
  · rw [H.ncoeff_field_apply_map] at hq
    rw [H.injective hq, map_ncoeff_field_apply, A.ncoeff_field_eq_zero_of_mem_center hu n hn,
      LinearMap.zero_apply]

end Lifts

/-! ### The polar products -/

variable [HasUniqueDiv V] [HasUniqueDiv W] (H : IsSpecialization π h)

/-- The product `u₍ₙ₎ v` divided by the parameter, on the lifts of central states. -/
private def dividedProduct (n : ℕ) :
    A.center.comap π.toLinearMap →ₗ[R] A.center.comap π.toLinearMap →ₗ[R] W :=
  LinearMap.codRestrict₂
    (((LinearMap.proj (n : ℤ) ∘ₗ ncoeff) ∘ₗ B.field).domRestrict₁₂
      (A.center.comap π.toLinearMap) (A.center.comap π.toLinearMap)) h H.injective
    fun u v ↦ H.exists_apply_eq_of_map_mem_center_right v.property u n.cast_nonneg

omit [HasUniqueDiv V] [HasUniqueDiv W] in
private theorem apply_dividedProduct (n : ℕ) (u v : A.center.comap π.toLinearMap) :
    h (dividedProduct H n u v) = ((B.field u)[[(n : ℤ)]]) v :=
  LinearMap.codRestrict₂_apply ..

/-- The specialization of `dividedProduct`, with values in the center. -/
private def dividedProductCenter (n : ℕ) :
    A.center.comap π.toLinearMap →ₗ[R] A.center.comap π.toLinearMap →ₗ[R] A.center :=
  LinearMap.codRestrict₂ ((dividedProduct H n).compr₂ π.toLinearMap) A.center.subtype
    A.center.injective_subtype fun u v ↦ by
      rw [Submodule.range_subtype]
      exact H.map_mem_center_of_apply_eq u.property v.property n.cast_nonneg
        (apply_dividedProduct H n u v)

private theorem coe_dividedProductCenter (n : ℕ) (u v : A.center.comap π.toLinearMap) :
    (dividedProductCenter H n u v : V) = π (dividedProduct H n u v) :=
  LinearMap.codRestrict₂_apply ((dividedProduct H n).compr₂ π.toLinearMap) A.center.subtype
    _ _ u v

private theorem dividedProductCenter_eq_zero (n : ℕ) {u v : A.center.comap π.toLinearMap}
    (h₀ : π.toLinearMap.submoduleComap A.center u = 0 ∨
      π.toLinearMap.submoduleComap A.center v = 0) : dividedProductCenter H n u v = 0 := by
  simp only [Subtype.ext_iff, LinearMap.submoduleComap_apply_coe, coe_toLinearMap,
    ZeroMemClass.coe_zero] at h₀
  rw [← ZeroMemClass.coe_eq_zero, coe_dividedProductCenter]
  exact H.map_eq_zero_of_apply_eq u.property v.property h₀ n.cast_nonneg
    (apply_dividedProduct H n u v)

/-- The **polar products** `a₍ₙ₎ᴾ b`, for `n ≥ 0`, of central states of a specialization at
`h = 0`: if `u` and `v` are lifts of `a` and `b` and `u₍ₙ₎ v = h q`, then `a₍ₙ₎ᴾ b` is the
specialization of `q` (`TauCeti.FormalVertexAxioms.Hom.IsSpecialization.coe_polarProduct_eq`). -/
def polarProduct (n : ℕ) : A.center →ₗ[R] A.center →ₗ[R] A.center :=
  LinearMap.liftOfSurjective₂ (π.toLinearMap.submoduleComap A.center)
    (LinearMap.submoduleComap_surjective_of_surjective _ _ H.surjective)
    (π.toLinearMap.submoduleComap A.center)
    (LinearMap.submoduleComap_surjective_of_surjective _ _ H.surjective)
    (dividedProductCenter H n)
    (fun _ hu ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun _ ↦
      dividedProductCenter_eq_zero H n (.inl (LinearMap.mem_ker.1 hu)))
    (fun _ hv ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun _ ↦ by
      rw [LinearMap.flip_apply, LinearMap.zero_apply]
      exact dividedProductCenter_eq_zero H n (.inr (LinearMap.mem_ker.1 hv)))

/-- **The polar products are computed by any lifts**: if `u` and `v` are lifts of `a` and `b` and
`h q = u₍ₙ₎ v`, then `q` is a lift of `a₍ₙ₎ᴾ b`. -/
theorem coe_polarProduct_eq {a b : A.center} {n : ℕ} {u v q : W} (hu : π u = a) (hv : π v = b)
    (hq : h q = ((B.field u)[[(n : ℤ)]]) v) : (H.polarProduct n a b : V) = π q := by
  let u' : A.center.comap π.toLinearMap := ⟨u, by simp [hu]⟩
  let v' : A.center.comap π.toLinearMap := ⟨v, by simp [hv]⟩
  have ha : π.toLinearMap.submoduleComap A.center u' = a := Subtype.ext hu
  have hb : π.toLinearMap.submoduleComap A.center v' = b := Subtype.ext hv
  rw [← ha, ← hb, polarProduct, LinearMap.liftOfSurjective₂_apply, coe_dividedProductCenter,
    H.injective ((apply_dividedProduct H n u' v').trans hq.symm)]

/-- For lifts `u` and `v` of central states `a` and `b`, the product `u₍ₙ₎ v` is `h q` for a lift
`q` of `a₍ₙ₎ᴾ b`. -/
theorem exists_map_eq_polarProduct {a b : A.center} {u v : W} (hu : π u = a) (hv : π v = b)
    (n : ℕ) : ∃ q, π q = H.polarProduct n a b ∧ h q = ((B.field u)[[(n : ℤ)]]) v := by
  obtain ⟨q, hq⟩ := H.exists_apply_eq_of_map_mem_center_right (hv ▸ b.property) u n.cast_nonneg
  exact ⟨q, (H.coe_polarProduct_eq hu hv hq).symm, hq⟩

/-- **Uniqueness of the polar products**: an operation computed by lifts as the `n`-th polar
product is the `n`-th polar product. -/
theorem eq_polarProduct {n : ℕ} {f : A.center → A.center → A.center}
    (hf : ∀ (a b : A.center) (u v q : W), π u = a → π v = b →
      h q = ((B.field u)[[(n : ℤ)]]) v → (f a b : V) = π q) :
    f = fun a b ↦ H.polarProduct n a b := by
  funext a b
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  obtain ⟨q, hπ, hq⟩ := H.exists_map_eq_polarProduct hu hv n
  exact Subtype.ext ((hf a b u v q hu hv hq).trans hπ)

/-- The polar product of two central states vanishes exactly when the product of their lifts is
divisible by the square of the parameter. -/
theorem polarProduct_eq_zero_iff {a b : A.center} {n : ℕ} {u v : W} (hu : π u = a) (hv : π v = b) :
    H.polarProduct n a b = 0 ↔ ∃ q, h (h q) = ((B.field u)[[(n : ℤ)]]) v := by
  obtain ⟨q, hπ, hq⟩ := H.exists_map_eq_polarProduct hu hv n
  rw [← ZeroMemClass.coe_eq_zero, ← hπ, H.exact q, ← hq]
  simp only [Set.mem_range, H.injective.eq_iff]

/-- **Finiteness**: the polar products `a₍ₙ₎ᴾ b` vanish for large `n`. -/
theorem exists_forall_polarProduct_eq_zero (a b : A.center) :
    ∃ N : ℕ, ∀ n, N ≤ n → H.polarProduct n a b = 0 := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  obtain ⟨N, hN⟩ := (B.field u).exists_forall_ncoeff_apply_eq_zero v
  exact ⟨N, fun n hn ↦ (H.polarProduct_eq_zero_iff hu hv).2
    ⟨0, by rw [hN n (by exact_mod_cast hn), map_zero, map_zero]⟩⟩

/-! ### Sesquilinearity -/

/-- The polar product of index zero vanishes on derivatives in the first argument:
`(∂a)₍₀₎ᴾ b = 0`. -/
@[simp]
theorem polarProduct_zero_centerDerivation_left (a b : A.center) :
    H.polarProduct 0 (A.centerDerivation a) b = 0 := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  exact (H.polarProduct_eq_zero_iff (u := B.translation u) (by simp [hu]) hv).2 ⟨0, by simp⟩

/-- **Sesquilinearity in the first argument**: `(∂a)₍ₙ₊₁₎ᴾ b = -(n + 1) a₍ₙ₎ᴾ b`. -/
@[simp]
theorem polarProduct_succ_centerDerivation_left (n : ℕ) (a b : A.center) :
    H.polarProduct (n + 1) (A.centerDerivation a) b = -((n + 1) • H.polarProduct n a b) := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  obtain ⟨q, hπ, hq⟩ := H.exists_map_eq_polarProduct hu hv n
  refine Subtype.ext ?_
  rw [H.coe_polarProduct_eq (u := B.translation u) (q := -((n + 1) • q)) (by simp [hu]) hv ?_]
  · rw [map_neg, map_nsmul, hπ, NegMemClass.coe_neg, AddSubmonoidClass.coe_nsmul]
  · rw [map_neg, map_nsmul, hq, B.ncoeff_field_translation, LinearMap.smul_apply, neg_smul,
      Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_succ, natCast_zsmul]

/-- **Translation is a derivation of the polar products**:
`∂(a₍ₙ₎ᴾ b) = (∂a)₍ₙ₎ᴾ b + a₍ₙ₎ᴾ (∂b)`. -/
theorem centerDerivation_polarProduct (n : ℕ) (a b : A.center) :
    A.centerDerivation (H.polarProduct n a b) =
      H.polarProduct n (A.centerDerivation a) b + H.polarProduct n a (A.centerDerivation b) := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  obtain ⟨q, hπ, hq⟩ := H.exists_map_eq_polarProduct hu hv n
  obtain ⟨q₁, hπ₁, hq₁⟩ := H.exists_map_eq_polarProduct (a := A.centerDerivation a)
    (u := B.translation u) (by simp [hu]) hv n
  obtain ⟨q₂, hπ₂, hq₂⟩ := H.exists_map_eq_polarProduct (b := A.centerDerivation b)
    (v := B.translation v) hu (by simp [hv]) n
  refine Subtype.ext ?_
  rw [coe_centerDerivation_apply, Submodule.coe_add, ← hπ, ← hπ₁, ← hπ₂, ← map_translation,
    ← map_add]
  refine congrArg π (H.injective ?_)
  rw [map_add, hq₁, hq₂, ← B.translation_ncoeff_apply, ← hq]
  exact LinearMap.congr_fun H.commute_translation.eq q

/-! ### Skew symmetry -/

/-- **Skew symmetry of the polar products**, with the divided powers `∂ˢ c / s!` of translation
written as the creation coefficients `c₍₋ₛ₋₁₎|0⟩`. Here `M` is any cutoff with `b₍ₖ₎ᴾ a = 0` for
`k ≥ n + M`. -/
theorem coe_polarProduct_eq_sum (n : ℕ) (a b : A.center) {M : ℕ}
    (hM : ∀ k, n + M ≤ k → H.polarProduct k b a = 0) :
    (H.polarProduct n a b : V) = ∑ s ∈ range M, (n + s + 1 : ℤ).negOnePow •
      ((A.field (H.polarProduct (n + s) b a : V))[[-s - 1]]) A.vacuum := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  choose q hπ hq using fun s : ℕ ↦ H.exists_map_eq_polarProduct hv hu (n + s)
  -- Skew symmetry in `B` needs a cutoff for the products of the lifts.
  obtain ⟨N, hN⟩ := (B.field v).exists_forall_ncoeff_apply_eq_zero u
  have hskew := B.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum u v n (max M N)
    fun k hk ↦ hN k (by omega)
  rw [H.coe_polarProduct_eq (q := ∑ s ∈ range (max M N), (n + s + 1 : ℤ).negOnePow •
    ((B.field (q s))[[-s - 1]]) B.vacuum) hu hv ?_]
  · simp only [map_sum, Units.smul_def, map_zsmul, map_ncoeff_field_apply, map_vacuum, hπ]
    refine (sum_subset (range_mono (le_max_left M N)) fun s _ hs ↦ ?_).symm
    rw [hM (n + s) (by simp only [mem_range] at hs; omega)]
    simp
  · simp only [hskew, map_sum, Units.smul_def, map_zsmul, ← H.ncoeff_field_map_apply, hq,
      Nat.cast_add]

/-- **Skew symmetry of the polar products** over `ℚ`:
`a₍ₙ₎ᴾ b = ∑_{s < M} (-1)^{n+s+1} ∂ˢ (b₍ₙ₊ₛ₎ᴾ a) / s!`, for any cutoff `M` with `b₍ₖ₎ᴾ a = 0` for
`k ≥ n + M`. -/
theorem coe_polarProduct_eq_sum_translation_pow [Module ℚ V] (n : ℕ) (a b : A.center) {M : ℕ}
    (hM : ∀ k, n + M ≤ k → H.polarProduct k b a = 0) :
    (H.polarProduct n a b : V) = ∑ s ∈ range M, (n + s + 1 : ℤ).negOnePow •
      (s.factorial : ℚ)⁻¹ • (A.translation ^ s) (H.polarProduct (n + s) b a : V) := by
  simp only [H.coe_polarProduct_eq_sum n a b hM, A.ncoeff_field_apply_vacuum_neg]

/-! ### The commutator formula -/

/-- **The commutator formula for the polar products**, the Jacobi identity of the vertex Poisson
algebra: `a₍ₘ₎ᴾ (b₍ₙ₎ᴾ c) - b₍ₙ₎ᴾ (a₍ₘ₎ᴾ c) = ∑_{j ≤ m} (m choose j) (a₍ⱼ₎ᴾ b)₍ₘ₊ₙ₋ⱼ₎ᴾ c`. -/
theorem polarProduct_polarProduct_sub (m n : ℕ) (a b c : A.center) :
    H.polarProduct m a (H.polarProduct n b c) - H.polarProduct n b (H.polarProduct m a c) =
      ∑ j ∈ range (m + 1),
        m.choose j • H.polarProduct (m + n - j) (H.polarProduct j a b) c := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  obtain ⟨w, hw⟩ := H.surjective c
  obtain ⟨p, hπp, hp⟩ := H.exists_map_eq_polarProduct hv hw n
  obtain ⟨q, hπq, hq⟩ := H.exists_map_eq_polarProduct hu hw m
  obtain ⟨p', hπp', hp'⟩ := H.exists_map_eq_polarProduct hu hπp m
  obtain ⟨q', hπq', hq'⟩ := H.exists_map_eq_polarProduct hv hπq n
  choose r hπr hr using H.exists_map_eq_polarProduct hu hv
  choose r' hπr' hr' using fun j ↦ H.exists_map_eq_polarProduct (hπr j) hw (m + n - j)
  have hsum : ((∑ j ∈ range (m + 1), m.choose j • H.polarProduct (m + n - j)
      (H.polarProduct j a b) c : A.center) : V) = π (∑ j ∈ range (m + 1), m.choose j • r' j) := by
    simp only [Submodule.coe_sum, AddSubmonoidClass.coe_nsmul, map_sum, map_nsmul, hπr']
  refine Subtype.ext ?_
  rw [Submodule.coe_sub, ← hπp', ← hπq', ← map_sub, hsum]
  -- After multiplication by `h²` this is the commutator formula of `B`.
  refine congrArg π (H.injective (H.injective ?_))
  have hcomm := LinearMap.congr_fun (B.lie_ncoeff_natCast_field u v m n) w
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ← hp, ← hq,
    H.ncoeff_field_apply_map, H.ncoeff_field_apply_map, ← hp', ← hq'] at hcomm
  simp only [map_sub, hcomm, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_nsmul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← hr, H.ncoeff_field_map_apply, hr', Nat.cast_sub (by rw [mem_range] at hj; omega),
    Nat.cast_add]

/-! ### The Leibniz rule -/

/-- **The Leibniz rule** for the polar products: `a₍ₙ₎ᴾ (b c) = b (a₍ₙ₎ᴾ c) + (a₍ₙ₎ᴾ b) c`. -/
theorem polarProduct_mul_right (n : ℕ) (a b c : A.center) :
    H.polarProduct n a (b * c) = b * H.polarProduct n a c + H.polarProduct n a b * c := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  obtain ⟨w, hw⟩ := H.surjective c
  obtain ⟨q, hπq, hq⟩ := H.exists_map_eq_polarProduct hu hw n
  choose r hπr hr using H.exists_map_eq_polarProduct hu hv
  have hcomm := LinearMap.congr_fun (B.lie_ncoeff_natCast_field u v n (-1)) w
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ← hq,
    H.ncoeff_field_apply_map, sub_eq_iff_eq_add'] at hcomm
  refine Subtype.ext ?_
  rw [H.coe_polarProduct_eq (v := ((B.field v)[[-1]]) w)
    (q := ((B.field v)[[-1]]) q +
      ∑ j ∈ range (n + 1), n.choose j • ((B.field (r j))[[n + -1 - j]]) w) hu
    (by rw [map_ncoeff_field_apply, hv, hw, coe_center_mul]) ?_]
  · -- Only the term `j = n` has a negative index, and the others die on the central state `c`.
    rw [map_add, sum_range_succ, map_add, map_sum, sum_eq_zero fun j hj ↦ ?_]
    · simp [coe_center_mul, hv, hw, hπq, hπr, -coe_center_mul_eq_centerToEnd_apply]
    · rw [map_nsmul, map_ncoeff_field_apply, hw, (A.mem_center _).1 c.property _ _
        (by rw [mem_range] at hj; omega), smul_zero]
  · rw [hcomm, map_add, map_sum, LinearMap.sum_apply]
    simp only [map_nsmul, LinearMap.smul_apply, ← hr, H.ncoeff_field_map_apply]

/-- The `n`-th polar product with a central state `a` is a derivation of the center. -/
def polarDerivation (n : ℕ) : A.center →ₗ[R] Derivation R A.center A.center where
  toFun a := Derivation.mk' (H.polarProduct n a) fun b c ↦ by
    rw [H.polarProduct_mul_right, smul_eq_mul, smul_eq_mul, mul_comm c]
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

/-- The derivation `polarDerivation n a` is `b ↦ a₍ₙ₎ᴾ b`. -/
@[simp]
theorem polarDerivation_apply (n : ℕ) (a b : A.center) :
    H.polarDerivation n a b = H.polarProduct n a b :=
  (rfl)

/-- The polar products vanish on scalars in the second argument. -/
@[simp]
theorem polarProduct_algebraMap_right (n : ℕ) (a : A.center) (r : R) :
    H.polarProduct n a (algebraMap R A.center r) = 0 := by
  rw [← polarDerivation_apply, Derivation.map_algebraMap]

/-- The polar products vanish on scalars in the first argument. -/
@[simp]
theorem polarProduct_algebraMap_left (n : ℕ) (r : R) (b : A.center) :
    H.polarProduct n (algebraMap R A.center r) b = 0 := by
  obtain ⟨v, hv⟩ := H.surjective b
  exact (H.polarProduct_eq_zero_iff (u := r • B.vacuum) (by simp) hv).2
    ⟨0, by simp [B.ncoeff_field_vacuum_of_ne (show (n : ℤ) ≠ -1 by omega)]⟩

/-- The polar products vanish on the vacuum in the second argument. -/
@[simp]
theorem polarProduct_one_right (n : ℕ) (a : A.center) : H.polarProduct n a 1 = 0 := by
  simpa using H.polarProduct_algebraMap_right n a 1

/-- The polar products vanish on the vacuum in the first argument. -/
@[simp]
theorem polarProduct_one_left (n : ℕ) (b : A.center) : H.polarProduct n 1 b = 0 := by
  simpa using H.polarProduct_algebraMap_left n 1 b

/-! ### Naturality -/

/-- **Naturality of the polar products.** Let `f : A → A'` be a morphism of specializations which
lifts to a morphism `F : B → B'` of the families intertwining the parameters. Then `f` preserves
the polar products of central states whose images are central. -/
theorem coe_polarProduct_map {V' W' : Type*} [AddCommGroup V'] [Module R V'] [AddCommGroup W']
    [Module R W'] [HasUniqueDiv V'] [HasUniqueDiv W'] {B' : FormalVertexAxioms R W'}
    {A' : FormalVertexAxioms R V'} {π' : B'.Hom A'} {h' : Module.End R W'}
    (H' : IsSpecialization π' h') {f : A.Hom A'} {F : B.Hom B'} (hπ : ∀ w, π' (F w) = f (π w))
    (hh : ∀ w, F (h w) = h' (F w)) (n : ℕ) {a b : A.center} {a' b' : A'.center}
    (ha : f a = a') (hb : f b = b') :
    (H'.polarProduct n a' b' : V') = f (H.polarProduct n a b) := by
  obtain ⟨u, hu⟩ := H.surjective a
  obtain ⟨v, hv⟩ := H.surjective b
  obtain ⟨q, hπq, hq⟩ := H.exists_map_eq_polarProduct hu hv n
  rw [H'.coe_polarProduct_eq (u := F u) (v := F v) (q := F q) (by rw [hπ, hu, ha])
    (by rw [hπ, hv, hb]) (by rw [← hh, hq, map_ncoeff_field_apply]), hπ, hπq]

end IsSpecialization

end TauCeti.FormalVertexAxioms.Hom
