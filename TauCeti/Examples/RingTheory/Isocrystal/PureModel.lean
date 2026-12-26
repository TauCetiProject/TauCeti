/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Isocrystal.PureModel.Slopes

/-!
# Examples of pure models

Let `A₀ → A` be a ring homomorphism, let `ϖ` be a unit of `A`, and let `Φ` be semilinear for an
endomorphism `σ` of `A`. The first two examples assume that `σ` is injective and restricts to a
surjective endomorphism of `A₀`.

* The unit Frobenius module, free on `e` with `Φ e = e`, has the `(0, d)`-pure model `A₀ e` for
  every `d > 0`.
* The free module on `e` with `Φ ^ d e = ϖ ^ (-c) e`, for some `d > 0`, has the `(c, d)`-pure model
  `A₀ e`.
* On the zero module, `0` is a `(c, d)`-pure model for every `c` and every `d > 0`.
* The rank one module over `L × L` with `Φ e = (1, ϖ⁻¹) e`, whose two factors have different slopes,
  has no `(c, d)`-pure model for any `c` and `d`, if `A₀` is Noetherian, `A₀[1/π] = L × L` for an
  element `π` of the Jacobson radical of `A₀`, and the endomorphism of `L × L` is `σ × σ` for an
  endomorphism `σ` of the field `L` and fixes the image `ϖ` of `π`.
-/

open LinearMap Submodule

section RankOne

variable {A₀ A : Type*} [CommRing A₀] [CommRing A] [Algebra A₀ A] {σ : A →+* A} {σ₀ : A₀ →+* A₀}
  {Φ : A →ₛₗ[σ] A} {ϖ : Aˣ} {d : ℕ}

-- A rank one module with `Φ ^ d e = ϖ ^ (-c) e`, which detects the sign of `c`.
example (hσ : ∀ a, σ (algebraMap A₀ A a) = algebraMap A₀ A (σ₀ a)) (hσi : Function.Injective σ)
    (hσ₀ : Function.Surjective σ₀) (hd : 0 < d) {c : ℤ} (hΦ : Φ^[d] 1 = ↑(ϖ ^ (-c))) :
    Φ.IsPureModel ϖ c d (span A₀ {(1 : A)}) := by
  simpa using IsPureModel.span_range_basis (Φ := Φ) (ϖ := ϖ) (c := c) hσ hσi hσ₀ hd
    (Module.Basis.singleton Unit A) (Module.Basis.singleton Unit A) rfl
    fun _ ↦ by simp [hΦ, Units.smul_def]

-- The unit Frobenius module.
example (hσ : ∀ a, σ (algebraMap A₀ A a) = algebraMap A₀ A (σ₀ a)) (hσi : Function.Injective σ)
    (hσ₀ : Function.Surjective σ₀) (hd : 0 < d) (hΦ : Φ 1 = 1) :
    Φ.IsPureModel ϖ 0 d (span A₀ {(1 : A)}) := by
  simpa using IsPureModel.span_range_basis (Φ := Φ) (ϖ := ϖ) (c := 0) hσ hσi hσ₀ hd
    (Module.Basis.singleton Unit A) (Module.Basis.singleton Unit A) rfl
    fun _ ↦ by simp [Function.iterate_fixed hΦ]

-- The zero module is pure of every slope.
example {Ψ : PUnit →ₛₗ[σ] PUnit} (hd : 0 < d) (c : ℤ) :
    Ψ.IsPureModel ϖ c d (⊥ : Submodule A₀ PUnit) :=
  .of_subsingleton hd

end RankOne

-- Let `A₀` be a Noetherian ring with `π` in its Jacobson radical and `A₀[1/π] = L × L`, such as
-- `O × O`, for a discrete valuation ring `O` with fraction field `L` and `π` a uniformizer in each
-- factor. Let `σ` be an endomorphism of `L` such that `σ × σ` fixes the image `ϖ` of `π`. The
-- module with `Φ e = (1, ϖ⁻¹) e`, for `Φ` semilinear along `σ × σ`, is a sum of modules of
-- different slopes, supported on the two factors.
example {A₀ L : Type*} [CommRing A₀] [IsNoetherianRing A₀] [Field L] [Algebra A₀ (L × L)] {π : A₀}
    [IsLocalization.Away π (L × L)] (hπj : π ∈ Ring.jacobson A₀) {ϖ : (L × L)ˣ}
    (hπ : algebraMap A₀ (L × L) π = ϖ) {σ : L →+* L} (hσϖ : σ.prodMap σ ϖ = ϖ)
    {Φ : (L × L) →ₛₗ[σ.prodMap σ] (L × L)} (hΦ : Φ 1 = (1, (ϖ⁻¹ : (L × L)ˣ).val.2))
    (c : ℤ) (d : ℕ) :
    ¬ ∃ M₀ : Submodule A₀ (L × L), Φ.IsPureModel ϖ c d M₀ := by
  rintro ⟨M₀, h⟩
  have hΦ' (x : L × L) : Φ x = σ.prodMap σ x * Φ 1 := by
    rw [← smul_eq_mul, ← map_smulₛₗ, smul_eq_mul, mul_one]
  have h₁ : c * (1 : ℕ) + 0 * d = 0 := by
    by_contra hne
    simpa using h.eq_zero_of_iterate_eq_zpow_smul (x := (1, 0)) hπ hπj hσϖ
      (by rw [Function.iterate_one, hΦ', hΦ]; simp) hne
  have h₂ : c * (1 : ℕ) + (-1) * d = 0 := by
    by_contra hne
    simpa using h.eq_zero_of_iterate_eq_zpow_smul (x := (0, 1)) hπ hπj hσϖ
      (by rw [Function.iterate_one, hΦ', hΦ]; ext <;> simp [Units.smul_def]) hne
  have := h.pos
  omega
