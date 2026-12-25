/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.Group.InjSurj
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic Hilbert weights

An *arithmetic weight* for Hilbert modular forms over a totally real field `F`, indexed by the
real embeddings `τ` of `F`, is a family of integers `k_τ` together with one integer `w`, the
central weight, such that `k_τ ≡ w (mod 2)` for every `τ`. Its *determinant exponents* are the
integers `m_τ = (w - k_τ) / 2`. These label the automorphic line bundles
`⊗_τ (ω_τ ^ k_τ ⊗ (det H_τ) ^ m_τ)` on Hilbert modular varieties, on which a central scalar `t`
acts through `∏_τ τ(t) ^ (k_τ + 2 m_τ) = Norm(t) ^ w`; tensor products of these line bundles
correspond to sums of weights.

This file develops the labels alone, for an arbitrary index type `I`: no finiteness is needed,
and both `k_τ` and `m_τ` may be negative.

* `TauCeti.AutomorphicBundles.HilbertArithmeticWeight I` is the type of arithmetic weights,
  extensional in `k` and `w`.
* `HilbertArithmeticWeight.detExponent` is `m_τ`, characterised by `2 m_τ = w - k_τ`
  (`HilbertArithmeticWeight.two_mul_detExponent`), equivalently `k_τ + 2 m_τ = w`.
* Arithmetic weights form an additive group under pointwise addition of `k` and addition of `w`,
  and `detExponent` is additive.
* `HilbertArithmeticWeight.ofDetExponent w m` is the weight with `k_τ = w - 2 m_τ`, the
  parametrization by `(m, w)` used for ramified Hilbert weights;
  `HilbertArithmeticWeight.wDetExponentEquiv` shows that arithmetic weights correspond exactly to
  pairs `(w, m) ∈ ℤ × (I → ℤ)`.

The weights `TauCeti.HilbertModularForm.Weight F` of the analytic theory carry no central weight:
their exponents are measured from the largest `k_τ` and are nonnegative. Here `w` is independent
data, since it fixes the central character: for a single embedding, `(k, w) = (4, 2)` and
`(k, w) = (4, 4)` have determinant exponents `-1` and `0`.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  III §8, pp. 63–64.
* Kai-Wen Lan, *An example-based introduction to Shimura varieties*, §4.2.7, pp. 49–50.
* Fred Diamond, *Geometric weight-shifting operators on Hilbert modular forms in characteristic
  p*, arXiv:2011.14128v2, §3.2, Definition 3.2.1 and the paragraph on paritious weights, p. 12.
-/

public section

namespace TauCeti.AutomorphicBundles

/-- An arithmetic Hilbert weight indexed by `I`: integers `k τ` for `τ : I` and a central weight
`w`, with `k τ ≡ w (mod 2)` for every `τ`. For Hilbert modular forms over a totally real field,
`I` is the set of real embeddings of the field. -/
@[ext]
structure HilbertArithmeticWeight (I : Type*) where
  /-- The weight `k τ` at the index `τ`. -/
  k : I → ℤ
  /-- The common central weight `w`. -/
  w : ℤ
  /-- Every `k τ` has the parity of `w`. -/
  modEq : ∀ τ, k τ ≡ w [ZMOD 2]

namespace HilbertArithmeticWeight

variable {I : Type*}

/-- Any two of the weights `k σ` and `k τ` have the same parity. -/
theorem k_modEq_k (a : HilbertArithmeticWeight I) (σ τ : I) : a.k σ ≡ a.k τ [ZMOD 2] :=
  (a.modEq σ).trans (a.modEq τ).symm

/-! ### The additive group of arithmetic weights -/

instance : Zero (HilbertArithmeticWeight I) :=
  ⟨⟨0, 0, fun _ ↦ Int.ModEq.refl _⟩⟩

instance : Add (HilbertArithmeticWeight I) :=
  ⟨fun a b ↦ ⟨a.k + b.k, a.w + b.w, fun τ ↦ (a.modEq τ).add (b.modEq τ)⟩⟩

instance : Neg (HilbertArithmeticWeight I) :=
  ⟨fun a ↦ ⟨-a.k, -a.w, fun τ ↦ (a.modEq τ).neg⟩⟩

instance : Sub (HilbertArithmeticWeight I) :=
  ⟨fun a b ↦ ⟨a.k - b.k, a.w - b.w, fun τ ↦ (a.modEq τ).sub (b.modEq τ)⟩⟩

instance : SMul ℕ (HilbertArithmeticWeight I) :=
  ⟨fun n a ↦ ⟨n • a.k, n • a.w, fun τ ↦ by simpa using (a.modEq τ).mul_left n⟩⟩

instance : SMul ℤ (HilbertArithmeticWeight I) :=
  ⟨fun n a ↦ ⟨n • a.k, n • a.w, fun τ ↦ by simpa using (a.modEq τ).mul_left n⟩⟩

@[simp]
theorem k_zero : (0 : HilbertArithmeticWeight I).k = 0 := (rfl)

@[simp]
theorem w_zero : (0 : HilbertArithmeticWeight I).w = 0 := (rfl)

@[simp]
theorem k_add (a b : HilbertArithmeticWeight I) : (a + b).k = a.k + b.k := (rfl)

@[simp]
theorem w_add (a b : HilbertArithmeticWeight I) : (a + b).w = a.w + b.w := (rfl)

@[simp]
theorem k_neg (a : HilbertArithmeticWeight I) : (-a).k = -a.k := (rfl)

@[simp]
theorem w_neg (a : HilbertArithmeticWeight I) : (-a).w = -a.w := (rfl)

@[simp]
theorem k_sub (a b : HilbertArithmeticWeight I) : (a - b).k = a.k - b.k := (rfl)

@[simp]
theorem w_sub (a b : HilbertArithmeticWeight I) : (a - b).w = a.w - b.w := (rfl)

@[simp]
theorem k_nsmul (n : ℕ) (a : HilbertArithmeticWeight I) : (n • a).k = n • a.k := (rfl)

@[simp]
theorem w_nsmul (n : ℕ) (a : HilbertArithmeticWeight I) : (n • a).w = n • a.w := (rfl)

@[simp]
theorem k_zsmul (n : ℤ) (a : HilbertArithmeticWeight I) : (n • a).k = n • a.k := (rfl)

@[simp]
theorem w_zsmul (n : ℤ) (a : HilbertArithmeticWeight I) : (n • a).w = n • a.w := (rfl)

/-- Arithmetic weights form an additive group under addition of `k` and of `w`. -/
instance : AddCommGroup (HilbertArithmeticWeight I) :=
  Function.Injective.addCommGroup (fun a ↦ (a.k, a.w))
    (fun a b h ↦ by ext <;> simp_all [Prod.ext_iff]) (rfl) (fun _ _ ↦ (rfl)) (fun _ ↦ (rfl))
    (fun _ _ ↦ (rfl)) (fun _ _ ↦ (rfl)) (fun _ _ ↦ (rfl))

/-! ### Determinant exponents -/

/-- The determinant exponent `m τ = (w - k τ) / 2` of an arithmetic weight at the index `τ`.
The division is exact (`HilbertArithmeticWeight.two_mul_detExponent`). -/
def detExponent (a : HilbertArithmeticWeight I) (τ : I) : ℤ := (a.w - a.k τ) / 2

/-- The defining property of the determinant exponent: `2 m τ = w - k τ`. -/
theorem two_mul_detExponent (a : HilbertArithmeticWeight I) (τ : I) :
    2 * a.detExponent τ = a.w - a.k τ :=
  Int.mul_ediv_cancel' (a.modEq τ).dvd

/-- The weight and twice the determinant exponent add up to the central weight:
`k τ + 2 m τ = w`. -/
theorem k_add_two_mul_detExponent (a : HilbertArithmeticWeight I) (τ : I) :
    a.k τ + 2 * a.detExponent τ = a.w := by
  linear_combination a.two_mul_detExponent τ

/-- The determinant exponent is the unique integer `m` with `2 m = w - k τ`. -/
theorem detExponent_eq_iff {a : HilbertArithmeticWeight I} {τ : I} {m : ℤ} :
    a.detExponent τ = m ↔ 2 * m = a.w - a.k τ := by
  have := a.two_mul_detExponent τ
  omega

/-- The determinant exponent vanishes exactly where the weight equals the central weight. -/
theorem detExponent_eq_zero_iff {a : HilbertArithmeticWeight I} {τ : I} :
    a.detExponent τ = 0 ↔ a.k τ = a.w := by
  rw [detExponent_eq_iff]
  omega

@[simp]
theorem detExponent_zero (τ : I) : (0 : HilbertArithmeticWeight I).detExponent τ = 0 :=
  detExponent_eq_zero_iff.mpr (rfl)

@[simp]
theorem detExponent_add (a b : HilbertArithmeticWeight I) (τ : I) :
    (a + b).detExponent τ = a.detExponent τ + b.detExponent τ := by
  rw [detExponent_eq_iff, k_add, w_add, Pi.add_apply]
  linear_combination a.two_mul_detExponent τ + b.two_mul_detExponent τ

@[simp]
theorem detExponent_neg (a : HilbertArithmeticWeight I) (τ : I) :
    (-a).detExponent τ = -a.detExponent τ := by
  rw [detExponent_eq_iff, k_neg, w_neg, Pi.neg_apply]
  linear_combination -a.two_mul_detExponent τ

@[simp]
theorem detExponent_sub (a b : HilbertArithmeticWeight I) (τ : I) :
    (a - b).detExponent τ = a.detExponent τ - b.detExponent τ := by
  rw [detExponent_eq_iff, k_sub, w_sub, Pi.sub_apply]
  linear_combination a.two_mul_detExponent τ - b.two_mul_detExponent τ

@[simp]
theorem detExponent_nsmul (n : ℕ) (a : HilbertArithmeticWeight I) (τ : I) :
    (n • a).detExponent τ = n • a.detExponent τ := by
  rw [detExponent_eq_iff, k_nsmul, w_nsmul, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  linear_combination (n : ℤ) * a.two_mul_detExponent τ

@[simp]
theorem detExponent_zsmul (n : ℤ) (a : HilbertArithmeticWeight I) (τ : I) :
    (n • a).detExponent τ = n • a.detExponent τ := by
  rw [detExponent_eq_iff, k_zsmul, w_zsmul, Pi.smul_apply]
  simp only [smul_eq_mul]
  linear_combination n * a.two_mul_detExponent τ

/-! ### The parametrization by determinant exponents -/

/-- The arithmetic weight with central weight `w` and determinant exponents `m`, that is, with
`k τ = w - 2 m τ`. -/
def ofDetExponent (w : ℤ) (m : I → ℤ) : HilbertArithmeticWeight I where
  k τ := w - 2 * m τ
  w := w
  modEq τ := Int.modEq_iff_dvd.mpr ⟨m τ, by omega⟩

@[simp]
theorem k_ofDetExponent (w : ℤ) (m : I → ℤ) (τ : I) : (ofDetExponent w m).k τ = w - 2 * m τ :=
  (rfl)

@[simp]
theorem w_ofDetExponent (w : ℤ) (m : I → ℤ) : (ofDetExponent w m).w = w := (rfl)

@[simp]
theorem detExponent_ofDetExponent (w : ℤ) (m : I → ℤ) (τ : I) :
    (ofDetExponent w m).detExponent τ = m τ := by
  rw [detExponent_eq_iff, k_ofDetExponent, w_ofDetExponent]
  omega

/-- Every arithmetic weight is determined by its central weight and determinant exponents. -/
@[simp]
theorem ofDetExponent_w_detExponent (a : HilbertArithmeticWeight I) :
    ofDetExponent a.w a.detExponent = a := by
  ext τ
  · rw [k_ofDetExponent]
    linear_combination -a.two_mul_detExponent τ
  · rfl

/-- Arithmetic weights correspond to pairs of a central weight `w` and a family of determinant
exponents `m`, which are free integers; the inverse sends `(w, m)` to the weight with
`k τ = w - 2 m τ`. -/
def wDetExponentEquiv : HilbertArithmeticWeight I ≃+ ℤ × (I → ℤ) where
  toFun a := (a.w, a.detExponent)
  invFun p := ofDetExponent p.1 p.2
  left_inv := ofDetExponent_w_detExponent
  right_inv p := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp]
theorem wDetExponentEquiv_apply (a : HilbertArithmeticWeight I) :
    wDetExponentEquiv a = (a.w, a.detExponent) := (rfl)

@[simp]
theorem wDetExponentEquiv_symm_apply (p : ℤ × (I → ℤ)) :
    wDetExponentEquiv.symm p = ofDetExponent p.1 p.2 := (rfl)

end HilbertArithmeticWeight

end TauCeti.AutomorphicBundles
