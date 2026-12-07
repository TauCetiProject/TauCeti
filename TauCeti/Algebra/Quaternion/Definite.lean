/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Quaternion.NormForm
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.Algebra.Quaternion.Map
import TauCeti.Algebra.Quaternion.SymbolEquiv

/-!
# Quaternion algebras at real embeddings

Using `baseChange`, `isDomain_of_algEquiv_quaternion` descends the domain property from the
Hamilton quaternions at one real embedding. The criterion `IsHamiltonAtAllRealEmbeddings`
requires the quaternion algebra over a field to become Hamilton at each real embedding.
If the field has a real embedding, `isDomain_of_isHamiltonAtAllRealEmbeddings` gives the
domain property.

A real symbol algebra `ℍ[ℝ,x,y]` is Hamilton exactly when `x < 0` and `y < 0`
(`nonempty_algEquiv_quaternion_iff`): negative parameters rescale to `-1` by real square roots,
while a nonnegative parameter `x = s²` gives the zero divisors `(s + i)(s - i) = 0`. So a symbol
algebra `ℍ[K,a,b]` is Hamilton at every real embedding exactly when `a` and `b` are negative under
each of them (`isHamiltonAtAllRealEmbeddings_iff_forall_neg`), and its norm form is then positive
definite at every real embedding (`IsHamiltonAtAllRealEmbeddings.posDef_normForm`).
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K]

/-- At every real embedding `σ : K →+* ℝ`, the quaternion algebra with parameters
`σ a`, `σ b`, and `σ c` is isomorphic to `ℍ[ℝ]` as an `ℝ`-algebra. This condition
does not assert that a real embedding exists. -/
def IsHamiltonAtAllRealEmbeddings (a b c : K) : Prop :=
  ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ])

/- Keep the named predicate in simp normal forms rather than expanding it into a quantifier. -/
/-- The all-real Hamilton condition holds if and only if the quaternion algebra at each real
embedding is isomorphic to the Hamilton quaternions as an `ℝ`-algebra. -/
theorem isHamiltonAtAllRealEmbeddings_iff {a b c : K} :
    IsHamiltonAtAllRealEmbeddings a b c ↔
      ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) :=
  Iff.rfl

/-- If a quaternion algebra becomes Hamilton at one real embedding, then it has no zero
divisors, by injection into the Hamilton quaternions. -/
theorem isDomain_of_algEquiv_quaternion {a b c : K} (σ : K →+* ℝ)
    (e : ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) : IsDomain ℍ[K,a,b,c] := by
  let _ : Algebra K ℝ := σ.toAlgebra
  let eσ : ℝ ⊗[K] ℍ[K,a,b,c] ≃ₐ[ℝ] ℍ[ℝ] := (baseChange K ℝ a b c).trans e
  let ι : ℍ[K,a,b,c] →ₐ[K] ℝ ⊗[K] ℍ[K,a,b,c] := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℝ).injective
  exact Function.Injective.isDomain (eσ.toRingEquiv.toRingHom.comp ι.toRingHom)
    (eσ.injective.comp hι)

/-- Over a field with a real embedding, a quaternion algebra that is Hamilton at every real
embedding has no zero divisors. -/
theorem isDomain_of_isHamiltonAtAllRealEmbeddings [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsHamiltonAtAllRealEmbeddings a b c) : IsDomain ℍ[K,a,b,c] := by
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℝ)›
  obtain ⟨e⟩ := isHamiltonAtAllRealEmbeddings_iff.mp h σ
  exact isDomain_of_algEquiv_quaternion σ e

/-- **Hamilton symbol algebras over `ℝ`.** The real quaternion algebra `ℍ[ℝ,x,y]` is isomorphic to
Hamilton's quaternions `ℍ[ℝ]` exactly when `x` and `y` are both negative. -/
theorem nonempty_algEquiv_quaternion_iff {x y : ℝ} :
    Nonempty (ℍ[ℝ,x,y] ≃ₐ[ℝ] ℍ[ℝ]) ↔ x < 0 ∧ y < 0 := by
  constructor
  · rintro ⟨e⟩
    -- `ℍ[ℝ,x,y]` embeds in the division ring `ℍ[ℝ]`, so it has no zero divisors.
    have hdom : ∀ p q : ℍ[ℝ,x,y], p * q = 0 → p = 0 ∨ q = 0 := fun p q h ↦ by
      simpa only [map_eq_zero_iff e e.injective] using
        mul_eq_zero.mp (by rw [← map_mul, h, map_zero] : e p * e q = 0)
    -- A square root `s` of a nonnegative parameter gives `(s + i)(s - i) = 0` or
    -- `(s + j)(s - j) = 0`.
    by_contra hneg
    rcases not_and_or.mp hneg with hx | hy
    · have hs := Real.mul_self_sqrt (not_lt.mp hx)
      rcases hdom ⟨√x, 1, 0, 0⟩ ⟨√x, -1, 0, 0⟩ (by ext <;> simp [hs]) with h | h <;>
        simpa using congrArg QuaternionAlgebra.imI h
    · have hs := Real.mul_self_sqrt (not_lt.mp hy)
      rcases hdom ⟨√y, 0, 1, 0⟩ ⟨√y, 0, -1, 0⟩ (by ext <;> simp [hs]) with h | h <;>
        simpa using congrArg QuaternionAlgebra.imJ h
  · rintro ⟨hx, hy⟩
    -- Write `x = u² · (-1)` and `y = v² · (-1)` and rescale `i` by `u` and `j` by `v`.
    obtain ⟨u, rfl⟩ : ∃ u : ℝˣ, x = (u : ℝ) ^ 2 * -1 :=
      ⟨Units.mk0 √(-x) (Real.sqrt_ne_zero'.mpr (neg_pos.mpr hx)), by
        simp [Real.sq_sqrt (neg_nonneg.mpr hx.le)]⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℝˣ, y = (v : ℝ) ^ 2 * -1 :=
      ⟨Units.mk0 √(-y) (Real.sqrt_ne_zero'.mpr (neg_pos.mpr hy)), by
        simp [Real.sq_sqrt (neg_nonneg.mpr hy.le)]⟩
    exact ⟨(QuaternionAlgebra.rescaleIEquiv (-1) _ u).trans
      (QuaternionAlgebra.rescaleJEquiv (-1) 0 (-1) v)⟩

/-- A symbol algebra `ℍ[K,a,b]` is Hamilton at every real embedding exactly when `a` and `b` are
negative under every real embedding. -/
theorem isHamiltonAtAllRealEmbeddings_iff_forall_neg {a b : K} :
    IsHamiltonAtAllRealEmbeddings a 0 b ↔ ∀ σ : K →+* ℝ, σ a < 0 ∧ σ b < 0 := by
  refine isHamiltonAtAllRealEmbeddings_iff.trans (forall_congr' fun σ ↦ ?_)
  rw [map_zero, nonempty_algEquiv_quaternion_iff]

/-- **Definite norm forms.** If `ℍ[K,a,b]` is Hamilton at every real embedding `σ`, then the norm
form of `ℍ[ℝ,σ a,σ b]`, the reduced norm at `σ`, is positive definite. -/
theorem IsHamiltonAtAllRealEmbeddings.posDef_normForm {a b : K}
    (h : IsHamiltonAtAllRealEmbeddings a 0 b) (σ : K →+* ℝ) :
    (_root_.QuaternionAlgebra.normForm (σ a) 0 (σ b)).PosDef :=
  _root_.QuaternionAlgebra.posDef_normForm_of_neg
    (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).1
    (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).2

/-- If `ℍ[K,a,b]` is Hamilton at every real embedding `σ`, then every nonzero element has reduced
norm positive under `σ`. -/
theorem IsHamiltonAtAllRealEmbeddings.normForm_pos {a b : K}
    (h : IsHamiltonAtAllRealEmbeddings a 0 b) (σ : K →+* ℝ) {x : ℍ[K,a,b]} (hx : x ≠ 0) :
    0 < σ (_root_.QuaternionAlgebra.normForm a 0 b x) := by
  rw [← normForm_map a 0 b σ rfl (map_zero σ) rfl]
  exact h.posDef_normForm σ _ fun hx' ↦ hx <| by
    simpa [QuaternionAlgebra.ext_iff] using hx'

end TauCeti.QuaternionAlgebra
