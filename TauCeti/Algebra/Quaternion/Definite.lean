/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Quaternion.NormForm
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.Algebra.Quaternion.Map
import TauCeti.Algebra.Quaternion.SquareSplit
import TauCeti.Algebra.Quaternion.SymbolEquiv
import TauCeti.LinearAlgebra.QuadraticForm.Real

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
definite at every real embedding (`IsHamiltonAtAllRealEmbeddings.posDef_normForm`). At a single
ring homomorphism `σ` making `a` and `b` negative, every nonzero quaternion has reduced norm
positive under `σ` (`map_normForm_pos_of_neg`). If instead `a` or `b` is positive under `σ`, some
quaternion has negative reduced norm under `σ` (`RingHom.exists_map_normForm_neg_of_pos_or_pos`).
Over an ordered field, the quaternions of bounded reduced norm have bounded coordinates if `a` and
`b` are negative (`exists_forall_abs_equivTuple_le`).

These two cases determine the reduced norms of units over an ordered real closed field `K`. Every
nonzero element of `K` is one when `a` or `b` is positive
(`range_units_map_normFormMonoidHom_eq_top_of_pos_or_pos`), and exactly the positive elements are
when `a` and `b` are nonpositive (`range_units_map_normFormMonoidHom_eq_posSubgroup_of_nonpos`).

A real symbol algebra is split when both parameters are nonzero and at least one of them is
positive. So `ℍ[ℝ,a,b]` and `ℍ[ℝ,c,d]` with nonzero parameters are isomorphic exactly when both or
neither of them are Hamilton (`nonempty_algEquiv_real_iff`).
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
    have : IsDomain ℍ[ℝ,x,y] := e.toRingEquiv.toMulEquiv.isDomain
    -- A square root `s` of a nonnegative parameter gives `(s + i)(s - i) = 0` or
    -- `(s + j)(s - j) = 0`.
    by_contra hneg
    rcases not_and_or.mp hneg with hx | hy
    · have hs := Real.mul_self_sqrt (not_lt.mp hx)
      have h := mul_eq_zero.mp (show (⟨√x, 1, 0, 0⟩ * ⟨√x, -1, 0, 0⟩ : ℍ[ℝ,x,y]) = 0 by
        ext <;> simp [hs])
      rcases h with h | h <;> simpa using congrArg QuaternionAlgebra.imI h
    · have hs := Real.mul_self_sqrt (not_lt.mp hy)
      have h := mul_eq_zero.mp (show (⟨√y, 0, 1, 0⟩ * ⟨√y, 0, -1, 0⟩ : ℍ[ℝ,x,y]) = 0 by
        ext <;> simp [hs])
      rcases h with h | h <;> simpa using congrArg QuaternionAlgebra.imJ h
  · rintro ⟨hx, hy⟩
    -- Write `x = u² · (-1)` and `y = v² · (-1)` and rescale `i` by `u` and `j` by `v`.
    have hunit {z : ℝ} (hz : z < 0) : ∃ u : ℝˣ, z = (u : ℝ) ^ 2 * -1 :=
      ⟨Units.mk0 √(-z) (Real.sqrt_ne_zero'.mpr (neg_pos.mpr hz)), by
        simp [Real.sq_sqrt (neg_nonneg.mpr hz.le)]⟩
    obtain ⟨u, rfl⟩ := hunit hx
    obtain ⟨v, rfl⟩ := hunit hy
    exact ⟨(QuaternionAlgebra.rescaleIEquiv (-1) _ u).trans
      (QuaternionAlgebra.rescaleJEquiv (-1) 0 (-1) v)⟩

/-- **Classification of quaternion algebras over `ℝ`.** For nonzero real parameters, `ℍ[ℝ,a,b]` and
`ℍ[ℝ,c,d]` are isomorphic exactly when the parameters `a` and `b` are both negative if and only if
`c` and `d` are. -/
theorem nonempty_algEquiv_real_iff {a b c d : ℝˣ} :
    Nonempty (ℍ[ℝ,(a : ℝ),(b : ℝ)] ≃ₐ[ℝ] ℍ[ℝ,(c : ℝ),(d : ℝ)]) ↔
      ((a : ℝ) < 0 ∧ (b : ℝ) < 0 ↔ (c : ℝ) < 0 ∧ (d : ℝ) < 0) := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hsq {x : ℝˣ} (hx : ¬(x : ℝ) < 0) : ∃ u : ℝˣ, x = u ^ 2 :=
    (Units.isSquare_coe_iff.mp (Real.isSquare_iff.mpr (not_lt.mp hx))).exists_sq
  -- A parameter that is not negative is a square, so the algebra is split.
  have hsplit {x y : ℝˣ} (h : ¬((x : ℝ) < 0 ∧ (y : ℝ) < 0)) :
      Nonempty (ℍ[ℝ,(x : ℝ),(y : ℝ)] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
    rcases not_and_or.mp h with hx | hy
    · obtain ⟨u, rfl⟩ := hsq hx
      rw [Units.val_pow_eq_pow_val]
      exact ⟨firstSquareEquivMatrix u y⟩
    · obtain ⟨u, rfl⟩ := hsq hy
      rw [Units.val_pow_eq_pow_val]
      exact ⟨secondSquareEquivMatrix x u⟩
  constructor
  · rintro ⟨e⟩
    rw [← nonempty_algEquiv_quaternion_iff, ← nonempty_algEquiv_quaternion_iff]
    exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  · intro h
    by_cases hab : (a : ℝ) < 0 ∧ (b : ℝ) < 0
    · obtain ⟨e⟩ := nonempty_algEquiv_quaternion_iff.mpr hab
      obtain ⟨f⟩ := nonempty_algEquiv_quaternion_iff.mpr (h.mp hab)
      exact ⟨e.trans f.symm⟩
    · obtain ⟨e⟩ := hsplit hab
      obtain ⟨f⟩ := hsplit (mt h.mpr hab)
      exact ⟨e.trans f.symm⟩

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

/-- If `a` and `b` become negative under a ring homomorphism `σ` from a field to a strictly
ordered commutative ring, then every nonzero element of `ℍ[K,a,b]` has reduced norm positive
under `σ`. -/
theorem map_normForm_pos_of_neg {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    {a b : K} (σ : K →+* S) (ha : σ a < 0) (hb : σ b < 0) {x : ℍ[K,a,b]} (hx : x ≠ 0) :
    0 < σ (_root_.QuaternionAlgebra.normForm a 0 b x) := by
  rw [← normForm_map a 0 b σ rfl (map_zero σ) rfl]
  exact _root_.QuaternionAlgebra.posDef_normForm_of_neg ha hb _ fun hx' ↦ hx <| by
    simpa [QuaternionAlgebra.ext_iff] using hx'

/-- If `ℍ[K,a,b]` is Hamilton at every real embedding `σ`, then every nonzero element has reduced
norm positive under `σ`. -/
theorem IsHamiltonAtAllRealEmbeddings.normForm_pos {a b : K}
    (h : IsHamiltonAtAllRealEmbeddings a 0 b) (σ : K →+* ℝ) {x : ℍ[K,a,b]} (hx : x ≠ 0) :
    0 < σ (_root_.QuaternionAlgebra.normForm a 0 b x) :=
  map_normForm_pos_of_neg σ (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).1
    (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).2 hx

/-- If `a` and `b` are negative in an ordered field, then the elements of `ℍ[K,a,b]` of reduced norm
at most `c` have bounded coordinates. -/
theorem exists_forall_abs_equivTuple_le [LinearOrder K] [IsStrictOrderedRing K] {a b : K}
    (ha : a < 0) (hb : b < 0) (c : K) :
    ∃ r : K, ∀ x : ℍ[K,a,b], _root_.QuaternionAlgebra.normForm a 0 b x ≤ c →
      ∀ k, |_root_.QuaternionAlgebra.equivTuple a 0 b x k| ≤ r := by
  have hab := mul_pos_of_neg_of_neg ha hb
  refine ⟨1 + (c + c / -a + c / -b + c / (a * b)), fun x hx k ↦ ?_⟩
  rw [_root_.QuaternionAlgebra.normForm_apply_coordinates] at hx
  have h₀ := sq_nonneg x.re
  have h₁ := mul_nonneg (neg_nonneg.2 ha.le) (sq_nonneg x.imI)
  have h₂ := mul_nonneg (neg_nonneg.2 hb.le) (sq_nonneg x.imJ)
  have h₃ := mul_nonneg hab.le (sq_nonneg x.imK)
  have hI : x.imI ^ 2 ≤ c / -a := (le_div_iff₀ (neg_pos.2 ha)).2 (by linarith)
  have hJ : x.imJ ^ 2 ≤ c / -b := (le_div_iff₀ (neg_pos.2 hb)).2 (by linarith)
  have hK : x.imK ^ 2 ≤ c / (a * b) := (le_div_iff₀ hab).2 (by linarith)
  have hsq (t : K) : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
  refine (hsq _).trans (add_le_add_right ?_ 1)
  have := sq_nonneg x.imI
  have := sq_nonneg x.imJ
  have := sq_nonneg x.imK
  rw [_root_.QuaternionAlgebra.equivTuple_apply]
  fin_cases k <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;> linarith

/-- If `a` or `b` becomes positive under a ring homomorphism `σ` from a commutative ring to a
nonassociative ring with an order preserved by addition on the left, then some element of
`ℍ[R,a,c₂,b]` has reduced norm negative under `σ`: the norms of `i` and `j` are `-a` and `-b`. -/
theorem _root_.RingHom.exists_map_normForm_neg_of_pos_or_pos {R S : Type*} [CommRing R]
    [NonAssocRing S] [LT S] [AddLeftStrictMono S] {a c₂ b : R} (σ : R →+* S)
    (h : 0 < σ a ∨ 0 < σ b) :
    ∃ x : ℍ[R,a,c₂,b], σ (_root_.QuaternionAlgebra.normForm a c₂ b x) < 0 := by
  rcases h with h | h
  · exact ⟨⟨0, 1, 0, 0⟩, by simpa [_root_.QuaternionAlgebra.normForm_apply_coordinates] using h⟩
  · exact ⟨⟨0, 0, 1, 0⟩, by simpa [_root_.QuaternionAlgebra.normForm_apply_coordinates] using h⟩

section RealClosed

variable [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {a b : K}

/-- If `a` or `b` is positive in an ordered real closed field `K`, then every nonzero element of `K`
is the norm of a unit of `ℍ[K,a,c₂,b]`. -/
theorem range_units_map_normFormMonoidHom_eq_top_of_pos_or_pos {c₂ : K} (h : 0 < a ∨ 0 < b) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom a c₂ b)).range = ⊤ := by
  obtain ⟨x, hx⟩ := (RingHom.id K).exists_map_normForm_neg_of_pos_or_pos (c₂ := c₂) h
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [_root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff,
    ← QuadraticMap.represents_iff]
  exact _root_.QuadraticForm.represents_of_apply_pos_of_apply_neg _ (u := 1) (v := x) (by simp)
    (by simpa using hx) _

/-- If `a` and `b` are nonpositive in an ordered real closed field `K`, then the norms of the units
of `ℍ[K,a,b]` are exactly the positive elements of `K`. -/
theorem range_units_map_normFormMonoidHom_eq_posSubgroup_of_nonpos (ha : a ≤ 0) (hb : b ≤ 0) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom a 0 b)).range =
      Units.posSubgroup K := by
  ext u
  rw [_root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff,
    Units.mem_posSubgroup]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hu ↦ ?_⟩
  · -- The norm form is a sum of nonnegative terms, and the norm of a unit is not zero.
    refine lt_of_le_of_ne ?_ u.ne_zero.symm
    rw [← hx, _root_.QuaternionAlgebra.normForm_apply_coordinates]
    have h₁ := mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg x.imI)
    have h₂ := mul_nonneg (neg_nonneg.mpr hb) (sq_nonneg x.imJ)
    have h₃ := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb) (sq_nonneg x.imK)
    linarith [sq_nonneg x.re]
  · obtain ⟨r, hr⟩ := IsSquare.of_nonneg hu.le
    exact ⟨(r : ℍ[K,a,b]), by rw [_root_.QuaternionAlgebra.normForm_coe, hr, pow_two]⟩

end RealClosed

end TauCeti.QuaternionAlgebra
