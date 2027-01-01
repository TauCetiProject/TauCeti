/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Cubic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Normalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Parameters
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.TwoTorsion

/-!
# All scaled Legendre models of an elliptic curve

Once one change of coordinates carries an elliptic curve to `y² = x (x - d) (x - d l)`,
which other pairs of scale and parameter are possible over the same field?

The six orders of the roots give the six entries of `TauCeti.legendreParameters l`. For
each order the scale is the second root minus the first, up to multiplication by a nonzero
square. The label matters even if parameters coincide. For example, at `l = -1` the first
two labels both give parameter `-1`, with scales `d` and `-d`.

* `WeierstrassCurve.smul_eq_scaledLegendre_of_legendreRootOrder` realizes each order by
  translation on `y² = f(x)` with `f` split over the base field, provided the first two roots
  differ in both the original and the chosen order.
* `WeierstrassCurve.exists_legendreRootOrder_of_smul_eq_scaledLegendre` recovers the order
  from any change to scaled Legendre form starting with an elliptic model `y² = f(x)`
  whose cubic splits over the base field.
* `WeierstrassCurve.exists_smul_eq_scaledLegendre_iff` classifies all pairs starting from
  any one normalization, such as that given by
  `WeierstrassCurve.exists_scaledLegendre_of_full_two_torsion`.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, §6, proof of Lemma 6.2.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.
-/

public section

open Polynomial TauCeti

namespace WeierstrassCurve

variable {K : Type*} [Field K]

section Split

variable (W : WeierstrassCurve K) [W.IsCharNeTwoNF] {e : Fin 3 → K}

/-- For `y² = f(x)` with `f` split over the base field, suppose the first two roots differ
in both the original order and order `i`. Translating the first root of order `i` to zero
gives the corresponding Legendre parameter. The scale is the second root minus the first
in that order, computed by `TauCeti.sub_legendreRootOrder`. -/
theorem smul_eq_scaledLegendre_of_legendreRootOrder
    (hf : W.toAffine.f = ∏ j, (X - C (e j))) (he : e 0 ≠ e 1) (i : Fin 6)
    (hi : e (legendreRootOrder i 0) ≠ e (legendreRootOrder i 1)) :
    (⟨1, e (legendreRootOrder i 0), 0, 0⟩ : VariableChange K) • W =
      scaledLegendre (e (legendreRootOrder i 1) - e (legendreRootOrder i 0))
        (legendreParameters ((e 2 - e 0) / (e 1 - e 0)) i) := by
  rw [← sub_div_sub_eq_legendreParameters he i]
  rw [← Equiv.prod_comp (legendreRootOrder i) (fun j ↦ X - C (e j)), Fin.prod_univ_three] at hf
  apply W.smul_eq_scaledLegendre hf
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr hi.symm)

/-- For an elliptic model `y² = f(x)` with `f` split over the base field, every change to
scaled Legendre form orders the roots of `f`.
Its translation is the first root, its squared scaling times the new scale is the difference
of the second and first roots, and the new parameter is the corresponding labelled ratio. -/
theorem exists_legendreRootOrder_of_smul_eq_scaledLegendre [W.IsElliptic]
    (hf : W.toAffine.f = ∏ j, (X - C (e j))) {T : VariableChange K} {d l : K}
    (hT : T • W = scaledLegendre d l) :
    ∃ i, T.r = e (legendreRootOrder i 0) ∧
      (T.u : K) ^ 2 * d = e (legendreRootOrder i 1) - e (legendreRootOrder i 0) ∧
      l = legendreParameters ((e 2 - e 0) / (e 1 - e 0)) i := by
  have hE : (scaledLegendre d l).IsElliptic := hT ▸ inferInstance
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero W.toAffine.ringChar_ne_two
  obtain ⟨hd, hl₀, hl₁⟩ := (isElliptic_scaledLegendre_iff_ne_zero d l h2).mp hE
  have : (T • W).IsCharNeTwoNF := by rw [hT]; infer_instance
  let a := ![0, d, d * l]
  have ha : Function.Injective a := scaledLegendre_roots_injective hd hl₀ hl₁
  -- The change sends each new root back to an old root, with zero y-coordinate.
  have roots (j : Fin 3) : ∃ k, e k = (T.u : K) ^ 2 * a j + T.r := by
    have hj := (Affine.variableChange_equation W T (a j) 0).mpr (by
      rw [hT]
      exact (nonsingular_scaledLegendre_root hd hl₀ hl₁ j).1)
    rw [T.s_eq_zero_of_isCharNeTwoNF W h2.isUnit.isRegular,
      T.t_eq_zero_of_isCharNeTwoNF W h2.isUnit.isRegular,
      Affine.equation_iff_eval_f_eq_sq, hf] at hj
    simpa only [zero_mul, mul_zero, add_zero, zero_pow two_ne_zero, ← IsRoot.def,
      isRoot_prod, Finset.mem_univ, true_and, root_X_sub_C] using hj
  choose σ hσ using roots
  have hinj : Function.Injective σ := by
    intro j k hjk
    apply ha
    exact (T.u.isUnit.pow 2).mul_right_inj.mp
      (add_right_cancel ((hσ j).symm.trans (by rw [hjk, hσ])))
  obtain ⟨i, hi⟩ := legendreRootOrder_bijective.surjective
    (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj))
  have he : Function.Injective e := separable_prod_X_sub_C_iff.mp (hf ▸ W.toAffine.separable_f)
  refine ⟨i, ?_⟩
  rw [← sub_div_sub_eq_legendreParameters (he.ne (by decide : (0 : Fin 3) ≠ 1)), hi]
  simp [Equiv.ofBijective_apply, hσ, a, ← mul_assoc, T.u.ne_zero, hd]

end Split

variable (E : WeierstrassCurve K) [E.IsElliptic] {S : VariableChange K} {d l : K}

/-- **Classification of scaled Legendre models over the base field.** Given one normalization
with scale `d` and parameter `l`, a pair `(d', l')` occurs exactly when some label `i` gives
`l' = legendreParameters l i` and `d'` is a nonzero square times entry `i` of
`(d, d l, -d, d (l - 1), d (1 - l), -d l)`. These entries are the second root minus the
first in each order of `0, d, d l` by `TauCeti.sub_legendreRootOrder`. -/
theorem exists_smul_eq_scaledLegendre_iff (hS : S • E = scaledLegendre d l) (d' l' : K) :
    (∃ T : VariableChange K, T • E = scaledLegendre d' l') ↔
      ∃ i, l' = legendreParameters l i ∧
        ∃ u : Kˣ, d' = (u : K) ^ 2 *
          (![0, d, d * l] (legendreRootOrder i 1) - ![0, d, d * l] (legendreRootOrder i 0)) := by
  rw [← MulAction.mem_orbit_iff, ← MulAction.orbit_smul S E, hS, MulAction.mem_orbit_iff]
  have hE : (scaledLegendre d l).IsElliptic := hS ▸ inferInstance
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (scaledLegendre d l).toAffine.ringChar_ne_two
  obtain ⟨hd, hl₀, hl₁⟩ := (isElliptic_scaledLegendre_iff_ne_zero d l h2).mp hE
  let e := ![0, d, d * l]
  have hf := f_scaledLegendre_eq_prod d l
  have he : Function.Injective e := scaledLegendre_roots_injective hd hl₀ hl₁
  have hl : (e 2 - e 0) / (e 1 - e 0) = l := by simp [e, hd]
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨i, -, hd', hl'⟩ :=
      (scaledLegendre d l).exists_legendreRootOrder_of_smul_eq_scaledLegendre hf hT
    rw [hl] at hl'
    refine ⟨i, hl', T.u⁻¹, ?_⟩
    rw [← Units.val_pow_eq_pow_val, inv_pow, Units.eq_inv_mul_iff_mul_eq]
    simpa only [Units.val_pow_eq_pow_val] using hd'
  · rintro ⟨i, rfl, u, rfl⟩
    have ht := (scaledLegendre d l).smul_eq_scaledLegendre_of_legendreRootOrder hf
      (he.ne (by decide)) i ((he.comp (legendreRootOrder i).injective).ne (by decide))
    rw [hl] at ht
    refine ⟨⟨u⁻¹, 0, 0, 0⟩ * ⟨1, e (legendreRootOrder i 0), 0, 0⟩, ?_⟩
    rw [mul_smul, ht, smul_scaledLegendre]

/-- The parameters of all scaled Legendre models of `E` are exactly the entries of the
six-tuple at the parameter of any one model. No distinctness of the entries is required. -/
theorem exists_smul_eq_scaledLegendre_iff_mem_range (hS : S • E = scaledLegendre d l) (l' : K) :
    (∃ (d' : K) (T : VariableChange K), T • E = scaledLegendre d' l') ↔
      l' ∈ Set.range (legendreParameters l) := by
  simp_rw [E.exists_smul_eq_scaledLegendre_iff hS]
  constructor
  · rintro ⟨_, i, hi, -⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, i, rfl, 1, rfl⟩

end WeierstrassCurve
