/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Normalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Parameters
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# All scaled Legendre models of an elliptic curve

Once one change of coordinates carries an elliptic curve to `y² = x (x - d) (x - d l)`,
which other pairs of scale and parameter are possible over the same field?

The six orders of the roots give the six entries of `TauCeti.legendreParameters l`. For
each order the scale is the second root minus the first, up to multiplication by a nonzero
square. The label matters even if parameters coincide. For example, at `l = -1` the first
two labels both give parameter `-1`, with scales `d` and `-d`.

* `WeierstrassCurve.smul_eq_scaledLegendre_of_legendreRootOrder` realizes each order by
  translating a split cubic.
* `WeierstrassCurve.exists_legendreRootOrder_of_smul_eq_scaledLegendre` recovers the order
  from an arbitrary change to scaled Legendre form.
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

/-- Translating the first root of any labelled order of a split cubic to zero gives the
corresponding Legendre parameter. The scale is the difference of the first two roots in
that order, computed by `TauCeti.sub_legendreRootOrder`. -/
theorem smul_eq_scaledLegendre_of_legendreRootOrder
    (hf : W.toAffine.f = ∏ j, (X - C (e j))) (he : Function.Injective e) (i : Fin 6) :
    (⟨1, e (legendreRootOrder i 0), 0, 0⟩ : VariableChange K) • W =
      scaledLegendre (e (legendreRootOrder i 1) - e (legendreRootOrder i 0))
        (legendreParameters ((e 2 - e 0) / (e 1 - e 0)) i) := by
  rw [← sub_div_sub_eq_legendreParameters (he.ne (by decide : (0 : Fin 3) ≠ 1)) i]
  rw [← Equiv.prod_comp (legendreRootOrder i) (fun j ↦ X - C (e j)), Fin.prod_univ_three] at hf
  apply W.smul_eq_scaledLegendre hf
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr ((he.comp (legendreRootOrder i).injective).ne
    (by decide : (1 : Fin 3) ≠ 0)))

/-- Every change to scaled Legendre form orders the roots of the original split cubic.
Its translation is the first root, its squared scaling times the new scale is the difference
of the second and first roots, and the new parameter is the corresponding labelled ratio. -/
theorem exists_legendreRootOrder_of_smul_eq_scaledLegendre [W.IsElliptic]
    (hf : W.toAffine.f = ∏ j, (X - C (e j))) {T : VariableChange K} {d l : K}
    (hT : T • W = scaledLegendre d l) :
    ∃ i, T.r = e (legendreRootOrder i 0) ∧
      (T.u : K) ^ 2 * d = e (legendreRootOrder i 1) - e (legendreRootOrder i 0) ∧
      l = legendreParameters ((e 2 - e 0) / (e 1 - e 0)) i := by
  have hE : (scaledLegendre d l).IsElliptic := hT ▸ inferInstance
  have h := (isElliptic_scaledLegendre_iff d l).mp hE
  simp only [IsUnit.mul_iff] at h
  obtain ⟨⟨⟨h2, hd⟩, _⟩, _⟩ := h
  have : (T • W).IsCharNeTwoNF := by rw [hT]; infer_instance
  let a := ![0, d, d * l]
  have ha : Function.Injective a := by
    apply separable_prod_X_sub_C_iff.mp
    simpa [Fin.prod_univ_three, a, f_scaledLegendre] using
      (scaledLegendre d l).toAffine.separable_f
  -- The change sends each new root back to an old root, with zero y-coordinate.
  have roots (j : Fin 3) : ∃ k, e k = (T.u : K) ^ 2 * a j + T.r := by
    have hj := (Affine.variableChange_equation W T (a j) 0).mpr (by
      rw [hT, equation_scaledLegendre_iff]
      fin_cases j <;> simp [a])
    rw [T.s_eq_zero_of_isCharNeTwoNF W h2.isRegular, T.t_eq_zero_of_isCharNeTwoNF W h2.isRegular,
      Affine.equation_iff_eval_f_eq_sq, hf] at hj
    simpa [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := e _)] using hj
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
  simp [Equiv.ofBijective_apply, hσ, a, ← mul_assoc, T.u.ne_zero, hd.ne_zero]

end Split

variable (E : WeierstrassCurve K) [E.IsElliptic] {S : VariableChange K} {d l : K}

/-- **Classification of scaled Legendre models over the base field.** Given one normalization
with scale `d` and parameter `l`, every other one comes from a label in the six Legendre
parameters at `l`. At that label the scale can vary by exactly a nonzero square factor. -/
theorem exists_smul_eq_scaledLegendre_iff (hS : S • E = scaledLegendre d l) (d' l' : K) :
    (∃ T : VariableChange K, T • E = scaledLegendre d' l') ↔
      ∃ i, l' = legendreParameters l i ∧
        ∃ u : Kˣ, d' = (u : K) ^ 2 * (d * ![1, l, -1, l - 1, 1 - l, -l] i) := by
  rw [← MulAction.mem_orbit_iff, ← MulAction.orbit_smul S E, hS, MulAction.mem_orbit_iff]
  have hE : (scaledLegendre d l).IsElliptic := hS ▸ inferInstance
  let e := ![0, d, d * l]
  have hf : (scaledLegendre d l).toAffine.f = ∏ j, (X - C (e j)) := by
    simp [f_scaledLegendre, Fin.prod_univ_three, e]
  have he : Function.Injective e :=
    separable_prod_X_sub_C_iff.mp (hf ▸ (scaledLegendre d l).toAffine.separable_f)
  have hl : (e 2 - e 0) / (e 1 - e 0) = l := by
    have hd : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
    rw [div_eq_iff hd]
    simp [e, mul_comm]
  have scale (i : Fin 6) : e (legendreRootOrder i 1) - e (legendreRootOrder i 0) =
      d * ![1, l, -1, l - 1, 1 - l, -l] i := by
    rw [sub_legendreRootOrder (l := l) (by simp [e])]
    simp [e]
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨i, -, hd', hl'⟩ :=
      (scaledLegendre d l).exists_legendreRootOrder_of_smul_eq_scaledLegendre hf hT
    rw [hl] at hl'
    refine ⟨i, hl', T.u⁻¹, ?_⟩
    rw [← Units.val_pow_eq_pow_val, inv_pow, Units.eq_inv_mul_iff_mul_eq]
    simpa only [Units.val_pow_eq_pow_val, scale] using hd'
  · rintro ⟨i, rfl, u, rfl⟩
    have ht := (scaledLegendre d l).smul_eq_scaledLegendre_of_legendreRootOrder hf he i
    rw [hl, scale] at ht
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
