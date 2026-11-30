/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Basic

/-!
# The Hodge–Tate cocharacter in coordinates

Let `G_{ℚ_p} = Gal(PadicAlgCl p / ℚ_p)` act on `ℂ_p`, and let `χ` be the cyclotomic character.
Fix points `x i ∈ ℂ_p` and integer weights `κ i`, for `i` in any index type, and a polynomial `F`
over `ℂ_p` in the variables `X i`. Suppose that `F` vanishes at the twisted translates
`(χ(g) ^ (-κ i) · g(x i))_i` for every `g` near `1`. Then `F` vanishes at `(T ^ κ i · x i)_i` in
the ring of Laurent polynomials `ℂ_p[T, T⁻¹]`. Equivalently, every weighted homogeneous component
of `F`, for the weights `κ`, vanishes at `x`.

In other words, a polynomial relation between the coordinates that holds along the twisted Galois
action near `1` also holds along the torus `T ↦ (T ^ κ i)_i`. This is a statement for finitely
many points of `ℂ_p` in the spirit of the theorem of Serre and Sen that the Hodge–Tate cocharacter
of a Hodge–Tate representation lies in the Zariski closure of the image of Galois; it concerns
arbitrary points of `ℂ_p`, not representations.

## Main results

* `PadicComplex.eval_weightedHomogeneousComponent_eq_zero_of_eventually_eval_eq_zero`: if `F`
  vanishes at the twisted translates of `x` near `1`, every weighted homogeneous component of `F`
  for the weights `κ` vanishes at `x`.
* `PadicComplex.aeval_C_mul_T_eq_zero_of_eventually_eval_eq_zero`: under the same hypothesis,
  `F` vanishes at `(T ^ κ i · x i)_i` in `ℂ_p[T, T⁻¹]`.

## Implementation notes

The proof indexes by the monomials `d` of `F`, with weights `u d = ∑ i, d i * κ i` and values
`y d = x ^ d`. The coefficient vectors `b` with `∑ d, b d · χ(g) ^ (-u d) · g(y d) = 0` for all
`g` near `1` form a subspace of `ℂ_p ^ (support F)` that is stable under the twisted action
`b ↦ (χ(h) ^ u d · h(b d))_d` for `h` near `1`, and it contains the coefficient vector of `F`.
By Hodge–Tate elimination
(`PadicComplex.eq_span_of_forall_eventually_cyclotomicCharacter_zpow_mul_smul_mem`) it is
spanned by vectors of a single weight `w` that are fixed near `1`. For such a vector `a` the
relation reads `χ(g) ^ (-w) · g(∑ d, a d · y d) = 0`, so `∑ d, a d · y d = 0`, and this is the
vanishing of every weighted homogeneous component at `x`.

## References

* J.-P. Serre, *Groupes algébriques associés aux modules de Hodge–Tate*, Astérisque 65 (1979),
  §1.
* S. Sen, *Lie algebras of Galois groups arising from Hodge–Tate modules*, Ann. of Math. 97
  (1973), 160–170.

The statement follows `New.Period.aeval_cocharacter_eq_zero`
(`src/Lib/GaloisRep/Main/CuspidalTypes.lean`) of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Topology Filter MvPolynomial

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {κ : ι → ℤ} {x : ι → ℂ_[p]}
  {F : MvPolynomial ι ℂ_[p]}

local notation "G_p" => PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

/-- The value of a monomial at the twisted translate of `x` by `g`. -/
private theorem eval_monomial_twist (g : G_p) (d : ι →₀ ℕ) (c : ℂ_[p]) :
    eval (fun i ↦ twist (-κ i) g.toRingEquiv * g • x i) (monomial d c) =
      c * (twist (-Finsupp.weight κ d) g.toRingEquiv * g • eval x (monomial d 1)) := by
  simp only [eval_monomial, one_mul, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    ← twist_nsmul, ← twist_sum, Finsupp.weight_apply, Finsupp.sum, smul_neg,
    Finset.sum_neg_distrib, Finset.smul_prod', smul_pow']

/-- The value of `F` at the twisted translate of `x` by `g`, as a combination over the monomials
of `F`. -/
private theorem eval_twist_eq_sum (g : G_p) :
    eval (fun i ↦ twist (-κ i) g.toRingEquiv * g • x i) F =
      ∑ d : F.support, F.coeff (d : ι →₀ ℕ) * (twist (-Finsupp.weight κ (d : ι →₀ ℕ))
        g.toRingEquiv * g • eval x (monomial (d : ι →₀ ℕ) 1)) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, ← Finset.sum_coe_sort]
  simp only [eval_monomial_twist]

/-- If a combination of the twisted values `χ(g) ^ (-u d) · g(y d)` vanishes for all `g` near `1`,
so does the combination with the twisted translate `(χ(h) ^ u d · h(b d))_d` of the coefficients,
for all `h` near `1`: the latter is `h` applied to the former at `h⁻¹ * g`. -/
private theorem eventually_eventually_dotProduct_twist_smul_eq_zero {s : Type*} [Fintype s]
    (u : s → ℤ) (y b : s → ℂ_[p])
    (hb : ∀ᶠ g in 𝓝 (1 : G_p), (b ⬝ᵥ fun d ↦ twist (-u d) g.toRingEquiv * g • y d) = 0) :
    ∀ᶠ h in 𝓝 (1 : G_p), ∀ᶠ g in 𝓝 (1 : G_p),
      ((fun d ↦ twist (u d) h.toRingEquiv * h • b d) ⬝ᵥ
        fun d ↦ twist (-u d) g.toRingEquiv * g • y d) = 0 := by
  have htrans (h g : G_p) :
      ((fun d ↦ twist (u d) h.toRingEquiv * h • b d) ⬝ᵥ
          fun d ↦ twist (-u d) g.toRingEquiv * g • y d) =
        h • (b ⬝ᵥ fun d ↦ twist (-u d) (h⁻¹ * g).toRingEquiv * (h⁻¹ * g) • y d) := by
    simp only [dotProduct, Finset.smul_sum, smul_mul', smul_twist, smul_smul, mul_inv_cancel_left,
      twist_algEquiv_mul, twist_algEquiv_inv, neg_neg]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  have ht : Tendsto (fun q : G_p × G_p ↦ q.1⁻¹ * q.2) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := by
    rw [← nhds_prod_eq]
    exact (continuous_fst.inv.mul continuous_snd).tendsto' _ _ (by simp)
  filter_upwards [(ht.eventually hb).curry] with h hh
  filter_upwards [hh] with g hg
  rw [htrans, hg, smul_zero]

/-- Let `a` be a coefficient vector of a single weight `w` (`a d = 0` unless `u d = w`) fixed by
all `g` near `1`. If the combination of the twisted values `χ(g) ^ (-u d) · g(y d)` with
coefficients `a` vanishes for all `g` near `1`, then the combination of the `y d` of every weight
`m` with coefficients `a` vanishes. -/
private theorem dotProduct_ite_eq_zero_of_single_weight {s : Type*} [Fintype s] (u : s → ℤ)
    (y a : s → ℂ_[p]) {w : ℤ} (hw : ∀ d, u d ≠ w → a d = 0)
    (ha : ∀ᶠ g in 𝓝 (1 : G_p), (a ⬝ᵥ fun d ↦ twist (-u d) g.toRingEquiv * g • y d) = 0)
    (hfix : ∀ᶠ g in 𝓝 (1 : G_p), g • a = a) (m : ℤ) :
    (a ⬝ᵥ fun d ↦ if u d = m then y d else 0) = 0 := by
  -- At some `g`, the twisted combination is `χ(g) ^ (-w) · g(a ⬝ᵥ y)`, so `a ⬝ᵥ y = 0`.
  have hy : a ⬝ᵥ y = 0 := by
    obtain ⟨g, hg, hga⟩ := (ha.and hfix).exists
    have hv : (a ⬝ᵥ fun d ↦ twist (-u d) g.toRingEquiv * g • y d) =
        twist (-w) g.toRingEquiv * g • (a ⬝ᵥ y) := by
      simp only [dotProduct, Finset.smul_sum, Finset.mul_sum, smul_mul']
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : u d = w
      · rw [show g • a d = a d from congrFun hga d, hd]
        ring
      · simp [hw d hd]
    rw [hv] at hg
    simpa [twist_ne_zero, smul_eq_zero_iff_eq] using hg
  -- Only the weight `w` contributes.
  by_cases hm : m = w
  · subst hm
    rw [← hy]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : u d = m
    · simp [hd]
    · simp [hd, hw d hd]
  · refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hd : u d = m
    · simp [hw d (hd ▸ hm)]
    · simp [hd]

/-- **The Hodge–Tate cocharacter in coordinates**, graded form. Let `x i ∈ ℂ_p` and `κ i ∈ ℤ`. If
the polynomial `F` vanishes at `(χ(g) ^ (-κ i) · g(x i))_i` for every `g` near `1` in
`Gal(PadicAlgCl p / ℚ_p)`, then every weighted homogeneous component of `F` for the weights `κ`
vanishes at `x`. -/
theorem eval_weightedHomogeneousComponent_eq_zero_of_eventually_eval_eq_zero
    (hF : ∀ᶠ g in 𝓝 (1 : G_p), eval (fun i ↦ twist (-κ i) g.toRingEquiv * g • x i) F = 0)
    (n : ℤ) : eval x (weightedHomogeneousComponent κ n F) = 0 := by
  classical
  -- Index by the monomials `d` of `F`, with weights `u d` and values `y d = x ^ d`.
  let u : F.support → ℤ := fun d ↦ Finsupp.weight κ (d : ι →₀ ℕ)
  let y : F.support → ℂ_[p] := fun d ↦ eval x (monomial (d : ι →₀ ℕ) 1)
  -- `W`: the coefficient vectors whose combination vanishes at the twisted translates near `1`.
  let W : Submodule ℂ_[p] (F.support → ℂ_[p]) :=
    { carrier := {b | ∀ᶠ g in 𝓝 (1 : G_p),
        (b ⬝ᵥ fun d ↦ twist (-u d) g.toRingEquiv * g • y d) = 0}
      add_mem' := fun {a b} ha hb ↦ by
        filter_upwards [ha, hb] with g hag hbg
        rw [add_dotProduct, hag, hbg, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c b hb ↦ by
        filter_upwards [hb] with g hg
        rw [smul_dotProduct, hg, smul_zero] }
  -- `K`: the coefficient vectors whose combination vanishes at `x` in every weight.
  let K : Submodule ℂ_[p] (F.support → ℂ_[p]) :=
    { carrier := {b | ∀ m, (b ⬝ᵥ fun d ↦ if u d = m then y d else 0) = 0}
      add_mem' := fun {a b} ha hb m ↦ by rw [add_dotProduct, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c b hb m ↦ by rw [smul_dotProduct, hb, smul_zero] }
  -- `W` is stable under the twisted action near `1`, so by Hodge–Tate elimination it is spanned
  -- by vectors of a single weight fixed near `1`; these lie in `K`, so `W ≤ K`.
  have hWK : W ≤ K := by
    rw [eq_span_of_forall_eventually_cyclotomicCharacter_zpow_mul_smul_mem (u := u) (W := W)
      le_rfl fun b hb ↦ by
        simp only [← twist_def]
        exact eventually_eventually_dotProduct_twist_smul_eq_zero u y b hb]
    exact Submodule.span_le.mpr fun a ⟨haW, hfix, k, _, ha⟩ ↦
      dotProduct_ite_eq_zero_of_single_weight u y a (w := u k) (fun d hd ↦ (ha d).2.2 hd) haW
        hfix
  -- The coefficient vector of `F` lies in `W`, hence in `K`.
  have hc : (fun d : F.support ↦ F.coeff (d : ι →₀ ℕ)) ∈ W := by
    filter_upwards [hF] with g hg
    rwa [eval_twist_eq_sum] at hg
  rw [weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter, ← Finset.sum_coe_sort]
  refine Eq.trans (Finset.sum_congr rfl fun d _ ↦ ?_) (hWK hc n)
  simp only [y, u]
  split_ifs <;> simp [eval_monomial]

/-- **The Hodge–Tate cocharacter in coordinates.** Let `x i ∈ ℂ_p` and `κ i ∈ ℤ`. If the
polynomial `F` vanishes at `(χ(g) ^ (-κ i) · g(x i))_i` for every `g` near `1` in
`Gal(PadicAlgCl p / ℚ_p)`, then `F` vanishes at `(T ^ κ i · x i)_i` in `ℂ_p[T, T⁻¹]`. -/
theorem aeval_C_mul_T_eq_zero_of_eventually_eval_eq_zero
    (hF : ∀ᶠ g in 𝓝 (1 : G_p), eval (fun i ↦ twist (-κ i) g.toRingEquiv * g • x i) F = 0) :
    aeval (fun i ↦ (LaurentPolynomial.C (x i) * LaurentPolynomial.T (κ i) :
      LaurentPolynomial ℂ_[p])) F = 0 :=
  (aeval_C_mul_T_eq_zero_iff κ x F).mpr fun n ↦
    eval_weightedHomogeneousComponent_eq_zero_of_eventually_eval_eq_zero hF n

end PadicComplex
