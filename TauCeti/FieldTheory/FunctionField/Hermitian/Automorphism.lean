/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Automorphism
public import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The automorphism group of the Hermitian curve `y ^ 3 + y = x ^ 4`

Let `F = K(x, y)` with `y ^ 3 + y = x ^ 4` over a field `K` of characteristic `3`: the Hermitian
function field with `q = 3`, of genus `3`. Its gaps at the pole `P_∞` of `x` are `1, 2, 5`, which
are not distinct in `K`, so the finiteness theorem for automorphism groups through Weierstrass
points (`TauCeti.finite_algEquiv_of_two_le_genus`) does not apply to it. This file proves directly
that **`Aut(F / K)` is finite**, over every field of characteristic `3`, perfect or not.

The proof is an orbit–stabilizer count at `P_∞`.

* *Riemann–Roch spaces at infinity.* The functions `1, x, y` have pole orders `0, 3, 4` at `P_∞`
  and no other poles, so `L(4 P_∞)` is spanned by them. The divisor `4 P_∞` has degree
  `4 = 2g - 2` and dimension `3 = g`, so it is canonical.
* *The stabilizer.* An automorphism `σ` fixing `P_∞` maps `L(3 P_∞) = K + K x` and
  `L(4 P_∞) = K + K x + K y` to themselves. Writing `σ x = λ x + μ` and `σ y = ν y + ρ x + τ` and
  comparing coefficients in `(σ y) ^ 3 + σ y = (σ x) ^ 4` gives `λ ^ 8 = 1`, `μ ^ 9 = μ`,
  `ν = λ ^ 4`, `ρ = λ μ ^ 3` and `τ ^ 3 + τ = μ ^ 4`: finitely many possibilities.
* *The orbit.* Automorphisms fix the canonical class, so `4 (σ P_∞)` is canonical too and
  `4 (σ P_∞) - 4 P_∞` is the divisor of some `f ∈ L(4 P_∞)`. If `σ P_∞ ≠ P_∞`, then `f` may be
  normalized to `y + β x + α`, which vanishes to order `4` at `Q = σ P_∞`. In characteristic `3`,
  `f ^ 3 + f = x ^ 4 + β ^ 3 x ^ 3 + β x + α ^ 3 + α` is a polynomial in `x`. Away from `P_∞` the
  extension `F / K(x)` is unramified, since the derivative of `T ^ 3 + T - x ^ 4` is `1`. So that
  polynomial has a root of multiplicity `4`, it is `(x - a) ^ 4`, and comparing coefficients gives
  `a ^ 9 = a`, `β = -a ^ 3` and `α ^ 3 + α = a ^ 4`. Hence `σ P_∞` is a zero of one of finitely
  many functions `y - a ^ 3 x + α`.

Over an algebraic closure of `𝔽₃` the group is `PGU₃(3)`, of order `6048 = 28 · 216`: the orbit
of `P_∞` consists of the `28` places rational over `𝔽₉`, and the stabilizer has the `216`
elements found above. This file proves finiteness, not this order.

## Main results

* `TauCeti.IsHermitianCoordinates.divisorClass_four_zsmul_ofPoint_eq_canonicalClass`: `4 P_∞` is
  a canonical divisor.
* `TauCeti.IsHermitianCoordinates.riemannRochSpace_four_zsmul_ofPoint_eq_span` and
  `TauCeti.IsHermitianCoordinates.mem_riemannRochSpace_three_zsmul_ofPoint_iff`:
  `L(4 P_∞) = K + K x + K y` and `L(3 P_∞) = K + K x`.
* `TauCeti.IsHermitianCoordinates.exists_apply_eq_of_smul_eq`: the automorphisms fixing `P_∞`
  are affine substitutions `x ↦ λ x + μ`, `y ↦ λ ^ 4 y + λ μ ^ 3 x + τ`, with `λ ^ 8 = 1`,
  `μ ^ 9 = μ` and `τ ^ 3 + τ = μ ^ 4`; hence
  `TauCeti.IsHermitianCoordinates.finite_stabilizer`.
* `TauCeti.IsHermitianCoordinates.exists_eq_neg_pow_three_of_four_le_ord`: if `y + β x + α`
  vanishes to order at least `4` at a place where `x` is regular, then `β = -a ^ 3` for some `a`
  with `a ^ 9 = a` and `α ^ 3 + α = a ^ 4`.
* `TauCeti.IsHermitianCoordinates.exists_ord_sub_mul_add_eq_four_of_divisorClass_eq`: a place
  `Q ≠ P_∞` with `4 Q` canonical is a zero of order `4` of some `y - a ^ 3 x + α` with
  `a ^ 9 = a` and `α ^ 3 + α = a ^ 4`; hence `TauCeti.IsHermitianCoordinates.finite_orbit`.
* `TauCeti.IsHermitianCoordinates.finite_algEquiv`: **the automorphism group of
  `y ^ 3 + y = x ^ 4` in characteristic `3` is finite.**

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11.
* H. Stichtenoth, *Über die Automorphismengruppe eines algebraischen Funktionenkörpers von
  Primzahlcharakteristik. II. Ein spezieller Typ von Funktionenkörpern*, Arch. Math. 24 (1973),
  615–631: the automorphism group of the Hermitian function field.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4 (Hermitian function fields), Proposition 1.6.2 (canonical divisors) and
  Theorem 3.5.10 (the different and the derivative of a generating equation).
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.IsHermitianCoordinates

open AlgebraicGeometry

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {x y : F} (h : IsHermitianCoordinates K 3 x y)
include h

omit h in
/-- The pairs `(a, α)` of constants with `a ^ 9 = a` and `α ^ 3 + α = a ^ 4` form a finite set:
`a` is `0` or an eighth root of unity, and `α` is a root of a cubic. -/
private theorem finite_setOf_hermitian_constants :
    {u : K × K | u.1 ^ 9 = u.1 ∧ u.2 ^ 3 + u.2 = u.1 ^ 4}.Finite := by
  classical
  have h9 : {a : K | a ^ 9 = a}.Finite :=
    ((nthRoots 8 (1 : K)).toFinset.finite_toSet.insert 0).subset fun a (ha : a ^ 9 = a) ↦ by
      have : a * (a ^ 8 - 1) = 0 := by linear_combination ha
      simpa [mem_nthRoots, sub_eq_zero] using mul_eq_zero.mp this
  refine (h9.biUnion fun a _ ↦ (Set.finite_singleton a).prod (finite_setOfPred_isRoot
    (Monic.ne_zero (by monicity! : (X ^ 3 + X - C (a ^ 4) : K[X]).Monic)))).subset ?_
  rintro ⟨a, α⟩ ⟨ha, hα⟩
  exact Set.mem_biUnion ha ⟨rfl, by simp [hα]⟩

/-! ### Unramifiedness away from the pole of `x` -/

section Unramified

variable (hchar : (3 : K) = 0)
include hchar

/-- **`F / K(x)` is unramified where `x` is regular.** At a place `Q` with `0 ≤ ord_Q x`, the
derivative criterion for the different (applied to `T ^ 3 + T - x ^ 4`, whose derivative is `1`
in characteristic `3`) shows that `Q` is unramified over the place of `K(x)` below it. That place
is finite, given by an irreducible `π ∈ K[X]`, so the order at `Q` of `p(x)` is the multiplicity
of `π` in `p`. -/
private theorem exists_ord_aeval_eq_multiplicity {Q : Place K F} (hQ : 0 ≤ Q.ord x) :
    ∃ π : K[X], Irreducible π ∧ ∀ p : K[X], Q.ord (aeval x p) = multiplicity π p := by
  have hx := h.transcendental_x
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := h.finiteDimensional_adjoin_x
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  set ψ : (RatFunc K)[X] := X ^ 3 + X - C (RatFunc.X ^ 4) with hψ_def
  have hψ : ψ.Monic := by rw [hψ_def]; monicity!
  have hψ' : derivative ψ = 1 := by
    have h3 : (3 : (RatFunc K)[X]) = 0 := by
      rw [← map_ofNat (algebraMap K (RatFunc K)[X]) 3, hchar, map_zero]
    simp only [hψ_def, derivative_sub, derivative_add, derivative_X_pow, derivative_X,
      derivative_C, sub_zero, Nat.cast_ofNat, map_ofNat]
    linear_combination X ^ 2 * h3
  have hy : aeval y ψ = 0 := by
    simp [hψ_def, algebraMap_ratFuncAlgebraOfTranscendental_X, h.equation]
  have hgen : (RatFunc K)⟮y⟯ = ⊤ := adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hx
    (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc K) F).mpr
    ((separable_def ψ |>.mpr (hψ' ▸ isCoprime_one_right)).of_dvd (minpoly.dvd _ _ hy))
  rw [hgen] at this
  have : Algebra.IsSeparable (RatFunc K) F :=
    AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv
  have hXQ := Place.ord_algebraMap_restrict K (RatFunc K) Q RatFunc.X
  rw [algebraMap_ratFuncAlgebraOfTranscendental_X] at hXQ
  have hX : 0 ≤ (Q.restrict K (RatFunc K)).ord RatFunc.X :=
    (mul_nonneg_iff_of_pos_left (mod_cast Place.ramificationIdx_pos (k' := K) _ Q)).mp (hXQ ▸ hQ)
  have hcoeff (i : ℕ) : ψ.coeff i ∈ (Q.restrict K (RatFunc K)).integers := by
    simp only [hψ_def, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C]
    refine sub_mem (add_mem ?_ ?_) ?_ <;> split_ifs <;>
      simp only [one_mem, zero_mem, Place.mem_integers_iff_ord_nonneg, Place.ord_pow]
    positivity
  have hdiff := Place.differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one K
    (RatFunc K) (P' := Q) hgen hψ hcoeff hy (by rw [hψ', map_one, map_one])
  have he : Place.ramificationIdx (RatFunc K) Q = 1 := by
    have := Place.ramificationIdx_le_differentExponent_add_one K (RatFunc K) Q
    have := Place.ramificationIdx_pos (k' := K) (RatFunc K) Q
    omega
  obtain hq | ⟨π, hπ, hq⟩ := (Q.restrict K (RatFunc K)).eq_infty_or_exists_eq_adicOfIrreducible
  · rw [hq, Place.ord_infty, RatFunc.intDegree_X] at hX
    norm_num at hX
  refine ⟨π, hπ, fun p ↦ ?_⟩
  rw [← algebraMap_ratFuncAlgebraOfTranscendental_X hx, aeval_algebraMap_apply,
    RatFunc.aeval_X_left_eq_algebraMap, Place.ord_algebraMap_restrict K (RatFunc K) Q, he,
    Nat.cast_one, one_mul, hq, Place.ord_adicOfIrreducible_algebraMap]

/-- **A function `y + β x + α` vanishing to order `4` at a place where `x` is regular.** In
characteristic `3`, `f = y + β x + α` satisfies `f ^ 3 + f = p(x)` for the monic quartic
`p = X ^ 4 + β ^ 3 X ^ 3 + β X + (α ^ 3 + α)`. As `F / K(x)` is unramified at the place, `p` has a
root of multiplicity `4`, so `p = (X - a) ^ 4 = X ^ 4 - a X ^ 3 - a ^ 3 X + a ^ 4`. -/
theorem exists_eq_neg_pow_three_of_four_le_ord {Q : Place K F} (hQ : 0 ≤ Q.ord x) {α β : K}
    (hf : 4 ≤ Q.ord (y + algebraMap K F β * x + algebraMap K F α)) :
    ∃ a : K, β = -a ^ 3 ∧ a ^ 9 = a ∧ α ^ 3 + α = a ^ 4 := by
  set f := y + algebraMap K F β * x + algebraMap K F α with hf_def
  set p : K[X] := X ^ 4 + C (β ^ 3) * X ^ 3 + C β * X + C (α ^ 3 + α) with hp_def
  have hpm : p.Monic := by rw [hp_def]; monicity!
  have hpd : p.natDegree = 4 := by rw [hp_def]; compute_degree!
  have h3 : (3 : F) = 0 := by rw [← map_ofNat (algebraMap K F) 3, hchar, map_zero]
  have hp : aeval x p = f * (f ^ 2 + 1) := by
    simp only [hp_def, hf_def, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination (-1 : F) * h.equation - (y ^ 2 * (algebraMap K F β * x) +
      y ^ 2 * algebraMap K F α + (algebraMap K F β * x) ^ 2 * y +
      (algebraMap K F β * x) ^ 2 * algebraMap K F α + (algebraMap K F α) ^ 2 * y +
      (algebraMap K F α) ^ 2 * (algebraMap K F β * x) +
      2 * y * (algebraMap K F β * x) * algebraMap K F α) * h3
  have hp0 : aeval x p ≠ 0 := fun h0 ↦ h.transcendental_x ⟨p, hpm.ne_zero, h0⟩
  have hf0 : f ≠ 0 := fun hf0 ↦ hp0 (by rw [hp, hf0, zero_mul])
  have hg0 : f ^ 2 + 1 ≠ 0 := fun hg0 ↦ hp0 (by rw [hp, hg0, mul_zero])
  have hg : 0 ≤ Q.ord (f ^ 2 + 1) := by
    have := Q.min_ord_le_ord_add hg0
    rw [Place.ord_pow, Place.ord_one] at this
    omega
  obtain ⟨π, hπ, hmul⟩ := h.exists_ord_aeval_eq_multiplicity hchar hQ
  have h4 : (4 : ℤ) ≤ multiplicity π p := by
    rw [← hmul, hp, Q.ord_mul hf0 hg0]
    omega
  -- `π ^ 4` divides the monic quartic `p`, so `π` is linear and `p = (X - a) ^ 4`.
  have hdvd : π ^ 4 ∣ p := pow_dvd_of_le_multiplicity (by exact_mod_cast h4)
  have hle := natDegree_le_of_dvd hdvd hpm.ne_zero
  rw [natDegree_pow, hpd] at hle
  have hπ0 : 0 < π.degree := degree_pos_of_irreducible hπ
  rw [degree_eq_natDegree hπ.ne_zero, Nat.cast_pos] at hπ0
  obtain ⟨a, ha⟩ := exists_root_of_degree_eq_one
    (by rw [degree_eq_natDegree hπ.ne_zero, show π.natDegree = 1 by omega, Nat.cast_one])
  have ha : p = (X - C a) ^ 4 := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C a).pow 4) hpm
    ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ha) 4).trans hdvd)
    (by rw [hpd, natDegree_pow, natDegree_X_sub_C])
  have h3' : (3 : K[X]) = 0 := by rw [← map_ofNat (algebraMap K K[X]) 3, hchar, map_zero]
  have key : C (β ^ 3 + a) * X ^ 3 + C (β + a ^ 3) * X + C (α ^ 3 + α - a ^ 4) = (0 : K[X]) := by
    rw [hp_def] at ha
    simp only [map_add, map_sub, map_pow] at ha ⊢
    linear_combination ha + (-C a * X ^ 3 + 2 * C a ^ 2 * X ^ 2 - C a ^ 3 * X) * h3'
  have e3 := congrArg (fun q : K[X] ↦ q.coeff 3) key
  have e1 := congrArg (fun q : K[X] ↦ q.coeff 1) key
  have e0 := congrArg (fun q : K[X] ↦ q.coeff 0) key
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at e3 e1 e0
  norm_num at e3 e1 e0
  refine ⟨a, by linear_combination e1, ?_, by linear_combination e0⟩
  linear_combination (β ^ 2 - β * a ^ 3 + a ^ 6) * e1 - e3

end Unramified

/-! ### Riemann–Roch spaces at the pole of `x` -/

section Infinity

variable {P : Place K F} (hP : P.ord x < 0)
include hP

private theorem ord_x : P.ord x = -3 := by
  simpa using h.ord_x_eq_of_ord_x_neg (by norm_num) hP

private theorem ord_y : P.ord y = -4 := by
  have := h.ord_y_eq_of_ord_x_neg (by norm_num) hP
  push_cast at this
  linarith

private theorem ord_x_nonneg {Q : Place K F} (hQ : Q ≠ P) : 0 ≤ Q.ord x :=
  not_lt.mp fun hlt ↦ hQ ((h.existsUnique_ord_x_neg (by norm_num)).unique hlt hP)

private theorem ord_y_nonneg {Q : Place K F} (hQ : Q ≠ P) : 0 ≤ Q.ord y :=
  h.ord_y_nonneg_of_ord_x_nonneg (by norm_num) (h.ord_x_nonneg hP hQ)

omit h hP in
private theorem one_mem {n : ℤ} (hn : 0 ≤ n) :
    (1 : F) ∈ riemannRochSpace (n • WeilDivisor.ofPoint P) :=
  (mem_riemannRochSpace_zsmul_ofPoint_iff one_ne_zero).mpr ⟨by simpa using hn, fun _ _ ↦ by simp⟩

private theorem x_mem : x ∈ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) :=
  (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_x.ne_zero).mpr
    ⟨by rw [h.ord_x hP], fun _ hQ ↦ h.ord_x_nonneg hP hQ⟩

private theorem y_mem : y ∈ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) :=
  (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_y.ne_zero).mpr
    ⟨by rw [h.ord_y hP], fun _ hQ ↦ h.ord_y_nonneg hP hQ⟩

private theorem y_notMem : y ∉ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) := by
  rw [mem_riemannRochSpace_iff_neg_le_ord h.transcendental_y.ne_zero]
  intro hy
  have := hy P
  simp [h.ord_y hP] at this

/-- The functions `1, x, y` are linearly independent over `K`: their orders at `P_∞` are
`0, -3, -4`. -/
private theorem linearIndependent_one_x_y : LinearIndependent K ![(1 : F), x, y] := by
  refine P.linearIndependent_of_injective_ord (fun i ↦ ?_) fun i j hij ↦ ?_
  · fin_cases i
    · exact one_ne_zero
    · exact h.transcendental_x.ne_zero
    · exact h.transcendental_y.ne_zero
  · fin_cases i <;> fin_cases j <;> simp_all [h.ord_x hP, h.ord_y hP]

private theorem span_le :
    Submodule.span K {1, x, y} ≤ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) := by
  have h34 : riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) ≤
      riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) :=
    riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) (by norm_num))
  rw [Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨one_mem (by norm_num), h34 (h.x_mem hP), h.y_mem hP⟩

private theorem finrank_span : Module.finrank K (Submodule.span K {(1 : F), x, y}) = 3 := by
  have := finrank_span_eq_card (h.linearIndependent_one_x_y hP)
  rw [show Set.range ![(1 : F), x, y] = {1, x, y} by
    ext; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]] at this
  simpa using this

variable (hchar : (3 : K) = 0)
include hchar

/-- **`4 P_∞` is a canonical divisor**: it has degree `4 = 2g - 2`, and its Riemann–Roch space
contains the three independent functions `1, x, y`, while `g = 3`. -/
theorem divisorClass_four_zsmul_ofPoint_eq_canonicalClass :
    (Place.orderSystem h.isFunctionField).divisorClass ((4 : ℤ) • WeilDivisor.ofPoint P) =
      canonicalClass h.isFunctionField (h.isIntegrallyClosedIn (by norm_num)) := by
  have := finiteDimensional_riemannRochSpace h.isFunctionField
    ((4 : ℤ) • WeilDivisor.ofPoint P)
  rw [divisorClass_eq_canonicalClass_iff, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    h.degree_eq_one_of_ord_x_neg (by norm_num) hP, h.genus_eq_three hchar, Divisor.dim_def]
  refine ⟨by norm_num, ?_⟩
  rw [← h.finrank_span hP]
  exact Submodule.finrank_mono (h.span_le hP)

/-- **`L(4 P_∞)` is spanned by `1`, `x` and `y`.** -/
theorem riemannRochSpace_four_zsmul_ofPoint_eq_span :
    riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) = Submodule.span K {1, x, y} := by
  have := finiteDimensional_riemannRochSpace h.isFunctionField
    ((4 : ℤ) • WeilDivisor.ofPoint P)
  have hdim := (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass _ _
    (h.divisorClass_four_zsmul_ofPoint_eq_canonicalClass hP hchar)).dim_eq h.isFunctionField
    (h.isIntegrallyClosedIn (by norm_num))
  rw [h.genus_eq_three hchar, Divisor.dim_def] at hdim
  exact (Submodule.eq_of_le_of_finrank_eq (h.span_le hP) (by rw [h.finrank_span hP, hdim])).symm

/-- **Membership in `L(4 P_∞)`**: the functions with poles bounded by `4 P_∞` are the
`a + b x + c y` with `a, b, c ∈ K`. -/
theorem mem_riemannRochSpace_four_zsmul_ofPoint_iff {f : F} :
    f ∈ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) ↔
      ∃ a b c : K, algebraMap K F a + algebraMap K F b * x + algebraMap K F c * y = f := by
  rw [h.riemannRochSpace_four_zsmul_ofPoint_eq_span hP hchar, Submodule.mem_span_insert]
  simp only [Submodule.mem_span_pair, Algebra.smul_def, mul_one]
  constructor
  · rintro ⟨a, z, ⟨b, c, rfl⟩, rfl⟩
    exact ⟨a, b, c, by ring⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨a, _, ⟨b, c, rfl⟩, by ring⟩

/-- **Membership in `L(3 P_∞)`**: the functions with poles bounded by `3 P_∞` are the `a + b x`
with `a, b ∈ K`. -/
theorem mem_riemannRochSpace_three_zsmul_ofPoint_iff {f : F} :
    f ∈ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) ↔
      ∃ a b : K, algebraMap K F a + algebraMap K F b * x = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hf4 := riemannRochSpace_mono
      (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) (by norm_num : (3 : ℤ) ≤ 4)) hf
    obtain ⟨a, b, c, rfl⟩ := (h.mem_riemannRochSpace_four_zsmul_ofPoint_iff hP hchar).mp hf4
    obtain rfl | hc := eq_or_ne c 0
    · exact ⟨a, b, by simp⟩
    refine absurd ?_ (h.y_notMem hP)
    have hy : y = c⁻¹ • ((algebraMap K F a + algebraMap K F b * x + algebraMap K F c * y) -
        (a • 1 + b • x)) := by
      have : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
      simp only [Algebra.smul_def, map_inv₀, mul_one]
      field_simp
      ring
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hf (Submodule.add_mem _
      (Submodule.smul_mem _ _ (one_mem (by norm_num))) (Submodule.smul_mem _ _ (h.x_mem hP))))
  · rintro ⟨a, b, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem (by norm_num)))
      (Submodule.smul_mem _ _ (h.x_mem hP))

/-! ### The stabilizer of the pole of `x` -/

omit hchar in
/-- The functions `x ^ 4, y, x ^ 3, x, 1` are linearly independent over `K`: their orders at
`P_∞` are `-12, -4, -9, -3, 0`. -/
private theorem linearIndependent_five :
    LinearIndependent K ![x ^ 4, y, x ^ 3, x, (1 : F)] := by
  refine P.linearIndependent_of_injective_ord (fun i ↦ ?_) fun i j hij ↦ ?_
  · fin_cases i <;> simp [h.transcendental_x.ne_zero, h.transcendental_y.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp_all [Place.ord_pow, h.ord_x hP, h.ord_y hP]

/-- **The automorphisms fixing `P_∞`** (Stichtenoth 1973): an automorphism `σ` of `F / K` with
`σ P_∞ = P_∞` is an affine substitution `x ↦ λ x + μ`, `y ↦ λ ^ 4 y + λ μ ^ 3 x + τ` with
`λ ^ 8 = 1`, `μ ^ 9 = μ` and `τ ^ 3 + τ = μ ^ 4`. -/
theorem exists_apply_eq_of_smul_eq {σ : F ≃ₐ[K] F} (hσ : σ • P = P) :
    ∃ l m t : K, l ^ 8 = 1 ∧ m ^ 9 = m ∧ t ^ 3 + t = m ^ 4 ∧
      σ x = algebraMap K F l * x + algebraMap K F m ∧
      σ y = algebraMap K F (l ^ 4) * y + algebraMap K F (l * m ^ 3) * x + algebraMap K F t := by
  have hD (n : ℤ) : σ • (n • WeilDivisor.ofPoint P) = n • WeilDivisor.ofPoint P := by
    rw [smul_comm, WeilDivisor.smul_ofPoint, hσ]
  have hx3 := (mem_riemannRochSpace_smul_iff σ _).mpr (h.x_mem hP)
  have hy4 := (mem_riemannRochSpace_smul_iff σ _).mpr (h.y_mem hP)
  rw [hD] at hx3 hy4
  obtain ⟨m, l, hx⟩ := (h.mem_riemannRochSpace_three_zsmul_ofPoint_iff hP hchar).mp hx3
  obtain ⟨t, r, c, hy⟩ := (h.mem_riemannRochSpace_four_zsmul_ofPoint_iff hP hchar).mp hy4
  have hl : l ≠ 0 := by
    rintro rfl
    refine h.transcendental_x ?_
    rw [map_zero, zero_mul, add_zero, ← σ.commutes] at hx
    exact σ.injective hx ▸ isAlgebraic_algebraMap m
  have h3 : (3 : F) = 0 := by rw [← map_ofNat (algebraMap K F) 3, hchar, map_zero]
  have heq : (σ y) ^ 3 + σ y = (σ x) ^ 4 := by
    rw [← map_pow, ← map_pow, ← map_add, h.equation]
  rw [← hx, ← hy] at heq
  have hcoef := Fintype.linearIndependent_iff.mp (h.linearIndependent_five hP)
    ![c ^ 3 - l ^ 4, c - c ^ 3, r ^ 3 - l ^ 3 * m, r - l * m ^ 3, t ^ 3 + t - m ^ 4] (by
      simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons, Algebra.smul_def, map_sub, map_add, map_mul, map_pow, mul_one]
      linear_combination heq - (algebraMap K F c) ^ 3 * h.equation -
        ((algebraMap K F t) ^ 2 * (algebraMap K F r * x) +
          (algebraMap K F t) ^ 2 * (algebraMap K F c * y) +
          (algebraMap K F r * x) ^ 2 * algebraMap K F t +
          (algebraMap K F r * x) ^ 2 * (algebraMap K F c * y) +
          (algebraMap K F c * y) ^ 2 * algebraMap K F t +
          (algebraMap K F c * y) ^ 2 * (algebraMap K F r * x) +
          2 * algebraMap K F t * (algebraMap K F r * x) * (algebraMap K F c * y) -
          ((algebraMap K F l) ^ 3 * algebraMap K F m * x ^ 3 +
            2 * (algebraMap K F l) ^ 2 * (algebraMap K F m) ^ 2 * x ^ 2 +
            algebraMap K F l * (algebraMap K F m) ^ 3 * x)) * h3)
  have e0 : c ^ 3 - l ^ 4 = 0 := hcoef 0
  have e1 : c - c ^ 3 = 0 := hcoef 1
  have e2 : r ^ 3 - l ^ 3 * m = 0 := hcoef 2
  have e3 : r - l * m ^ 3 = 0 := hcoef 3
  have e4 : t ^ 3 + t - m ^ 4 = 0 := hcoef 4
  obtain rfl : c = l ^ 4 := by linear_combination e0 + e1
  obtain rfl : r = l * m ^ 3 := by linear_combination e3
  refine ⟨l, m, t, ?_, ?_, by linear_combination e4, by rw [← hx]; ring, by rw [← hy]; ring⟩
  · have : l ^ 4 * (l ^ 8 - 1) = 0 := by linear_combination -e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hl))
  · have : l ^ 3 * (m ^ 9 - m) = 0 := by linear_combination e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hl))

/-- **The stabilizer of `P_∞` is finite**: by
`TauCeti.IsHermitianCoordinates.exists_apply_eq_of_smul_eq` its elements are determined by
finitely many choices of constants. -/
theorem finite_stabilizer : Finite (MulAction.stabilizer (F ≃ₐ[K] F) P) := by
  classical
  let T : Set (K × K × K) :=
    {u | u.1 ^ 8 = 1 ∧ u.2.1 ^ 9 = u.2.1 ∧ u.2.2 ^ 3 + u.2.2 = u.2.1 ^ 4}
  have hT : T.Finite :=
    ((nthRoots 8 (1 : K)).toFinset.finite_toSet.prod finite_setOf_hermitian_constants).subset
      fun u ⟨hl, hm, ht⟩ ↦ ⟨by simpa [mem_nthRoots] using hl, hm, ht⟩
  let g : K × K × K → F × F := fun u ↦
    (algebraMap K F u.1 * x + algebraMap K F u.2.1,
      algebraMap K F (u.1 ^ 4) * y + algebraMap K F (u.1 * u.2.1 ^ 3) * x + algebraMap K F u.2.2)
  have := (hT.image g).to_subtype
  refine Finite.of_injective (β := g '' T)
    (fun σ ↦ ⟨((σ : F ≃ₐ[K] F) x, (σ : F ≃ₐ[K] F) y), ?_⟩) fun σ τ hστ ↦ ?_
  · obtain ⟨l, m, t, hl, hm, ht, hx, hy⟩ :=
      h.exists_apply_eq_of_smul_eq hP hchar (MulAction.mem_stabilizer_iff.mp σ.property)
    exact ⟨(l, m, t), ⟨hl, hm, ht⟩, by rw [hx, hy]⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at hστ
    exact Subtype.ext (TauCeti.IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top
      (by rintro z (rfl | rfl) <;> simp [hστ]))

/-! ### The orbit of the pole of `x` -/

/-- **Places `Q` with `4 Q` canonical.** If `Q ≠ P_∞` and `4 Q` is canonical, then `4 Q` is the
divisor of zeros of a function `y - a ^ 3 x + α` with `a ^ 9 = a` and `α ^ 3 + α = a ^ 4`: the
divisor `4 Q - 4 P_∞` is principal, so `Q` is a zero of order `4` of some `f ∈ L(4 P_∞)`, which
`TauCeti.IsHermitianCoordinates.exists_eq_neg_pow_three_of_four_le_ord` puts in this shape. -/
theorem exists_ord_sub_mul_add_eq_four_of_divisorClass_eq {Q : Place K F} (hQ : Q ≠ P)
    (hcan : (Place.orderSystem h.isFunctionField).divisorClass ((4 : ℤ) • WeilDivisor.ofPoint Q) =
      canonicalClass h.isFunctionField (h.isIntegrallyClosedIn (by norm_num))) :
    ∃ a α : K, a ^ 9 = a ∧ α ^ 3 + α = a ^ 4 ∧
      Q.ord (y - algebraMap K F (a ^ 3) * x + algebraMap K F α) = 4 := by
  have hF := h.isFunctionField
  obtain ⟨z, hz⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp (show
    (Place.orderSystem hF).divisorClass
      ((4 : ℤ) • WeilDivisor.ofPoint Q - (4 : ℤ) • WeilDivisor.ofPoint P) = 0 by
    rw [map_sub, hcan, h.divisorClass_four_zsmul_ofPoint_eq_canonicalClass hP hchar, sub_self])
  have hord (R : Place K F) : R.ord (z : F) =
      4 * (WeilDivisor.ofPoint Q).coeff R - 4 * (WeilDivisor.ofPoint P).coeff R := by
    rw [← Divisor.coeff_principal hF, hz]
    simp
  have hzQ : Q.ord (z : F) = 4 := by
    simpa [WeilDivisor.coeff_ofPoint_of_ne hQ] using hord Q
  have hzP : P.ord (z : F) = -4 := by
    simpa [WeilDivisor.coeff_ofPoint_of_ne hQ.symm] using hord P
  have hzmem : (z : F) ∈ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) := by
    refine (mem_riemannRochSpace_zsmul_ofPoint_iff z.ne_zero).mpr ⟨hzP.ge, fun R hR ↦ ?_⟩
    rw [hord R, WeilDivisor.coeff_ofPoint_of_ne hR]
    rcases eq_or_ne R Q with rfl | hRQ
    · simp
    · simp [WeilDivisor.coeff_ofPoint_of_ne hRQ]
  obtain ⟨a₀, b₀, c₀, hz'⟩ := (h.mem_riemannRochSpace_four_zsmul_ofPoint_iff hP hchar).mp hzmem
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    have h3 : (z : F) ∈ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) :=
      (h.mem_riemannRochSpace_three_zsmul_ofPoint_iff hP hchar).mpr ⟨a₀, b₀, by simpa using hz'⟩
    have := ((mem_riemannRochSpace_zsmul_ofPoint_iff z.ne_zero).mp h3).1
    omega
  have hf : y + algebraMap K F (b₀ / c₀) * x + algebraMap K F (a₀ / c₀) =
      algebraMap K F c₀⁻¹ * z := by
    have : algebraMap K F c₀ ≠ 0 := (_root_.map_ne_zero _).mpr hc₀
    rw [← hz', map_div₀, map_div₀, map_inv₀]
    field_simp
    ring
  obtain ⟨a, hβ, ha, hα⟩ := h.exists_eq_neg_pow_three_of_four_le_ord hchar (h.ord_x_nonneg hP hQ)
    (α := a₀ / c₀) (β := b₀ / c₀) (by
      rw [hf, Q.ord_mul ((_root_.map_ne_zero _).mpr (inv_ne_zero hc₀)) z.ne_zero,
        Place.ord_algebraMap, hzQ, zero_add])
  refine ⟨a, a₀ / c₀, ha, hα, ?_⟩
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg, ← hβ, hf,
    Q.ord_mul ((_root_.map_ne_zero _).mpr (inv_ne_zero hc₀)) z.ne_zero, Place.ord_algebraMap, hzQ,
    zero_add]

/-- **The orbit of `P_∞` is finite**: an automorphism `σ` moves `P_∞` to a place `Q` with `4 Q`
canonical, and such places are among the zeros of finitely many functions. -/
theorem finite_orbit : (MulAction.orbit (F ≃ₐ[K] F) P).Finite := by
  refine ((Set.finite_singleton P).union (finite_setOf_hermitian_constants.biUnion fun u _ ↦
    Place.finite_setOf_ord_pos h.isFunctionField
      (y - algebraMap K F (u.1 ^ 3) * x + algebraMap K F u.2))).subset ?_
  rintro _ ⟨σ, rfl⟩
  by_cases hQ : σ • P = P
  · exact Or.inl hQ
  obtain ⟨a, α, ha, hα, hord⟩ := h.exists_ord_sub_mul_add_eq_four_of_divisorClass_eq hP hchar hQ
    (by rw [← WeilDivisor.smul_ofPoint, smul_comm, ← Divisor.smul_divisorClass,
      h.divisorClass_four_zsmul_ofPoint_eq_canonicalClass hP hchar, smul_canonicalClass])
  exact Or.inr (Set.mem_biUnion (x := (a, α)) ⟨ha, hα⟩
    (show 0 < (σ • P).ord _ by rw [hord]; norm_num))

end Infinity

/-- **The automorphism group of the Hermitian curve `y ^ 3 + y = x ^ 4` is finite** in
characteristic `3` (Stichtenoth 1973; over the algebraic closure of `𝔽₃` it is `PGU₃(3)`, of
order `6048`). The gap sequence at `P_∞` is `1, 2, 5`, so the finiteness theorem through
Weierstrass points does not apply; instead the orbit and the stabilizer of `P_∞` are both
finite. -/
theorem finite_algEquiv (hchar : (3 : K) = 0) : Finite (F ≃ₐ[K] F) := by
  obtain ⟨P, hP⟩ := (h.existsUnique_ord_x_neg (by norm_num)).exists
  have := h.finite_stabilizer hP hchar
  exact (finite_iff_finite_orbit_of_finite_stabilizer P).mpr (h.finite_orbit hP hchar)

end TauCeti.IsHermitianCoordinates
