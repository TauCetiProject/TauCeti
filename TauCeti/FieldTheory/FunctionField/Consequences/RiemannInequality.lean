/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Upper bounds for the genus, and Riemann's inequality

Let `F / k` be an algebraic function field with exact constant field `k`, and let `F₀ ⊆ F` be a
subfield containing `k` over which `F` is finite, of degree `n`.  If a basis `z₁, …, zₙ` of
`F / F₀` lies in the Riemann–Roch space `L(C)` of a divisor `C` of `F`, then

`g(F) ≤ 1 + n (g(F₀) - 1) + deg C`.

The proof counts sections.  For a divisor `A` of `F₀`, the products `u zᵢ` of a `k`-basis `u` of
`L(A)` with the `zᵢ` are `k`-linearly independent, because the `zᵢ` are linearly independent over
`F₀`; and they lie in `L(Con A + C)`.  Hence `n ℓ(A) ≤ ℓ(Con A + C)`.  The conorm multiplies
degrees by `n`, Riemann's theorem bounds `ℓ(A)` below by `deg A + 1 - g(F₀)`, and Riemann–Roch
evaluates `ℓ(Con A + C)` as `n deg A + deg C + 1 - g(F)` once `deg A` is large; comparing the two
gives the bound.  The section count is the case `k' = k` of
`TauCeti.Divisor.card_mul_dim_le_finrank_mul_dim_conorm_add` in
`TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm`.

For `F = k(x, z)` finite over `k(x)`, **Riemann's inequality** gives

`g(F) ≤ ([F : k(x)] - 1) ([F : k(z)] - 1)`.

Here the constants need not be exact. For transcendental `x` and nonzero `z`, count products
of powers of `x` with the basis `1, z, …, z^{m - 1}` over `k(x)`, where `m = [F : k(x)]`.
Using `TauCeti.Divisor.card_mul_succ_le_dim_nsmul_poles_add` and comparing degree-dimension
defects avoids the large-degree equality. When `m` is prime, any `z` outside `k(x)` suffices.

## Main results

* `TauCeti.genus_le_one_add_finrank_mul_genus_sub_one_add_degree`:
  `g(F) ≤ 1 + [F : F₀] (g(F₀) - 1) + deg C` for a basis of `F / F₀` in `L(C)`.
* `TauCeti.genus_le_finrank_sub_one_mul_finrank_sub_one`: **Riemann's inequality**
  `g ≤ ([F : k(x)] - 1) ([F : k(y)] - 1)` for `F = k(x, y)` finite over `k(x)`.
* `TauCeti.genus_le_of_finrank_prime_of_not_le`: the prime-index case for `k(y) ⊈ k(x)`.
* `TauCeti.adjoin_eq_adjoin_of_finrank_adjoin_eq_prime`: a rational subfield of prime
  index `p` is unique when `g > (p - 1)²`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.11, Theorem 3.11.3 and Corollary 3.11.4.
-/

public section

open scoped IntermediateField

namespace TauCeti

open AlgebraicGeometry

variable {k F₀ F : Type*} [Field k] [Field F₀] [Field F]
variable [Algebra k F₀] [Algebra k F] [Algebra F₀ F] [IsScalarTower k F₀ F]
variable [FiniteDimensional F₀ F]

/-- **An upper bound for the genus from a subfield**: if `F / k` has exact constants, `F₀` is a
subfield over which `F` is finite, and a basis of `F / F₀` lies in `L(C)`, then
`g(F) ≤ 1 + [F : F₀] (g(F₀) - 1) + deg C`.

No hypothesis is placed on the constants of `F₀`: only Riemann's lower bound for `ℓ` on `F₀`
enters. -/
theorem genus_le_one_add_finrank_mul_genus_sub_one_add_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ι : Type*} (b : Module.Basis ι F₀ F)
    {C : Divisor k F} (hb : ∀ i, b i ∈ riemannRochSpace C) :
    (genus k F : ℤ) ≤
      1 + Module.finrank F₀ F * ((genus k F₀ : ℤ) - 1) + Divisor.degree C := by
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic F₀ F := Algebra.IsAlgebraic.of_finite F₀ F
  have hF₀ : IsFunctionField k F₀ := hF.of_isAlgebraic_top
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  obtain ⟨P⟩ := Place.nonempty hF₀
  -- A divisor `A = N P` of `F₀` whose conorm, plus `C`, is in the range of Riemann–Roch.
  set A : Divisor k F₀ := Finsupp.single P ((c - Divisor.degree C).toNat : ℤ)
  have hP : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF₀
  have hn : (1 : ℤ) ≤ Module.finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have hdegA : c - Divisor.degree C ≤ Divisor.degree A := by
    rw [Divisor.degree_single]
    nlinarith [Int.self_le_toNat (c - Divisor.degree C)]
  have hdegCon : Divisor.degree (Divisor.conorm k F A) =
      Module.finrank F₀ F * Divisor.degree A :=
    Divisor.degree_conorm_of_finrank_eq_one k F hF₀ (Module.finrank_self k) A
  have hA0 : 0 ≤ Divisor.degree A := by
    rw [Divisor.degree_single]
    positivity
  have hRR := hc (Divisor.conorm k F A + C) (by
    rw [Divisor.degree_add, hdegCon]
    nlinarith)
  have hcount : (Module.finrank F₀ F : ℤ) * Divisor.dim A ≤
      Divisor.dim (Divisor.conorm k F A + C) := by
    have h := Divisor.card_mul_dim_le_finrank_mul_dim_conorm_add hF b.linearIndependent hb A
    rw [← Module.finrank_eq_card_basis b, Module.finrank_self, one_mul] at h
    exact_mod_cast h
  have hRiemann := Divisor.degree_add_one_sub_genus_le_dim hF₀ A
  rw [hRR, Divisor.degree_add, hdegCon] at hcount
  nlinarith

-- Count powers in the nondegenerate case before treating algebraic x and zero z.
private theorem genus_le_of_adjoin_simple_eq_top {x z : F} [FiniteDimensional k⟮x⟯ F]
    (hx : Transcendental k x) (hz : z ≠ 0) (htop : k⟮x⟯⟮z⟯ = ⊤) :
    genus k F ≤ (Module.finrank k⟮x⟯ F - 1) * (Module.finrank k⟮z⟯ F - 1) := by
  have hF := IsFunctionField.of_finiteDimensional_adjoin hx
  let u := Units.mk0 x hx.ne_zero
  let v := Units.mk0 z hz
  -- The powers of z below p are independent over k(x).
  have hp : 1 ≤ Module.finrank k⟮x⟯ F := Module.finrank_pos
  set p := Module.finrank k⟮x⟯ F
  have hm : (minpoly k⟮x⟯ z).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮x⟯ z), htop,
      IntermediateField.finrank_top']
  let c : Fin (minpoly k⟮x⟯ z).natDegree → Fˣ := fun i ↦ v ^ i.val
  have hli : LinearIndependent k⟮x⟯ fun i ↦ (c i : F) := by
    simpa only [c, Units.val_pow_eq_pow_val, v, Units.val_mk0] using
      linearIndependent_pow (K := k⟮x⟯) z
  let C := (p - 1) • Divisor.poles hF v
  have hC (i : Fin (minpoly k⟮x⟯ z).natDegree) : Divisor.poles hF (v ^ i.val) ≤ C := by
    rw [Divisor.poles_pow]
    exact nsmul_le_nsmul_left (Divisor.poles_nonneg hF v) (by omega)
  set q := Module.finrank k⟮z⟯ F
  have hq : Divisor.degree (Divisor.poles hF v) ≤ ((q - 1 : ℕ) : ℤ) + 1 := by
    by_cases ha : IsAlgebraic k (v : F)
    · have hzero : Divisor.poles hF v = 0 :=
        AlgebraicGeometry.WeilDivisor.ext fun P ↦ by simp [P.ord_eq_zero_of_isAlgebraic ha]
      rw [hzero, Divisor.degree_zero]
      positivity
    rw [Divisor.degree_poles hF v ha, Units.val_mk0]
    omega
  -- Compare each divisor with a sufficiently large multiple of the poles of x plus C.
  refine genus_le fun A ↦ ?_
  obtain ⟨n, hne⟩ := exists_riemannRochSpace_nsmul_poles_add_sub_ne_bot hF (u := u) hx A C
  let D := n • Divisor.poles hF u + C
  have hbound := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne
  have hg : p * (n + 1) ≤ Divisor.dim D := by
    simpa only [Fintype.card_fin, hm] using Divisor.card_mul_succ_le_dim_nsmul_poles_add hF u hx
      c hli hC n
  have hu : Divisor.degree (Divisor.poles hF u) = (p : ℤ) := Divisor.degree_poles hF u hx
  have hmul := mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg (p - 1))
  have hg' : (p : ℤ) * (n + 1) ≤ Divisor.dim D := by exact_mod_cast hg
  simp only [D, C, Divisor.degree_add, map_nsmul, nsmul_eq_mul, hu] at hbound hg'
  push_cast [hp] at hbound hmul ⊢
  linarith only [hg', hbound, hmul]

/-- **Riemann's inequality** (Stichtenoth, Corollary 3.11.4). If `F = k(x, z)` is finite
over `k(x)`, then `g ≤ ([F : k(x)] - 1) ([F : k(z)] - 1)`, even when the constant field
is larger than `k`. If `z` is algebraic over `k`, the genus is zero. -/
theorem genus_le_finrank_sub_one_mul_finrank_sub_one {x z : F} [FiniteDimensional k⟮x⟯ F]
    (hxz : k⟮x, z⟯ = ⊤) :
    genus k F ≤ (Module.finrank k⟮x⟯ F - 1) * (Module.finrank k⟮z⟯ F - 1) := by
  by_cases hx : IsAlgebraic k x
  · have : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    have : FiniteDimensional k F := Module.Finite.trans k⟮x⟯ F
    simp [genus_eq_zero_of_finiteDimensional]
  by_cases hz : z = 0
  · rw [hz, ← Set.singleton_union, IntermediateField.adjoin_union,
      IntermediateField.adjoin_zero, sup_bot_eq] at hxz
    simp [genus_eq_zero_of_adjoin_eq_top hxz]
  apply genus_le_of_adjoin_simple_eq_top hx hz
  apply IntermediateField.restrictScalars_injective k
  rw [IntermediateField.adjoin_simple_adjoin_simple, hxz, IntermediateField.restrictScalars_top]

/-- If `k(x)` has prime index `p` and `z` lies outside it, the genus is at most
`(p - 1) * (q - 1)` for `q = [F : k(z)]`. This also covers algebraic `z`, when the genus
is zero. -/
theorem genus_le_of_finrank_prime_of_not_le {x z : F} (hp : (Module.finrank k⟮x⟯ F).Prime)
    (h : ¬ k⟮z⟯ ≤ k⟮x⟯) :
    genus k F ≤ (Module.finrank k⟮x⟯ F - 1) * (Module.finrank k⟮z⟯ F - 1) := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos hp.pos
  have htop := IntermediateField.adjoin_range_algebraMap_eq_top_of_finrank_prime hp h
  rw [← IntermediateField.adjoin_eq_range_algebraMap_adjoin,
    IntermediateField.adjoin_adjoin_right] at htop
  apply genus_le_finrank_sub_one_mul_finrank_sub_one
  rw [← IntermediateField.adjoin_simple_adjoin_simple, htop, IntermediateField.restrictScalars_top]

/-- Two rational subfields of the same prime index `p` coincide if the genus exceeds
`(p - 1)²`. -/
theorem adjoin_eq_adjoin_of_finrank_adjoin_eq_prime {p : ℕ} (hp : p.Prime)
    (hg : (p - 1) * (p - 1) < genus k F) {x z : F}
    (hx : Module.finrank k⟮x⟯ F = p) (hz : Module.finrank k⟮z⟯ F = p) :
    k⟮z⟯ = k⟮x⟯ := by
  have : FiniteDimensional k⟮z⟯ F := Module.finite_of_finrank_pos (by rw [hz]; exact hp.pos)
  refine IntermediateField.eq_of_le_of_finrank_eq' ?_ (hz.trans hx.symm)
  by_contra h
  have hprime : (Module.finrank k⟮x⟯ F).Prime := hx ▸ hp
  have hbound := genus_le_of_finrank_prime_of_not_le hprime h
  rw [hx, hz] at hbound
  exact hg.not_ge hbound

end TauCeti
