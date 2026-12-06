/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic
public import TauCeti.Analysis.Normed.Field.PowerModulus
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Normalizing Gram pairings of arrow triangles

Suppose the first arrow of each row has a Gram formula with a common denominator.
After multiplying the full chain's Gram pairing by a terminal normalization, the
powers of this denominator and the three weight factors cancel. The remaining scalar
modulus is the product of the square moduli, up to a power of the twisting norm. The
ordered product of the first-arrow operators remains in the Gram operator; the
operators need not commute.

The normalization follows the mathematical statements `New.Data.exists_inner_weightedChain_eq`
and `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` in
[`New/Determinant/Chain/NormOfChain.lean` of grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean
-/

public section

open Finset
open scoped InnerProductSpace

namespace TauCeti.IsArrowTriangle

variable {𝕜 I U V : Type*} [RCLike 𝕜]
  {F : ℕ → ℕ → Type*} [∀ i n, NormedAddCommGroup (F i n)]
  [∀ i n, InnerProductSpace 𝕜 (F i n)]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  {m : ℕ} {w : I → ℕ → ℝ}
  {a : I → ∀ i n, F i n →ₗ[𝕜] F i (n + 1)}
  {d : I → ∀ i n, F i (n + 1) →ₗ[𝕜] F (i + 1) n}
  {j : ∀ i, V →ₗᵢ[𝕜] F i 0}

open ArrowTriangle in
/-- A terminal change of Gram pairing cancels the arrow weights and the common first-arrow
normalization `D`. Here `q` is the factor left from the terminal normalization and `b` is its
remaining scalar, of modulus `1` up to a power of `N`. The Gram pairing of `f` on `U` therefore
factors through the ordered product of the operators `A`, with the scalar `c * q ^ m` and with
`c` of modulus `∏ i ∈ Ioc 0 m, ∏ k ∈ Ioc i m, L i k` up to a power of `N`.
If `m > 0` and `D` vanishes at a parameter, the first-arrow formula and injectivity
force `U` to be trivial, so no nonvanishing hypothesis on `D` is needed. -/
theorem exists_inner_eq_mul_inner_prod_of_terminal_normalization
    (htri : IsArrowTriangle m w a d j) {N : I → ℕ+} {L : ℕ → ℕ → I → ℝ}
    (hmod : HasSquareModuli m w (HasNormUpToPower N) L a d)
    {G : I → Type*} [∀ t, NormedAddCommGroup (G t)] [∀ t, InnerProductSpace 𝕜 (G t)]
    (s : U →ₗᵢ[𝕜] V) (f : ∀ t, U →ₗ[𝕜] G t) (A : I → ℕ → Module.End 𝕜 U)
    {D q b : I → 𝕜} {C : ℕ → I → 𝕜}
    (hb : HasNormUpToPower N b 1)
    (hC : ∀ i < m, HasNormUpToPower N (C i) 1)
    (hfirst : ∀ i < m, ∀ t (x : V) (y : U),
      (w t 0 : 𝕜) * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫_𝕜 =
        (C i t / D t) * ⟪x, s (A t i y)⟫_𝕜)
    (hterminal : ∀ t (x y : U), ⟪f t x, f t y⟫_𝕜 =
      (b t * (w t m : 𝕜) / ((w t 0 : 𝕜) * (w t 1 : 𝕜) ^ m) * (D t * q t) ^ m) *
        ⟪weightedChain w a t 0 m (j 0 (s x)), weightedChain w a t 0 m (j 0 (s y))⟫_𝕜) :
    ∃ c : I → 𝕜, HasNormUpToPower N c (∏ i ∈ Ioc 0 m, ∏ k ∈ Ioc i m, L i k) ∧
      ∀ t (x y : U), ⟪f t x, f t y⟫_𝕜 =
        (c t * q t ^ m) * ⟪x, (((List.range m).map (A t)).prod) y⟫_𝕜 := by
  let C' (i : ℕ) : I → 𝕜 := if i < m then C i else 1
  have hC' (i : ℕ) : HasNormUpToPower N (C' i) 1 := by
    by_cases hi : i < m
    · simpa only [C', ite_eq_left hi] using hC i hi
    · simpa only [C', ite_eq_right hi] using HasNormUpToPower.one (𝕜 := 𝕜) N
  -- Put the common denominator inside the first-arrow operators before forming their product.
  have hfirst' (i : ℕ) (hi : i < m) (t : I) (x : V) (y : U) :
      (w t 0 : 𝕜) * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫_𝕜 =
        C' i t * ⟪x, s (((D t)⁻¹ • A t i) y)⟫_𝕜 := by
    rw [hfirst i hi]
    simp only [C', ite_eq_left hi, LinearMap.smul_apply, map_smul, inner_smul_right, div_eq_mul_inv,
      mul_assoc]
  obtain ⟨κ, hκ, hchain⟩ := htri.exists_inner_weightedChain_eq hmod
    (s := s) (fun t i ↦ (D t)⁻¹ • A t i) hC' hfirst' m 0 (Nat.zero_add m)
  refine ⟨b * κ, by simpa only [one_mul] using hb.mul hκ, fun t x y ↦ ?_⟩
  have hprod : ((List.range' 0 m).map (fun i ↦ (D t)⁻¹ • A t i)).prod =
      (D t)⁻¹ ^ m • ((List.range m).map (A t)).prod := by
    simpa only [List.range_eq_range', List.map_map, Function.comp_def, List.length_map,
      List.length_range'] using (List.smul_prod ((List.range m).map (A t)) (D t)⁻¹).symm
  have hw (n : ℕ) : (w t n : 𝕜) ≠ 0 := by
    exact_mod_cast htri.weight_ne_zero t n
  by_cases hpow : D t ^ m = 0
  · -- A zero denominator in a nonempty chain forces the subspace of test vectors to vanish.
    have hm : 0 < m := by contrapose! hpow; simp [Nat.eq_zero_of_le_zero hpow]
    have he := hfirst 0 hm t (s x) x
    rw [eq_zero_of_pow_eq_zero hpow, div_zero, zero_mul, mul_eq_zero, inner_self_eq_zero] at he
    have hzero := htri.eq_zero_of_comp_eq_zero 0 hm t (s x) (by
      rw [he.resolve_left (hw 0), map_zero])
    have hx : x = 0 := (map_eq_zero_iff s s.injective).mp hzero
    simp [hx]
  rw [hterminal, hchain, hprod]
  simp only [LinearMap.smul_apply, map_smul, s.inner_map_map, inner_smul_right, Pi.mul_apply]
  push_cast
  rw [mul_pow, inv_pow]
  field_simp [hw, hpow]

end TauCeti.IsArrowTriangle
