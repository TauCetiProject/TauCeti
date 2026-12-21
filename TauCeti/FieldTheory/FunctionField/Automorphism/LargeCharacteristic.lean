/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Automorphism
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic

/-!
# Finiteness of automorphism groups in characteristic zero and in large characteristic

Let `F / k` be a function field with exact constants over an arbitrary field `k`, let `K` be an
algebraically closed algebraic extension of `k` and let `F' = F · K`. If `F' / K` has genus
`g' ≥ 2` and the characteristic `p` of `k` is zero or at least `2g' - 1`, then `F` has finitely
many `k`-automorphisms. Over a perfect field `k` the genus does not change under the separable
extension `K / k`, so a function field of genus `g ≥ 2` over a perfect field of characteristic zero
or at least `2g - 1` has finitely many `k`-automorphisms. In particular this holds over every field
of characteristic zero.

The Weierstrass gaps of a place of a function field of genus `g` lie in `1, …, 2g - 1`, so in
characteristic zero or at least `2g - 1` they stay pairwise distinct in `k`
(`TauCeti.Place.natCast_injOn_weierstrassGaps`). Over the algebraically closed `K`, the
Weierstrass-point proof of finiteness then applies to `F' / K`
(`TauCeti.finite_algEquiv_of_two_le_genus`), and the injective extension homomorphism
`Aut(F / k) → Aut(F' / K)` (`AlgEquiv.constantExtensionHom`) carries finiteness down to `F`.

The bound `p ≥ 2g - 1` makes the gaps distinct for every function field of genus `g`, whatever
its Weierstrass points. In smaller positive characteristic this argument does not apply to
non-classical curves such as the Hermitian curve `y³ + y = x⁴` over the algebraic closure of `𝔽₃`
(genus `3`, `p = 3 < 5`), and over imperfect fields the genus can also drop under extension of
constants.

## Main results

* `TauCeti.Place.natCast_injOn_weierstrassGaps`: in characteristic zero or at least `2g - 1`, the
  Weierstrass gaps are pairwise distinct in `k`.
* `TauCeti.finite_algEquiv_of_two_le_genus_of_constantCompositum`: finiteness over an arbitrary
  field `k` when `F · K` has genus `g' ≥ 2` and the characteristic is zero or at least `2g' - 1`.
* `TauCeti.finite_algEquiv_of_two_le_genus_of_perfectField`: finiteness over a perfect field of
  characteristic zero or at least `2g - 1`.
* `TauCeti.finite_algEquiv_of_two_le_genus_of_charZero`: **a function field of genus at least two
  over a field of characteristic zero has finitely many automorphisms.**

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, p. 5, for the extension of automorphisms to `F · K`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.6.3, for the genus under separable constant field extensions.
* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser, 2006,
  Chapter 9, for the Weierstrass-point proof over algebraically closed fields.
-/

public section

namespace TauCeti

/-- **Weierstrass gaps are distinct in characteristic zero or at least `2g - 1`**: the gaps at a
place of a function field of genus `g` lie in `1, …, 2g - 1`, so their images in `k` are pairwise
distinct when the characteristic of `k` is zero or at least `2g - 1`. -/
theorem Place.natCast_injOn_weierstrassGaps {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (hk : ringChar k = 0 ∨ 2 * genus k F - 1 ≤ ringChar k) :
    Set.InjOn (Nat.cast : ℕ → k) P.weierstrassGaps := by
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_weierstrassGaps_iff] at ha hb
  have hmod : a ≡ b [MOD ringChar k] := (CharP.natCast_eq_natCast k (ringChar k)).mp hab
  rcases hk with hk | hk
  · rwa [hk, Nat.modEq_zero_iff] at hmod
  -- both gaps lie in `1, …, p`, so `a - 1` and `b - 1` are congruent residues below `p`
  have hmod' : a - 1 ≡ b - 1 [MOD ringChar k] :=
    Nat.ModEq.add_right_cancel' 1 (by rwa [Nat.sub_add_cancel ha.1, Nat.sub_add_cancel hb.1])
  have := hmod'.eq_of_lt_of_lt (by omega) (by omega)
  omega

section ConstantCompositum

variable {k K F F' : Type*} [Field k] [Field K] [Field F] [Field F']
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F'] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

/-- **Finiteness of the automorphism group when the geometric genus is at least two, in
characteristic zero or large characteristic.** Let `F / k` be a function field with exact
constants over an arbitrary field `k`, and let `F' = F · K` for an algebraically closed algebraic
extension `K / k`. If `F' / K` has genus `g' ≥ 2` and the characteristic of `k` is zero or at least
`2g' - 1`, then `F` has finitely many `k`-automorphisms. -/
theorem finite_algEquiv_of_two_le_genus_of_constantCompositum (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hc : constantCompositum F K F' = ⊤)
    (hg : 2 ≤ genus K F') (hk : ringChar k = 0 ∨ 2 * genus K F' - 1 ≤ ringChar k) :
    Finite (F ≃ₐ[k] F) := by
  have hF' : IsFunctionField K F' := hF.of_constantCompositum_eq_top hc
  rw [Algebra.ringChar_eq k K] at hk
  have : Finite (F' ≃ₐ[K] F') := finite_algEquiv_of_two_le_genus hF'
    isIntegrallyClosedIn_of_isAlgClosed (fun P ↦ P.natCast_injOn_weierstrassGaps hk) hg
  exact finite_algEquiv_of_constantCompositum_eq_top hex hc

end ConstantCompositum

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Finiteness of the automorphism group in genus at least two over a perfect field of
characteristic zero or large characteristic.** A function field `F / k` with exact constants and
genus `g ≥ 2` over a perfect field `k` whose characteristic is zero or at least `2g - 1` has
finitely many `k`-automorphisms. -/
theorem finite_algEquiv_of_two_le_genus_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (hk : ringChar k = 0 ∨ 2 * genus k F - 1 ≤ ringChar k) : Finite (F ≃ₐ[k] F) := by
  -- the compositum `F' = F · K` of `F` with the algebraic closure `K` of `k` inside that of `F`
  let Ω := AlgebraicClosure F
  let K := algebraicClosure k Ω
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let F' := constantCompositum F K Ω
  let := constantCompositumAlgebra F K Ω
  have := isScalarTower_constantCompositum F K Ω
  have := isScalarTower_base_constantCompositum k F K Ω
  have hc : constantCompositum F K F' = ⊤ := (constantCompositum_eq_top_iff F K Ω F').2 rfl
  -- `K / k` is separable, so `F' / K` keeps the genus `g`
  have hg' : genus K F' = genus k F := genus_eq_genus_of_constantCompositum_eq_top hF hex hc
  exact finite_algEquiv_of_two_le_genus_of_constantCompositum hF hex hc (hg'.symm ▸ hg)
    (hg'.symm ▸ hk)

/-- **A function field of genus at least two over a field of characteristic zero has finitely
many automorphisms.** No condition on `k` beyond characteristic zero is needed: `k` may be a number
field, `ℝ`, or a field of rational functions over one. -/
theorem finite_algEquiv_of_two_le_genus_of_charZero [CharZero k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) : Finite (F ≃ₐ[k] F) :=
  finite_algEquiv_of_two_le_genus_of_perfectField hF hex hg (.inl (ringChar.eq_zero (R := k)))

end TauCeti
