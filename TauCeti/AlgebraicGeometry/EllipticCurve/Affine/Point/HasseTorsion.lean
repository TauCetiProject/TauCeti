/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction

import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Residue-characteristic torsion at good reduction over a prime residue field

Let `A` be a Dedekind domain with fraction field `F`, let `u` be a height-one prime of `A` with
residue field `k = A ⧸ u` of `p` elements for a prime `p`, and let `W` be an elliptic curve over `F`
with good reduction at `u`. Suppose the ramification of `p` at `u` is small, `p ∉ u ^ (p - 1)`, as
at every odd prime of `ℤ` or `ℤ_p`. Then the `p`-primary torsion `W(F)[p^∞]` has order dividing
`p`, so it equals the `p`-torsion `W(F)[p]`. More generally, for a residue field with `q = p ^ f`
elements, the order of `W(F)[p^∞]` divides `q`.

Indeed, under the ramification hypothesis the kernel of reduction has no `p`-power torsion
(Silverman AEC IV.6.1;
`WeierstrassCurve.eq_zero_of_mem_kerReduction_of_nsmul_eq_zero_of_forall_prime_dvd`), so reduction
embeds `W(F)[p^∞]` into the group `E(k)` of points of the reduced curve `E`. By the Hasse bound
`E(k)` has at most `q + 1 + 2√q ≤ 2q + 1 < p q` points, while the order of the `p`-group
`W(F)[p^∞]` is a power of `p` dividing `#E(k)`, hence divides `q`; for `q = p` it is `1` or `p`.

For `F = ℚ_p` with `p ≥ 5` this is the local input to Skinner's converse theorem for a mod-`p`
Selmer line: it identifies the image of `W(ℚ_p)[p^∞]` in `W(ℚ_p) ⧸ p W(ℚ_p)` with that of
`W(ℚ_p)[p]`, so the condition that the localization of the `p`-Selmer group avoids the image of
local torsion may be stated with either.

At `p = 2` the ramification hypothesis fails, and so does the conclusion: the curve `15a1`,
`y² + x y + y = x³ + x² - 10 x - 10`, of discriminant `3⁴ 5⁴`, has good reduction at `2` and the
rational point `(-2, -2)` of order `4`. Over a residue field with `p ^ f` elements, `f ≥ 2`, the
order bound `p ^ f` no longer forces `W(F)[p^∞]` to be killed by `p`.

## Main results

* `WeierstrassCurve.Affine.Point.natCard_primaryComponent_dvd`: the order of `W(F)[p^∞]` divides
  `#(A ⧸ u)`.
* `WeierstrassCurve.Affine.Point.nsmul_eq_zero_of_mem_primaryComponent`: every point of
  `p`-power order is killed by `p`.
* `WeierstrassCurve.Affine.Point.primaryComponent_eq_torsionBy`: `W(F)[p^∞] = W(F)[p]`.
* `WeierstrassCurve.Affine.Point.primaryComponent_eq_torsionBy_padic`: `W(ℚ_p)[p^∞] = W(ℚ_p)[p]`
  for an elliptic curve `W` over `ℚ_p` with good reduction, `p` odd.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.6.1, V.1.1 and VII.3.1.
* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math. 191 (2020),
  329–354, proof of Theorem C.
-/

public section

namespace WeierstrassCurve.Affine.Point

open IsDedekindDomain IsLocalRing

section DedekindDomain

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A) {W : Affine F}
  [IsIntegral (u.valuation F).valuationSubring W]
  [(integralModel (u.valuation F).valuationSubring W).IsElliptic] [DecidableEq F]

/-- **At good reduction with small ramification, the `p`-primary torsion has order dividing the
size of the residue field.** Let `u` be a height-one prime above the prime `p`, at which `p` has
small ramification, `p ∉ u ^ (p - 1)`. If `W` has good reduction at `u`, then the subgroup of points
of `W(F)` of `p`-power order has order dividing `#(A ⧸ u)`. -/
theorem natCard_primaryComponent_dvd {p : ℕ} (hp : p.Prime) (hmem : (p : A) ∈ u.asIdeal)
    (hpu : (p : A) ∉ u.asIdeal ^ (p - 1)) :
    Nat.card (AddCommGroup.primaryComponent W.Point p) ∣ Nat.card (A ⧸ u.asIdeal) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- `p ∈ u` and `p ∉ u ^ (p - 1)` rule out `p = 2`.
  have hp3 : 3 ≤ p := by
    have h2 : p ≠ 2 := by
      rintro rfl
      exact hpu (by simpa using hmem)
    have := hp.two_le
    omega
  rcases finite_or_infinite (A ⧸ u.asIdeal) with hfin | hinf
  swap
  · rw [Nat.card_eq_zero_of_infinite (α := A ⧸ u.asIdeal)]
    exact dvd_zero _
  -- The residue field is killed by `p`, so it has `p ^ f` elements.
  obtain ⟨f, hf⟩ := IsAddPGroup.iff_card.mp fun x : A ⧸ u.asIdeal ↦ ⟨1, by
    rw [pow_one, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul]⟩
  have hk' : Nat.card (ResidueField (u.valuation F).valuationSubring) = p ^ f :=
    u.natCard_residueField_valuationSubring.trans hf
  have : Finite (ResidueField (u.valuation F).valuationSubring) :=
    Nat.finite_of_card_ne_zero (hk' ▸ (pow_pos hp.pos f).ne')
  have hq : 1 < p ^ f := hk' ▸ Finite.one_lt_card
  set E := (integralModel (u.valuation F).valuationSubring W).map
    (residue (u.valuation F).valuationSubring)
  set G := AddCommGroup.primaryComponent W.Point p
  -- Reduction embeds `G` into the finite group `E(k)`, which has at most `2 p ^ f + 1` points.
  have hinj : Function.Injective ((reductionHom (u.valuation F)).comp G.subtype) :=
    fun P Q hPQ ↦ Subtype.ext
      (injOn_reductionHom_primaryComponent u hp hpu P.property Q.property hPQ)
  have hdvd : Nat.card G ∣ Nat.card E.toAffine.Point :=
    AddSubgroup.card_dvd_of_injective _ hinj
  have hle : Nat.card E.toAffine.Point ≤ 2 * p ^ f + 1 := hk' ▸ E.natCard_point_le
  have : Finite G := Finite.of_injective _ hinj
  obtain ⟨m, hm⟩ := IsAddPGroup.iff_card.mp (AddCommGroup.primaryComponent.isAddPGroup W.Point p)
  rw [hm] at hdvd
  rw [hm, hf]
  -- `p ^ m ≤ #E(k) ≤ 2 p ^ f + 1 < p ^ (f + 1)` forces `m ≤ f`.
  have hlt : 2 * p ^ f + 1 < p ^ (f + 1) := by
    rw [pow_succ]
    nlinarith
  have hmf : m < f + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    (((Nat.le_of_dvd Nat.card_pos hdvd).trans hle).trans_lt hlt)
  exact Nat.pow_dvd_pow p (by omega)

/-- At good reduction over a residue field with `p` elements, at which `p` has small ramification,
every point of `p`-power order is killed by `p`. -/
theorem nsmul_eq_zero_of_mem_primaryComponent {p : ℕ} (hp : p.Prime)
    (hk : Nat.card (A ⧸ u.asIdeal) = p) (hpu : (p : A) ∉ u.asIdeal ^ (p - 1)) {P : W.Point}
    (hP : P ∈ AddCommGroup.primaryComponent W.Point p) : p • P = 0 := by
  have : Fintype (A ⧸ u.asIdeal) :=
    have : Finite (A ⧸ u.asIdeal) := Nat.finite_of_card_ne_zero (hk.trans_ne hp.ne_zero)
    .ofFinite _
  have hmem : (p : A) ∈ u.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hk, Nat.card_eq_fintype_card,
      Nat.cast_card_eq_zero]
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact ((AddCommGroup.primaryComponent W.Point p).addOrderOf_dvd_natCard hP).trans
    ((natCard_primaryComponent_dvd u hp hmem hpu).trans hk.dvd)

/-- **`W(F)[p^∞] = W(F)[p]`** at good reduction over a residue field with `p` elements, at which
`p` has small ramification, `p ∉ u ^ (p - 1)`. -/
theorem primaryComponent_eq_torsionBy {p : ℕ} (hp : p.Prime) (hk : Nat.card (A ⧸ u.asIdeal) = p)
    (hpu : (p : A) ∉ u.asIdeal ^ (p - 1)) :
    AddCommGroup.primaryComponent W.Point p = AddSubgroup.torsionBy W.Point p := by
  ext P
  rw [AddSubgroup.torsionBy.nsmul_iff]
  refine ⟨nsmul_eq_zero_of_mem_primaryComponent u hp hk hpu, fun h ↦ ?_⟩
  exact AddCommGroup.mem_primaryComponent.mpr ⟨1, by rwa [pow_one]⟩

end DedekindDomain

section Padic

variable {p : ℕ} [Fact p.Prime] (u : HeightOneSpectrum ℤ_[p])

/-- **`W(ℚ_p)[p^∞] = W(ℚ_p)[p]`** for an elliptic curve `W` over `ℚ_p` with good reduction, `p` odd:
every point of `p`-power order is killed by `p`. -/
theorem primaryComponent_eq_torsionBy_padic {W : Affine ℚ_[p]}
    [IsIntegral (u.valuation ℚ_[p]).valuationSubring W]
    [(integralModel (u.valuation ℚ_[p]).valuationSubring W).IsElliptic] [DecidableEq ℚ_[p]]
    (hp : p ≠ 2) :
    AddCommGroup.primaryComponent W.Point p = AddSubgroup.torsionBy W.Point p := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu : u.asIdeal = Ideal.span {(p : ℤ_[p])} := by
    rw [IsLocalRing.eq_maximalIdeal u.isMaximal, PadicInt.maximalIdeal_eq_span_p]
  refine primaryComponent_eq_torsionBy u Fact.out ?_ ?_
  · rw [hu, PadicInt.natCard_quotient_span hp0, PadicInt.valuation_p, pow_one]
  · -- `p` has valuation `1 < p - 1`.
    have := (Fact.out : p.Prime).two_le
    rw [hu, Ideal.span_singleton_pow, PadicInt.mem_span_pow_iff_le_valuation _ hp0,
      PadicInt.valuation_p]
    omega

end Padic

end WeierstrassCurve.Affine.Point
