/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX.CharThree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.AutGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace.Zero
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Level-four structures on `y² = x³ - x` over `𝔽₉`

Let `C₉` be the supersingular curve `y² = x³ - x` over a field `K` with nine elements. Over `𝔽₃` its
trace of Frobenius is `a₃ = 0`, so the general results on curves of trace zero over the quadratic
extension (`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace.Zero`) apply with
`q + 1 = 4`: `C₉(K)` has `16` points, all killed by `4`, and `C₉(K) ≃ (ℤ/4)²`. In particular the
whole geometric `4`-torsion of `C₉` is already defined over `K`: for every field `L` over `K`, the
`4`-torsion of `C₉(L)` is the image of `C₉(K)`.

So the ordered bases of `C₉[4]`, the level-four structures on `C₉`, are the `|GL₂(ℤ/4)| = 96`
bases of `C₉(K)`. The twelve automorphisms of `C₉` act freely on them, as the automorphisms of any
elliptic curve do on its level-`N` structures for `N ≥ 3`
(`TauCeti.Isogeny.Hom.autGroupToTorsionLinearEquiv_smul_eq_self_iff`). Hence the bases form
`96 / 12 = 8` free orbits under `Aut(C₉)`.

In the moduli scheme of elliptic curves with full level-four structure in characteristic `3`,
these eight orbits are the supersingular geometric points (Goerss–Henn–Mahowald–Rezk, §1). Each has
stabilizer of order `96 / 8 = 12` in `GL₂(ℤ/4)`. They form four closed points over `𝔽₃`, each a
pair of Galois-conjugate geometric points, and the stabilizer in `GL₂(ℤ/4)` of one closed point, of
order `96 / 4 = 24`, is identified with the group `TauCeti.CurveX3SubX.G₂₄` of semilinear
automorphisms of `C₉`, whose homotopy fixed points on the Morava `E`-theory of `(𝔽₉, Ê_{C₉})` give
the `K(2)`-localization of topological modular forms at the prime `3`. That moduli scheme is not
used here.

## Main results

* `TauCeti.CurveX3SubX.natCard_point_baseChange_of_natCard_eq_nine`: `#C₉(K) = 16`.
* `TauCeti.CurveX3SubX.four_nsmul_eq_zero_of_natCard_eq_nine`: every point of `C₉(K)` is killed
  by `4`.
* `TauCeti.CurveX3SubX.nonempty_point_addEquiv_of_natCard_eq_nine`: `C₉(K) ≃ (ℤ/4)²`.
* `TauCeti.CurveX3SubX.torsionBaseChange_bijective_of_natCard_eq_nine`: for every field `L` over
  `K`, the `4`-torsion of `C₉(K)` maps bijectively onto that of `C₉(L)`.
* `TauCeti.CurveX3SubX.natCard_basis_torsionBy_four_of_natCard_eq_nine`: `C₉[4]` has `96` ordered
  bases.
* `TauCeti.CurveX3SubX.natCard_orbitRel_quotient_basis_of_natCard_eq_nine`: they form eight
  `Aut(C₉)`-orbits, all free.

## References

* P. Goerss, H.-W. Henn, M. Mahowald, C. Rezk, *A resolution of the `K(2)`-local sphere at the
  prime 3*, Ann. of Math. 162 (2005), §1.
* M. Behrens, *A modular description of the `K(2)`-local sphere at the prime 3*, Topology 45
  (2006), §1.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.4 and V.2.3.1.
-/

public section

open WeierstrassCurve TauCeti.Isogeny

namespace TauCeti.CurveX3SubX

variable {K : Type*} [Field K] [Algebra (ZMod 3) K]

/-- **`y² = x³ - x` has `16` points over a field with `9` elements**: its trace of Frobenius over
`𝔽₃` is `0`, so it has `(3 + 1)²` points over the quadratic extension. -/
theorem natCard_point_baseChange_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nat.card ((curve (ZMod 3))⁄K).toAffine.Point = 16 := by
  have hE : Module.finrank (ZMod 3) K = 2 :=
    FiniteField.finrank_eq_of_natCard_eq_pow (by simp [hK])
  rw [natCard_point_baseChange_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX hE, Nat.card_zmod]
  norm_num

variable [DecidableEq K]

/-- **Every point of `y² = x³ - x` over a field with `9` elements is killed by `4`**: the
`3`-power Frobenius `π` satisfies `π² = -3`, and `π²` fixes the points over `𝔽₉`. -/
theorem four_nsmul_eq_zero_of_natCard_eq_nine (hK : Nat.card K = 9)
    (P : ((curve (ZMod 3))⁄K).toAffine.Point) : 4 • P = 0 := by
  have hE : Module.finrank (ZMod 3) K = 2 :=
    FiniteField.finrank_eq_of_natCard_eq_pow (by simp [hK])
  simpa only [Nat.card_zmod] using natCard_add_one_nsmul_eq_zero_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX hE P

/-- **The `4`-torsion of `y² = x³ - x` over a field with `9` elements is everything.** -/
theorem torsionBy_four_eq_top_of_natCard_eq_nine (hK : Nat.card K = 9) :
    AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ) = ⊤ := by
  have hE : Module.finrank (ZMod 3) K = 2 :=
    FiniteField.finrank_eq_of_natCard_eq_pow (by simp [hK])
  simpa only [Nat.card_zmod] using torsionBy_natCard_add_one_eq_top_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX hE

/-- **`C₉(𝔽₉) ≃ (ℤ/4)²`**: the points of `y² = x³ - x` over a field with `9` elements form a
group isomorphic to `ℤ/4 × ℤ/4`. -/
theorem nonempty_point_addEquiv_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nonempty (((curve (ZMod 3))⁄K).toAffine.Point ≃+ ZMod 4 × ZMod 4) := by
  have hE : Module.finrank (ZMod 3) K = 2 :=
    FiniteField.finrank_eq_of_natCard_eq_pow (by simp [hK])
  have h := nonempty_point_addEquiv_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX hE
  rwa [Nat.card_zmod] at h

/-- **The geometric `4`-torsion of `y² = x³ - x` is defined over `𝔽₉`**: for a field `K` with `9`
elements and any field `L` over `K`, the points of order dividing `4` over `K` map bijectively onto
those over `L`. -/
theorem torsionBaseChange_bijective_of_natCard_eq_nine (hK : Nat.card K = 9) {L : Type*}
    [Field L] [DecidableEq L] [Algebra (ZMod 3) L] (ψ : K →ₐ[ZMod 3] L) :
    Function.Bijective ((curve (ZMod 3)).torsionBaseChange ψ ((4 : ℕ) : ℤ)) := by
  have hE : Module.finrank (ZMod 3) K = 2 :=
    FiniteField.finrank_eq_of_natCard_eq_pow (by simp [hK])
  have h := torsionBaseChange_bijective_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX hE ψ
  rwa [Nat.card_zmod] at h

/-- **`C₉[4]` has `96` ordered bases**: over a field with `9` elements the `4`-torsion of
`y² = x³ - x` is free of rank two over `ℤ/4`, and its ordered bases are a torsor under
`GL₂(ℤ/4)`, of order `|SL₂(ℤ/4)| · |(ℤ/4)ˣ| = 48 · 2`. -/
theorem natCard_basis_torsionBy_four_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nat.card (Module.Basis (Fin 2) (ZMod 4)
      (AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ))) = 96 := by
  have hE : Module.finrank (ZMod 3) K = 2 :=
    FiniteField.finrank_eq_of_natCard_eq_pow (by simp [hK])
  rw [natCard_basis_torsionBy_of_frobeniusTrace_eq_zero _ WorkedExamples.frobeniusTrace_curveX3SubX
      hE (by rw [Nat.card_zmod]),
    ← Matrix.card_SL_mul_card_units, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) = 48 := by decide
  rw [this]
  decide

/-- **The `96` ordered bases of `C₉[4]` form eight free `Aut(C₉)`-orbits**: over a field with `9`
elements, the twelve automorphisms of `y² = x³ - x` act freely on the ordered bases of its
`4`-torsion, with `96 / 12 = 8` orbits. -/
theorem natCard_orbitRel_quotient_basis_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nat.card (MulAction.orbitRel.Quotient
      (Hom.autGroupToTorsionLinearEquiv ((curve (ZMod 3))⁄K).toAffine 4).range
      (Module.Basis (Fin 2) (ZMod 4)
        (AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ)))) = 8 := by
  set ρ := Hom.autGroupToTorsionLinearEquiv ((curve (ZMod 3))⁄K).toAffine 4
  have hfree : ∀ b : Module.Basis (Fin 2) (ZMod 4)
      (AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ)),
      MulAction.stabilizer ρ.range b = ⊥ := by
    intro b
    refine eq_bot_iff.2 fun g hg ↦ ?_
    obtain ⟨α, hα⟩ := g.property
    have h : ρ α • b = b := by
      rw [hα]
      exact hg
    rw [(Hom.autGroupToTorsionLinearEquiv_smul_eq_self_iff (by norm_num) b).1 h, map_one] at hα
    exact Subtype.ext hα.symm
  have hE : Module.finrank (ZMod 3) K = 2 :=
    FiniteField.finrank_eq_of_natCard_eq_pow (by simp [hK])
  obtain ⟨b⟩ := nonempty_basis_torsionBy_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX hE (d := 4) (by rw [Nat.card_zmod])
  have hinj : Function.Injective ρ :=
    Hom.autGroupToTorsionLinearEquiv_injective (by norm_num) b
  have hcard := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree)
  have : CharP K 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have : Fintype K := Fintype.ofFinite K
  have haut : Nat.card ρ.range = 12 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, baseChange_curve]
    refine card_autGroup_curve_of_char_three (FiniteField.isSquare_neg_one_iff_natCard.2 ?_)
    rw [hK]
    decide
  rw [Nat.card_prod, haut, natCard_basis_torsionBy_four_of_natCard_eq_nine hK] at hcard
  -- `MulAction.orbitRel.Quotient G X` is by definition the quotient `Quotient (orbitRel G X)`
  -- appearing in `MulAction.selfEquivOrbitsQuotientProd`
  change 96 = Nat.card (MulAction.orbitRel.Quotient _ _) * 12 at hcard
  omega

end TauCeti.CurveX3SubX
