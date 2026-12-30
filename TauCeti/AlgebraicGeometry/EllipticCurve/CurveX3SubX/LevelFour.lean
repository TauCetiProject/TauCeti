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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.TraceZero
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples
import TauCeti.LinearAlgebra.Basis.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Level-four structures on `y² = x³ - x` over `𝔽₉`

Let `C₉` be the supersingular curve `y² = x³ - x` over a field `K` with nine elements. Over `𝔽₃` its
trace of Frobenius is `a₃ = 0`, so the general results on curves of trace zero over the quadratic
extension (`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.TraceZero`) apply with
`q + 1 = 4`: `C₉(K)` has `16` points, all killed by `4`, and `C₉(K) ≃ (ℤ/4)²`. In particular the
whole geometric `4`-torsion of `C₉` is already defined over `K`: for every field `L` over `K`, the
`4`-torsion of `C₉(L)` is the image of `C₉(K)`.

So the ordered bases of `C₉[4]`, the level-four structures on `C₉`, are the `|GL₂(ℤ/4)| = 96`
bases of `C₉(K)`. The twelve automorphisms of `C₉` act freely on them. An automorphism
`(u, r, s, t)` fixing all of `C₉(K)` fixes `(0, 0)` and `(1, 0)`, so `r = s = t = 0` and `u² = 1`,
and it fixes a point `(x, y)` with `y ≠ 0`, of which there are some since only four points of
`C₉(K)` are killed by `2`; so `u³ = 1` and `u = 1`. Hence the bases form `96 / 12 = 8` free
orbits under `Aut(C₉)`.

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
* `TauCeti.CurveX3SubX.four_smul_eq_zero_of_natCard_eq_nine`: every point of `C₉(K)` is killed
  by `4`.
* `TauCeti.CurveX3SubX.nonempty_point_addEquiv_of_natCard_eq_nine`: `C₉(K) ≃ (ℤ/4)²`.
* `TauCeti.CurveX3SubX.torsionBaseChange_bijective_of_natCard_eq_nine`: for every field `L` over
  `K`, the `4`-torsion of `C₉(K)` maps bijectively onto that of `C₉(L)`.
* `TauCeti.CurveX3SubX.natCard_basis_torsionBy_four_of_natCard_eq_nine`: `C₉[4]` has `96` ordered
  bases.
* `TauCeti.CurveX3SubX.autGroupToTorsionLinearEquiv_smul_eq_self_iff_of_natCard_eq_nine`:
  `Aut(C₉)` acts freely on them.
* `TauCeti.CurveX3SubX.natCard_orbitRel_quotient_basis_of_natCard_eq_nine`: they form eight
  `Aut(C₉)`-orbits.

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

/-- A field with `9` elements has degree `2` over `𝔽₃`. -/
private theorem finrank_eq_two_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Module.finrank (ZMod 3) K = 2 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := K)
  rw [hK, Nat.card_zmod] at h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (h.symm.trans (by norm_num : 9 = 3 ^ 2))

/-- **`y² = x³ - x` has `16` points over a field with `9` elements**: its trace of Frobenius over
`𝔽₃` is `0`, so it has `(3 + 1)²` points over the quadratic extension. -/
theorem natCard_point_baseChange_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nat.card ((curve (ZMod 3))⁄K).toAffine.Point = 16 := by
  rw [natCard_point_baseChange_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX (finrank_eq_two_of_natCard_eq_nine hK), Nat.card_zmod]
  norm_num

variable [DecidableEq K]

/-- **Every point of `y² = x³ - x` over a field with `9` elements is killed by `4`**: the
`3`-power Frobenius `π` satisfies `π² = -3`, and `π²` fixes the points over `𝔽₉`. -/
theorem four_smul_eq_zero_of_natCard_eq_nine (hK : Nat.card K = 9)
    (P : ((curve (ZMod 3))⁄K).toAffine.Point) : 4 • P = 0 := by
  simpa only [Nat.card_zmod] using card_add_one_nsmul_eq_zero_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX (finrank_eq_two_of_natCard_eq_nine hK) P

/-- **The `4`-torsion of `y² = x³ - x` over a field with `9` elements is everything.** -/
theorem torsionBy_four_eq_top_of_natCard_eq_nine (hK : Nat.card K = 9) :
    AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ) = ⊤ :=
  eq_top_iff.2 fun P _ ↦
    AddSubgroup.torsionBy.nsmul_iff.2 (four_smul_eq_zero_of_natCard_eq_nine hK P)

/-- **`C₉(𝔽₉) ≃ (ℤ/4)²`**: the points of `y² = x³ - x` over a field with `9` elements form a
group isomorphic to `ℤ/4 × ℤ/4`. -/
theorem nonempty_point_addEquiv_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nonempty (((curve (ZMod 3))⁄K).toAffine.Point ≃+ ZMod 4 × ZMod 4) := by
  have h := nonempty_point_addEquiv_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX (finrank_eq_two_of_natCard_eq_nine hK)
  rwa [Nat.card_zmod] at h

/-- **The geometric `4`-torsion of `y² = x³ - x` is defined over `𝔽₉`**: for a field `K` with `9`
elements and any field `L` over `K`, the points of order dividing `4` over `K` map bijectively onto
those over `L`. -/
theorem torsionBaseChange_bijective_of_natCard_eq_nine (hK : Nat.card K = 9) {L : Type*}
    [Field L] [DecidableEq L] [Algebra (ZMod 3) L] (ψ : K →ₐ[ZMod 3] L) :
    Function.Bijective ((curve (ZMod 3)).torsionBaseChange ψ ((4 : ℕ) : ℤ)) := by
  have h := torsionBaseChange_bijective_of_frobeniusTrace_eq_zero _
    WorkedExamples.frobeniusTrace_curveX3SubX (finrank_eq_two_of_natCard_eq_nine hK) ψ
  rwa [Nat.card_zmod] at h

/-- **`C₉[4]` has `96` ordered bases**: over a field with `9` elements the `4`-torsion of
`y² = x³ - x` is free of rank two over `ℤ/4`, and its ordered bases are a torsor under
`GL₂(ℤ/4)`, of order `|SL₂(ℤ/4)| · |(ℤ/4)ˣ| = 48 · 2`. -/
theorem natCard_basis_torsionBy_four_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nat.card (Module.Basis (Fin 2) (ZMod 4)
      (AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ))) = 96 := by
  set M := AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ)
  -- a basis of `M`, from `M ≃ (ℤ/4)²`
  obtain ⟨e⟩ := nonempty_point_addEquiv_of_natCard_eq_nine hK
  let e' : M ≃+ ZMod 4 × ZMod 4 :=
    ((AddEquiv.addSubgroupCongr (torsionBy_four_eq_top_of_natCard_eq_nine hK)).trans
      AddSubgroup.topEquiv).trans e
  let b₀ : Module.Basis (Fin 2) (ZMod 4) M := (Module.Basis.finTwoProd (ZMod 4)).map
    ({ e' with map_smul' := ZMod.map_smul e' } : M ≃ₗ[ZMod 4] ZMod 4 × ZMod 4).symm
  rw [b₀.natCard_eq_natCard_GL, ← Matrix.card_SL_mul_card_units, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) = 48 := by decide
  rw [this]
  decide

omit [DecidableEq K] in
/-- Over a field with `9` elements, `y² = x³ - x` has an affine point `(x, y)` with `y ≠ 0`:
otherwise every point would be its own negative, but only four of the sixteen points are killed by
`2`. -/
private theorem exists_nonsingular_ne_zero_of_natCard_eq_nine (hK : Nat.card K = 9) :
    ∃ x y : K, ∃ _ : ((curve (ZMod 3))⁄K).toAffine.Nonsingular x y, y ≠ 0 := by
  classical
  by_contra! h
  have htop : AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((2 : ℕ) : ℤ) = ⊤ := by
    refine eq_top_iff.2 fun P _ ↦ AddSubgroup.torsionBy.nsmul_iff.2 ?_
    rcases P with _ | ⟨x, y, hP⟩
    · rfl
    · rw [two_nsmul, ← neg_eq_iff_add_eq_zero, Affine.Point.neg_some]
      congr
      rw [h x y hP, Affine.negY]
      simp [baseChange_curve]
  have h2 := (curve (ZMod 3)).natCard_torsionBy_of_frobeniusTrace_eq_zero (d := 2)
    WorkedExamples.frobeniusTrace_curveX3SubX (finrank_eq_two_of_natCard_eq_nine hK)
    (by rw [Nat.card_zmod]; norm_num)
  rw [htop, AddSubgroup.card_top, natCard_point_baseChange_of_natCard_eq_nine hK] at h2
  exact absurd h2 (by norm_num)

/-- **An automorphism of `C₉` fixing every point of `C₉(𝔽₉)` is the identity**: for a field `K`
with `9` elements, the automorphisms of `y² = x³ - x` over `K` act faithfully on its points over
`K`. This fails over `𝔽₃`, where all four points are killed by `2` and so fixed by `-1`. -/
theorem eq_one_of_forall_pointMap_eq_self_of_natCard_eq_nine (hK : Nat.card K = 9)
    (α : ((curve (ZMod 3))⁄K).autGroup)
    (hα : ∀ P, (Hom.autGroupToUnits ((curve (ZMod 3))⁄K).toAffine α).val.pointMap P = P) :
    α = 1 := by
  have hns (x : K) (hx : x ^ 3 - x = 0) : ((curve (ZMod 3))⁄K).toAffine.Nonsingular x 0 :=
    Affine.equation_iff_nonsingular.1 (by rw [baseChange_curve, equation_iff]; simp [hx])
  obtain ⟨x, y, hxy, hy⟩ := exists_nonsingular_ne_zero_of_natCard_eq_nine hK
  obtain ⟨_, e₀⟩ := Hom.exists_pointMap_autGroupToUnits_some_eq _ α (hns 0 (by ring))
  obtain ⟨_, e₁⟩ := Hom.exists_pointMap_autGroupToUnits_some_eq _ α (hns 1 (by ring))
  obtain ⟨_, e₂⟩ := Hom.exists_pointMap_autGroupToUnits_some_eq _ α hxy
  rw [hα, Affine.Point.some.injEq] at e₀ e₁ e₂
  set C := (α : VariableChange K)
  set v : K := ((C.u⁻¹ : Kˣ) : K)
  have hv : v ≠ 0 := Units.ne_zero _
  -- fixing `(0, 0)` and `(1, 0)` forces `r = s = t = 0` and `v² = 1`
  have hr : C.r = 0 := by
    have := e₀.1
    simpa [hv] using this
  have ht : C.t = 0 := by
    have := e₀.2
    simpa [hr, hv] using this
  have hs : C.s = 0 := by
    have := e₁.2
    simpa [hr, ht, hv] using this
  have hv2 : v ^ 2 = 1 := by
    have := e₁.1
    simpa [hr] using this.symm
  -- fixing `(x, y)` with `y ≠ 0` forces `v³ = 1`, so `v = 1`
  have hv3 : v ^ 3 = 1 := by
    have := e₂.2
    simp only [hr, hs, ht, zero_mul, sub_zero] at this
    exact (mul_eq_right₀ hy).1 this.symm
  have hv1 : v = 1 := by
    calc v = v ^ 3 * (v ^ 2)⁻¹ := by field_simp
      _ = 1 := by rw [hv2, hv3]; simp
  have hu : C.u = 1 := by
    rw [← inv_eq_one, ← Units.val_eq_one]
    exact hv1
  exact Subtype.ext (VariableChange.ext hu hr hs ht)

/-- **`Aut(C₉)` acts freely on the ordered bases of `C₉[4]`**: over a field with `9` elements an
automorphism of `y² = x³ - x` fixing an ordered basis of its `4`-torsion is the identity. -/
theorem autGroupToTorsionLinearEquiv_smul_eq_self_iff_of_natCard_eq_nine (hK : Nat.card K = 9)
    (α : ((curve (ZMod 3))⁄K).autGroup)
    (b : Module.Basis (Fin 2) (ZMod 4)
      (AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ))) :
    Hom.autGroupToTorsionLinearEquiv _ 4 α • b = b ↔ α = 1 := by
  refine ⟨fun h ↦ eq_one_of_forall_pointMap_eq_self_of_natCard_eq_nine hK α fun P ↦ ?_,
    fun h ↦ by rw [h, map_one, one_smul]⟩
  -- the automorphism of the torsion fixes the basis `b`, hence every point of `C₉[4] = C₉(K)`
  have hb : Hom.autGroupToTorsionLinearEquiv _ 4 α = LinearEquiv.refl _ _ :=
    b.ext' fun i ↦ by
      simpa [Module.Basis.smul_eq_map] using congrArg (· i) h
  have hP : P ∈ AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ) := by
    rw [torsionBy_four_eq_top_of_natCard_eq_nine hK]
    trivial
  have := congrArg (fun g ↦ ((g ⟨P, hP⟩ : AddSubgroup.torsionBy _ _) :
    ((curve (ZMod 3))⁄K).toAffine.Point)) hb
  rwa [LinearEquiv.refl_apply, Hom.coe_autGroupToTorsionLinearEquiv_apply] at this

/-- Over a field with `9` elements, the action of `Aut(C₉)` on `C₉[4]` is faithful. -/
theorem autGroupToTorsionLinearEquiv_injective_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Function.Injective (Hom.autGroupToTorsionLinearEquiv ((curve (ZMod 3))⁄K).toAffine 4) := by
  refine (injective_iff_map_eq_one _).2 fun α hα ↦ ?_
  obtain ⟨b⟩ := (Nat.card_pos_iff.1 (by
    rw [natCard_basis_torsionBy_four_of_natCard_eq_nine hK]; norm_num) :
      Nonempty (Module.Basis (Fin 2) (ZMod 4)
        (AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ))) ∧ _).1
  exact (autGroupToTorsionLinearEquiv_smul_eq_self_iff_of_natCard_eq_nine hK α b).1 (by
    rw [hα, one_smul])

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
    rw [(autGroupToTorsionLinearEquiv_smul_eq_self_iff_of_natCard_eq_nine hK α b).1 h,
      map_one] at hα
    exact Subtype.ext hα.symm
  have hcard := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree)
  have : CharP K 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have : Fintype K := Fintype.ofFinite K
  have haut : Nat.card ρ.range = 12 := by
    rw [Nat.card_congr (MonoidHom.ofInjective
      (autGroupToTorsionLinearEquiv_injective_of_natCard_eq_nine hK)).toEquiv.symm,
      baseChange_curve]
    refine card_autGroup_curve_of_char_three (FiniteField.isSquare_neg_one_iff_natCard.2 ?_)
    rw [hK]
    decide
  rw [Nat.card_prod, haut, natCard_basis_torsionBy_four_of_natCard_eq_nine hK] at hcard
  -- `MulAction.orbitRel.Quotient G X` is by definition the quotient `Quotient (orbitRel G X)`
  -- appearing in `MulAction.selfEquivOrbitsQuotientProd`
  change 96 = Nat.card (MulAction.orbitRel.Quotient _ _) * 12 at hcard
  omega

end TauCeti.CurveX3SubX
