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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Level-four structures on `y² = x³ - x` over `𝔽₉`

Let `C₉` be the supersingular curve `y² = x³ - x` over a field `K` with nine elements. Its
`3`-power Frobenius `π` satisfies `π² = a₃ π - 3 = -3`, as the trace of Frobenius of
`y² = x³ - x` over `𝔽₃` is `a₃ = 0`. On points over `K` the map `π²` raises coordinates to the
ninth power, which is the identity, so every point `P ∈ C₉(K)` satisfies `P = -3 P`, that is
`4 P = 0`. As `C₉(K)` has `9 + 1 - a₉ = 16` points, it is a group of order `16` killed by `4` whose
`2`-torsion has at most four points, hence `C₉(K) ≃ (ℤ/4)²`. In particular the whole
geometric `4`-torsion of `C₉` is already defined over `K`: for every field `L` over `K`, the
`4`-torsion of `C₉(L)` is the image of `C₉(K)`.

So the ordered bases of `C₉[4]`, the level-four structures on `C₉`, are the `|GL₂(ℤ/4)| = 96`
bases of `C₉(K)`. The twelve automorphisms of `C₉` act freely on them. An automorphism
`(u, r, s, t)` fixing all of `C₉(K)` fixes `(0, 0)` and `(1, 0)`, so `r = s = t = 0` and `u² = 1`,
and it fixes a point `(x, y)` with `y ≠ 0`, of which there are some since only four points of
`C₉(K)` are killed by `2`; so `u³ = 1` and `u = 1`. Hence the bases form `96 / 12 = 8` free
orbits under `Aut(C₉)`.

In the moduli scheme of elliptic curves with full level-four structure in characteristic `3`,
these eight orbits are the supersingular geometric points (Goerss–Henn–Mahowald–Rezk, §1). There
the stabilizer of one of them is identified with the group `TauCeti.CurveX3SubX.G₂₄` of
semilinear automorphisms of `C₉`, whose homotopy fixed points on the Morava `E`-theory of
`(𝔽₉, Ê_{C₉})` give the `K(2)`-localization of topological modular forms at the prime `3`. That
moduli scheme is not used here.

## Main results

* `TauCeti.CurveX3SubX.natCard_point_baseChange_of_natCard_eq_nine`: `#C₉(K) = 16`.
* `TauCeti.CurveX3SubX.four_smul_eq_zero_of_natCard_eq_nine`: every point of `C₉(K)` is killed
  by `4`.
* `TauCeti.CurveX3SubX.nonempty_point_addEquiv_of_natCard_eq_nine`: `C₉(K) ≃ (ℤ/4)²`.
* `TauCeti.CurveX3SubX.torsionBaseChange_bijective_of_natCard_eq_nine`: for every field `L` over
  `K`, the `4`-torsion of `C₉(K)` maps bijectively onto that of `C₉(L)`.
* `TauCeti.CurveX3SubX.natCard_basis_torsionBy_four_of_natCard_eq_nine`: `C₉[4]` has `96` ordered
  bases.
* `TauCeti.CurveX3SubX.autGroupToTorsionLinearEquiv_smul_eq_iff_of_natCard_eq_nine`: `Aut(C₉)` acts
  freely on them.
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

/-- **`y² = x³ - x` has `16` points over a field with `9` elements**: its trace of Frobenius over
`𝔽₉` is `a₉ = -6`, so it has `9 + 1 + 6` points. -/
theorem natCard_point_baseChange_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nat.card ((curve (ZMod 3))⁄K).toAffine.Point = 16 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have h := frobeniusTrace_eq_card_point ((curve (ZMod 3))⁄K)
  rw [WorkedExamples.frobeniusTrace_baseChange_curveX3SubX K hK, hK] at h
  omega

variable [DecidableEq K]

/-- **Every point of `y² = x³ - x` over a field with `9` elements is killed by `4`**: the
`3`-power Frobenius `π` satisfies `π² = -3`, and `π²` fixes the points over `𝔽₉`. -/
theorem four_smul_eq_zero_of_natCard_eq_nine (hK : Nat.card K = 9)
    (P : ((curve (ZMod 3))⁄K).toAffine.Point) : 4 • P = 0 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have : Fintype K := Fintype.ofFinite K
  -- `π (π P) = a₃ • π P - 3 • P` with `a₃ = 0`, and `π ∘ π` is the ninth power map
  have h := map_frobeniusAlgHom_map_frobeniusAlgHom (curve (ZMod 3)).toAffine P
  rw [WorkedExamples.frobeniusTrace_curveX3SubX, zero_smul, zero_sub, Nat.card_zmod,
    Affine.Point.map_map] at h
  have hid : (FiniteField.frobeniusAlgHom (ZMod 3) K).comp
      (FiniteField.frobeniusAlgHom (ZMod 3) K) = AlgHom.id (ZMod 3) K := by
    ext x
    have hx : x ^ Fintype.card K = x := FiniteField.pow_card x
    rw [Fintype.card_eq_nat_card, hK] at hx
    simp [← pow_mul, hx]
  have hP : Affine.Point.map (W' := curve (ZMod 3)) (AlgHom.id (ZMod 3) K) P = P := by
    cases P <;> rfl
  rw [hid, hP] at h
  rw [show (4 : ℕ) = 1 + 3 from rfl, add_nsmul, one_nsmul]
  nth_rewrite 1 [h]
  exact neg_add_cancel _

/-- **The `4`-torsion of `y² = x³ - x` over a field with `9` elements is everything.** -/
theorem torsionBy_four_eq_top_of_natCard_eq_nine (hK : Nat.card K = 9) :
    AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((4 : ℕ) : ℤ) = ⊤ :=
  eq_top_iff.2 fun P _ ↦
    AddSubgroup.torsionBy.nsmul_iff.2 (four_smul_eq_zero_of_natCard_eq_nine hK P)

/-- Over a field with `9` elements, exactly four points of `y² = x³ - x` are killed by `2`: the
doubling map of the group `C₉(K)` of order `16` has kernel `C₉(K)[2]` and image inside
`C₉(K)[2]`, as `4` kills `C₉(K)`, and an elliptic curve has at most four points killed by `2`. -/
private theorem natCard_torsionBy_two_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nat.card (AddSubgroup.torsionBy ((curve (ZMod 3))⁄K).toAffine.Point ((2 : ℕ) : ℤ)) = 4 := by
  set G := ((curve (ZMod 3))⁄K).toAffine.Point
  have hle : Nat.card (AddSubgroup.torsionBy G ((2 : ℕ) : ℤ)) ≤ 4 := by
    simpa using ((curve (ZMod 3))⁄K).natCard_torsionBy_le_natAbs_sq (n := 2) two_ne_zero
  let φ : G →+ G := nsmulAddMonoidHom 2
  have hker : φ.ker = AddSubgroup.torsionBy G ((2 : ℕ) : ℤ) := by
    ext P
    rw [AddMonoidHom.mem_ker, AddSubgroup.torsionBy.nsmul_iff]
    rfl
  have hrange : φ.range ≤ AddSubgroup.torsionBy G ((2 : ℕ) : ℤ) := by
    rintro _ ⟨P, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmulAddMonoidHom_apply, ← mul_nsmul]
    exact four_smul_eq_zero_of_natCard_eq_nine hK P
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [natCard_point_baseChange_of_natCard_eq_nine hK]; norm_num)
  have hcard := AddSubgroup.card_ker_mul_card_range φ
  rw [hker, natCard_point_baseChange_of_natCard_eq_nine hK] at hcard
  have := AddSubgroup.card_le_of_le hrange
  nlinarith

/-- **`C₉(𝔽₉) ≃ (ℤ/4)²`**: the points of `y² = x³ - x` over a field with `9` elements form a
group isomorphic to `ℤ/4 × ℤ/4`. -/
theorem nonempty_point_addEquiv_of_natCard_eq_nine (hK : Nat.card K = 9) :
    Nonempty (((curve (ZMod 3))⁄K).toAffine.Point ≃+ ZMod 4 × ZMod 4) := by
  set G := ((curve (ZMod 3))⁄K).toAffine.Point
  have htop := torsionBy_four_eq_top_of_natCard_eq_nine hK
  obtain ⟨e⟩ := (AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff (G := G) (n := 4)
    (r := 2) four_ne_zero).2 fun d hd ↦ by
      have hd : d ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, four_ne_zero⟩
      rw [show Nat.divisors 4 = {1, 2, 4} by decide] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · simp [AddSubgroup.torsionBy, Submodule.torsionBy_one]
      · exact natCard_torsionBy_two_of_natCard_eq_nine hK
      · rw [htop, AddSubgroup.card_top, natCard_point_baseChange_of_natCard_eq_nine hK]
        norm_num
  exact ⟨((AddEquiv.addSubgroupCongr htop).trans AddSubgroup.topEquiv).symm.trans
    (e.trans (LinearEquiv.finTwoArrow ℕ (ZMod 4)).toAddEquiv)⟩

/-- **The geometric `4`-torsion of `y² = x³ - x` is defined over `𝔽₉`**: for a field `K` with `9`
elements and any field `L` over `K`, the points of order dividing `4` over `K` map bijectively onto
those over `L`. -/
theorem torsionBaseChange_bijective_of_natCard_eq_nine (hK : Nat.card K = 9) {L : Type*}
    [Field L] [DecidableEq L] [Algebra (ZMod 3) L] (ψ : K →ₐ[ZMod 3] L) :
    Function.Bijective ((curve (ZMod 3)).torsionBaseChange ψ ((4 : ℕ) : ℤ)) := by
  have : CharP K 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  refine (curve (ZMod 3)).torsionBaseChange_bijective_of_natCard ψ ?_ ?_
  · rw [Int.cast_natCast, show (4 : ℕ) = 3 + 1 from rfl, Nat.cast_add, CharP.cast_eq_zero,
      zero_add, Nat.cast_one]
    exact one_ne_zero
  · rw [torsionBy_four_eq_top_of_natCard_eq_nine hK, AddSubgroup.card_top,
      natCard_point_baseChange_of_natCard_eq_nine hK]
    rfl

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
  -- the ordered bases of `M` are the images of `b₀` under the linear automorphisms of `M`
  let f : (M ≃ₗ[ZMod 4] M) ≃ Module.Basis (Fin 2) (ZMod 4) M :=
    { toFun g := b₀.map g
      invFun b := b₀.equiv b (Equiv.refl _)
      left_inv g := b₀.ext' fun i ↦ by simp
      right_inv b := by ext i; simp }
  rw [← Nat.card_congr f,
    ← Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 4) M).toEquiv,
    ← Nat.card_congr (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b₀).toMulEquiv).symm.toEquiv,
    ← Matrix.card_SL_mul_card_units, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]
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
  have h2 := natCard_torsionBy_two_of_natCard_eq_nine hK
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
theorem autGroupToTorsionLinearEquiv_smul_eq_iff_of_natCard_eq_nine (hK : Nat.card K = 9)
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
  exact (autGroupToTorsionLinearEquiv_smul_eq_iff_of_natCard_eq_nine hK α b).1 (by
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
    rw [(autGroupToTorsionLinearEquiv_smul_eq_iff_of_natCard_eq_nine hK α b).1 h, map_one] at hα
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
