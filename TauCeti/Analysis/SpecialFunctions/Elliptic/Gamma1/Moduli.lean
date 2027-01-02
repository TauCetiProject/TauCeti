/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Weight
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ExactOrder
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Basic

/-!
# The complex moduli of elliptic curves with a point of order `N`

Fix a positive level `N`. A point `z` of the upper half-plane gives the complex elliptic curve
`E_z = ℂ / (ℤ z + ℤ)`, in its Weierstrass model `y² = x³ - (g₂ / 4) x - g₃ / 4`
(`PeriodPair.weierstrassCurve`), together with
the point `P_z` of exact order `N` given by `1 / N`
(`UpperHalfPlane.pointedWeierstrassCurve`). This file proves that `z ↦ (E_z, P_z)` induces a
bijection from `Γ₁(N) \ ℍ` onto the isomorphism classes of pairs `(E, P)` of an elliptic curve
over `ℂ` and a point `P ∈ E(ℂ)` of exact order `N` (`TauCeti.gamma1QuotientEquivExactOrder`). An
isomorphism of such pairs is a change of variables of Weierstrass curves carrying one marked point
to the other, so the isomorphism classes are the orbits of the sub-action
`TauCeti.PointedWeierstrassCurve.exactOrder ℂ N`.

A choice of primitive `N`-th root of unity identifies points of exact order `N` with embeddings
`μ_N ↪ E[N]`, so this is also the complex moduli description of the `μ_N`-marked curves. It is the
input that identifies `Γ₁(N) \ ℍ` with the complex points of the modular curve `Y₁(N)`.

* **Surjectivity.** Every elliptic curve over `ℂ` is a change of variables of some `E_τ`
  (`WeierstrassCurve.exists_variableChange_smul_weierstrassCurve_periodPair_eq`), and its point
  of order `N` is then the image of `(m τ + n) / N` with `gcd(m, n)` prime to `N`. Such a pair is
  congruent modulo `N` to the bottom row of some `γ ∈ SL(2, ℤ)`
  (`Matrix.SpecialLinearGroup.exists_SL2_row_intCast_eq_iff`), and rescaling the lattice by
  `(c τ + d)⁻¹` carries `(E_τ, (m τ + n) / N)` to `(E_{γ τ}, 1 / N)`.
* **Injectivity.** A change of variables from `E_z` to `E_{z'}` is the rescaling by `(c z + d)⁻¹`
  for some `γ ∈ SL(2, ℤ)` with bottom row `(c, d)` and `γ z = z'`
  (`UpperHalfPlane.exists_smul_eq_and_eq_mk_of_variableChange_smul_eq`). The rescaling carries
  `(c z + d) / N` to `1 / N`. So it carries `1 / N` to `1 / N` exactly when the two agree modulo
  `ℤ z + ℤ`, that is, when `c ≡ 0` and `d ≡ 1 mod N`, or `γ ∈ Γ₁(N)`
  (`UpperHalfPlane.exists_mem_Gamma1_of_smul_pointedWeierstrassCurve_eq`).

At positive levels the bijection is natural. For `γ ∈ Γ₀(N)` with lower-right entry `d`, the point
`(c z + d) / N` is `d / N` modulo `ℤ z + ℤ`, so the class of `γ z` corresponds to
`(E_z, d • P_z)`: the diamond
operator `⟨d⟩` multiplies the marked point by `d`, that is, it precomposes the embedding
`μ_N ↪ E[N]` with multiplication by `d`. For `M ≠ 0`, the map `Γ₁(N M) \ ℍ → Γ₁(N) \ ℍ`
corresponds to multiplying the marked point by `M`, since `M / (N M) = 1 / N`: it restricts an
embedding `μ_{NM} ↪ E[NM]` to `μ_N`, using compatible primitive roots
`ζ_N = ζ_{NM}^M`, for example `ζ_k = exp(2πi/k)`.

## Main definitions

* `TauCeti.gamma1QuotientEquivExactOrder N`: the bijection from `Γ₁(N) \ ℍ` to the isomorphism
  classes of complex elliptic curves with a point of exact order `N`.

## Main results

* `UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`: rescaling by `(c z + d)⁻¹` carries `E_z`
  with the point of `(c z + d) / N` to `(E_{γ z}, P_{γ z})`.
* `UpperHalfPlane.mk_weierstrassPoint_denom_div_mem_exactOrder`: the point of `(c z + d) / N` on
  `E_z` has exact order `N`.
* `UpperHalfPlane.denom_div_notMem_lattice`: for `N ≠ 1`, `(c z + d) / N` is not a period.
* `UpperHalfPlane.exists_smul_mk_weierstrassPoint_div_eq`: `E_τ` with a point `(m τ + n) / N` of
  exact order `N` is isomorphic to `(E_{γ τ}, P_{γ τ})` for some `γ ∈ SL(2, ℤ)` with bottom row
  congruent to `(m, n)` modulo `N`.
* `UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq`: every complex elliptic curve with a
  point of exact order `N` is isomorphic to some `(E_z, P_z)`.
* `TauCeti.WeierstrassCurve.HasWeight.eq_zero_of_pointedWeierstrassCurve`: a rule of weight `k`
  which vanishes at all pairs `(E_z, P_z)` is zero.
* `UpperHalfPlane.smul_pointedWeierstrassCurve_of_mem_Gamma1`: for `γ ∈ Γ₁(N)`, rescaling by
  `(c z + d)⁻¹` carries `(E_z, P_z)` to `(E_{γ z}, P_{γ z})`.
* `UpperHalfPlane.exists_mem_Gamma1_of_smul_pointedWeierstrassCurve_eq`: every change of variables
  carrying `(E_z, P_z)` to `(E_{z'}, P_{z'})` is of this form, with `z' = γ z`.
* `UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq_iff`: `(E_z, P_z)` and `(E_{z'}, P_{z'})`
  are isomorphic exactly when `z' ∈ Γ₁(N) z`.
* `UpperHalfPlane.smul_mk_zsmul_weierstrassPoint_one_div`: for `γ ∈ Γ₀(N)` with lower-right
  entry `d`, rescaling by `(c z + d)⁻¹` carries `(E_z, d • P_z)` to `(E_{γ z}, P_{γ z})`.
* `TauCeti.gamma1QuotientEquivExactOrder_mk_smul`: for `γ ∈ Γ₀(N)` with lower-right entry `d`, the
  class of `γ z` corresponds to the class of `d • (E_z, P_z)`.
* `TauCeti.gamma1QuotientEquivExactOrder_smul`: the moduli bijection carries the diamond
  operator `⟨d⟩` to multiplication of the marked point by `d`.
* `TauCeti.gamma1QuotientEquivExactOrder_map_of_le`: the moduli bijection carries the map
  `Γ₁(N M) \ ℍ → Γ₁(N) \ ℍ` to multiplication of the marked point by `M`.

## Imported prerequisites

* `UpperHalfPlane.pointedWeierstrassCurve N z`, the curve `E_z` with the point given by `1 / N`,
  comes from `TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Pointed`, and
  `UpperHalfPlane.addOrderOf_weierstrassPoint_one_div`, stating that this point has exact
  order `N`, from its sibling `Gamma1.ExactOrder`.
* `PeriodPair.coprime_gcd_of_addOrderOf_weierstrassPoint_div`, stating that a division point
  `(m ω₁ + n ω₂) / N` of exact order `N` has `gcd(m, n)` prime to `N`, comes from
  `TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic`.
* `TauCeti.gamma1QuotientDiamond N`, the diamond action of `(ℤ/Nℤ)ˣ` on `Γ₁(N) \ X` for any
  `SL(2, ℤ)`-space `X`, comes from
  `TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond.Basic`.
* The map `PointedWeierstrassCurve.nsmulExactOrder` comes from
  `TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic`, and the action of
  `(ℤ/Nℤ)ˣ` on marked curves and on their isomorphism classes comes from its siblings
  `Pointed.Units` and `Pointed.Quotient`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, Theorem 1.5.1.
* J. S. Milne, *Modular Functions and Modular Forms*, Lemma 8.7.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace UpperHalfPlane

variable {N : ℕ}

variable (N) in
/-- **Rescaling by `(c z + d)⁻¹` gives `(E_{γ z}, P_{γ z})`**: the change of variables with
`u = (c z + d)⁻¹` carries `E_z` with the point of `(c z + d) / N` to `E_{γ z}` with the point of
`1 / N`. At `N = 0`, both marked points are zero by Lean’s division-by-zero convention. -/
theorem smul_mk_weierstrassPoint_denom_div (γ : SL(2, ℤ)) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (denom γ z / N)⟩ :
          PointedWeierstrassCurve ℂ) =
      (γ • z).pointedWeierstrassCurve N := by
  rw [PeriodPair.smul_mk_weierstrassPoint (lattice_periodPair_smul γ z),
    pointedWeierstrassCurve_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div,
    div_div_cancel_left₀ (denom_ne_zero γ z), one_div]

/-- The point of `(c z + d) / N` on `E_z` has exact order `N`. -/
theorem mk_weierstrassPoint_denom_div_mem_exactOrder [NeZero N] (γ : SL(2, ℤ)) (z : ℍ) :
    (⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (denom γ z / N)⟩ :
      PointedWeierstrassCurve ℂ) ∈ PointedWeierstrassCurve.exactOrder ℂ N := by
  rw [← SubMulAction.smul_mem_iff' _ (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ :
    VariableChange ℂ), smul_mk_weierstrassPoint_denom_div]
  exact pointedWeierstrassCurve_mem_exactOrder _

/-- For `N ≠ 1`, `(c z + d) / N` is not a period. -/
theorem denom_div_notMem_lattice [NeZero N] (hN : N ≠ 1) (γ : SL(2, ℤ)) (z : ℍ) :
    denom γ z / N ∉ z.periodPair.lattice := fun h ↦ hN <| by
  have hord := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp
    (mk_weierstrassPoint_denom_div_mem_exactOrder (N := N) γ z)).2
  simpa [PeriodPair.weierstrassPoint_of_mem _ h] using hord.symm

/-- If `m ≡ c` and `n ≡ d` modulo `N` for the bottom row `(c, d)` of `γ`, then `(m z + n) / N` is
`(c z + d) / N` modulo `ℤ z + ℤ`, so both give the same point of `E_z`. This specializes
`PeriodPair.weierstrassPoint_div_eq_of_intCast_eq` to the bottom row of `γ`. -/
private lemma weierstrassPoint_div_eq_weierstrassPoint_denom_div {γ : SL(2, ℤ)} {z : ℍ} {m n : ℤ}
    (hm : ((γ 1 0 : ℤ) : ZMod N) = m) (hn : ((γ 1 1 : ℤ) : ZMod N) = n) :
    z.periodPair.weierstrassPoint ((m * z + n) / N) =
      z.periodPair.weierstrassPoint (denom γ z / N) := by
  simpa only [periodPair_ω₁, periodPair_ω₂, mul_one, ModularGroup.denom_apply] using
    (z.periodPair.weierstrassPoint_div_eq_of_intCast_eq N hm hn).symm

/-- **Moving a division point of exact order `N` to `1 / N`.** If `(m τ + n) / N` gives a point of
exact order `N` of `E_τ`, then `(m, n)` is congruent modulo `N` to the bottom row `(c, d)` of some
`γ ∈ SL(2, ℤ)`, and rescaling by `(c τ + d)⁻¹` carries `E_τ` with this point to
`(E_{γ τ}, P_{γ τ})`. -/
theorem exists_smul_mk_weierstrassPoint_div_eq {τ : ℍ} {m n : ℤ}
    (h : addOrderOf (τ.periodPair.weierstrassPoint ((m * τ + n) / N)) = N) :
    ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod N) = m ∧ ((γ 1 1 : ℤ) : ZMod N) = n ∧
      (⟨(Units.mk0 _ (denom_ne_zero γ τ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
          (⟨τ.periodPair.weierstrassCurve, τ.periodPair.weierstrassPoint ((m * τ + n) / N)⟩ :
            PointedWeierstrassCurve ℂ) =
        (γ • τ).pointedWeierstrassCurve N := by
  have hcop : Nat.Coprime (Int.gcd m n) N :=
    τ.periodPair.coprime_gcd_of_addOrderOf_weierstrassPoint_div N <| by
      rwa [periodPair_ω₁, periodPair_ω₂, mul_one]
  obtain ⟨γ, hγ₀, hγ₁⟩ := (Matrix.SpecialLinearGroup.exists_SL2_row_intCast_eq_iff 1).mpr hcop
  refine ⟨γ, hγ₀, hγ₁, ?_⟩
  rw [weierstrassPoint_div_eq_weierstrassPoint_denom_div hγ₀ hγ₁,
    smul_mk_weierstrassPoint_denom_div]

/-- **Every complex elliptic curve with a point of exact order `N` is some `(E_z, P_z)`**: it is
isomorphic, by a change of variables, to `E_z` with the point given by `1 / N`. -/
theorem exists_smul_pointedWeierstrassCurve_eq [NeZero N] {X : PointedWeierstrassCurve ℂ}
    (hX : X ∈ PointedWeierstrassCurve.exactOrder ℂ N) :
    ∃ (z : ℍ) (C : VariableChange ℂ), C • z.pointedWeierstrassCurve N = X := by
  obtain ⟨hE, hN⟩ := (PointedWeierstrassCurve.mem_exactOrder_iff X).mp hX
  -- Move `X` onto the lattice curve `E_τ`, where its point is the image of some `w`.
  obtain ⟨τ, C, hC⟩ := X.curve.exists_variableChange_smul_weierstrassCurve_periodPair_eq
  obtain ⟨Q, hQ⟩ := PointedWeierstrassCurve.exists_eq_mk (X := C⁻¹ • X)
    (W := τ.periodPair.weierstrassCurve) (by rw [PointedWeierstrassCurve.smul_curve, ← hC,
      inv_smul_smul])
  have hQN : addOrderOf Q = N := by
    rw [← PointedWeierstrassCurve.addOrderOf_smul_point C⁻¹ X, hQ] at hN
    exact hN
  obtain ⟨w, rfl⟩ := τ.periodPair.weierstrassPoint_surjective Q
  -- `N w = m τ + n` is a period, so `w` is a division point.
  have hNw : (N : ℂ) * w ∈ τ.periodPair.lattice := by
    rw [← PeriodPair.weierstrassPoint_eq_zero_iff, ← PeriodPair.nsmul_weierstrassPoint, ← hQN,
      addOrderOf_nsmul_eq_zero]
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hNw
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
  have hN₀ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw : w = (m * τ + n) / N := by rw [hmn, mul_div_cancel_left₀ _ hN₀]
  rw [hw] at hQ hQN
  obtain ⟨γ, -, -, hγ⟩ := exists_smul_mk_weierstrassPoint_div_eq hQN
  refine ⟨γ • τ, (⟨(Units.mk0 _ (denom_ne_zero γ τ))⁻¹, 0, 0, 0⟩ * C⁻¹)⁻¹, ?_⟩
  rw [inv_smul_eq_iff, mul_smul, hQ, hγ]

/-- A weight-`k` rule on complex elliptic curves with a point of exact order `N` vanishes when its
values at the pairs `(E_z, P_z)` do. -/
theorem _root_.TauCeti.WeierstrassCurve.HasWeight.eq_zero_of_pointedWeierstrassCurve [NeZero N]
    {k : ℤ} {s : PointedWeierstrassCurve.exactOrder ℂ N → ℂ}
    (hs : TauCeti.WeierstrassCurve.HasWeight k s)
    (h : ∀ z : ℍ, s ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ = 0) :
    s = 0 := by
  ext X
  obtain ⟨z, C, hC⟩ := exists_smul_pointedWeierstrassCurve_eq X.property
  obtain rfl : C • ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ = X :=
    Subtype.ext hC
  rw [hs.apply_smul, h, mul_zero, Pi.zero_apply]

/-- **`Γ₁(N)`-equivalent pairs `(E_z, P_z)` are isomorphic**: for `γ ∈ Γ₁(N)`, `1 / N` is
`(c z + d) / N` modulo `ℤ z + ℤ`, so rescaling by `(c z + d)⁻¹` carries `(E_z, P_z)` to
`(E_{γ z}, P_{γ z})` (`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`). -/
theorem smul_pointedWeierstrassCurve_of_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z.pointedWeierstrassCurve N = (γ • z).pointedWeierstrassCurve N := by
  obtain ⟨-, h₁, h₀⟩ := (Gamma1_mem N γ).mp hγ
  have hD : z.periodPair.weierstrassPoint (1 / N) =
      z.periodPair.weierstrassPoint (denom γ z / N) := by
    simpa using weierstrassPoint_div_eq_weierstrassPoint_denom_div (z := z) (m := 0) (n := 1)
      (by simpa using h₀) (by simpa using h₁)
  rw [pointedWeierstrassCurve_def z, hD, smul_mk_weierstrassPoint_denom_div]

/-- **Isomorphisms between the pairs `(E_z, P_z)` come from `Γ₁(N)`**: a change of variables
carrying `(E_z, P_z)` to `(E_{z'}, P_{z'})` is the rescaling by `(c z + d)⁻¹` for some `γ ∈ Γ₁(N)`
with bottom row `(c, d)` and `γ z = z'`. This is the converse of
`UpperHalfPlane.smul_pointedWeierstrassCurve_of_mem_Gamma1`. -/
theorem exists_mem_Gamma1_of_smul_pointedWeierstrassCurve_eq [NeZero N] {z z' : ℍ}
    {C : VariableChange ℂ}
    (hC : C • z.pointedWeierstrassCurve N = z'.pointedWeierstrassCurve N) :
    ∃ γ ∈ Gamma1 N, γ • z = z' ∧ C = ⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ := by
  -- On the underlying curves, `C` is the rescaling by `(c z + d)⁻¹` for some `γ ∈ SL(2, ℤ)`.
  obtain ⟨γ, rfl, hCγ⟩ := exists_smul_eq_and_eq_mk_of_variableChange_smul_eq (by
    simpa only [PointedWeierstrassCurve.smul_curve, pointedWeierstrassCurve_curve] using
      congrArg PointedWeierstrassCurve.curve hC)
  -- So `1 / N` and `(c z + d) / N` give the same point of `E_z`, hence `c ≡ 0` and `d ≡ 1 mod N`.
  rw [hCγ, ← smul_mk_weierstrassPoint_denom_div, smul_left_cancel_iff, pointedWeierstrassCurve_def,
    PointedWeierstrassCurve.mk_inj] at hC
  have h := z.periodPair.weierstrassPoint_div_eq_weierstrassPoint_div_iff (N := N)
    (m := 0) (n := 1) (m' := γ 1 0) (n' := γ 1 1)
  simp only [Int.cast_one, Int.cast_zero, periodPair_ω₁, periodPair_ω₂, zero_mul, mul_one,
    zero_add, ← ModularGroup.denom_apply] at h
  obtain ⟨h₀, h₁⟩ := h.mp hC
  exact ⟨γ, mem_Gamma1_iff.mpr ⟨Gamma0_mem.mpr h₀.symm, h₁.symm⟩, rfl, hCγ⟩

/-- **Isomorphic pairs `(E_z, P_z)` are `Γ₁(N)`-equivalent**: `(E_z, P_z)` and `(E_{z'}, P_{z'})`
are isomorphic by a change of variables exactly when `z' = γ z` for some `γ ∈ Γ₁(N)`. -/
theorem exists_smul_pointedWeierstrassCurve_eq_iff [NeZero N] {z z' : ℍ} :
    (∃ C : VariableChange ℂ, C • z.pointedWeierstrassCurve N = z'.pointedWeierstrassCurve N) ↔
      ∃ γ ∈ Gamma1 N, γ • z = z' := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨γ, hγ, hz, -⟩ := exists_mem_Gamma1_of_smul_pointedWeierstrassCurve_eq hC
    exact ⟨γ, hγ, hz⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, smul_pointedWeierstrassCurve_of_mem_Gamma1 hγ z⟩

/-- For `γ ∈ Γ₀(N)`, the points of `d / N` and `(c z + d) / N` agree since `N ∣ c`. -/
theorem zsmul_weierstrassPoint_one_div {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (z : ℍ) :
    γ 1 1 • z.periodPair.weierstrassPoint (1 / N) =
      z.periodPair.weierstrassPoint (denom γ z / N) := calc
    _ = z.periodPair.weierstrassPoint (((0 : ℤ) * z + γ 1 1) / N) := by
      rw [PeriodPair.zsmul_weierstrassPoint]
      congr 1
      push_cast
      ring
    _ = _ := weierstrassPoint_div_eq_weierstrassPoint_denom_div
      (by simpa using Gamma0_mem.mp hγ) rfl

variable (N) in
/-- **Diamond operators on `(E_z, P_z)`**: for `γ ∈ Γ₀(N)` with lower-right entry `d`, rescaling
by `(c z + d)⁻¹` carries `E_z` with the point `d • P_z` to `(E_{γ z}, P_{γ z})`. Indeed
`(c z + d) / N` is `d / N` modulo `ℤ z + ℤ`, since `N ∣ c`. This is the diamond
interpretation for `N > 0`; at `N = 0`, both points are zero by Lean’s division-by-zero
convention. -/
theorem smul_mk_zsmul_weierstrassPoint_one_div {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨z.periodPair.weierstrassCurve, γ 1 1 • z.periodPair.weierstrassPoint (1 / N)⟩ :
          PointedWeierstrassCurve ℂ) =
      (γ • z).pointedWeierstrassCurve N := by
  rw [zsmul_weierstrassPoint_one_div hγ, smul_mk_weierstrassPoint_denom_div]

variable (N) in
/-- Lowering the level of `(E_z, 1 / (N M))` to `N` gives `(E_z, 1 / N)`. -/
@[simp]
theorem nsmulExactOrder_pointedWeierstrassCurve [NeZero N] (M : ℕ) [NeZero M] (z : ℍ) :
    PointedWeierstrassCurve.nsmulExactOrder N M
        ⟨z.pointedWeierstrassCurve (N * M), z.pointedWeierstrassCurve_mem_exactOrder⟩ =
      ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ := by
  refine Subtype.ext ?_
  rw [PointedWeierstrassCurve.val_nsmulExactOrder_apply]
  -- As in `units_smul_pointedWeierstrassCurve`, reduce the projections out of the subtype
  -- `⟨z.pointedWeierstrassCurve (N * M), _⟩` so that its defining equation can be rewritten.
  change (⟨(z.pointedWeierstrassCurve (N * M)).curve,
    M • (z.pointedWeierstrassCurve (N * M)).point⟩ : PointedWeierstrassCurve ℂ) =
      z.pointedWeierstrassCurve N
  rw [pointedWeierstrassCurve_def, pointedWeierstrassCurve_def, PointedWeierstrassCurve.mk_inj,
    PeriodPair.nsmul_weierstrassPoint]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M)]

/-- The diamond of a matrix in `Γ₀(N)` replaces the standard point by `(c z + d) / N`. -/
theorem units_smul_pointedWeierstrassCurve [NeZero N] (z : ℍ) (γ : Gamma0 N) :
    (Gamma0Map N).toHomUnits γ •
        (⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ :
          PointedWeierstrassCurve.exactOrder ℂ N) =
      ⟨_, mk_weierstrassPoint_denom_div_mem_exactOrder (γ : SL(2, ℤ)) z⟩ := by
  apply Subtype.ext
  rw [PointedWeierstrassCurve.val_units_smul_of_intCast_eq
    (n := (γ : SL(2, ℤ)) 1 1) _ _ (by rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply])]
  -- The goal still projects out of the subtype `⟨z.pointedWeierstrassCurve N, _⟩`, whose
  -- membership proof mentions `z.pointedWeierstrassCurve N`, so rewriting with its defining
  -- equation would give an ill-typed motive. `change` reduces these projections first.
  change (⟨(z.pointedWeierstrassCurve N).curve,
    (γ : SL(2, ℤ)) 1 1 • (z.pointedWeierstrassCurve N).point⟩ : PointedWeierstrassCurve ℂ) = _
  rw [pointedWeierstrassCurve_def, zsmul_weierstrassPoint_one_div γ.property]

end UpperHalfPlane

namespace TauCeti

variable (N : ℕ)

variable [NeZero N]

/-- **The moduli bijection for `Γ₁(N)`**: `z ↦ (E_z, P_z)`, the curve `ℂ / (ℤ z + ℤ)` with the
point given by `1 / N`, induces a bijection from `Γ₁(N) \ ℍ` onto the isomorphism classes of
complex elliptic curves with a point of exact order `N`. -/
noncomputable def gamma1QuotientEquivExactOrder :
    MulAction.orbitRel.Quotient (Gamma1 N) ℍ ≃
      MulAction.orbitRel.Quotient (VariableChange ℂ) (PointedWeierstrassCurve.exactOrder ℂ N) :=
  MulAction.orbitRelQuotientEquivOfIff
    (fun z ↦ ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩)
    (fun z z' ↦ by
      simpa only [Subtype.ext_iff, SubMulAction.val_smul, Subtype.exists, Subgroup.mk_smul,
        exists_prop] using
          UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq_iff (z := z) (z' := z'))
    fun X ↦ by
      obtain ⟨z, C, hC⟩ := UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq X.property
      exact ⟨z, C, Subtype.ext hC⟩

@[simp]
theorem gamma1QuotientEquivExactOrder_mk (z : ℍ) :
    gamma1QuotientEquivExactOrder N ⟦z⟧ =
      ⟦⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩⟧ :=
  MulAction.orbitRelQuotientEquivOfIff_mk _ _ _ z

/-- **The moduli bijection commutes with the diamond operators**: for `γ ∈ Γ₀(N)` with
lower-right entry `d`, the class of `γ z` corresponds to `(E_z, d • P_z)`. In terms of the
embeddings `α : μ_N ↪ E[N]`, the diamond operator `⟨d⟩` precomposes `α` with multiplication by
`d` on `μ_N`. -/
@[simp↓]
theorem gamma1QuotientEquivExactOrder_mk_smul (γ : Gamma0 N) (z : ℍ) :
    gamma1QuotientEquivExactOrder N ⟦(γ : SL(2, ℤ)) • z⟧ =
      ⟦(Gamma0Map N).toHomUnits γ •
        ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩⟧ := by
  rw [gamma1QuotientEquivExactOrder_mk]
  refine Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨⟨(Units.mk0 _ (denom_ne_zero (γ : SL(2, ℤ)) z))⁻¹, 0, 0, 0⟩, Subtype.ext ?_⟩))
  rw [SubMulAction.val_smul, z.units_smul_pointedWeierstrassCurve γ]
  exact smul_mk_weierstrassPoint_denom_div N γ z

/-- The moduli bijection is equivariant for diamonds on arbitrary quotient classes. Over ℂ
with a chosen primitive `N`-th root, this is precomposition of the μ-marking by the unit. -/
@[simp↓]
theorem gamma1QuotientEquivExactOrder_smul (d : (ZMod N)ˣ)
    (q : MulAction.orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientEquivExactOrder N (d • q) = d • gamma1QuotientEquivExactOrder N q := by
  obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  induction q using Quotient.inductionOn with
  | h z =>
    rw [units_smul_gamma1Quotient_mk, gamma1QuotientEquivExactOrder_mk_smul,
      gamma1QuotientEquivExactOrder_mk, PointedWeierstrassCurve.units_smul_quotient_mk]

/-- **The moduli bijection is natural in the level**: for `M ≠ 0`, the map
`Γ₁(N M) \ ℍ → Γ₁(N) \ ℍ` induced by `Γ₁(N M) ≤ Γ₁(N)` corresponds to multiplying the point of
exact order `N M` by `M`. In terms of the embeddings `α : μ_{NM} ↪ E[NM]`, it restricts `α` to
`μ_N`, forgetting the auxiliary marking, using compatible primitive roots
`ζ_N = ζ_{NM}^M` (for example `ζ_k = exp(2πi/k)`). -/
@[simp↓]
theorem gamma1QuotientEquivExactOrder_map_of_le (M : ℕ) [NeZero M]
    (q : MulAction.orbitRel.Quotient (Gamma1 (N * M)) ℍ) :
    gamma1QuotientEquivExactOrder N (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le
        (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N M))) q) =
      (PointedWeierstrassCurve.nsmulExactOrder N M).orbitRelQuotientMap
        (gamma1QuotientEquivExactOrder (N * M) q) := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Setoid.map_of_le_mk, gamma1QuotientEquivExactOrder_mk, gamma1QuotientEquivExactOrder_mk,
      MulActionHom.orbitRelQuotientMap_mk]
    exact congrArg _ (z.nsmulExactOrder_pointedWeierstrassCurve N M).symm

end TauCeti
