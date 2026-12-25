/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.WeilPairing
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The complex moduli of elliptic curves with a full level-`N` structure

Fix a positive level `N` and put `ζ_N = exp(2π i / N)`. A point `z` of the upper half-plane gives
the complex elliptic curve `E_z = ℂ / (ℤ z + ℤ)`, in its Weierstrass model, together with the
ordered pair of `N`-torsion points given by `z / N` and `1 / N`
(`UpperHalfPlane.framedWeierstrassCurve`). The Weil pairing of this frame is `ζ_N`
(`UpperHalfPlane.weilPairing_periodPair_standard`). This file proves that `z ↦ (E_z, z / N, 1 / N)`
induces a bijection from `Γ(N) \ ℍ` onto the isomorphism classes of triples `(E, P, Q)` of an
elliptic curve over `ℂ` and two `N`-torsion points of Weil pairing `ζ_N`
(`TauCeti.gammaQuotientEquivWeilPairingEq`). An isomorphism of such triples is a change of
variables of Weierstrass curves carrying the frames to each other, so the isomorphism classes are
the orbits of the sub-action `TauCeti.FramedWeierstrassCurve.weilPairingEq ℂ N _ ζ_N`. This is the
point bijection `Γ(N) \ ℍ ≃ Y(N, ζ_N)(ℂ)` of the full-level open modular uniformization.

* **Surjectivity.** Every elliptic curve over `ℂ` is a change of variables of some `E_τ`
  (`WeierstrassCurve.exists_variableChange_smul_weierstrassCurve_periodPair_eq`). Its two torsion
  points are then the images of `(a τ + b) / N` and `(c τ + d) / N`. The Weil pairing is unchanged
  by the change of variables (`WeierstrassCurve.VariableChange.weilPairing_smul`), and it is
  `ζ_N` exactly when `a d - b c ≡ 1 mod N` (`UpperHalfPlane.weilPairing_periodPair_eq_exp_iff`).
  So the matrix `(a, b; c, d)` lifts to some `γ ∈ SL(2, ℤ)`
  (`Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`,
  `UpperHalfPlane.exists_eq_weierstrassPoint_of_weilPairing_eq`). Rescaling the lattice by
  `(c τ + d)⁻¹` carries `E_τ` with this frame to `(E_{γ τ}, γ τ / N, 1 / N)`.
* **Injectivity.** A change of variables between lattice curves is a rescaling `u` of the lattices,
  and `ℤ z' + ℤ = u (ℤ z + ℤ)` comes from `σ ∈ SL(2, ℤ)` with `σ z' = z` and `u = c z' + d`. The
  rescaling carries `z / N` to `u z / N = (a z' + b) / N` and `1 / N` to `(c z' + d) / N`. These
  are `z' / N` and `1 / N` modulo `ℤ z' + ℤ` exactly when `σ ≡ 1 mod N`, that is, when
  `σ ∈ Γ(N)`.

Retaining the second point of the frame recovers the marked curve `(E_z, 1 / N)` of the `Γ₁(N)`
moduli bijection (`UpperHalfPlane.toPointedSnd_framedWeierstrassCurve`). Hence the two bijections
are compatible: the map `Γ(N) \ ℍ → Γ₁(N) \ ℍ` corresponds to forgetting the first point
(`TauCeti.gamma1QuotientEquivExactOrder_map_gammaQuotient`).

## Main definitions

* `UpperHalfPlane.framedWeierstrassCurve N z`: the curve `E_z` with the frame `(z / N, 1 / N)`.
* `TauCeti.gammaQuotientEquivWeilPairingEq N`: the bijection from `Γ(N) \ ℍ` to the isomorphism
  classes of complex elliptic curves with a pair of `N`-torsion points of Weil pairing `ζ_N`.

## Main results

* `UpperHalfPlane.framedWeierstrassCurve_mem_weilPairingEq`: the frame `(z / N, 1 / N)` has Weil
  pairing `ζ_N`.
* `UpperHalfPlane.smul_mk_weierstrassPoint_num_div_denom_div`: rescaling by `(c z + d)⁻¹` carries
  `E_z` with the frame `((a z + b) / N, (c z + d) / N)` to `E_{γ z}` with its standard frame.
* `UpperHalfPlane.exists_eq_weierstrassPoint_of_weilPairing_eq`: two `N`-torsion points of `E_τ`
  with Weil pairing `ζ_N` are the points of `(a τ + b) / N` and `(c τ + d) / N` for some
  `γ ∈ SL(2, ℤ)`.
* `UpperHalfPlane.exists_smul_framedWeierstrassCurve_eq`: every complex elliptic curve with a pair
  of `N`-torsion points of Weil pairing `ζ_N` is isomorphic to some `(E_z, z / N, 1 / N)`.
* `UpperHalfPlane.exists_smul_framedWeierstrassCurve_eq_iff`: `(E_z, z / N, 1 / N)` and
  `(E_{z'}, z' / N, 1 / N)` are isomorphic exactly when `z' ∈ Γ(N) z`.
* `TauCeti.gamma1QuotientEquivExactOrder_map_gammaQuotient`: the moduli bijections for `Γ(N)` and
  `Γ₁(N)` are compatible with `Γ(N) ≤ Γ₁(N)` and with forgetting the first point of the frame.

## Imported prerequisites

* `TauCeti.FramedWeierstrassCurve.weilPairingEq`, the sub-action of frames with prescribed Weil
  pairing, and `TauCeti.FramedWeierstrassCurve.sndExactOrder`, retaining the second point, come
  from `TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange`.
* `UpperHalfPlane.smul_mk_weierstrassPoint_denom_div` and `TauCeti.gamma1QuotientEquivExactOrder`
  come from `TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, Theorem 1.5.1.
* J. S. Milne, *Modular Functions and Modular Forms*, Lemma 8.7.
* B. Conrad, *Modular curves and their analytic families*, Proposition 7.16.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup TauCeti TauCeti.Isogeny
open scoped Real MatrixGroups

namespace UpperHalfPlane

variable {N : ℕ}

variable (N) in
/-- The complex elliptic curve `E_z = ℂ / (ℤ z + ℤ)`, in its Weierstrass model
`y² = x³ - (g₂ / 4) x - g₃ / 4`, with the ordered pair of points given by `z / N` and `1 / N`. For
`N ≠ 0` these are `N`-torsion points of Weil pairing `exp(2π i / N)`
(`UpperHalfPlane.framedWeierstrassCurve_mem_weilPairingEq`). -/
noncomputable def framedWeierstrassCurve (z : ℍ) : FramedWeierstrassCurve ℂ :=
  ⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (z / N),
    z.periodPair.weierstrassPoint (1 / N)⟩

/-- The defining equation of `UpperHalfPlane.framedWeierstrassCurve`. -/
theorem framedWeierstrassCurve_def (z : ℍ) :
    z.framedWeierstrassCurve N =
      ⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (z / N),
        z.periodPair.weierstrassPoint (1 / N)⟩ :=
  (rfl)

@[simp]
theorem framedWeierstrassCurve_curve (z : ℍ) :
    (z.framedWeierstrassCurve N).curve = z.periodPair.weierstrassCurve :=
  (rfl)

/-- Retaining the second point of `(E_z, z / N, 1 / N)` gives the marked curve `(E_z, 1 / N)` of
the `Γ₁(N)` moduli problem. -/
@[simp]
theorem toPointedSnd_framedWeierstrassCurve (z : ℍ) :
    (z.framedWeierstrassCurve N).toPointedSnd = z.pointedWeierstrassCurve N := by
  rw [framedWeierstrassCurve_def, FramedWeierstrassCurve.toPointedSnd_mk,
    pointedWeierstrassCurve_def]

/-- The curve `E_z` with the frame `(z / N, 1 / N)`, written with the torsion coordinates of the
lattice `ℤ z + ℤ`. -/
theorem framedWeierstrassCurve_eq_mk_torsionEquivCoordinates_symm [NeZero N] (z : ℍ) :
    z.framedWeierstrassCurve N =
      ⟨z.periodPair.weierstrassCurve, (z.periodPair.torsionEquivCoordinates N).symm ![1, 0],
        (z.periodPair.torsionEquivCoordinates N).symm ![0, 1]⟩ := by
  have h₁ := z.periodPair.coe_torsionEquivCoordinates_symm_intCast N 1 0
  have h₂ := z.periodPair.coe_torsionEquivCoordinates_symm_intCast N 0 1
  simp only [Int.cast_one, Int.cast_zero, periodPair_ω₁, periodPair_ω₂, one_mul, zero_mul,
    mul_one, add_zero, zero_add] at h₁ h₂
  rw [framedWeierstrassCurve_def, FramedWeierstrassCurve.mk_inj, h₁, h₂]
  exact ⟨rfl, rfl⟩

variable (N) in
/-- **The standard frame has Weil pairing `ζ_N`**: the points of `z / N` and `1 / N` are
`N`-torsion points of `E_z` with Weil pairing `exp(2π i / N)`. -/
theorem framedWeierstrassCurve_mem_weilPairingEq [NeZero N] (z : ℍ) :
    z.framedWeierstrassCurve N ∈
      FramedWeierstrassCurve.weilPairingEq ℂ N (NeZero.ne _) (cexp (2 * π * I / N)) := by
  rw [framedWeierstrassCurve_eq_mk_torsionEquivCoordinates_symm,
    FramedWeierstrassCurve.mk_mem_weilPairingEq_iff]
  exact z.weilPairing_periodPair_standard N

variable (N) in
/-- **Rescaling by `(c z + d)⁻¹` gives the standard frame of `E_{γ z}`**: the change of variables
with `u = (c z + d)⁻¹` carries `E_z` with the frame `((a z + b) / N, (c z + d) / N)` to `E_{γ z}`
with the frame `(γ z / N, 1 / N)`. -/
theorem smul_mk_weierstrassPoint_num_div_denom_div (γ : SL(2, ℤ)) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨z.periodPair.weierstrassCurve,
          z.periodPair.weierstrassPoint ((γ 0 0 * z + γ 0 1) / N),
          z.periodPair.weierstrassPoint (denom γ z / N)⟩ : FramedWeierstrassCurve ℂ) =
      (γ • z).framedWeierstrassCurve N := by
  refine FramedWeierstrassCurve.ext_toPointed ?_ ?_
  · rw [FramedWeierstrassCurve.toPointedFst_smul, FramedWeierstrassCurve.toPointedFst_mk,
      PeriodPair.smul_mk_weierstrassPoint (lattice_periodPair_smul γ z), framedWeierstrassCurve_def,
      FramedWeierstrassCurve.toPointedFst_mk, PointedWeierstrassCurve.mk_inj,
      Units.val_inv_eq_inv_val, Units.val_mk0, coe_specialLinearGroup_apply]
    congr 1
    simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast, ModularGroup.denom_apply]
    ring
  · rw [FramedWeierstrassCurve.toPointedSnd_smul, FramedWeierstrassCurve.toPointedSnd_mk,
      smul_mk_weierstrassPoint_denom_div, toPointedSnd_framedWeierstrassCurve]

/-- For `γ ∈ Γ(N)`, the frame `(z / N, 1 / N)` is `((a z + b) / N, (c z + d) / N)` modulo
`ℤ z + ℤ`. -/
private lemma framedWeierstrassCurve_eq_mk_of_mem_Gamma {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) (z : ℍ) :
    z.framedWeierstrassCurve N =
      ⟨z.periodPair.weierstrassCurve,
        z.periodPair.weierstrassPoint ((γ 0 0 * z + γ 0 1) / N),
        z.periodPair.weierstrassPoint (denom γ z / N)⟩ := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := Gamma_mem.mp hγ
  have h₁ := z.periodPair.weierstrassPoint_div_eq_of_intCast_eq N (m := 1) (n := 0)
    (h₀₀.trans Int.cast_one.symm).symm (h₀₁.trans Int.cast_zero.symm).symm
  have h₂ := z.periodPair.weierstrassPoint_div_eq_of_intCast_eq N (m := 0) (n := 1)
    (h₁₀.trans Int.cast_zero.symm).symm (h₁₁.trans Int.cast_one.symm).symm
  simp only [Int.cast_one, Int.cast_zero, periodPair_ω₁, periodPair_ω₂, one_mul, zero_mul,
    mul_one, add_zero, zero_add] at h₁ h₂
  rw [framedWeierstrassCurve_def, FramedWeierstrassCurve.mk_inj, h₁, h₂,
    ModularGroup.denom_apply]
  exact ⟨rfl, rfl⟩

/-- **`Γ(N)`-equivalent frames are isomorphic**: for `γ ∈ Γ(N)`, rescaling by `(c z + d)⁻¹`
carries `(E_z, z / N, 1 / N)` to `(E_{γ z}, γ z / N, 1 / N)`. -/
theorem smul_framedWeierstrassCurve_of_mem_Gamma {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z.framedWeierstrassCurve N = (γ • z).framedWeierstrassCurve N := by
  rw [framedWeierstrassCurve_eq_mk_of_mem_Gamma hγ z, smul_mk_weierstrassPoint_num_div_denom_div]

variable (N) in
/-- **Frames of Weil pairing `ζ_N` on `E_τ` come from `SL(2, ℤ)`**: if two `N`-torsion points of
`E_τ` have Weil pairing `exp(2π i / N)`, then they are the points of `(a τ + b) / N` and
`(c τ + d) / N` for some `γ ∈ SL(2, ℤ)` with rows `(a, b)` and `(c, d)`. -/
theorem exists_eq_weierstrassPoint_of_weilPairing_eq [NeZero N] (τ : ℍ)
    {S T : AddSubgroup.torsionBy τ.periodPair.weierstrassCurve.toAffine.Point (N : ℤ)}
    (h : (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _) S T).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I / N)) :
    ∃ γ : SL(2, ℤ), (S : τ.periodPair.weierstrassCurve.toAffine.Point) =
        τ.periodPair.weierstrassPoint ((γ 0 0 * τ + γ 0 1) / N) ∧
      (T : τ.periodPair.weierstrassCurve.toAffine.Point) =
        τ.periodPair.weierstrassPoint (denom γ τ / N) := by
  -- Integer lifts `(a, b)` and `(c, d)` of the coordinates of the two points.
  set x := τ.periodPair.torsionEquivCoordinates N S
  set y := τ.periodPair.torsionEquivCoordinates N T
  have hx : (τ.periodPair.torsionEquivCoordinates N).symm
      ![((x 0).val : ℤ), ((x 1).val : ℤ)] = S := by
    rw [LinearEquiv.symm_apply_eq]
    ext i
    fin_cases i <;> simp [x]
  have hy : (τ.periodPair.torsionEquivCoordinates N).symm
      ![((y 0).val : ℤ), ((y 1).val : ℤ)] = T := by
    rw [LinearEquiv.symm_apply_eq]
    ext i
    fin_cases i <;> simp [y]
  -- The Weil pairing gives `a d - b c ≡ 1 mod N`, so the matrix lifts to `γ ∈ SL(2, ℤ)`.
  have hdet := (τ.weilPairing_periodPair_eq_exp_iff N (x 0).val (x 1).val (y 0).val
    (y 1).val).mp (by rwa [hx, hy])
  let M : SL(2, ZMod N) := ⟨!![x 0, x 1; y 0, y 1], by
    rw [Matrix.det_fin_two_of]
    simpa using hdet⟩
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) M
  have hγ' (i j : Fin 2) : ((γ i j : ℤ) : ZMod N) = M i j := by
    rw [← hγ]
    rfl
  refine ⟨γ, ?_, ?_⟩
  · rw [← hx, PeriodPair.coe_torsionEquivCoordinates_symm_intCast]
    simpa using τ.periodPair.weierstrassPoint_div_eq_of_intCast_eq N
      (m := (x 0).val) (n := (x 1).val) (m' := γ 0 0) (n' := γ 0 1)
      (by simpa [M] using (hγ' 0 0).symm) (by simpa [M] using (hγ' 0 1).symm)
  · rw [← hy, PeriodPair.coe_torsionEquivCoordinates_symm_intCast, ModularGroup.denom_apply]
    simpa using τ.periodPair.weierstrassPoint_div_eq_of_intCast_eq N
      (m := (y 0).val) (n := (y 1).val) (m' := γ 1 0) (n' := γ 1 1)
      (by simpa [M] using (hγ' 1 0).symm) (by simpa [M] using (hγ' 1 1).symm)

/-- **Every complex elliptic curve with a pair of `N`-torsion points of Weil pairing `ζ_N` is some
`(E_z, z / N, 1 / N)`**: it is isomorphic, by a change of variables, to `E_z` with the frame given
by `z / N` and `1 / N`. -/
theorem exists_smul_framedWeierstrassCurve_eq [NeZero N] {X : FramedWeierstrassCurve ℂ}
    (hX : X ∈ FramedWeierstrassCurve.weilPairingEq ℂ N (NeZero.ne _) (cexp (2 * π * I / N))) :
    ∃ (z : ℍ) (C : VariableChange ℂ), C • z.framedWeierstrassCurve N = X := by
  obtain ⟨hE, -, -, -⟩ := (FramedWeierstrassCurve.mem_weilPairingEq_iff X).mp hX
  -- Move `X` onto the lattice curve `E_τ`, where its frame comes from some `γ ∈ SL(2, ℤ)`.
  obtain ⟨τ, C, hC⟩ := X.curve.exists_variableChange_smul_weierstrassCurve_periodPair_eq
  obtain ⟨P, Q, hPQ⟩ := FramedWeierstrassCurve.exists_eq_mk (X := C⁻¹ • X)
    (W := τ.periodPair.weierstrassCurve) (by
      rw [FramedWeierstrassCurve.smul_curve, ← hC, inv_smul_smul])
  have hY := (FramedWeierstrassCurve.weilPairingEq ℂ N (NeZero.ne _)
    (cexp (2 * π * I / N))).smul_mem C⁻¹ hX
  rw [hPQ] at hY
  obtain ⟨_, hP, hQ, hζ⟩ := (FramedWeierstrassCurve.mem_weilPairingEq_iff _).mp hY
  obtain ⟨γ, hP', hQ'⟩ := exists_eq_weierstrassPoint_of_weilPairing_eq N τ hζ
  -- Rescaling by `(c τ + d)⁻¹` carries this frame to the standard frame of `E_{γ τ}`.
  refine ⟨γ • τ, (⟨(Units.mk0 _ (denom_ne_zero γ τ))⁻¹, 0, 0, 0⟩ * C⁻¹)⁻¹, ?_⟩
  replace hP' : P = _ := hP'
  replace hQ' : Q = _ := hQ'
  rw [inv_smul_eq_iff, mul_smul, hPQ, hP', hQ', smul_mk_weierstrassPoint_num_div_denom_div]

/-- **Isomorphic frames `(E_z, z / N, 1 / N)` are `Γ(N)`-equivalent**: `(E_z, z / N, 1 / N)` and
`(E_{z'}, z' / N, 1 / N)` are isomorphic by a change of variables exactly when `z' = γ z` for some
`γ ∈ Γ(N)`. -/
theorem exists_smul_framedWeierstrassCurve_eq_iff [NeZero N] {z z' : ℍ} :
    (∃ C : VariableChange ℂ, C • z.framedWeierstrassCurve N = z'.framedWeierstrassCurve N) ↔
      ∃ γ ∈ CongruenceSubgroup.Gamma N, γ • z = z' := by
  constructor
  · rintro ⟨C, hC⟩
    -- The change of variables is a rescaling `u` of the lattices, with `u = c z' + d`.
    have hcurve : C • z.periodPair.weierstrassCurve = z'.periodPair.weierstrassCurve := by
      simpa only [FramedWeierstrassCurve.smul_curve, framedWeierstrassCurve_curve] using
        congrArg FramedWeierstrassCurve.curve hC
    have hlat := PeriodPair.lattice_eq_smul_of_variableChange_smul_eq hcurve
    rw [PeriodPair.variableChange_eq_mk_of_smul_eq hcurve] at hC
    have h₁ := congrArg FramedWeierstrassCurve.toPointedFst hC
    have h₂ := congrArg FramedWeierstrassCurve.toPointedSnd hC
    rw [FramedWeierstrassCurve.toPointedFst_smul, framedWeierstrassCurve_def,
      framedWeierstrassCurve_def, FramedWeierstrassCurve.toPointedFst_mk,
      FramedWeierstrassCurve.toPointedFst_mk, PeriodPair.smul_mk_weierstrassPoint hlat,
      PointedWeierstrassCurve.mk_inj, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff] at h₁
    rw [FramedWeierstrassCurve.toPointedSnd_smul, framedWeierstrassCurve_def,
      framedWeierstrassCurve_def, FramedWeierstrassCurve.toPointedSnd_mk,
      FramedWeierstrassCurve.toPointedSnd_mk, PeriodPair.smul_mk_weierstrassPoint hlat,
      PointedWeierstrassCurve.mk_inj, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff] at h₂
    obtain ⟨σ, hσ, hden⟩ := exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq hlat
    -- `u z = a z' + b`, since `z = σ z'` and `u = c z' + d`.
    have hnum : (C.u : ℂ) * z = σ 0 0 * z' + σ 0 1 := by
      rw [← hden, ← hσ, coe_specialLinearGroup_apply]
      simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast, ModularGroup.denom_apply]
      field_simp [show (σ 1 0 * (z' : ℂ) + σ 1 1) ≠ 0 from denom_ne_zero σ z']
    -- `u z / N - z' / N = ((a - 1) z' + b) / N` is a period, so `a ≡ 1` and `b ≡ 0 mod N`.
    obtain ⟨h₀₀, h₀₁⟩ := (z'.periodPair.div_mem_lattice_iff_intCast_eq_zero (N := N)
      (m := σ 0 0 - 1) (n := σ 0 1)).mp (by
        convert h₁ using 1
        rw [periodPair_ω₁, periodPair_ω₂, mul_div_assoc', hnum]
        push_cast
        ring)
    -- `u / N - 1 / N = (c z' + (d - 1)) / N` is a period, so `c ≡ 0` and `d ≡ 1 mod N`.
    obtain ⟨h₁₀, h₁₁⟩ := (z'.periodPair.div_mem_lattice_iff_intCast_eq_zero (N := N)
      (m := σ 1 0) (n := σ 1 1 - 1)).mp (by
        convert h₂ using 1
        rw [← hden, ModularGroup.denom_apply, periodPair_ω₁, periodPair_ω₂]
        push_cast
        ring)
    have hσΓ : σ ∈ CongruenceSubgroup.Gamma N := Gamma_mem.mpr
      ⟨by simpa [sub_eq_zero] using h₀₀, h₀₁, h₁₀, by simpa [sub_eq_zero] using h₁₁⟩
    exact ⟨σ⁻¹, inv_mem hσΓ, by rw [← hσ, inv_smul_smul]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, smul_framedWeierstrassCurve_of_mem_Gamma hγ z⟩

end UpperHalfPlane

namespace TauCeti

variable (N : ℕ) [NeZero N]

/-- **The moduli bijection for `Γ(N)`**: `z ↦ (E_z, z / N, 1 / N)`, the curve `ℂ / (ℤ z + ℤ)` with
the frame given by `z / N` and `1 / N`, induces a bijection from `Γ(N) \ ℍ` onto the isomorphism
classes of complex elliptic curves with a pair of `N`-torsion points of Weil pairing
`ζ_N = exp(2π i / N)`, that is, with a full level-`N` structure of Weil pairing `ζ_N`. -/
noncomputable def gammaQuotientEquivWeilPairingEq :
    MulAction.orbitRel.Quotient (Gamma N) ℍ ≃
      MulAction.orbitRel.Quotient (VariableChange ℂ)
        (FramedWeierstrassCurve.weilPairingEq ℂ N (NeZero.ne _) (cexp (2 * π * I / N))) :=
  Equiv.ofBijective
    (Quotient.map
      (fun z ↦ ⟨z.framedWeierstrassCurve N, z.framedWeierstrassCurve_mem_weilPairingEq N⟩)
      fun z z' h ↦ by
        obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        obtain ⟨C, hC⟩ := UpperHalfPlane.exists_smul_framedWeierstrassCurve_eq_iff.mpr
          ⟨γ, γ.property, hγ⟩
        exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨C, Subtype.ext hC⟩))
    ⟨fun q q' ↦ Quotient.inductionOn₂ q q' fun z z' h ↦ by
        obtain ⟨C, hC⟩ := MulAction.mem_orbit_iff.mp
          (MulAction.orbitRel_apply.mp (Quotient.exact h))
        obtain ⟨γ, hγ, hγz⟩ := UpperHalfPlane.exists_smul_framedWeierstrassCurve_eq_iff.mp
          ⟨C, congrArg Subtype.val hC⟩
        exact Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ⟨⟨γ, hγ⟩, hγz⟩)),
      fun q ↦ Quotient.inductionOn q fun X ↦ by
        obtain ⟨z, C, hC⟩ := UpperHalfPlane.exists_smul_framedWeierstrassCurve_eq X.property
        exact ⟨⟦z⟧, Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr
            ⟨C⁻¹, Subtype.ext (by rw [SubMulAction.val_smul, ← hC, inv_smul_smul])⟩))⟩⟩

@[simp]
theorem gammaQuotientEquivWeilPairingEq_mk (z : ℍ) :
    gammaQuotientEquivWeilPairingEq N ⟦z⟧ =
      ⟦⟨z.framedWeierstrassCurve N, z.framedWeierstrassCurve_mem_weilPairingEq N⟩⟧ :=
  (rfl)

/-- **Retaining the second point**: the map `Γ(N) \ ℍ → Γ₁(N) \ ℍ` induced by `Γ(N) ≤ Γ₁(N)`
corresponds to forgetting the first point of the frame, `(E, P, Q) ↦ (E, Q)`. On representatives,
the class of `(E_z, z / N, 1 / N)` goes to the class of `(E_z, 1 / N)`. -/
@[simp↓]
theorem gamma1QuotientEquivExactOrder_map_gammaQuotient
    (q : MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma N) ℍ) :
    gamma1QuotientEquivExactOrder N (Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (Gamma_le_Gamma1 N)) q) =
      (FramedWeierstrassCurve.sndExactOrder
        (isPrimitiveRoot_exp N (NeZero.ne N))).orbitRelQuotientMap
          (gammaQuotientEquivWeilPairingEq N q) := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Setoid.map_of_le_mk, gamma1QuotientEquivExactOrder_mk, gammaQuotientEquivWeilPairingEq_mk,
      MulActionHom.orbitRelQuotientMap_mk]
    refine congrArg _ (Subtype.ext ?_)
    rw [FramedWeierstrassCurve.val_sndExactOrder_apply, toPointedSnd_framedWeierstrassCurve]

end TauCeti
