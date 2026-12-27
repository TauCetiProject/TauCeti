/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.TateCurve
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
public import TauCeti.Analysis.SpecialFunctions.Elliptic.TateUniformization
public import TauCeti.NumberTheory.ModularForms.QExpansion.CuspAlgebra
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates.Expansion
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# The marked Tate curve over the functions meromorphic at `i∞`

Let `A` be the algebra of holomorphic functions on the upper half-plane of period `M` which are
meromorphic at `i∞` (`TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra`). The points `z` of
the upper half-plane give homomorphisms `A → ℂ`, and the Laurent expansion in `exp (2 π i z / M)`
gives a homomorphism `A → ℂ⸨X⸩`.

Let `γ ∈ SL₂(ℤ)` have bottom row `(c, d)`, and let `M c = N b`. This file constructs a marked
elliptic curve over `A` (`TauCeti.exists_map_eval_eq_and_map_laurentQExpansionAlgHom_eq`) with the
following two kinds of fibres.

* At `z` it is the curve `E_z = ℂ / (ℤ z + ℤ)` with the marking of level `N` which carries
  `exp (2 π i / N)` to `(c z + d) / N`, in the coordinates of the complex Tate curve.
* Along the Laurent expansion it is the Tate curve over `ℂ⸨X⸩` with parameter `q = X ^ M` and the
  marking which carries `exp (2 π i / N)` to the point of `exp (2 π i d / N) X ^ b`.

So the algebraic Tate curve is the expansion at `i∞` of the analytic family of the `E_z`, together
with its level structures. A rule which is natural in the base ring takes a value in `A` at this
curve, and its values at the complex fibres are therefore the values of a function whose
Laurent expansion is its value at the Tate curve.

The coefficients of the curve are given by the integral power series `a₄` and `a₆` of the Tate curve
in `q = exp (2 π i z / M) ^ M` (`TauCeti.hasSum_coeff_tateCurve_a₄`,
`TauCeti.hasSum_coeff_tateCurve_a₆`). The coordinates of the marked point are given by the power
series in `exp (2 π i z / M)` of `TauCeti.exists_hasSum_tateUniformizationX_pow` and
`TauCeti.exists_hasSum_tateUniformizationY_pow`, which compute the Tate coordinates over `ℂ` and
over `ℂ⸨X⸩` at the same time.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1 and Appendix 1.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CategoryTheory AlgebraicGeometry PowerSeries
open TauCeti.MuMarkedWeierstrassCurve TauCeti.LaurentSeries
open TauCeti.UpperHalfPlane hiding laurentQExpansionAlgHom
open TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra
open scoped MatrixGroups LaurentSeries

namespace TauCeti

variable {N : ℕ} [NeZero N] (M : ℕ) [NeZero M]

/-- A power series which sums to `f z` at `exp (2 π i z / M)` and to `Z` at `X` gives an element of
the algebra with the values `f z` and the Laurent expansion `Z`. -/
private theorem exists_eval_eq_and_laurent_eq {G : ℂ⟦X⟧} {f : ℍ → ℂ} {Z : ℂ⸨X⸩}
    (hf : ∀ z : ℍ, HasSum (fun n ↦ coeff n G * Function.Periodic.qParam M z ^ n) (f z))
    (hZ : letI := xAdicNormedField ℂ
      HasSum (fun n ↦ HahnSeries.C (coeff n G) * ((unitX : ℂ⸨X⸩ˣ) : ℂ⸨X⸩) ^ n) Z) :
    ∃ x : periodicCuspMeromorphicSubalgebra M, (∀ z, eval z x = f z) ∧
      laurentQExpansionAlgHom M x = Z := by
  obtain ⟨x, hx, hG⟩ := exists_eval_eq_and_laurentQExpansionAlgHom_eq
    (Nat.cast_pos.mpr (NeZero.pos M)) hf
  let _ := xAdicNormedField ℂ
  refine ⟨x, hx, hG.trans (HasSum.unique (G.hasSum_coe_monomial.congr_fun fun n ↦ ?_) hZ)⟩
  rw [monomial_eq_C_mul_X_pow, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, val_unitX]

/-- An integral power series in `q = exp (2 π i z)` gives an element of the algebra whose Laurent
expansion is its value at `X ^ M`. -/
private theorem exists_eval_eq_and_laurent_eq_evalIntSeries (F : ℤ⟦X⟧) {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, HasSum (fun n ↦ ((coeff n F : ℤ) : ℂ) * cexp (2 * Real.pi * I * z) ^ n) (f z)) :
    ∃ x : periodicCuspMeromorphicSubalgebra M, (∀ z, eval z x = f z) ∧
      laurentQExpansionAlgHom M x =
        (letI := xAdicNormedField ℂ
        letI := xAdicNormedField_completeSpace (K := ℂ)
        letI := xAdicNormedField_isUltrametricDist (K := ℂ)
        evalIntSeries ((unitX ^ M : ℂ⸨X⸩ˣ) : ℂ⸨X⸩)
          (xAdicNormedField_norm_unitX_pow_lt_one M) F) := by
  let _ := xAdicNormedField ℂ
  let _ := xAdicNormedField_completeSpace (K := ℂ)
  let _ := xAdicNormedField_isUltrametricDist (K := ℂ)
  have hM := NeZero.ne M
  refine exists_eval_eq_and_laurent_eq M (G := expand M hM (map (Int.castRingHom ℂ) F))
    (fun z ↦ ?_) ?_
  · refine (PowerSeries.hasSum_expand_iff (RingHom.id ℂ) M hM).mpr ?_
    have h := TauCeti.Periodic.qParam_nat_mul_pow (h := 1) hM z
    rw [mul_one] at h
    rw [h]
    simpa [Function.Periodic.qParam] using hf z
  · refine (PowerSeries.hasSum_expand_iff (HahnSeries.C : ℂ →+* ℂ⸨X⸩) M hM).mpr ?_
    simp only [coeff_map, eq_intCast, map_intCast]
    rw [evalIntSeries_apply, Units.val_pow_eq_pow_val]
    exact (summable_intCast_mul_pow (fun n ↦ coeff n F)
      (by simpa using xAdicNormedField_norm_unitX_pow_lt_one (K := ℂ) M)).hasSum

/-- The curve of the family. -/
private theorem exists_weierstrassCurve_map_eval_eq :
    ∃ W : WeierstrassCurve (periodicCuspMeromorphicSubalgebra M), W.IsElliptic ∧
      (∀ z : ℍ, W.map (eval (h := M) z : periodicCuspMeromorphicSubalgebra M →+* ℂ) =
        complexTateCurve (cexp (2 * Real.pi * I * z))) ∧
      W.map (laurentQExpansionAlgHom M : periodicCuspMeromorphicSubalgebra M →+* ℂ⸨X⸩) =
        (letI := xAdicNormedField ℂ
        letI := xAdicNormedField_completeSpace (K := ℂ)
        letI := xAdicNormedField_isUltrametricDist (K := ℂ)
        tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one M)) := by
  obtain ⟨a, ha, hΦa⟩ := exists_eval_eq_and_laurent_eq_evalIntSeries M _
    fun z ↦ hasSum_coeff_tateCurve_a₄ (norm_exp_two_pi_I_lt_one z)
  obtain ⟨b, hb, hΦb⟩ := exists_eval_eq_and_laurent_eq_evalIntSeries M _
    fun z ↦ hasSum_coeff_tateCurve_a₆ (norm_exp_two_pi_I_lt_one z)
  have hW (z : ℍ) : (⟨1, 0, 0, a, b⟩ : WeierstrassCurve (periodicCuspMeromorphicSubalgebra M)).map
      (eval (h := M) z : periodicCuspMeromorphicSubalgebra M →+* ℂ) =
        complexTateCurve (cexp (2 * Real.pi * I * z)) := by
    ext
    · simp
    · simp
    · simp
    · rw [map_a₄, AlgHom.coe_toRingHom, ha]
    · rw [map_a₆, AlgHom.coe_toRingHom, hb]
  refine ⟨⟨1, 0, 0, a, b⟩, ⟨isUnit_iff.mpr fun z ↦ ?_⟩, hW, ?_⟩
  · have h := WeierstrassCurve.map_Δ (⟨1, 0, 0, a, b⟩ : WeierstrassCurve _)
      (eval (h := M) z : periodicCuspMeromorphicSubalgebra M →+* ℂ)
    rw [hW] at h
    exact h ▸ (isElliptic_complexTateCurve (Complex.exp_ne_zero _)
      (norm_exp_two_pi_I_lt_one z)).isUnit.ne_zero
  · let _ := xAdicNormedField ℂ
    let _ := xAdicNormedField_completeSpace (K := ℂ)
    let _ := xAdicNormedField_isUltrametricDist (K := ℂ)
    rw [tateCurveAt_def]
    ext : 1
    · simp [tateCurve_a₁]
    · simp [tateCurve_a₂]
    · simp [tateCurve_a₃]
    · rw [map_a₄, AlgHom.coe_toRingHom, hΦa, map_a₄]
    · rw [map_a₆, AlgHom.coe_toRingHom, hΦb, map_a₆]

/-! ### The marked point -/

omit [NeZero M] in
/-- A section of an elliptic curve over the algebra of functions has exact order `N` if it does at
every `z`. -/
private theorem isOfExactOrder_of_forall_eval
    {W : WeierstrassCurve (periodicCuspMeromorphicSubalgebra M)} [W.IsElliptic]
    {x y : periodicCuspMeromorphicSubalgebra M} (h : W.toAffine.Equation x y)
    (H : ∀ z : ℍ, ∃ hns : (W.map
      (eval (h := M) z : periodicCuspMeromorphicSubalgebra M →+* ℂ)).toAffine.Nonsingular
        (eval z x) (eval z y), addOrderOf (Affine.Point.some _ _ hns) = N) :
    W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N := by
  have key (z : ℍ) (n : ℕ) : eval z ((W.ΨSq n).eval x) = 0 ↔ N ∣ n := by
    obtain ⟨hns, hord⟩ := H z
    have h := (W.ΨSq n).eval_map_apply
      (f := (eval (h := M) z : periodicCuspMeromorphicSubalgebra M →+* ℂ)) x
    rw [← map_ΨSq, AlgHom.coe_toRingHom] at h
    rw [← h]
    refine (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ hns n).trans ?_
    rw [zsmul_fromAffine_eq_zero_iff, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
  refine (isOfExactOrder_affineSection_iff _ ?_ _).mpr
    ⟨ext_eval fun z ↦ ?_, fun n h0 hn ↦ isUnit_iff.mpr fun z ↦ ?_⟩
  · exact isUnit_iff.mpr fun z ↦ by simp [NeZero.ne N]
  · rw [map_zero, key]
  · rw [Ne, key]
    exact Nat.not_dvd_of_pos_of_lt h0 hn

/-- The root of unity `exp (2 π i / N)`, as a unit of `ℂ`. -/
private noncomputable abbrev cuspRoot (N : ℕ) [NeZero N] : ℂˣ :=
  (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity

/-- The value of the root of unity `cuspRoot N`. -/
private theorem val_cuspRoot (N : ℕ) [NeZero N] : (cuspRoot N : ℂ) = cexp (2 * Real.pi * I / N) :=
  IsPrimitiveRoot.val_toRootsOfUnity_coe _

/-- In the coordinates of the complex Tate curve, `E_z` with the point `(c z + d) / N` is the Tate
curve with the point of parameter `exp (2 π i d / N) exp (2 π i z / M) ^ b`. -/
private theorem exists_smul_ofPoint_eq (hN : N ≠ 1) (γ : SL(2, ℤ)) {b : ℤ}
    (hb : M * γ 1 0 = N * b) (z : ℍ) {q t : ℂˣ} (hq : (q : ℂ) = cexp (2 * Real.pi * I * z))
    (ht : t = cuspRoot N ^ γ 1 1 * Units.mk0 _ (Function.Periodic.qParam_ne_zero (h := M) z) ^ b) :
    ∃ (h : (complexTateCurve q).toAffine.Nonsingular (tateUniformizationX q t)
        (tateUniformizationY q t))
      (hP : (⟨complexTateCurve q, .some _ _ h⟩ : PointedWeierstrassCurve ℂ) ∈
        PointedWeierstrassCurve.exactOrder ℂ N),
      complexTateVariableChange •
          ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
            ⟨_, mk_weierstrassPoint_denom_div_mem_exactOrder γ z⟩ =
        ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection ⟨_, hP⟩ := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ht' : (t : ℂ) = cexp (2 * Real.pi * I * (denom γ z / N)) := by
    have hb' : (M : ℂ) * γ 1 0 = N * b := by exact_mod_cast hb
    simp only [ht, Units.val_mul, Units.val_zpow_eq_zpow_val, val_cuspRoot, Units.val_mk0,
      Function.Periodic.qParam, ModularGroup.denom_apply]
    rw [← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (-(z : ℂ)) * hb'
  have htq : t ∉ Subgroup.zpowers q :=
    (mem_zpowers_iff_mem_lattice_periodPair z hq ht').not.mpr (denom_div_notMem_lattice hN γ z)
  have h := nonsingular_complexTateCurve q t (hq ▸ norm_exp_two_pi_I_lt_one z) htq
  have he : complexTateVariableChange •
      (⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (denom γ z / N)⟩ :
        PointedWeierstrassCurve ℂ) = ⟨complexTateCurve q, .some _ _ h⟩ := by
    rw [complexTateVariableChange_smul_mk_weierstrassPoint z hq,
      ← complexTateUniformization_mk_of_notMem_zpowers z hq htq h]
    congr
    exact Units.ext ht'.symm
  refine ⟨h, he ▸ SubMulAction.smul_mem _ _ (mk_weierstrassPoint_denom_div_mem_exactOrder γ z), ?_⟩
  rw [← map_smul]
  exact congrArg _ (Subtype.ext he)

/-! ### The family -/

omit [NeZero M] in
/-- The coordinates of the marked point of the family. In the degenerate case `M = 0` they are
`0`. -/
private theorem exists_eval_eq_tateUniformization (d b : ℤ) :
    ∃ x y : periodicCuspMeromorphicSubalgebra M,
      (∀ z : ℍ, eval z x = tateUniformizationX
          (Units.mk0 _ (Function.Periodic.qParam_ne_zero (h := M) z) ^ M)
          (cuspRoot N ^ d * Units.mk0 _ (Function.Periodic.qParam_ne_zero (h := M) z) ^ b) ∧
        eval z y = tateUniformizationY
          (Units.mk0 _ (Function.Periodic.qParam_ne_zero (h := M) z) ^ M)
          (cuspRoot N ^ d * Units.mk0 _ (Function.Periodic.qParam_ne_zero (h := M) z) ^ b)) ∧
      (letI := xAdicNormedField ℂ
       laurentQExpansionAlgHom M x =
            tateUniformizationX (unitX ^ M) (tateCuspParameter (cuspRoot N) d b) ∧
          laurentQExpansionAlgHom M y =
            tateUniformizationY (unitX ^ M) (tateCuspParameter (cuspRoot N) d b)) := by
  let _ := xAdicNormedField ℂ
  obtain rfl | hM := eq_or_ne M 0
  · exact ⟨0, 0, by simp⟩
  have : NeZero M := ⟨hM⟩
  let _ := xAdicNormedField_completeSpace (K := ℂ)
  obtain ⟨Gx, hx⟩ := exists_hasSum_tateUniformizationX_pow.{0, 0} (cuspRoot N ^ d) M b
  obtain ⟨Gy, hy⟩ := exists_hasSum_tateUniformizationY_pow.{0, 0} (cuspRoot N ^ d) M b
  have hε : ‖((cuspRoot N ^ d : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, val_cuspRoot,
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).norm'_eq_one (NeZero.ne N), one_zpow]
  have hw (z : ℍ) : ‖Function.Periodic.qParam M z‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr (NeZero.pos M)) z.im_pos
  have hC : ‖(HahnSeries.C ((cuspRoot N ^ d : ℂˣ) : ℂ) : ℂ⸨X⸩)‖ = 1 :=
    xAdicNormedField_norm_C (cuspRoot N ^ d).ne_zero
  have hu : tateCuspParameter (cuspRoot N) d b =
      Units.map ((HahnSeries.C : ℂ →+* ℂ⸨X⸩) : ℂ →* ℂ⸨X⸩) (cuspRoot N ^ d) * unitX ^ b := by
    rw [tateCuspParameter_def]
    congr 1
    exact Units.ext (by simp [algebraMap_eq_C])
  obtain ⟨x, hx₁, hx₂⟩ := exists_eval_eq_and_laurent_eq M
    (fun z ↦ hx ℂ (RingHom.id ℂ) (Units.mk0 _ (Function.Periodic.qParam_ne_zero z)) hε (hw z))
    (hx ℂ⸨X⸩ HahnSeries.C unitX hC xAdicNormedField_norm_unitX_lt_one)
  obtain ⟨y, hy₁, hy₂⟩ := exists_eval_eq_and_laurent_eq M
    (fun z ↦ hy ℂ (RingHom.id ℂ) (Units.mk0 _ (Function.Periodic.qParam_ne_zero z)) hε (hw z))
    (hy ℂ⸨X⸩ HahnSeries.C unitX hC xAdicNormedField_norm_unitX_lt_one)
  have hid : Units.map ((RingHom.id ℂ : ℂ →+* ℂ) : ℂ →* ℂ) (cuspRoot N ^ d) = cuspRoot N ^ d :=
    Units.ext (by simp)
  simp only [hid] at hx₁ hy₁
  exact ⟨x, y, fun z ↦ ⟨hx₁ z, hy₁ z⟩, hu ▸ hx₂, hu ▸ hy₂⟩

/-- **The family of marked Tate curves.** Let `γ ∈ SL₂(ℤ)` have bottom row `(c, d)` and let
`M c = N b`. Over the algebra of holomorphic functions on `ℍ` of period `M` which are meromorphic
at `i∞` there is a marked elliptic curve whose fibre at every `z` is `E_z` with the marking which
carries `exp (2 π i / N)` to `(c z + d) / N`, in the coordinates of the complex Tate curve, and
whose base change along the Laurent expansion in `exp (2 π i z / M)` is the Tate curve over `ℂ⸨X⸩`
with parameter `X ^ M` and the marking which carries `exp (2 π i / N)` to the point of
`exp (2 π i d / N) X ^ b`. -/
theorem exists_map_eval_eq_and_map_laurentQExpansionAlgHom_eq (γ : SL(2, ℤ)) {b : ℤ}
    (hb : M * γ 1 0 = N * b) :
    ∃ X : MuMarkedWeierstrassCurve (periodicCuspMeromorphicSubalgebra M) N,
      (∀ z : ℍ, X.map (eval (h := M) z : periodicCuspMeromorphicSubalgebra M →+* ℂ) =
        complexTateVariableChange •
          ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
            ⟨_, mk_weierstrassPoint_denom_div_mem_exactOrder γ z⟩) ∧
      ∀ hu, X.map (laurentQExpansionAlgHom M : periodicCuspMeromorphicSubalgebra M →+* ℂ⸨X⸩) =
        tateMarkedCurve ((Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ⸨X⸩)))) M
          (tateCuspParameter (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity
            (γ 1 1) b) hu := by
  classical
  obtain ⟨W, hell, hWz, hWΦ⟩ := exists_weierstrassCurve_map_eval_eq M
  obtain rfl | hN := eq_or_ne N 1
  · refine ⟨ofCurve W, fun z ↦ eq_of_curve_eq ?_, fun hu ↦ eq_of_curve_eq ?_⟩
    · rw [map_curve, ofCurve_curve, smul_curve, ofPoint_curve, hWz]
      exact (complexTateVariableChange_smul_weierstrassCurve z rfl).symm
    · rw [map_curve, ofCurve_curve, tateMarkedCurve_curve_eq_tateCurveAt, hWΦ]
  obtain ⟨x, y, hxy, hxΦ, hyΦ⟩ := exists_eval_eq_tateUniformization (N := N) M (γ 1 1) b
  have hq (z : ℍ) : ((Units.mk0 _ (Function.Periodic.qParam_ne_zero (h := M) z) ^ M : ℂˣ) : ℂ) =
      cexp (2 * Real.pi * I * z) := by
    have h := TauCeti.Periodic.qParam_nat_mul_pow (h := 1) (NeZero.ne M) z
    rw [mul_one] at h
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, h]
    simp [Function.Periodic.qParam]
  choose hns hP hfib using fun z ↦ exists_smul_ofPoint_eq M hN γ hb z (hq z) rfl
  have hWz' (z : ℍ) : W.map (eval (h := M) z : periodicCuspMeromorphicSubalgebra M →+* ℂ) =
      complexTateCurve ((Units.mk0 _ (Function.Periodic.qParam_ne_zero (h := M) z) ^ M : ℂˣ) : ℂ) :=
    (hWz z).trans (by rw [hq])
  have hE : W.toAffine.Equation x y := by
    refine (Affine.equation_iff _ _).mpr (ext_eval fun z ↦ ?_)
    have h := (hns z).1
    rw [← hWz' z, ← (hxy z).1, ← (hxy z).2, Affine.equation_iff] at h
    simpa only [map_add, map_mul, map_pow, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      RingHom.coe_coe] using h
  have hord : W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection hE) N := by
    refine isOfExactOrder_of_forall_eval M hE fun z ↦ ?_
    rw [hWz' z, (hxy z).1, (hxy z).2]
    exact ⟨hns z, ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp (hP z)).2⟩
  have hζ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  refine ⟨ofSection (hζ.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (periodicCuspMeromorphicSubalgebra M))))) _ _ hord, fun z ↦ ?_, fun hu ↦ ?_⟩
  · rw [hfib z]
    refine map_ofSection_affineSection hζ _ hE hord _ ?_ (hWz' z) (hxy z).1 (hxy z).2 _ _
    rw [GroupScheme.muSectionPullback_algebraMap]
    simp
  · obtain ⟨h, hP', he⟩ := exists_tateMarkedCurve_eq_ofPoint (hζ.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ⸨X⸩)))) M hu hN
    rw [he]
    exact map_ofSection_affineSection _ _ hE hord _
      (GroupScheme.muSectionPullback_algebraMap _ (laurentQExpansionAlgHom M)) hWΦ hxΦ hyΦ h hP'

end TauCeti
