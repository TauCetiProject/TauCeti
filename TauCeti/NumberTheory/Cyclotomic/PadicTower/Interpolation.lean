/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.PowerSeries
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Teichmuller
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
import TauCeti.NumberTheory.Padics.FermatLittle
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PowerSeries.Frobenius
import TauCeti.RingTheory.PowerSeries.Frobenius.Limit
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Coleman's interpolation theorem for the cyclotomic tower over `ℚ_p`

Let `O n` be the integers of the level `ℚ_p(ρ n)` of the local cyclotomic tower, `ζ n` its chosen
root of unity of order `p ^ (n + 1)`, and `N` Coleman's norm on `ℤ_p⟦T⟧`, the determinant norm of
`ℤ_p⟦T⟧` as an algebra over itself through `F ↦ F((1 + T) ^ p - 1)`. This file proves Coleman's
theorem: for every norm-compatible system of units `u n ∈ (O n)ˣ` there is exactly one power series
`F` over `ℤ_p` with `F(ζ n - 1) = u n` for all `n`. It is a unit with `N F = F`, and `u ↦ F` is an
isomorphism of topological groups from the norm-compatible systems to the units fixed by `N`. This
is how norm-compatible local units become power series, and hence `p`-adic measures.

Three facts enter. The relative norm of `F(ζ (n + 1) - 1)` is `(N F)(ζ n - 1)`, because the powers
of `1 + T` form a basis of the Frobenius algebra and evaluate to the powers of `ζ (n + 1)`, a basis
of `ℚ_p(ρ (n + 1))` over `ℚ_p(ρ n)`. A series is determined by its values at all the points
`ζ n - 1`, which gives uniqueness. For existence, a unit lifting `u (2 * k)` has a norm limit that
interpolates `u` up to level `k` with error at most `p ^ (-(k + 1))`, and compactness of the
norm-fixed units yields one that interpolates `u` exactly.

Everything holds for every prime. At `p = 2` the signs matter: the roots `ζ n` themselves are not
norm compatible, while the system `-ζ n` is, with series `-(1 + T)`.

## Main definitions

* `TauCeti.padicCyclotomicField.colemanInterpolation p Ω`: the topological isomorphism from the
  norm-compatible systems of units to the norm-fixed units of `ℤ_p⟦T⟧`.
* `TauCeti.padicCyclotomicField.interpolationFiber p Ω u k`: the norm-fixed units interpolating `u`
  up to level `k` with precision `p ^ (-(k + 1))`.

## Main results

* `TauCeti.padicCyclotomicField.integralNorm_powerSeriesEval`: the relative norm of
  `F(ζ (n + 1) - 1)` is `(N F)(ζ n - 1)`; on units this is
  `TauCeti.padicCyclotomicField.unitsMap_integralNorm_unitsMap_powerSeriesEval`.
* `TauCeti.padicCyclotomicField.norm_frobeniusAlgebra_eq_self_iff`: a series is fixed by `N` exactly
  when its values are norm compatible.
* `TauCeti.padicCyclotomicField.exists_norm_powerSeriesEval_sub_le`: interpolation up to level `k`
  with precision `p ^ (-(k + 1))`.
* `TauCeti.padicCyclotomicField.nonempty_interpolationFiber`,
  `TauCeti.padicCyclotomicField.isCompact_interpolationFiber` and
  `TauCeti.padicCyclotomicField.antitone_interpolationFiber`: the interpolation fibers of `u` are
  nonempty, compact and decreasing.
* `TauCeti.padicCyclotomicField.powerSeriesEval_colemanInterpolation`: the interpolating series of
  `u` has value `u n` at `ζ n - 1`.
* `TauCeti.padicCyclotomicField.coe_colemanInterpolation_eq_iff`: it is the only power series with
  these values.
* `TauCeti.padicCyclotomicField.toZMod_constantCoeff_colemanInterpolation`: its constant coefficient
  reduces to the residue of `u`.
* `TauCeti.padicCyclotomicField.coe_colemanInterpolation_signedRoot` and
  `TauCeti.padicCyclotomicField.coe_colemanInterpolation_teichTower`: the series of the signed roots
  and of the Teichmüller systems.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116, Theorem 16
  and Corollary 17.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemma 10.7, Proposition 10.12 and Theorem 10.13.
-/

public section

open PowerSeries.WithPiTopology

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [IsAlgClosed Ω] [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

local notation "O" n => integralClosure ℤ_[p] (padicCyclotomicField p Ω n)

-- Keep the Frobenius algebra explicit, since the ordinary self-algebra has rank one.
local notation "N" =>
  @Algebra.norm (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]) _ _ (PowerSeries.frobeniusAlgebra ℤ_[p] p)

/-! ### The norm square -/

/-- **Coleman's norm and the relative norms.** The relative norm of the value `F(ζ (n + 1) - 1)`
is the value of Coleman's norm of `F` at `ζ n - 1`. -/
@[simp]
theorem integralNorm_powerSeriesEval (n : ℕ) (f : PowerSeries ℤ_[p]) :
    integralNorm p Ω n (powerSeriesEval p Ω (n + 1) f) = powerSeriesEval p Ω n (N f) := by
  ext1
  rw [coe_integralNorm]
  exact (PowerSeries.map_norm_frobeniusAlgebra_eq_norm_of_powerBasis p
    PadicInt.isRegular_natCast_p.left (relativePowerBasis p Ω n) (relativePowerBasis_dim p Ω n)
    ((O n).val.toRingHom.comp (powerSeriesEval p Ω n).toRingHom)
    ((O (n + 1)).val.toRingHom.comp (powerSeriesEval p Ω (n + 1)).toRingHom)
    (fun a ↦ coe_powerSeriesEval_succ_frobeniusSubst p Ω n a)
    (by simp [coe_integralRoot]) f).symm

/-- **The norm square on units.** The relative norm of the unit `F(ζ (n + 1) - 1)` is the value at
`ζ n - 1` of Coleman's norm of the unit `F`. -/
theorem unitsMap_integralNorm_unitsMap_powerSeriesEval (n : ℕ) (F : (PowerSeries ℤ_[p])ˣ) :
    Units.map (integralNorm p Ω n)
        (Units.map (powerSeriesEval p Ω (n + 1) : PowerSeries ℤ_[p] →* O (n + 1)) F) =
      Units.map (powerSeriesEval p Ω n : PowerSeries ℤ_[p] →* O n) (Units.map N F) :=
  Units.ext <| by simp

/-- The values of a norm-fixed unit at the points `ζ n - 1` are compatible, as units, for the
relative norms. -/
theorem unitsMap_integralNorm_unitsMap_powerSeriesEval_of_mem {F : (PowerSeries ℤ_[p])ˣ}
    (hF : F ∈ PowerSeries.frobeniusNormFixedUnits ℤ_[p] p) (n : ℕ) :
    Units.map (integralNorm p Ω n)
        (Units.map (powerSeriesEval p Ω (n + 1) : PowerSeries ℤ_[p] →* O (n + 1)) F) =
      Units.map (powerSeriesEval p Ω n : PowerSeries ℤ_[p] →* O n) F := by
  rw [unitsMap_integralNorm_unitsMap_powerSeriesEval]
  exact congrArg _ (Units.ext ((PowerSeries.mem_frobeniusNormFixedUnits p).mp hF))

/-- A power series over `ℤ_p` is fixed by Coleman's norm exactly when its values at the points
`ζ n - 1` are compatible for the relative norms. -/
theorem norm_frobeniusAlgebra_eq_self_iff {f : PowerSeries ℤ_[p]} :
    N f = f ↔ ∀ n, integralNorm p Ω n (powerSeriesEval p Ω (n + 1) f) = powerSeriesEval p Ω n f :=
  ⟨fun h n ↦ by rw [integralNorm_powerSeriesEval, h],
    fun h ↦ eq_of_forall_powerSeriesEval_eq p Ω fun n ↦ by rw [← integralNorm_powerSeriesEval, h]⟩

/-! ### Approximate interpolation -/

/-- If `f` takes the value `u (n + k)` at `ζ (n + k) - 1`, for a norm-compatible system `u`, then
the `k`-fold Coleman norm of `f` takes the value `u n` at `ζ n - 1`. -/
theorem powerSeriesEval_iterate_norm (u : unitNormLimit p Ω) (n k : ℕ) {f : PowerSeries ℤ_[p]}
    (hf : powerSeriesEval p Ω (n + k) f = u.val (n + k)) :
    powerSeriesEval p Ω n ((⇑N)^[k] f) = u.val n := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    rw [← integralNorm_powerSeriesEval, ← integralNorm_coe_unitNormLimit p Ω u (n + k)]
    exact congrArg _ hf

/-- **Finite-precision interpolation.** For a norm-compatible system `u` and every `k` there is a
norm-fixed unit whose values at `ζ n - 1`, for `n ≤ k`, are within `p ^ (-(k + 1))` of `u n`. -/
theorem exists_norm_powerSeriesEval_sub_le (u : unitNormLimit p Ω) (k : ℕ) :
    ∃ F : PowerSeries.frobeniusNormFixedUnits ℤ_[p] p, ∀ n ≤ k,
      ‖powerSeriesEval p Ω n (F : (PowerSeries ℤ_[p])ˣ) - u.val n‖ ≤
        (p : ℝ) ^ (-(k + 1 : ℕ) : ℤ) := by
  have hp : IsSMulRegular ℤ_[p] (p : ℤ_[p]) := PadicInt.isRegular_natCast_p.left
  -- Take the norm limit of a unit lifting `u (2 * k)`.
  obtain ⟨f, -, ⟨v, hv⟩, hf⟩ := exists_polynomial_lift_powerSeriesEval p Ω (2 * k) (u.val (2 * k))
  refine ⟨PowerSeries.frobeniusNormLimitHom p hp PadicInt.dvd_pow_sub_self v, fun n hn ↦ ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show n ≤ 2 * k by omega)
  rw [← powerSeriesEval_iterate_norm p Ω u n j (f := v) (by rw [← hj, hv, hf]),
    PowerSeries.coe_frobeniusNormLimitHom]
  exact norm_powerSeriesEval_sub_le p Ω n <| (pow_dvd_pow _ (by omega)).trans
    (PowerSeries.natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate p hp
      PadicInt.dvd_pow_sub_self v j)

/-- The norm-fixed units that interpolate a norm-compatible system `u` up to level `k` with
precision `p ^ (-(k + 1))`: those whose values at `ζ n - 1`, for `n ≤ k`, are within
`p ^ (-(k + 1))` of `u n`. For varying `k` these are decreasing nonempty compact sets. -/
def interpolationFiber (u : unitNormLimit p Ω) (k : ℕ) :
    Set (PowerSeries.frobeniusNormFixedUnits ℤ_[p] p) :=
  {F | ∀ n ≤ k, ‖powerSeriesEval p Ω n (F : (PowerSeries ℤ_[p])ˣ) - u.val n‖ ≤
    (p : ℝ) ^ (-(k + 1 : ℕ) : ℤ)}

/-- Membership in an interpolation fiber is the finite-precision interpolation condition. -/
@[simp]
theorem mem_interpolationFiber {u : unitNormLimit p Ω} {k : ℕ}
    {F : PowerSeries.frobeniusNormFixedUnits ℤ_[p] p} :
    F ∈ interpolationFiber p Ω u k ↔
      ∀ n ≤ k, ‖powerSeriesEval p Ω n (F : (PowerSeries ℤ_[p])ˣ) - u.val n‖ ≤
        (p : ℝ) ^ (-(k + 1 : ℕ) : ℤ) :=
  Iff.rfl

/-- The interpolation fibers are nonempty. -/
theorem nonempty_interpolationFiber (u : unitNormLimit p Ω) (k : ℕ) :
    (interpolationFiber p Ω u k).Nonempty :=
  exists_norm_powerSeriesEval_sub_le p Ω u k

/-- The interpolation fibers decrease as the level and the precision grow. -/
theorem antitone_interpolationFiber (u : unitNormLimit p Ω) :
    Antitone (interpolationFiber p Ω u) := fun _ _ hkl _ hF n hn ↦
  (hF n (hn.trans hkl)).trans <|
    zpow_le_zpow_right₀ (mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

/-- The interpolation fibers are closed in the norm-fixed units. -/
theorem isClosed_interpolationFiber (u : unitNormLimit p Ω) (k : ℕ) :
    IsClosed (interpolationFiber p Ω u k) := by
  simp only [interpolationFiber, Set.ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_le
    ((((continuous_powerSeriesEval p Ω n).comp Units.continuous_val).comp
      continuous_subtypeVal).sub continuous_const).norm continuous_const

/-- The interpolation fibers are compact. -/
theorem isCompact_interpolationFiber (u : unitNormLimit p Ω) (k : ℕ) :
    IsCompact (interpolationFiber p Ω u k) :=
  (isClosed_interpolationFiber p Ω u k).isCompact

/-! ### The interpolation isomorphism -/

/-- Evaluation of norm-fixed units at the points `ζ n - 1`. -/
private noncomputable def evalNormFixedUnits :
    PowerSeries.frobeniusNormFixedUnits ℤ_[p] p →* unitNormLimit p Ω :=
  (unitNormTower p Ω).lift
    (fun n ↦ (Units.map (powerSeriesEval p Ω n : PowerSeries ℤ_[p] →* O n)).comp
      (PowerSeries.frobeniusNormFixedUnits ℤ_[p] p).subtype)
    fun n F ↦ Units.ext <| by
      simpa using congrArg (powerSeriesEval p Ω n)
        ((PowerSeries.mem_frobeniusNormFixedUnits p).mp F.property)

private theorem coe_evalNormFixedUnits (F : PowerSeries.frobeniusNormFixedUnits ℤ_[p] p) (n : ℕ) :
    ((evalNormFixedUnits p Ω F).val n : O n) =
      powerSeriesEval p Ω n (F : (PowerSeries ℤ_[p])ˣ) := by
  simp [evalNormFixedUnits]

private theorem continuous_evalNormFixedUnits : Continuous (evalNormFixedUnits p Ω) :=
  (unitNormTower p Ω).continuous_lift _ _ fun n ↦
    ((continuous_powerSeriesEval p Ω n).units_map _).comp continuous_subtypeVal

private theorem evalNormFixedUnits_injective : Function.Injective (evalNormFixedUnits p Ω) :=
  fun F G h ↦ Subtype.ext <| Units.ext <| eq_of_forall_powerSeriesEval_eq p Ω fun n ↦ by
    rw [← coe_evalNormFixedUnits, h, coe_evalNormFixedUnits]

private theorem evalNormFixedUnits_surjective : Function.Surjective (evalNormFixedUnits p Ω) := by
  intro u
  obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (interpolationFiber p Ω u) (fun k ↦ antitone_interpolationFiber p Ω u k.le_succ)
    (nonempty_interpolationFiber p Ω u) (isCompact_interpolationFiber p Ω u 0)
    (isClosed_interpolationFiber p Ω u)
  refine ⟨F, Subtype.ext <| funext fun n ↦ Units.ext ?_⟩
  rw [coe_evalNormFixedUnits, ← sub_eq_zero, ← norm_le_zero_iff]
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (p : ℝ) ^ (-(k + 1 : ℕ) : ℤ)) Filter.atTop (nhds 0) := by
    have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
    simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).comp
      (Filter.tendsto_add_atTop_nat 1)
  exact ge_of_tendsto hlim <| (Filter.eventually_ge_atTop n).mono fun k hk ↦
    Set.mem_iInter.mp hF k n hk

private theorem evalNormFixedUnits_bijective : Function.Bijective (evalNormFixedUnits p Ω) :=
  ⟨evalNormFixedUnits_injective p Ω, evalNormFixedUnits_surjective p Ω⟩

/-- **Coleman's interpolation theorem.** The topological isomorphism from the norm-compatible
systems of units `u` of the tower `ℚ_p(ρ n)` to the units of `ℤ_p⟦T⟧` fixed by Coleman's norm. The
series attached to `u` is the unique one with value `u n` at `ζ n - 1` for every `n`
(`TauCeti.padicCyclotomicField.coe_colemanInterpolation_eq_iff`). -/
noncomputable def colemanInterpolation :
    unitNormLimit p Ω ≃ₜ* PowerSeries.frobeniusNormFixedUnits ℤ_[p] p :=
  (ContinuousMulEquiv.ofBijectiveOfCompact (evalNormFixedUnits p Ω)
    (continuous_evalNormFixedUnits p Ω) (evalNormFixedUnits_bijective p Ω)).symm

/-- The inverse of Coleman's interpolation evaluates a norm-fixed unit at the points `ζ n - 1`. -/
@[simp]
theorem coe_colemanInterpolation_symm_apply (F : PowerSeries.frobeniusNormFixedUnits ℤ_[p] p)
    (n : ℕ) :
    (((colemanInterpolation p Ω).symm F).val n : O n) =
      powerSeriesEval p Ω n (F : (PowerSeries ℤ_[p])ˣ) := by
  rw [colemanInterpolation, ContinuousMulEquiv.symm_symm,
    ContinuousMulEquiv.coe_ofBijectiveOfCompact, coe_evalNormFixedUnits]

/-- The coordinates of the inverse of Coleman's interpolation, as units: the coordinate at level `n`
is the image of the norm-fixed unit under evaluation at `ζ n - 1`. -/
theorem colemanInterpolation_symm_apply (F : PowerSeries.frobeniusNormFixedUnits ℤ_[p] p) (n : ℕ) :
    ((colemanInterpolation p Ω).symm F).val n =
      Units.map (powerSeriesEval p Ω n : PowerSeries ℤ_[p] →* O n) F :=
  Units.ext <| by simp

/-- **The interpolation property.** The series attached to `u` takes the value `u n` at
`ζ n - 1`. -/
@[simp]
theorem powerSeriesEval_colemanInterpolation (u : unitNormLimit p Ω) (n : ℕ) :
    powerSeriesEval p Ω n (colemanInterpolation p Ω u : (PowerSeries ℤ_[p])ˣ) = u.val n := by
  rw [← coe_colemanInterpolation_symm_apply, ContinuousMulEquiv.symm_apply_apply]

/-- **Uniqueness of the interpolating series**, among all power series over `ℤ_p`. -/
theorem coe_colemanInterpolation_eq_iff {u : unitNormLimit p Ω} {f : PowerSeries ℤ_[p]} :
    ((colemanInterpolation p Ω u : (PowerSeries ℤ_[p])ˣ) : PowerSeries ℤ_[p]) = f ↔
      ∀ n, powerSeriesEval p Ω n f = u.val n :=
  ⟨fun h n ↦ h ▸ powerSeriesEval_colemanInterpolation p Ω u n,
    fun h ↦ eq_of_forall_powerSeriesEval_eq p Ω fun n ↦ by
      rw [powerSeriesEval_colemanInterpolation, h]⟩

/-! ### Residues -/

/-- The constant coefficient of the interpolating series reduces to the residue of the system. -/
@[simp]
theorem toZMod_constantCoeff_colemanInterpolation (u : unitNormLimit p Ω) :
    PadicInt.toZMod (PowerSeries.constantCoeff
      ((colemanInterpolation p Ω u : (PowerSeries ℤ_[p])ˣ) : PowerSeries ℤ_[p])) =
        unitNormLimitResidue p Ω u := by
  rw [← reduction_powerSeriesEval p Ω 0, powerSeriesEval_colemanInterpolation,
    coe_unitNormLimitResidue]

/-- A norm-compatible system consists of principal units exactly when the constant coefficient of
its interpolating series is `1` modulo `p`. -/
theorem mem_principalNormCompatibleUnits_iff_toZMod_constantCoeff {u : unitNormLimit p Ω} :
    u ∈ principalNormCompatibleUnits p Ω ↔ PadicInt.toZMod (PowerSeries.constantCoeff
      ((colemanInterpolation p Ω u : (PowerSeries ℤ_[p])ˣ) : PowerSeries ℤ_[p])) = 1 := by
  rw [toZMod_constantCoeff_colemanInterpolation, principalNormCompatibleUnits_def,
    MonoidHom.mem_ker, Units.val_eq_one]

/-! ### The signed roots and the Teichmüller systems -/

/-- The system of signed roots `(-1) ^ (p + 1) ζ n` is interpolated by `(-1) ^ (p + 1) (1 + T)`. -/
@[simp]
theorem coe_colemanInterpolation_signedRoot :
    ((colemanInterpolation p Ω (signedRoot p Ω) : (PowerSeries ℤ_[p])ˣ) : PowerSeries ℤ_[p]) =
      (-1) ^ (p + 1) * (1 + PowerSeries.X) :=
  (coe_colemanInterpolation_eq_iff p Ω).mpr fun n ↦ by
    simp only [map_mul, map_pow, map_neg, map_add, map_one, powerSeriesEval_X, add_sub_cancel,
      coe_signedRoot_apply]

/-- The Teichmüller system of a residue is interpolated by a constant series, the Teichmüller
representative of the residue in `ℤ_p`. -/
@[simp]
theorem coe_colemanInterpolation_teichTower (r : (ZMod p)ˣ) :
    ((colemanInterpolation p Ω (teichTower p Ω r) : (PowerSeries ℤ_[p])ˣ) : PowerSeries ℤ_[p]) =
      PowerSeries.C (teichmuller ℤ_[p]
        (Units.map PadicInt.residueField.symm.toMonoidHom r) : ℤ_[p]) :=
  (coe_colemanInterpolation_eq_iff p Ω).mpr fun n ↦ by
    simp only [powerSeriesEval_C, teichTower_apply, teichmuller_eq_map, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

end TauCeti.padicCyclotomicField
