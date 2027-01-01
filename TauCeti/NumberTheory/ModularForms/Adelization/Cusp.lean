/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.Adelization.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.Adelization.Growth
public import TauCeti.NumberTheory.ModularForms.Adelization.Smooth
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Congruence
import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Slash
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import TauCeti.NumberTheory.ModularForms.QExpansion.Mean
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Cuspidality of the adelization

Let `J` be an open subgroup of `GL₂(𝔸_f)` over `ℚ`, let `η : J → ℂ^×` be a character with open
kernel, and let `φ` be an adelic lift, in weight `k`, of a function `f` on the upper half-plane.
This file computes the constant term `φ_N(x) = ∫_{N(ℚ) \ N(𝔸)} φ(n x) dn` of `φ` along the upper
triangular Borel subgroup, and deduces that `f` vanishes at all cusps exactly when `φ_N = 0`, if the
determinants of `J` contain `Ô^×`.

**The constant term.** Let `u ∈ GL₂(𝔸_f)` and let `γ` be a rational matrix with `det γ > 0` and
`γ_f u ∈ J`; if `det J ⊇ Ô^×`, there is one for every `u`. Put `F = f |ᵤ γ`. If `f` is Borel
measurable, then for `g ∈ GL₂⁺(ℝ)` the value `φ_N(g u)` is
`η(γ_f u) (det g)^{k/2} j(g, i)^{-k}` times the mean of `F` over a period, along the horizontal line
through `g • i`. If `f` is holomorphic and `F` is bounded at `i∞`, this mean is the constant term
`F(i∞)` of the `q`-expansion of `F`. For `u = 1` and `g = diag(y^{1/2}, y^{-1/2})` the constant term
is `a₀ y^{k/2}`, where `f = ∑ aₙ qⁿ`.

**Cuspidality.** As `u` varies, `F` runs through the slash transforms of `f` which represent its
behaviour at the cusps. So `φ_N = 0` exactly when `f` vanishes at every cusp of
`Γ_J = GL₂(ℚ)^+ ∩ J`, if `f` is holomorphic and bounded at the cusps. The constant term along a
single parabolic subgroup sees all cusps because its argument runs through all of `GL₂(𝔸)`.

## Main results

* `TauCeti.AdelicGL2.IsAdelicLift.exists_constantTerm_eq`: the constant term of an adelic lift, as
  a mean over a period.
* `TauCeti.AdelicGL2.IsAdelicLift.constantTerm_ofReal_mul_ofFinite`: the constant term of an adelic
  lift of a holomorphic function, through the value at `i∞` of a slash transform.
* `TauCeti.AdelicGL2.IsAdelicLift.constantTerm_ofReal_toSL2R`: its value `y^{k/2} f(i∞)` at the real
  matrix taking `i` to `x + iy`.
* `TauCeti.AdelicGL2.IsAdelicLift.cusp_iff`: **the constant term is zero exactly when `f` vanishes
  at all cusps**.
* `TauCeti.AdelicGL2.IsAdelicLift.hasModerateGrowth_and_constantTerm_eq_zero_iff`: a holomorphic
  function vanishes at all cusps exactly when its adelic lift has moderate growth and zero constant
  term.
* `TauCeti.AdelicGL2.IsAdelicLift.cusp_level0_iff`,
  `TauCeti.AdelicGL2.IsAdelicLift.cusp_level1_iff`: the criterion at the levels `K₀(N)`, with
  nebentypus, and `K₁(N)`.
* `TauCeti.AdelicGL2.constantTerm_adelize_eq_zero_iff_isCuspForm_Gamma1`: a modular form for `Γ₁(N)`
  is a cusp form exactly when its adelization has zero constant term.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf),
  Definition 6.13 for cuspidality, and §6.4, Lemma 6.19 and Remark 6.20, for the adelization.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup MeasureTheory NumberField UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm OnePoint

namespace TauCeti

open TauCeti.UpperHalfPlane

namespace AdelicGL2

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}
  {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-! ### The constant term of an adelic lift -/

/-- **The constant term of an adelic lift as a mean over a period.** Let `J` be open and let `η`
have open kernel. Let `φ` be an adelic lift of a Borel measurable function `f`, let `u ∈ GL₂(𝔸_f)`,
and let `γ ∈ GL₂(ℚ)⁺` with `γ_f u ∈ J`. Then `F = f |ᵤ γ` has an integral period `m > 0` such that,
for all `g ∈ GL₂⁺(ℝ)`,
`φ_N(g u) = η(γ_f u) (det g)^{k/2} j(g, i)^{-k} m⁻¹ ∫₀ᵐ F(t + g • i) dt`. -/
theorem IsAdelicLift.exists_constantTerm_eq (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J))
    (hf : Measurable f) {γ : GL (Fin 2) ℚ} (hγ : 0 < γ.det.val)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hu : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u ∈ J) :
    ∃ m : ℤ, 0 < m ∧
      (∀ τ : ℍ, unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f ((m : ℝ) +ᵥ τ) =
        unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f τ) ∧
      ∀ g : GL (Fin 2) ℝ, 0 < g.det.val →
        constantTerm φ (ofReal g * ofFinite u) = η ⟨_, hu⟩ *
          (((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g UpperHalfPlane.I ^ (-k) *
            ⨍ t in (0 : ℝ)..m, unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f
              (t +ᵥ g • UpperHalfPlane.I)) := by
  set F := unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f
  -- The values of `φ` along a horocycle.
  have hval (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (t : ℝ) :
      φ (ofReal (upperRightHom t * g) * ofFinite u) = η ⟨_, hu⟩ *
        (((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g UpperHalfPlane.I ^ (-k) *
          F (t +ᵥ g • UpperHalfPlane.I)) := by
    rw [h.apply_ofReal_mul_ofFinite hγ (by simpa using hg) hu, unitarySlash_mul,
      unitarySlash_upperRightHom, unitarySlash_apply_of_det_pos k hg]
  obtain ⟨m, hm, H⟩ := exists_constantTerm_eq_intervalAverage (fun q ↦ h.ofRat_mul _)
    (Subgroup.isOpen_map_subtype hJ hη) (fun x _ hv ↦ h.mul_ofFinite_of_mem_map_ker hv x) u
  refine ⟨m, hm, fun τ ↦ ?_, fun g hg ↦ ?_⟩
  · have hτ : 0 < (mapGL ℝ τ.toSL2R).det.val := by simp
    have hper := (H (mapGL ℝ τ.toSL2R)).1 0
    simp only [zero_add, hval _ hτ, mapGL_smul, toSL2R_smul_I, zero_vadd] at hper
    refine mul_left_cancel₀ (mul_ne_zero ?_ ?_) (mul_left_cancel₀ (Units.ne_zero _) hper)
    · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ _).ne'
    · exact zpow_ne_zero _ (denom_ne_zero _ _)
  · have hline : Continuous fun t : ℝ ↦ t +ᵥ g • UpperHalfPlane.I :=
      UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr <| by
        simp only [Function.comp_def, coe_vadd]
        fun_prop
    have hF : Measurable fun t : ℝ ↦ F (t +ᵥ g • UpperHalfPlane.I) :=
      (measurable_unitarySlash k _ hf).comp hline.measurable
    rw [(H g).2 (by
      simp only [hval g hg]
      rw [← BorelSpace.measurable_eq (X := ℂ)]
      exact (hF.const_mul _).const_mul _)]
    simp only [hval g hg, interval_average_eq, intervalIntegral.integral_const_mul, mul_smul_comm]

/-- **The constant term of the adelization.** Let `J` be open and let `η` have open kernel. Let `φ`
be an adelic lift of a holomorphic function `f`, let `u ∈ GL₂(𝔸_f)` and `γ ∈ GL₂(ℚ)⁺`
with `γ_f u ∈ J`, and suppose that `F = f |ᵤ γ` is bounded at `i∞`. Then
`φ_N(g u) = η(γ_f u) (det g)^{k/2} j(g, i)^{-k} F(i∞)` for `g ∈ GL₂⁺(ℝ)`, where `F(i∞)` is the
constant term of the `q`-expansion of `F`. -/
theorem IsAdelicLift.constantTerm_ofReal_mul_ofFinite (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) {γ : GL (Fin 2) ℚ} (hγ : 0 < γ.det.val)
    (hb : IsBoundedAtImInfty (unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f))
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hu : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u ∈ J)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    constantTerm φ (ofReal g * ofFinite u) = η ⟨_, hu⟩ *
      (((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g UpperHalfPlane.I ^ (-k) *
        valueAtInfty (unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f)) := by
  obtain ⟨m, hm, hper, H⟩ := h.exists_constantTerm_eq hJ hη hf.continuous.measurable hγ hu
  rw [H g hg, intervalAverage_vadd_eq_valueAtInfty (by exact_mod_cast hm) hper
    (mdifferentiable_unitarySlash k _ hf) hb]

/-- **The constant term of the adelization on `GL₂⁺(ℝ)`.** Let `J` be open and let `η` have open
kernel. Let `f` be holomorphic and bounded at `i∞`, and let `φ` be an adelic lift of `f`. Then
`φ_N(g) = (det g)^{k/2} j(g, i)^{-k} a₀` for `g ∈ GL₂⁺(ℝ)`, where `a₀` is the constant term of the
`q`-expansion of `f`. -/
theorem IsAdelicLift.constantTerm_ofReal (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    constantTerm φ (ofReal g) =
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g UpperHalfPlane.I ^ (-k) *
        valueAtInfty f := by
  have hu : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) 1 * 1 ∈ J := by simp
  have hη1 : η ⟨_, hu⟩ = 1 := by
    rw [← map_one η]
    exact congrArg η (Subtype.ext (by simp))
  have H := h.constantTerm_ofReal_mul_ofFinite hJ hη hf (γ := 1) (by simp)
    (by simpa only [map_one, unitarySlash_one] using hb) hu hg
  rwa [hη1, map_one ofFinite, map_one (GeneralLinearGroup.map (algebraMap ℚ ℝ)),
    unitarySlash_one, mul_one, Units.val_one, one_mul] at H

/-- Let `J` be open and let `η` have open kernel. Let `f = ∑ aₙ qⁿ` be holomorphic and bounded at
`i∞`. The constant term of an adelic lift of `f` at the real matrix
`toSL2R (x + iy) = (√y, x/√y; 0, 1/√y)` is `y^{k/2} a₀`, with `y^{k/2}` written as an integral power
of `√y`. For `x = 0` this matrix is `diag(y^{1/2}, y^{-1/2})`. -/
theorem IsAdelicLift.constantTerm_ofReal_toSL2R (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) (τ : ℍ) :
    constantTerm φ (ofReal (mapGL ℝ τ.toSL2R)) = ((√τ.im : ℝ) : ℂ) ^ k * valueAtInfty f := by
  have hτ : 0 < (mapGL ℝ τ.toSL2R).det.val := by simp
  -- The factor is the one in the unitary slash of the constant function `f(i∞)`.
  rw [h.constantTerm_ofReal hJ hη hf hb hτ,
    ← unitarySlash_apply_of_det_pos k hτ (fun _ ↦ valueAtInfty f), unitarySlash_toSL2R_apply_I]

/-! ### Cuspidality -/

/-- Let `J` be open, let `η` have open kernel and let `f` be holomorphic. Let `δ ∈ SL₂(ℤ)` be such
that `f ∣[k] δ` is bounded at `i∞`. If the constant term of an adelic lift `φ` of `f` is zero at the
finite adelic matrix `δ⁻¹`, then `f ∣[k] δ` vanishes at `i∞`. -/
theorem IsAdelicLift.isZeroAtImInfty_slash (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) {δ : SL(2, ℤ)} (hb : IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)))
    (hφ : constantTerm φ (ofFinite
      (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ))⁻¹) = 0) :
    IsZeroAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) := by
  have hslash : unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ δ)) f =
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) := by
    rw [map_mapGL, unitarySlash_mapGL]
  have hδ : 0 < (mapGL ℚ δ).det.val := by simp
  -- The finite part `δ_f⁻¹` moves the cusp `δ • ∞` to `∞`.
  have hu : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ) *
      (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ))⁻¹ ∈ J := by
    rw [mul_inv_cancel]
    exact one_mem J
  obtain ⟨m, hm, hper, -⟩ := h.exists_constantTerm_eq hJ hη hf.continuous.measurable hδ hu
  have H := h.constantTerm_ofReal_mul_ofFinite hJ hη hf hδ (hslash ▸ hb) hu (g := 1) (by simp)
  rw [map_one ofReal, one_mul, hφ, eq_comm, mul_eq_zero_iff_left (Units.ne_zero _)] at H
  rw [hslash] at H hper
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hper' := periodic_comp_ofComplex_iff.2 hper
  refine (isZeroAtImInfty_iff_valueAtInfty_eq_zero hm' hper'
    (analyticAt_cuspFunction_zero hm' hper' (hf.slash k _) hb)).mpr ?_
  simpa [denom] using H

/-- Let `J` be open with `det J ⊇ Ô^×` and let `η` have open kernel. If `f` is holomorphic and
`f ∣[k] δ` vanishes at `i∞` for every `δ ∈ SL₂(ℤ)`, then the constant term of an adelic lift of `f`
is zero. -/
theorem IsAdelicLift.constantTerm_eq_zero (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f)
    (H : ∀ δ : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ))) :
    constantTerm φ = 0 := by
  refine constantTerm_eq_zero_of_forall_det_pos
    (h.continuous hJ hdet hη hf.continuous).borel_measurable
    (fun q ↦ h.ofRat_mul _) (h.ofRat_mul _) fun g u hg ↦ ?_
  obtain ⟨q, hq, j, hj, rfl⟩ := AdelicExamples.GL2.exists_glpos_mul_eq hJ hdet u
  have hq' : 0 < (q⁻¹).det.val := (mem_glpos _).mp (inv_mem hq)
  have hu : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q⁻¹ *
      (GeneralLinearGroup.map (algebraMap ℚ _) q * j) ∈ J := by
    rwa [map_inv, inv_mul_cancel_left]
  have hzero :
      IsZeroAtImInfty (unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) q⁻¹) f) := by
    rw [unitarySlash_def, ← ModularForm.rat_slash]
    exact Filter.ZeroAtFilter.smul _ (isZeroAtImInfty_rat_slash_of_forall_SL2Z H q⁻¹)
  rw [h.constantTerm_ofReal_mul_ofFinite hJ hη hf hq' hzero.isBoundedAtImInfty hu hg,
    hzero.valueAtInfty_eq_zero, mul_zero, mul_zero]

/-- **Cuspidality**, with the cusps represented by `SL₂(ℤ)`. Let `J` be open with `det J ⊇ Ô^×` and
let `η` have open kernel. Let `f` be holomorphic with `f ∣[k] δ` bounded at `i∞` for every
`δ ∈ SL₂(ℤ)`. Then the constant term of an adelic lift of `f`, of level `J` and character `η`, is
zero exactly when `f ∣[k] δ` vanishes at `i∞` for every `δ ∈ SL₂(ℤ)`. -/
theorem IsAdelicLift.cusp_iff_forall_slash (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f)
    (hb : ∀ δ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ))) :
    constantTerm φ = 0 ↔
      ∀ δ : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) :=
  ⟨fun hφ δ ↦ h.isZeroAtImInfty_slash hJ hη hf (hb δ) (by rw [hφ, Pi.zero_apply]),
    h.constantTerm_eq_zero hJ hdet hη hf⟩

/-- **Cuspidality of the adelization.** Let `J` be open with `det J ⊇ Ô^×` and let `η` have open
kernel. Let `f` be holomorphic and bounded, in weight `k`, at every cusp of the rational
intersection `Γ_J = GL₂(ℚ)^+ ∩ J`. Then the constant term `∫_{N(ℚ) \ N(𝔸)} φ(n x) dn` of an adelic
lift `φ` of `f`, of level `J` and character `η`, is zero for all `x ∈ GL₂(𝔸)` exactly when `f`
vanishes at every cusp of `Γ_J`. -/
theorem IsAdelicLift.cusp_iff (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f)
    (hb : ∀ c : OnePoint ℝ, IsCusp c (AdelicExamples.GL2.componentGroupReal J 1) →
      c.IsBoundedAt f k) :
    constantTerm φ = 0 ↔
      ∀ c : OnePoint ℝ, IsCusp c (AdelicExamples.GL2.componentGroupReal J 1) →
        c.IsZeroAt f k := by
  simp only [AdelicExamples.GL2.isCusp_componentGroupReal_iff hJ, isCusp_SL2Z_iff'] at hb ⊢
  rw [h.cusp_iff_forall_slash hJ hdet hη hf fun δ ↦
    (OnePoint.isBoundedAt_iff rfl).mp (hb _ ⟨δ, rfl⟩)]
  constructor
  · rintro H _ ⟨δ, rfl⟩
    exact (OnePoint.isZeroAt_iff rfl).mpr (H δ)
  · exact fun H δ ↦ (OnePoint.isZeroAt_iff rfl).mp (H _ ⟨δ, rfl⟩)

/-- **Cusp forms on the adelic side.** Let `J` be open with `det J ⊇ Ô^×` and let `η` have open
kernel. A holomorphic function vanishes, in weight `k`, at every cusp of `Γ_J = GL₂(ℚ)^+ ∩ J`
exactly when its adelic lift of level `J` and character `η` has moderate growth and zero constant
term. Boundedness at the cusps is not assumed: it is the condition of moderate growth. -/
theorem IsAdelicLift.hasModerateGrowth_and_constantTerm_eq_zero_iff (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) :
    HasModerateGrowth height φ ∧ constantTerm φ = 0 ↔
      ∀ c : OnePoint ℝ, IsCusp c (AdelicExamples.GL2.componentGroupReal J 1) →
        c.IsZeroAt f k := by
  rw [h.hasModerateGrowth_iff hJ hdet hη hf]
  refine ⟨fun ⟨hb, hφ⟩ ↦ (h.cusp_iff hJ hdet hη hf hb).mp hφ, fun H ↦ ?_⟩
  have hb := fun c hc g hg ↦ (H c hc g hg).isBoundedAtImInfty
  exact ⟨hb, (h.cusp_iff hJ hdet hη hf hb).mpr H⟩

/-! ### Levels `K₀(N)` and `K₁(N)` -/

section Level

variable {N : ℕ} [NeZero N]

/-- **Level `K₀(N)` with nebentypus `χ`**: for a holomorphic function `f` bounded at the cusps of
`Γ₀(N)`, the constant term of an adelic lift is zero exactly when `f` vanishes at every cusp of
`Γ₀(N)`. -/
theorem IsAdelicLift.cusp_level0_iff {χ : (ZMod N)ˣ →* ℂˣ}
    (h : IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f φ) (hf : MDiff f)
    (hb : ∀ c : OnePoint ℝ, IsCusp c ((Gamma0 N).map (mapGL ℝ)) → c.IsBoundedAt f k) :
    constantTerm φ = 0 ↔
      ∀ c : OnePoint ℝ, IsCusp c ((Gamma0 N).map (mapGL ℝ)) → c.IsZeroAt f k := by
  rw [← AdelicExamples.GL2.componentGroupReal_level0] at hb ⊢
  exact h.cusp_iff (isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    (map_det_level0 ℚ _).ge (isOpen_ker_levelCharacter N χ) hf hb

/-- **Level `K₁(N)`**: for a holomorphic function `f` bounded at the cusps of `Γ₁(N)`, the constant
term of an adelic lift, for the trivial character, is zero exactly when `f` vanishes at every cusp
of `Γ₁(N)`. -/
theorem IsAdelicLift.cusp_level1_iff
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ) (hf : MDiff f)
    (hb : ∀ c : OnePoint ℝ, IsCusp c ((Gamma1 N).map (mapGL ℝ)) → c.IsBoundedAt f k) :
    constantTerm φ = 0 ↔
      ∀ c : OnePoint ℝ, IsCusp c ((Gamma1 N).map (mapGL ℝ)) → c.IsZeroAt f k := by
  rw [← AdelicExamples.GL2.componentGroupReal_level1] at hb ⊢
  exact h.cusp_iff (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    (map_det_level1 ℚ _).ge (by simp [MonoidHom.ker_one]) hf hb

/-- **Cusp forms for `Γ₁(N)`**: a modular form for `Γ₁(N)` is a cusp form exactly when its
adelization has zero constant term. -/
theorem constantTerm_adelize_eq_zero_iff_isCuspForm_Gamma1
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    constantTerm (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) = 0 ↔ f.IsCuspForm := by
  rw [(isAdelicLift_slashInvariantForm_Gamma1 f).cusp_level1_iff (ModularFormClass.holo f)
    fun _ hc ↦ ModularFormClass.bdd_at_cusps f hc, ModularForm.isCuspForm_iff]

/-- The adelization of a cusp form of weight `k` for `Γ₁(N)` has zero constant term. -/
theorem constantTerm_adelize_eq_zero_of_cuspForm_Gamma1 {F : Type*} [FunLike F ℍ ℂ]
    [CuspFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    constantTerm (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) = 0 :=
  ((isAdelicLift_slashInvariantForm_Gamma1 f).cusp_level1_iff (ModularFormClass.holo f)
    fun _ hc ↦ ModularFormClass.bdd_at_cusps f hc).mpr fun _ hc ↦ CuspFormClass.zero_at_cusps f hc

end Level

end AdelicGL2

end TauCeti
