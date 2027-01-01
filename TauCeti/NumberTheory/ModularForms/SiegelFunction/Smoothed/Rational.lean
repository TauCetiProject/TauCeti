/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Ring
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothed.ModularUnit
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothing
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothed.Distribution
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothed.GeneralLinear

/-!
# Kato's rational Siegel units

For `c` prime to `6`, Kato's smoothed Siegel unit `c-g_{a/N}`, with index `a ∈ (ℤ/Nℤ)²` such that
`c a ≠ 0`, is a unit of the ring `𝒪(Y(N))_ℚ` (`TauCeti.modularFunctionRing`) of modular functions
of level `N` with Fourier coefficients in `ℚ(ζ_N)` and no pole on the open modular curve
(`TauCeti.ModularForm.smoothedSiegelRingUnit`). It depends on the auxiliary integer `c`. Kato
removes this dependence in `𝒪(Y(N))_ℚˣ ⊗ ℚ`, written additively here: the **rational Siegel unit**
is

`g_{a/N} = [c-g_{a/N}] / (c² - 1)` for any `c > 1` prime to `6` with `c a = a`

(`TauCeti.ModularForm.rationalSiegelUnit`). For example, at level `4` the index `a = (2, 0)` is
fixed by `c = 5` and `c = 7`, and `[5-g_{a/4}] / 24 = [7-g_{a/4}] / 48`.

The quotient does not depend on `c` because of the auxiliary identity
`c-g_{a/N}^{d²} d-g_{c a/N} = d-g_{a/N}^{c²} c-g_{d a/N}`, which holds with no root of unity. The
same identity gives the smoothing formula `[c-g_{a/N}] = c² g_{a/N} - g_{c a/N}` for every `c` prime
to `6` with `c a ≠ 0`, and not only for those which fix `a`. The definition below uses the auxiliary
integer `c = 6 N + 1`, which is prime to `6` and fixes every index of level `N`.
`TauCeti.ModularForm.rationalSiegelUnit_eq_inv_smul` shows that the choice does not matter.

There is no Siegel unit of index `0`, and `g_0` is set to be `0`. With this convention the action of
`GL(2, ℤ/Nℤ)` and the level maps are described by formulas valid for every index.

## Main results

* `TauCeti.ModularForm.smoothedSiegelRingUnit`: `c-g_{a/N}` as a unit of `𝒪(Y(N))_ℚ`, with the
  auxiliary identity `smoothedSiegelRingUnit_pow_sq_mul_smoothedSiegelRingUnit`.
* `TauCeti.ModularForm.rationalSiegelUnit`: the rational Siegel unit `g_{a/N}`.
* `TauCeti.ModularForm.rationalSiegelUnit_eq_inv_smul`: it does not depend on `c`.
* `TauCeti.ModularForm.one_tmul_smoothedSiegelRingUnit`: the smoothing formula.
* `TauCeti.ModularForm.baseChange_modularFunctionRingGLAction_rationalSiegelUnit`:
  `γ ∈ GL(2, ℤ/Nℤ)` sends `g_{a/N}` to `g_{a γ/N}`.
* `TauCeti.ModularForm.baseChange_modularFunctionRingMap_rationalSiegelUnit`: the pullback to a
  higher level does not change the fractional index.
* `TauCeti.ModularForm.sum_rationalSiegelUnit_eq`: the distribution relation
  `∑_{A β = α} g_β = g_α` for `α ≠ 0`, in which both coordinates of `β` vary.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290: §§1.3–1.5 (the auxiliary identity and the rational units `g_{α,β}`), §1.6 (the
  action of `GL₂(ℤ/N)`) and Lemma 1.7 (the distribution relation).
* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface Additive
open scoped Matrix TensorProduct

namespace TauCeti.ModularForm

variable {N c d : ℕ} [NeZero N] {a : Fin 2 → ZMod N}

/-! ### The smoothed Siegel units in `𝒪(Y(N))_ℚˣ` -/

omit [NeZero N] in
/-- For an integral lift `b` of `a`, the condition `c b ∈ N ℤ²` says that `c a = 0`. -/
private theorem forall_dvd_mul_iff_smul_eq_zero {b : Fin 2 → ℤ}
    (hb : ∀ j, (b j : ZMod N) = a j) : (∀ j, (N : ℤ) ∣ c * b j) ↔ c • a = 0 := by
  simp [funext_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hb]

/-- For `c` prime to `6` with `c a ≠ 0`, there is a unit of `𝒪(Y(N))_ℚ` which is `c-g_{b/N}` for
every integral lift `b` of `a`. -/
private theorem exists_coe_eq_smoothedSiegelUnit (hc : c.Coprime 6) (ha : c • a ≠ 0) :
    ∃ u : (modularFunctionRing N)ˣ, ∀ b : Fin 2 → ℤ, (∀ j, (b j : ZMod N) = a j) →
      (((u : modularFunctionRing N) : modularFunctionField N) :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
        smoothedSiegelUnit N c b := by
  choose b hb using fun j ↦ ZMod.intCast_surjective (a j)
  have hb₀ : ¬ ∀ j, (N : ℤ) ∣ c * b j := (forall_dvd_mul_iff_smul_eq_zero hb).not.mpr ha
  have hval := smoothedSiegelUnit_ofQuotient_mk hb₀ (twelve_dvd_gcd_mul_sq_sub_one_of_coprime N hc)
  have hmem : (⟨smoothedSiegelUnit N c b, smoothedSiegelUnit_mem_modularFunctionField⟩ :
      modularFunctionField N) ∈ modularFunctionRing N :=
    mem_modularFunctionRing.mpr fun τ ↦ by simp [hval τ]
  obtain ⟨u, hu⟩ := (isUnit_modularFunctionRing_iff (F := ⟨_, hmem⟩)).mpr fun τ ↦ by
    rw [hval τ, Ne, OnePoint.coe_eq_coe]
    exact smoothedTheta_intCast_div_ne_zero hb₀ τ
  refine ⟨u, fun b' hb' ↦ ?_⟩
  rw [hu]
  exact smoothedSiegelUnit_eq_of_intCast_eq fun j ↦ (hb j).trans (hb' j).symm

/-- **Kato's smoothed Siegel unit as a unit of `𝒪(Y(N))_ℚ`.** For `c` prime to `6` and an index
`a ∈ (ℤ/Nℤ)²` with `c a ≠ 0`, the modular unit `c-g_{a/N}` of level `N`. As a meromorphic function
on `X(N)` it is `TauCeti.ModularForm.smoothedSiegelUnit N c b` for any integral lift `b` of `a`
(`TauCeti.ModularForm.coe_smoothedSiegelRingUnit`). -/
def smoothedSiegelRingUnit (hc : c.Coprime 6) (a : Fin 2 → ZMod N) (ha : c • a ≠ 0) :
    (modularFunctionRing N)ˣ :=
  (exists_coe_eq_smoothedSiegelUnit hc ha).choose

/-- The unit `c-g_{a/N}` of `𝒪(Y(N))_ℚ` is the meromorphic function `c-g_{b/N}` on `X(N)`, for any
integral lift `b` of `a`. -/
theorem coe_smoothedSiegelRingUnit (hc : c.Coprime 6) (ha : c • a ≠ 0) {b : Fin 2 → ℤ}
    (hb : ∀ j, (b j : ZMod N) = a j) :
    (((smoothedSiegelRingUnit hc a ha : modularFunctionRing N) : modularFunctionField N) :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      smoothedSiegelUnit N c b :=
  (exists_coe_eq_smoothedSiegelUnit hc ha).choose_spec b hb

/-- **The auxiliary identity** `c-g_{a/N}^{d²} d-g_{c a/N} = d-g_{a/N}^{c²} c-g_{d a/N}` in
`𝒪(Y(N))_ℚˣ`, for `c` and `d` prime to `6` with `c d a ≠ 0`. -/
theorem smoothedSiegelRingUnit_pow_sq_mul_smoothedSiegelRingUnit (hc : c.Coprime 6)
    (hd : d.Coprime 6) (hcda : (c * d) • a ≠ 0) :
    smoothedSiegelRingUnit hc a (fun h ↦ hcda (by rw [mul_comm, mul_smul, h, smul_zero])) ^
          (d ^ 2) *
        smoothedSiegelRingUnit hd (c • a) (by rwa [← mul_smul, mul_comm]) =
      smoothedSiegelRingUnit hd a (fun h ↦ hcda (by rw [mul_smul, h, smul_zero])) ^ (c ^ 2) *
        smoothedSiegelRingUnit hc (d • a) (by rwa [← mul_smul]) := by
  choose b hb using fun j ↦ ZMod.intCast_surjective (a j)
  have hsmul (k : ℕ) (j : Fin 2) : (((k • b) j : ℤ) : ZMod N) = (k • a) j := by simp [hb]
  refine Units.ext (Subtype.ext (Subtype.ext ?_))
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Subring.coe_mul,
    Subfield.coe_mul, SubmonoidClass.coe_pow, coe_smoothedSiegelRingUnit _ _ hb,
    coe_smoothedSiegelRingUnit _ _ (hsmul _)]
  have h2 : 2 ∣ 6 := by norm_num
  exact smoothedSiegelUnit_pow_sq_mul_smoothedSiegelUnit
    (Nat.coprime_two_right.mp (hc.coprime_dvd_right h2))
    (Nat.coprime_two_right.mp (hd.coprime_dvd_right h2))

/-- **`GL(2, ℤ/Nℤ)` permutes the units `c-g_{a/N}` of `𝒪(Y(N))_ℚ`** through their indices: `γ`
sends `c-g_{a/N}` to `c-g_{a γ/N}`. -/
theorem map_modularFunctionRingGLAction_smoothedSiegelRingUnit (hc : c.Coprime 6)
    (ha : c • a ≠ 0) (γ : GL (Fin 2) (ZMod N)) (haγ : c • (a ᵥ* γ.val) ≠ 0) :
    Units.map ((unop (modularFunctionRingGLAction N γ) : modularFunctionRing N ≃+* _) :
          modularFunctionRing N →* modularFunctionRing N)
        (smoothedSiegelRingUnit hc a ha) =
      smoothedSiegelRingUnit hc (a ᵥ* γ.val) haγ := by
  choose b hb using fun j ↦ ZMod.intCast_surjective (a j)
  choose b' hb' using fun j ↦ ZMod.intCast_surjective ((a ᵥ* γ.val) j)
  refine Units.ext (Subtype.ext (Subtype.ext ?_))
  have h : ((smoothedSiegelRingUnit hc a ha : modularFunctionRing N) : modularFunctionField N) =
      ⟨smoothedSiegelUnit N c b, smoothedSiegelUnit_mem_modularFunctionField⟩ :=
    Subtype.ext (coe_smoothedSiegelRingUnit hc ha hb)
  rw [coe_smoothedSiegelRingUnit hc haγ hb', Units.coe_map]
  refine (congrArg _ ((coe_unop_modularFunctionRingGLAction_apply γ _).trans
    (congrArg _ h))).trans ?_
  exact coe_unop_modularFunctionFieldGLAction_smoothedSiegelUnit hc γ
    ((funext hb').trans (by rw [funext hb]))

/-- **The level maps on the units `c-g_{a/M}`.** For `N = M k`, the pullback along `Y(N) → Y(M)`
of the unit `c-g_{a/M}` of level `M` is the unit `c-g_{k a/N}` of level `N`, with the same
fractional index. -/
theorem map_modularFunctionRingMap_smoothedSiegelRingUnit {M k : ℕ} [NeZero M] (h : M * k = N)
    (hc : c.Coprime 6) {a : Fin 2 → ZMod M} (ha : c • a ≠ 0)
    (hka : c • (fun j ↦ ZMod.mulCastHom k h (a j)) ≠ 0) :
    Units.map (modularFunctionRingMap (Dvd.intro k h) :
          modularFunctionRing M →* modularFunctionRing N) (smoothedSiegelRingUnit hc a ha) =
      smoothedSiegelRingUnit hc (fun j ↦ ZMod.mulCastHom k h (a j)) hka := by
  choose b hb using fun j ↦ ZMod.intCast_surjective (a j)
  have hk : N / M = k := by rw [← h, Nat.mul_div_cancel_left _ (NeZero.pos M)]
  have hkb (j : Fin 2) : (((k • b) j : ℤ) : ZMod N) = ZMod.mulCastHom k h (a j) := by
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.intCast_natCast_mul_eq_mulCastHom k h, hb]
  refine Units.ext (Subtype.ext (Subtype.ext ?_))
  rw [coe_smoothedSiegelRingUnit hc hka hkb, Units.coe_map, MonoidHom.coe_ofClass,
    coe_modularFunctionRingMap_apply, coe_modularFunctionFieldMap_apply,
    coe_smoothedSiegelRingUnit hc ha hb,
    compactifiedQuotientComap_smoothedSiegelUnit (Dvd.intro k h)
      (twelve_dvd_gcd_mul_sq_sub_one_of_coprime M hc), hk]

/-! ### The rational Siegel units -/

omit [NeZero N] in
private theorem coprime_six_mul_add_one : (6 * N + 1).Coprime 6 := by simp

omit [NeZero N] in
private theorem six_mul_add_one_smul (a : Fin 2 → ZMod N) : (6 * N + 1) • a = a := by
  ext j
  simp

private theorem six_mul_add_one_sq_sub_one_ne_zero :
    (((6 * N + 1 : ℕ) : ℚ) ^ 2 - 1) ≠ 0 := by
  have : (0 : ℚ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  push_cast
  nlinarith

variable (N) in
/-- **Kato's rational Siegel unit** `g_{a/N}` with index `a ∈ (ℤ/Nℤ)²`, as an element of
`𝒪(Y(N))_ℚˣ ⊗ ℚ`, written additively. For `a ≠ 0` it is `[c-g_{a/N}] / (c² - 1)` for any `c > 1`
prime to `6` with `c a = a` (`TauCeti.ModularForm.rationalSiegelUnit_eq_inv_smul`); the definition
uses `c = 6 N + 1`. There is no Siegel unit of index `0`, and the value there is `0`. -/
def rationalSiegelUnit (a : Fin 2 → ZMod N) : ℚ ⊗[ℤ] Additive (modularFunctionRing N)ˣ :=
  if ha : a = 0 then 0 else (((6 * N + 1 : ℕ) : ℚ) ^ 2 - 1)⁻¹ ⊗ₜ
    ofMul (smoothedSiegelRingUnit coprime_six_mul_add_one a (by rwa [six_mul_add_one_smul]))

/-- The rational Siegel unit of index `0` is `0`, by convention. -/
@[simp]
theorem rationalSiegelUnit_zero : rationalSiegelUnit N 0 = 0 := by
  rw [rationalSiegelUnit, dite_eq_left rfl]

private theorem one_tmul_smoothedSiegelRingUnit_six_mul_add_one (ha : (6 * N + 1) • a ≠ 0) :
    (1 : ℚ) ⊗ₜ[ℤ] ofMul (smoothedSiegelRingUnit coprime_six_mul_add_one a ha) =
      (((6 * N + 1 : ℕ) : ℚ) ^ 2 - 1) • rationalSiegelUnit N a := by
  have ha₀ : a ≠ 0 := by rwa [six_mul_add_one_smul] at ha
  rw [rationalSiegelUnit, dite_eq_right ha₀, TensorProduct.smul_tmul', smul_eq_mul,
    mul_inv_cancel₀ six_mul_add_one_sq_sub_one_ne_zero]

/-- **The smoothing formula** (Kato, §1.5): `[c-g_{a/N}] = c² g_{a/N} - g_{c a/N}` in
`𝒪(Y(N))_ℚˣ ⊗ ℚ`, for every `c` prime to `6` with `c a ≠ 0`. -/
theorem one_tmul_smoothedSiegelRingUnit (hc : c.Coprime 6) (ha : c • a ≠ 0) :
    (1 : ℚ) ⊗ₜ[ℤ] ofMul (smoothedSiegelRingUnit hc a ha) =
      rationalSmoothing c (rationalSiegelUnit N a) (rationalSiegelUnit N (c • a)) := by
  have hmul : (c * (6 * N + 1)) • a ≠ 0 := by rwa [mul_smul, six_mul_add_one_smul]
  have h := congrArg (fun u ↦ (1 : ℚ) ⊗ₜ[ℤ] ofMul u)
    (smoothedSiegelRingUnit_pow_sq_mul_smoothedSiegelRingUnit hc
      (coprime_six_mul_add_one (N := N)) hmul)
  simp only [ofMul_mul, ofMul_pow, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    one_tmul_smoothedSiegelRingUnit_six_mul_add_one, six_mul_add_one_smul,
    ← Nat.cast_smul_eq_nsmul ℚ] at h
  refine smul_right_injective _ (six_mul_add_one_sq_sub_one_ne_zero (N := N)) ?_
  simp only [rationalSmoothing_eq]
  push_cast at h ⊢
  linear_combination (norm := module) h

/-- **Independence of the auxiliary integer** (Kato, §1.4): `g_{a/N} = [c-g_{a/N}] / (c² - 1)` for
every `c ≠ 1` prime to `6` with `c a = a`. -/
theorem rationalSiegelUnit_eq_inv_smul (hc : c.Coprime 6) (hc₁ : c ≠ 1) (ha : a ≠ 0)
    (hca : c • a = a) :
    rationalSiegelUnit N a = ((c : ℚ) ^ 2 - 1)⁻¹ •
      ((1 : ℚ) ⊗ₜ[ℤ] ofMul (smoothedSiegelRingUnit hc a (by rwa [hca]))) := by
  have hc' : (c : ℚ) ^ 2 - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, pow_eq_one_iff_of_nonneg (Nat.cast_nonneg c) two_ne_zero]
    exact_mod_cast hc₁
  rw [one_tmul_smoothedSiegelRingUnit, hca, rationalSmoothing_self, inv_smul_smul₀ hc']

/-- A ring homomorphism which sends `c-g_{a/M}` to `c-g_{b/N}` for `c = 6 N + 1` sends `g_{a/M}`
to `g_{b/N}`. -/
private theorem baseChange_map_rationalSiegelUnit {M : ℕ} [NeZero M] {a : Fin 2 → ZMod M}
    {b : Fin 2 → ZMod N} (f : modularFunctionRing M →* modularFunctionRing N) (ha : a ≠ 0)
    (hMN : (6 * N + 1) • a = a) (hb : b ≠ 0)
    (hf : Units.map f (smoothedSiegelRingUnit (coprime_six_mul_add_one (N := N)) a
        (by rwa [hMN])) =
      smoothedSiegelRingUnit coprime_six_mul_add_one b (by rwa [six_mul_add_one_smul])) :
    (Units.map f).toAdditive.toIntLinearMap.baseChange ℚ (rationalSiegelUnit M a) =
      rationalSiegelUnit N b := by
  have hc₁ : 6 * N + 1 ≠ 1 := by simp [NeZero.ne N]
  rw [rationalSiegelUnit_eq_inv_smul coprime_six_mul_add_one hc₁ ha hMN,
    rationalSiegelUnit_eq_inv_smul coprime_six_mul_add_one hc₁ hb (six_mul_add_one_smul b),
    map_smul, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, hf]

/-- **`GL(2, ℤ/Nℤ)` permutes the rational Siegel units** (Kato, §1.6): `γ` sends `g_{a/N}` to
`g_{a γ/N}`, with the row vector `a` multiplied on the right by `γ`. For example, at level `5` the
upper shear `[[1, 1], [0, 1]]` sends `g_{(1/5, 0)}` to `g_{(1/5, 1/5)}`. -/
theorem baseChange_modularFunctionRingGLAction_rationalSiegelUnit (γ : GL (Fin 2) (ZMod N))
    (a : Fin 2 → ZMod N) :
    (Units.map ((unop (modularFunctionRingGLAction N γ) : modularFunctionRing N ≃+* _) :
        modularFunctionRing N →* modularFunctionRing N)).toAdditive.toIntLinearMap.baseChange ℚ
        (rationalSiegelUnit N a) =
      rationalSiegelUnit N (a ᵥ* γ.val) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have haγ : a ᵥ* γ.val ≠ 0 := fun h ↦ ha <|
    Matrix.vecMul_injective_of_isUnit γ.isUnit (h.trans (Matrix.zero_vecMul _).symm)
  exact baseChange_map_rationalSiegelUnit _ ha (six_mul_add_one_smul a) haγ
    (map_modularFunctionRingGLAction_smoothedSiegelRingUnit _ _ γ _)

/-- The rational Siegel units are even in the index: `g_{-a/N} = g_{a/N}`. -/
@[simp]
theorem rationalSiegelUnit_neg (a : Fin 2 → ZMod N) :
    rationalSiegelUnit N (-a) = rationalSiegelUnit N a := by
  have h := baseChange_modularFunctionRingGLAction_rationalSiegelUnit (-1) a
  rw [modularFunctionRingGLAction_neg,
    baseChange_modularFunctionRingGLAction_rationalSiegelUnit 1 a] at h
  simpa [Matrix.vecMul_neg] using h.symm

/-- **The level maps on the rational Siegel units.** For `N = M k`, the pullback along
`Y(N) → Y(M)` of `g_{a/M}` is `g_{k a/N}`, with the same fractional index. -/
theorem baseChange_modularFunctionRingMap_rationalSiegelUnit {M k : ℕ} [NeZero M] (h : M * k = N)
    (a : Fin 2 → ZMod M) :
    (Units.map (modularFunctionRingMap (Dvd.intro k h) :
        modularFunctionRing M →* modularFunctionRing N)).toAdditive.toIntLinearMap.baseChange ℚ
        (rationalSiegelUnit M a) =
      rationalSiegelUnit N fun j ↦ ZMod.mulCastHom k h (a j) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [← Pi.zero_def]
  have hk : k ≠ 0 := right_ne_zero_of_mul (h.trans_ne (NeZero.ne N))
  have hka : (fun j ↦ ZMod.mulCastHom k h (a j)) ≠ 0 := fun h₀ ↦ ha <| funext fun j ↦
    ZMod.mulCastHom_injective k h hk ((congrFun h₀ j).trans (map_zero _).symm)
  have hN : (N : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Dvd.intro k h)
  exact baseChange_map_rationalSiegelUnit _ ha (by ext j; simp [hN]) hka
    (map_modularFunctionRingMap_smoothedSiegelRingUnit h _ _ _)

/-- **The distribution relation of the rational Siegel units** (Kato, Lemma 1.7). For `A ≥ 1` and
`α = a/N ≠ 0`, the sum of `g_β` over the `A²` solutions `β ∈ (ℚ/ℤ)²` of `A β = α` is `g_α`. The
solutions are `β = b/(A N)` for the indices `b` of level `A N` which reduce to `a` modulo `N`, and
`g_α` is pulled back to level `A N`, where its index is `A a`
(`TauCeti.ModularForm.baseChange_modularFunctionRingMap_rationalSiegelUnit`).

The relation fails for `a = 0`: at `N = 1` and `A = 2` the right-hand side is `0`, and the left-hand
side is the class of the product of the three Siegel functions of order `2`, which is the constant
`2` times a root of unity. -/
theorem sum_rationalSiegelUnit_eq (A : ℕ) [NeZero A] (ha : a ≠ 0) :
    ∑ b ∈ {b : Fin 2 → ZMod (A * N) | ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ b = a},
        rationalSiegelUnit (A * N) b =
      rationalSiegelUnit (A * N) fun j ↦ ZMod.mulCastHom A (mul_comm N A) (a j) := by
  rw [ZMod.sum_filter_castHom_comp_eq_sum_range_sum_range]
  have hc := coprime_six_mul_add_one (N := A * N)
  have hc₂ : Odd (6 * (A * N) + 1) :=
    Nat.coprime_two_right.mp (hc.coprime_dvd_right (by norm_num))
  have hcA : (6 * (A * N) + 1).Coprime A := by
    rw [show 6 * (A * N) + 1 = 1 + 6 * N * A by ring]
    simp
  have hb (i j : ℕ) : (6 * (A * N) + 1) • ![(((a 0).val + N * i : ℕ) : ZMod (A * N)),
      (((a 1).val + N * j : ℕ) : ZMod (A * N))] ≠ 0 := by
    rw [six_mul_add_one_smul]
    refine fun h ↦ ha (funext fun k ↦ ?_)
    have hk := congrArg (ZMod.castHom (dvd_mul_left N A) (ZMod N)) (congrFun h k)
    rw [Pi.zero_apply, map_zero] at hk
    rw [Pi.zero_apply, ← hk]
    fin_cases k <;> simp [-ZMod.castHom_apply]
  have hAa : (6 * (A * N) + 1) • (fun j ↦ ZMod.mulCastHom A (mul_comm N A) (a j)) ≠ 0 := by
    rw [six_mul_add_one_smul]
    exact fun h ↦ ha <| funext fun j ↦ ZMod.mulCastHom_injective A (mul_comm N A) (NeZero.ne A)
      ((congrFun h j).trans (map_zero _).symm)
  -- The distribution relation of the smoothed units, for the auxiliary integer `6 A N + 1`.
  have key : ∏ i ∈ Finset.range A, ∏ j ∈ Finset.range A, smoothedSiegelRingUnit hc _ (hb i j) =
      smoothedSiegelRingUnit hc _ hAa := by
    refine Units.ext (Subtype.ext (Subtype.ext ?_))
    have hval (k : Fin 2) : ((((a k).val : ℕ) : ℤ) : ZMod N) = a k := by simp
    rw [coe_smoothedSiegelRingUnit hc hAa (b := A • fun k ↦ (((a k).val : ℕ) : ℤ)) fun j ↦ by
        rw [Pi.smul_apply, nsmul_eq_mul, ZMod.intCast_natCast_mul_eq_mulCastHom A (mul_comm N A),
          hval], ← prod_prod_smoothedSiegelUnit hc₂ hcA]
    simp only [Units.coe_prod, SubmonoidClass.coe_finsetProd]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    exact coe_smoothedSiegelRingUnit hc (hb i j) fun k ↦ by fin_cases k <;> simp
  have h := congrArg (fun u ↦ (1 : ℚ) ⊗ₜ[ℤ] ofMul u) key
  simp only [ofMul_prod, TensorProduct.tmul_sum,
    one_tmul_smoothedSiegelRingUnit_six_mul_add_one, ← Finset.smul_sum] at h
  exact smul_right_injective _ (six_mul_add_one_sq_sub_one_ne_zero (N := A * N)) h

end TauCeti.ModularForm
