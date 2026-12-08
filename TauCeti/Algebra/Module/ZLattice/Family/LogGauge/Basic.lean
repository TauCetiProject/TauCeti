/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.BaseChange.Basic
public import TauCeti.Algebra.Module.ZLattice.Family.CyclicQuotient
public import TauCeti.Algebra.Module.ZLattice.Family.LogTwist.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Branch

/-!
# The logarithmic gauge of a cyclic quotient of a family of tori

Let `D_t` be the disc of radius `r ^ m` about `0` and `P : D_t → (Λ →ₗ[ℤ] E)` a family of
periods, with family of tori `Y = (D_t × E)/Λ`. Its pullback along the power map
`β_m : D_z → D_t`, `z ↦ z ^ m`, from the disc `D_z` of radius `r` is the family
`X = (D_z × E)/Λ` with periods `P (z ^ m)` (`TauCeti.powPullbackPeriod`). Fix `l : Λ`. The
rotation by an `m`-th root of unity `ζ` acts on `X` by
`ζ • [z, e] = [ζ z, e + (log ζ / 2πi) • P (z ^ m) l]`
(`TauCeti.logTranslationMulAction`): the linear part is trivial and the translation part is the
normalized pure translation. Any logarithm of `ζ` may be used in this formula, since two of them
change the translation by a period (`TauCeti.logTranslationMulAction_smul_mk_of_exp_eq`); for the
generator `ζ = exp (2πi / m)` the translation is `(1 / m) • P (z ^ m) l`. The action and cyclic
quotient depend only on the class of `l` modulo `mΛ`
(`TauCeti.logTranslationMulAction_add_nsmul`, `TauCeti.logTranslationQuotientAddNsmulEquiv`). Let
`Q = X / C_m` be the orbit space, with its coordinate `t = z ^ m`
(`TauCeti.torusFamilyCyclicQuotientProjection`) and quotient atlas
`TauCeti.logTranslationQuotientChartedSpace`.

Over the punctured disc `D_t*` the cyclic quotient is canonically the family `Y` itself, by the
*logarithmic gauge*
`G [z, e] = [z ^ m, e - (log z / 2πi) • P (z ^ m) l]`.
Here too the logarithm of `z` is any branch: a change of branch by `2πi k` changes the
representative of `G` by the period `-k • P (z ^ m) l`
(`TauCeti.torusFamilyLogGauge_mk_of_exp_eq`), so the local formulas patch to a single map
`X* → Y*`. Replacing `z` by `ζ z` adds `log ζ` to the logarithm, which
cancels the translation of the action, so `G` is invariant under the rotations
(`TauCeti.torusFamilyLogGauge_smul`) and descends to `Q* → Y*`. Its inverse sends `[t, e]` to the
class of `[z, e + (log z / 2πi) • P t l]` for any `m`-th root `z` of `t` and any logarithm of `z`
(`TauCeti.torusFamilyLogGaugeEquiv_symm_mk`). The result is an equivalence over `D_t*`
(`TauCeti.torusFamilyLogGaugeEquiv`), and for continuous periods a homeomorphism
(`TauCeti.torusFamilyLogGaugeHomeomorph`). The period family `P` remains varying throughout.

Over the centre the gauge has no meaning: the logarithm has no limit at `0`, and the cyclic
quotient need not be locally a family of tori there.

## Main definitions

* `TauCeti.powPullbackPeriod`: the pullback of a family of periods along `z ↦ z ^ m`.
* `TauCeti.logTranslationMulAction`: the action of the `m`-th roots of unity on the pulled-back
  family by rotation and normalized translation.
* `TauCeti.logTranslationQuotientChartedSpace`: the quotient atlas on `Q = X / C_m` for a free
  normalized pure translation action.
* `TauCeti.logTranslationQuotientAddNsmulEquiv`: canonical identification of the cyclic quotients
  for `l + m • μ` and `l`.
* `TauCeti.logTranslationQuotientNonzeroOpens`: the punctured cyclic quotient `{t ≠ 0}` for
  `TauCeti.logTranslationMulAction`.
* `TauCeti.torusFamilyLogGauge`: the logarithmic gauge `X → Y`, meaningful over `z ≠ 0`.
* `TauCeti.torusFamilyLogGaugeEquiv`: the equivalence `Q* ≃ Y*` over `D_t*`.
* `TauCeti.torusFamilyLogGaugeHomeomorph`: the same equivalence as a homeomorphism.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
-/

public section

open MulAction Set Filter Topology Complex
open scoped Real

namespace TauCeti

section

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E)

/-! ### The pulled-back family and its normalized translation action -/

variable (m r) in
/-- The pullback of a family of periods over the disc of radius `r ^ m` along the power map
`z ↦ z ^ m` from the disc of radius `r`: the periods at `z` are those of `P` at `z ^ m`. -/
noncomputable def powPullbackPeriod : rootsOfUnityBall m r → Λ →ₗ[ℤ] E :=
  fun z ↦ P (rootsOfUnityBall.powMap m r z)

/-- The pullback of periods is composition with the power map `z ↦ z ^ m`. -/
theorem powPullbackPeriod_eq_comp :
    powPullbackPeriod m r P = P ∘ rootsOfUnityBall.powMap m r := (rfl)

/-- The periods of the pullback at `z` are those of `P` at `z ^ m`. -/
@[simp] theorem powPullbackPeriod_apply (z : rootsOfUnityBall m r) :
    powPullbackPeriod m r P z = P (rootsOfUnityBall.powMap m r z) := (rfl)

/-- Pulling back periods preserves injectivity at the corresponding base point. -/
theorem powPullbackPeriod_injective (z : rootsOfUnityBall m r)
    (hinj : Function.Injective (P (rootsOfUnityBall.powMap m r z))) :
    Function.Injective (powPullbackPeriod m r P z) := by
  simpa only [powPullbackPeriod_apply] using hinj

/-- Pullback along the power map preserves continuity of each period. -/
theorem continuous_powPullbackPeriod [TopologicalSpace E] {l : Λ}
    (hP : Continuous fun t ↦ P t l) :
    Continuous fun z ↦ powPullbackPeriod m r P z l := by
  simpa only [powPullbackPeriod_apply, Function.comp_def] using
    hP.comp rootsOfUnityBall.continuous_powMap

/-- Pulling back periods preserves discreteness of their ranges. -/
instance [TopologicalSpace E] (z : rootsOfUnityBall m r)
    [DiscreteTopology (LinearMap.range (P (rootsOfUnityBall.powMap m r z)))] :
    DiscreteTopology (LinearMap.range (powPullbackPeriod m r P z)) := by
  rw [powPullbackPeriod_apply]
  infer_instance

/-- Pulling back periods preserves the full-lattice property of their ranges. -/
instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] F)
    (z : rootsOfUnityBall m r)
    [DiscreteTopology (LinearMap.range (P (rootsOfUnityBall.powMap m r z)))]
    [IsZLattice ℝ (LinearMap.range (P (rootsOfUnityBall.powMap m r z)))] :
    IsZLattice ℝ (LinearMap.range (powPullbackPeriod m r P z)) := by
  simpa only [powPullbackPeriod_apply] using
    (inferInstance : IsZLattice ℝ (LinearMap.range (P (rootsOfUnityBall.powMap m r z))))

/-- The pulled-back periods are invariant under the rotations. This is the period-equivariance
law of `TauCeti.torusFamilyAffineMulAction` for the trivial linear part and the trivial
representation on `Λ`. -/
theorem powPullbackPeriod_smul_apply (ζ : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r) (l : Λ) :
    powPullbackPeriod m r P (ζ • z) (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ ζ l) =
      AddMonoidHom.id E (powPullbackPeriod m r P z l) := by
  simp

section NormalizedAction

variable [Module ℂ E]

section

variable (l : Λ)

/-- The translation part of the normalized pure translation action: the rotation by `ζ` sends
the fibre over `z` to the fibre over `ζ z`, translating by `(log ζ / 2πi) • P (z ^ m) l`. -/
noncomputable def logTranslationSection (ζ : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r) :
    letI := periodAddAction (powPullbackPeriod m r P)
    AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E) :=
  Quotient.mk _ (ζ • z, (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • powPullbackPeriod m r P z l)

/-- The translation section of `ζ` at `z` lies over `ζ z`. -/
@[simp] theorem torusFamilyProjection_logTranslationSection (ζ : rootsOfUnity m ℂ)
    (z : rootsOfUnityBall m r) :
    torusFamilyProjection (powPullbackPeriod m r P) (logTranslationSection P l ζ z) = ζ • z :=
  torusFamilyProjection_mk _ _

/-- The identity rotation translates by zero. -/
@[simp] theorem logTranslationSection_one (z : rootsOfUnityBall m r) :
    logTranslationSection P l 1 z = Quotient.mk _ (z, 0) := by
  simp [logTranslationSection]

/-- **Changing the logarithm.** The class of the translation section does not depend on the
logarithm of `ζ`: any `L` with `exp L = ζ` gives the same point. -/
theorem logTranslationSection_eq_mk_of_exp_eq {ζ : rootsOfUnity m ℂ} {L : ℂ}
    (hL : exp L = ((ζ : ℂˣ) : ℂ)) (z : rootsOfUnityBall m r) :
    logTranslationSection P l ζ z =
      Quotient.mk _ (ζ • z, (L / (2 * π * I)) • powPullbackPeriod m r P z l) := by
  have hexp : exp (log ((ζ : ℂˣ) : ℂ)) = exp L := (exp_log (ζ : ℂˣ).ne_zero).trans hL.symm
  have h := torusFamily_mk_add_div_two_pi_I_smul_eq_of_exp_eq (powPullbackPeriod m r P) l hexp
    (ζ • z) 0
  have hP : powPullbackPeriod m r P (ζ • z) l = powPullbackPeriod m r P z l := by
    rw [powPullbackPeriod_apply, rootsOfUnityBall.powMap_smul, powPullbackPeriod_apply]
  rw [zero_add, zero_add, hP] at h
  rw [logTranslationSection]
  exact h

/-- **The cocycle law** of the translation section: translating by the section of `g * h` is
translating by the section of `h` and then applying the affine map of `g`. Both sides differ by
`(log (g h) - log g - log h) / 2πi`, an integer, times a period. -/
theorem logTranslationSection_mul (g h : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r) :
    logTranslationSection P l (g * h) z =
      torusFamilyAffineMap (fun _ _ ↦ AddMonoidHom.id E) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l) g
        (logTranslationSection P l h z) := by
  have hL : exp (log ((g : ℂˣ) : ℂ) + log ((h : ℂˣ) : ℂ)) =
      (((g * h : rootsOfUnity m ℂ) : ℂˣ) : ℂ) := by
    rw [Complex.exp_add, exp_log (g : ℂˣ).ne_zero, exp_log (h : ℂˣ).ne_zero, Subgroup.coe_mul,
      Units.val_mul]
  rw [logTranslationSection_eq_mk_of_exp_eq P l hL, logTranslationSection,
    torusFamilyAffineMap_mk_of_eq _ _ _ _ _ _ (logTranslationSection_eq_mk_of_exp_eq P l
      (exp_log (g : ℂˣ).ne_zero) _)]
  simp only [AddMonoidHom.id_apply, powPullbackPeriod_apply, rootsOfUnityBall.powMap_smul,
    mul_smul, add_div, add_smul]
  rw [add_comm]

/-- **The normalized pure translation action** of the `m`-th roots of unity on the family of
tori pulled back along `z ↦ z ^ m`: the rotation by `ζ` sends `[z, e]` to
`[ζ z, e + (log ζ / 2πi) • P (z ^ m) l]`. It is the affine action
`TauCeti.torusFamilyAffineMulAction` with trivial linear part and translation section
`TauCeti.logTranslationSection`. -/
@[expose, instance_reducible]
noncomputable def logTranslationMulAction :
    letI := periodAddAction (powPullbackPeriod m r P)
    MulAction (rootsOfUnity m ℂ) (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :=
  torusFamilyAffineMulAction (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (powPullbackPeriod m r P) (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ)
    (powPullbackPeriod_smul_apply P) (logTranslationSection P l)
    (torusFamilyProjection_logTranslationSection P l)
    (logTranslationSection_mul P l)

/-- The normalized action on representatives, with any logarithm `L` of `ζ`. -/
theorem logTranslationMulAction_smul_mk_of_exp_eq {ζ : rootsOfUnity m ℂ} {L : ℂ}
    (hL : exp L = ((ζ : ℂˣ) : ℂ)) (z : rootsOfUnityBall m r) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ζ • (Quotient.mk _ (z, e) : AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) =
      Quotient.mk _ (ζ • z, e + (L / (2 * π * I)) • P (rootsOfUnityBall.powMap m r z) l) := by
  rw [logTranslationMulAction, torusFamilyAffineMulAction_smul,
    torusFamilyAffineMap_mk_of_eq _ _ _ _ _ _ (logTranslationSection_eq_mk_of_exp_eq P l hL z),
    AddMonoidHom.id_apply, powPullbackPeriod_apply]

/-- The normalized action on representatives, with the principal logarithm of `ζ`. -/
theorem logTranslationMulAction_smul_mk (ζ : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r)
    (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ζ • (Quotient.mk _ (z, e) : AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) =
      Quotient.mk _ (ζ • z, e + (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) •
        P (rootsOfUnityBall.powMap m r z) l) :=
  logTranslationMulAction_smul_mk_of_exp_eq P l (exp_log (ζ : ℂˣ).ne_zero) z e

/-- **The generator.** The rotation by `ζ = exp (2πi / m)` acts by the normalized translation
`[z, e] ↦ [ζ z, e + (1 / m) • P (z ^ m) l]`, the normal form produced by cyclic averaging
(`TauCeti.exists_torusFamilyGaugeDiffeomorph_cyclic_normalization`). -/
theorem logTranslationMulAction_smul_mk_of_exp_two_pi_I_div_eq {ζ : rootsOfUnity m ℂ}
    (hζ : exp (2 * π * I / m) = ((ζ : ℂˣ) : ℂ)) (z : rootsOfUnityBall m r) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ζ • (Quotient.mk _ (z, e) : AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) =
      Quotient.mk _ (ζ • z, e + (m : ℂ)⁻¹ • P (rootsOfUnityBall.powMap m r z) l) := by
  rw [logTranslationMulAction_smul_mk_of_exp_eq P l hζ, div_div_cancel_left₀ two_pi_I_ne_zero]

end

/-- Each translation section of the normalized pure translation action is continuous for continuous
periods. -/
theorem continuous_logTranslationSection [TopologicalSpace E] [ContinuousSMul ℂ E] {l : Λ}
    (hcont : Continuous fun t ↦ P t l) (ζ : rootsOfUnity m ℂ) :
    letI := periodAddAction (powPullbackPeriod m r P)
    Continuous (logTranslationSection P l ζ) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  have heq : logTranslationSection P l ζ = fun z ↦
      Quotient.mk _ (ζ • z, (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • powPullbackPeriod m r P z l) :=
    funext fun z ↦ logTranslationSection_eq_mk_of_exp_eq P l (exp_log (ζ : ℂˣ).ne_zero) z
  rw [heq]
  exact continuous_quotient_mk'.comp
    ((continuous_const_smul ζ).prodMk
      (continuous_const.smul (continuous_powPullbackPeriod P hcont)))

/-- Adding an element of `mΛ` to `l` does not change the normalized translation section:
`m * log ζ` is an integer multiple of `2πi`, so `(log ζ / 2πi) • P (z ^ m) (m • μ)` is a period. -/
@[simp] theorem logTranslationSection_add_nsmul (l μ : Λ) (ζ : rootsOfUnity m ℂ)
    (z : rootsOfUnityBall m r) :
    logTranslationSection P (l + m • μ) ζ z = logTranslationSection P l ζ z := by
  have hexp : exp ((m : ℂ) * log ((ζ : ℂˣ) : ℂ)) = exp 0 := by
    rw [exp_natCast_mul, exp_log (ζ : ℂˣ).ne_zero, exp_zero]
    have hpow : (ζ : ℂˣ) ^ m = 1 := (_root_.mem_rootsOfUnity m (ζ : ℂˣ)).1 ζ.property
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hpow
  have h := torusFamily_mk_add_div_two_pi_I_smul_eq_of_exp_eq (powPullbackPeriod m r P) μ hexp
    (ζ • z) ((log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • powPullbackPeriod m r P z l)
  have hvec₁ :
      (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • powPullbackPeriod m r P z (l + m • μ) =
        (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • powPullbackPeriod m r P z l +
          (((m : ℂ) * log ((ζ : ℂˣ) : ℂ)) / (2 * π * I)) •
            powPullbackPeriod m r P (ζ • z) μ := by
    rw [map_add, map_nsmul, smul_add, div_two_pi_I_smul_nsmul _ m, powPullbackPeriod_apply,
      powPullbackPeriod_apply, rootsOfUnityBall.powMap_smul]
  have hvec₂ : (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • powPullbackPeriod m r P z l =
      (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • powPullbackPeriod m r P z l +
        (0 / (2 * π * I)) • powPullbackPeriod m r P (ζ • z) μ := by
    rw [zero_div, zero_smul, add_zero]
  rw [logTranslationSection_eq_mk_of_exp_eq P (l + m • μ) (exp_log (ζ : ℂˣ).ne_zero) z,
    logTranslationSection_eq_mk_of_exp_eq P l (exp_log (ζ : ℂˣ).ne_zero) z]
  conv_lhs => rw [hvec₁]
  conv_rhs => rw [hvec₂]
  exact h

/-- The normalized translation action depends only on the class of `l` modulo `mΛ`. -/
@[simp] theorem logTranslationMulAction_add_nsmul (l μ : Λ) :
    logTranslationMulAction P (l + m • μ) = logTranslationMulAction P l := by
  have hsec : logTranslationSection P (l + m • μ) = logTranslationSection P l :=
    funext fun ζ ↦ funext fun z ↦ logTranslationSection_add_nsmul P l μ ζ z
  simp only [logTranslationMulAction, hsec]

/-- Freeness of the normalized pure translation action is invariant under replacing `l` by
`l + m • μ`. -/
theorem isCancelSMul_logTranslationMulAction_add_nsmul (l μ : Λ)
    (hfree : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      IsCancelSMul (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P (l + m • μ)
    IsCancelSMul (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  rw [logTranslationMulAction_add_nsmul P l μ]
  exact hfree

/-- Canonical identification of the cyclic quotients for `l + m • μ` and `l`, induced by the
identity upstairs (the two `μ_m`-actions coincide by `logTranslationMulAction_add_nsmul`). -/
noncomputable def logTranslationQuotientAddNsmulEquiv (l μ : Λ) :
    (letI := periodAddAction (powPullbackPeriod m r P);
      letI := logTranslationMulAction P (l + m • μ);
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) ≃
    (letI := periodAddAction (powPullbackPeriod m r P);
      letI := logTranslationMulAction P l;
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  Quotient.congrRight fun _ _ ↦ by
    rw [logTranslationMulAction_add_nsmul P l μ]

/-- On representatives, `logTranslationQuotientAddNsmulEquiv` sends the orbit class of `x` to the
orbit class of `x`. -/
@[simp] theorem logTranslationQuotientAddNsmulEquiv_mk (l μ : Λ)
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    letI := periodAddAction (powPullbackPeriod m r P)
    logTranslationQuotientAddNsmulEquiv P l μ
        (letI := logTranslationMulAction P (l + m • μ); Quotient.mk _ x) =
      (letI := logTranslationMulAction P l; Quotient.mk _ x) := (rfl)

/-- On representatives, the inverse of `logTranslationQuotientAddNsmulEquiv` sends the orbit class
of `x` to the orbit class of `x`. -/
@[simp] theorem logTranslationQuotientAddNsmulEquiv_symm_mk (l μ : Λ)
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    letI := periodAddAction (powPullbackPeriod m r P)
    (logTranslationQuotientAddNsmulEquiv P l μ).symm
        (letI := logTranslationMulAction P l; Quotient.mk _ x) =
      (letI := logTranslationMulAction P (l + m • μ); Quotient.mk _ x) := (rfl)

/-- Function-level composition of `logTranslationQuotientAddNsmulEquiv` with `Quotient.mk`. -/
@[simp] theorem logTranslationQuotientAddNsmulEquiv_comp_mk (l μ : Λ) :
    letI := periodAddAction (powPullbackPeriod m r P)
    ⇑(logTranslationQuotientAddNsmulEquiv P l μ) ∘
        (letI := logTranslationMulAction P (l + m • μ); Quotient.mk _) =
      (letI := logTranslationMulAction P l; Quotient.mk _) :=
  funext (logTranslationQuotientAddNsmulEquiv_mk P l μ)

/-- Function-level composition of `(logTranslationQuotientAddNsmulEquiv).symm` with
`Quotient.mk`. -/
@[simp] theorem logTranslationQuotientAddNsmulEquiv_symm_comp_mk (l μ : Λ) :
    letI := periodAddAction (powPullbackPeriod m r P)
    ⇑(logTranslationQuotientAddNsmulEquiv P l μ).symm ∘
        (letI := logTranslationMulAction P l; Quotient.mk _) =
      (letI := logTranslationMulAction P (l + m • μ); Quotient.mk _) :=
  funext (logTranslationQuotientAddNsmulEquiv_symm_mk P l μ)

/-- The canonical identification between the cyclic quotients for `l + m • μ` and `l` preserves the
descended base coordinate `t = z ^ m`. -/
@[simp] theorem torusFamilyCyclicQuotientProjection_logTranslationQuotientAddNsmulEquiv
    (l μ : Λ)
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P (l + m • μ)
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :
    letI := periodAddAction (powPullbackPeriod m r P)
    (letI := logTranslationMulAction P l;
      torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) (logTranslationQuotientAddNsmulEquiv P l μ q)) =
      (letI := logTranslationMulAction P (l + m • μ);
        torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
          (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
          (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
          (logTranslationSection P (l + m • μ))
          (torusFamilyProjection_logTranslationSection P (l + m • μ))
          (logTranslationSection_mul P (l + m • μ)) q) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [logTranslationQuotientAddNsmulEquiv_mk, torusFamilyCyclicQuotientProjection_mk,
    torusFamilyCyclicQuotientProjection_mk]

/-- The punctured cyclic quotient `{t ≠ 0}` for the normalized pure translation action
`TauCeti.logTranslationMulAction`, as an open subset of `Q = X / C_m`. -/
noncomputable def logTranslationQuotientNonzeroOpens [TopologicalSpace E] (l : Λ) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    TopologicalSpace.Opens (orbitRel.Quotient (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :=
  torusFamilyCyclicQuotientNonzeroOpens (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (logTranslationSection_mul P l)

/-- A point of the normalized cyclic quotient belongs to `logTranslationQuotientNonzeroOpens` iff
its coordinate `t = z ^ m` is nonzero. -/
theorem mem_logTranslationQuotientNonzeroOpens [TopologicalSpace E] (l : Λ)
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :
    q ∈ logTranslationQuotientNonzeroOpens P l ↔
      torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q ≠ 0 :=
  mem_torusFamilyCyclicQuotientNonzeroOpens _ _ _ _ _ _ _ _ _ q

/-- A representative class lies in `logTranslationQuotientNonzeroOpens` iff its base coordinate
`z` is nonzero. -/
@[simp] theorem mem_logTranslationQuotientNonzeroOpens_mk [TopologicalSpace E] (l : Λ)
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (Quotient.mk _ x : orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) ∈
        logTranslationQuotientNonzeroOpens P l ↔
      ((torusFamilyProjection (powPullbackPeriod m r P) x : rootsOfUnityBall m r) : ℂ) ≠ 0 :=
  mem_torusFamilyCyclicQuotientNonzeroOpens_mk _ _ _ _ _ _ _ _ _ x

/-- Internal transport between `logTranslationQuotientNonzeroOpens P l` and the raw predicate
subtype `{q // torusFamilyCyclicQuotientProjection ... q ≠ 0}`. -/
private noncomputable def logTranslationQuotientNonzeroOpensEquiv [TopologicalSpace E] (l : Λ) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ↥(logTranslationQuotientNonzeroOpens P l) ≃
      {q : orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) //
        torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
          (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
          (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
          (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
          (logTranslationSection_mul P l) q ≠ 0} :=
  Equiv.subtypeEquivRight fun q ↦
    SetLike.mem_coe.trans (mem_logTranslationQuotientNonzeroOpens P l q)

private theorem coe_logTranslationQuotientNonzeroOpensEquiv [TopologicalSpace E] (l : Λ)
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      ↥(logTranslationQuotientNonzeroOpens P l)) :
    ((logTranslationQuotientNonzeroOpensEquiv P l q :
        letI := periodAddAction (powPullbackPeriod m r P)
        letI := logTranslationMulAction P l
        orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))) = q.val :=
  (rfl)

private theorem coe_logTranslationQuotientNonzeroOpensEquiv_symm [TopologicalSpace E] (l : Λ)
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      {q : orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) //
        torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
          (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
          (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
          (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
          (logTranslationSection_mul P l) q ≠ 0}) :
    (((logTranslationQuotientNonzeroOpensEquiv P l).symm q :
        letI := periodAddAction (powPullbackPeriod m r P)
        letI := logTranslationMulAction P l
        orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))) = q.val :=
  (rfl)

/-- Internal transport between `torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal` and
the raw predicate subtype `{y // (torusFamilyProjection P y : ℂ) ≠ 0}`. -/
private noncomputable def torusFamilyBallNonzeroOpensEquiv [TopologicalSpace E] :
    (letI := periodAddAction P;
      ↥(torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal)) ≃
    (letI := periodAddAction P;
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0}) :=
  Equiv.subtypeEquivRight fun y ↦
    SetLike.mem_coe.trans (mem_torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal y)

omit [NeZero m] [Module ℂ E] in
private theorem coe_torusFamilyBallNonzeroOpensEquiv [TopologicalSpace E]
    (y : letI := periodAddAction P
      ↥(torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal)) :
    ((torusFamilyBallNonzeroOpensEquiv P y :
        letI := periodAddAction P
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E))) = y.val :=
  (rfl)

omit [NeZero m] [Module ℂ E] in
private theorem coe_torusFamilyBallNonzeroOpensEquiv_symm [TopologicalSpace E]
    (y : letI := periodAddAction P
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0}) :
    (((torusFamilyBallNonzeroOpensEquiv P).symm y :
        letI := periodAddAction P
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E))) = y.val :=
  (rfl)

end NormalizedAction

variable [Module ℂ E] (l : Λ)

/-! ### The logarithmic gauge -/

/-- **The logarithmic gauge** `[z, e] ↦ [z ^ m, e - (log z / 2πi) • P (z ^ m) l]` from the
pulled-back family `X` to the family `Y`. It is meaningful over `z ≠ 0`, where it does not depend
on the branch of the logarithm (`TauCeti.torusFamilyLogGauge_mk_of_exp_eq`) and is invariant
under the normalized action (`TauCeti.torusFamilyLogGauge_smul`); over `z = 0` it uses
`log 0 = 0`. It is the logarithmic twist `TauCeti.torusFamilyLogTwistMap` for `-l` on `X`,
followed by the base change `TauCeti.torusFamilyBaseChangeMap` along the power map. -/
noncomputable def torusFamilyLogGauge :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := periodAddAction P
    AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E) →
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) :=
  torusFamilyBaseChangeMap P (rootsOfUnityBall.powMap m r) ∘
    torusFamilyLogTwistMap Subtype.val (powPullbackPeriod m r P) (-l)

/-- Unfolding `torusFamilyLogGauge` as the logarithmic twist for `-l` followed by base change
along `z ↦ z ^ m`. Kept `private` because `powPullbackPeriod` is not `@[expose]`. -/
private theorem torusFamilyLogGauge_apply
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    torusFamilyLogGauge P l x =
      torusFamilyBaseChangeMap P (rootsOfUnityBall.powMap m r)
        (torusFamilyLogTwistMap Subtype.val (powPullbackPeriod m r P) (-l) x) :=
  (rfl)

/-- The logarithmic gauge on representatives, with the principal logarithm. -/
@[simp] theorem torusFamilyLogGauge_mk (z : rootsOfUnityBall m r) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    torusFamilyLogGauge P l (Quotient.mk _ (z, e)) =
      Quotient.mk _ (rootsOfUnityBall.powMap m r z,
        e - (log (z : ℂ) / (2 * π * I)) • P (rootsOfUnityBall.powMap m r z) l) := by
  rw [torusFamilyLogGauge_apply, torusFamilyLogTwistMap_mk]
  refine (torusFamilyBaseChangeMap_mk P (rootsOfUnityBall.powMap m r) z _).trans ?_
  simp [powPullbackPeriod_apply, sub_eq_add_neg]

/-- The logarithmic gauge lies over the power map `z ↦ z ^ m`. -/
@[simp] theorem torusFamilyProjection_torusFamilyLogGauge
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    torusFamilyProjection P (torusFamilyLogGauge P l x) =
      rootsOfUnityBall.powMap m r (torusFamilyProjection (powPullbackPeriod m r P) x) :=
  (torusFamilyProjection_baseChangeMap P _ _).trans
    (congrArg _ (torusFamilyProjection_torusFamilyLogTwistMap _ _ _ x))

/-- **Independence of the branch.** Over `z ≠ 0`, the logarithmic gauge may be computed with any
logarithm `L` of `z`: replacing `L` by `L + 2πi k` changes the representative by the period
`-k • P (z ^ m) l`. -/
theorem torusFamilyLogGauge_mk_of_exp_eq {z : rootsOfUnityBall m r} {L : ℂ}
    (hL : exp L = (z : ℂ)) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    torusFamilyLogGauge P l (Quotient.mk _ (z, e)) =
      Quotient.mk _ (rootsOfUnityBall.powMap m r z,
        e - (L / (2 * π * I)) • P (rootsOfUnityBall.powMap m r z) l) := by
  rw [torusFamilyLogGauge_apply,
    torusFamilyLogTwistMap_mk_of_exp_eq Subtype.val (powPullbackPeriod m r P) (-l) hL e]
  refine (torusFamilyBaseChangeMap_mk P (rootsOfUnityBall.powMap m r) z _).trans ?_
  simp [powPullbackPeriod_apply, sub_eq_add_neg]

/-- **Cyclic invariance.** Over `z ≠ 0` the logarithmic gauge is invariant under the normalized
action: rotating `z` by `ζ` adds `log ζ` to a logarithm of `z`, which cancels the translation. -/
theorem torusFamilyLogGauge_smul (ζ : rootsOfUnity m ℂ)
    {x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)}
    (hx : ((torusFamilyProjection (powPullbackPeriod m r P) x : rootsOfUnityBall m r) : ℂ) ≠ 0) :
    letI := logTranslationMulAction P l
    torusFamilyLogGauge P l (ζ • x) = torusFamilyLogGauge P l x := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨z, e⟩ := p
    have hz : (z : ℂ) ≠ 0 := by rwa [torusFamilyProjection_mk] at hx
    have hL : exp (log ((ζ : ℂˣ) : ℂ) + log (z : ℂ)) = ((ζ • z : rootsOfUnityBall m r) : ℂ) := by
      rw [Complex.exp_add, exp_log (ζ : ℂˣ).ne_zero, exp_log hz, SubMulAction.val_smul,
        rootsOfUnity.smul_eq_mul]
    rw [logTranslationMulAction_smul_mk, torusFamilyLogGauge_mk_of_exp_eq P l hL,
      torusFamilyLogGauge_mk, rootsOfUnityBall.powMap_smul, add_div, add_smul]
    congr 2
    abel

/-! ### The equivalence of the punctured cyclic quotient with the punctured family -/

variable {P l} in
/-- On the punctured part, the logarithmic gauge of any representative of an orbit is the same. -/
private theorem torusFamilyLogGauge_out
    {x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)}
    (hx : ((torusFamilyProjection (powPullbackPeriod m r P) x : rootsOfUnityBall m r) : ℂ) ≠ 0) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    torusFamilyLogGauge P l
        (Quotient.out (Quotient.mk _ x : orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))) =
      torusFamilyLogGauge P l x := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  obtain ⟨ζ, hζ⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel (rootsOfUnity m ℂ) _) x)
  rw [← hζ, torusFamilyLogGauge_smul P l ζ hx]

variable (hr : 0 ≤ r)

/-- The inverse of the logarithmic gauge on representatives, `[t, e] ↦ [[z, e + (log z / 2πi) •
P t l]]` with `z` the principal `m`-th root of `t`. Over `t ≠ 0` any root and any logarithm may
be used instead (`TauCeti.torusFamilyLogGaugeEquiv_symm_mk`). -/
private noncomputable def torusFamilyLogGaugeInv :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) →
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :=
  letI := periodAddAction P
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  Quotient.lift (fun p ↦ Quotient.mk _ (Quotient.mk _ (rootsOfUnityBall.rootMap hr p.1,
      p.2 + (log (rootsOfUnityBall.rootMap hr p.1 : ℂ) / (2 * π * I)) • P p.1 l)))
    fun p q hpq ↦ by
      obtain ⟨h1, h2⟩ := (mem_orbit_periodAddAction_iff _).1 (AddAction.orbitRel_apply.1 hpq)
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      obtain rfl : p1 = q1 := h1
      congr 1
      rw [Quotient.eq, AddAction.orbitRel_apply, mem_orbit_periodAddAction_iff]
      refine ⟨rfl, ?_⟩
      rw [add_sub_add_right_eq_sub, powPullbackPeriod_apply, rootsOfUnityBall.powMap_rootMap]
      exact h2

private theorem torusFamilyLogGaugeInv_mk (t : Metric.ball (0 : ℂ) (r ^ m)) (e : E) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    torusFamilyLogGaugeInv P l hr (Quotient.mk _ (t, e)) =
      Quotient.mk _ (Quotient.mk _ (rootsOfUnityBall.rootMap hr t,
        e + (log (rootsOfUnityBall.rootMap hr t : ℂ) / (2 * π * I)) • P t l)) := (rfl)

/-- **Independence of root and branch.** The inverse formula may use any `m`-th root `z` of
`t ≠ 0` and any logarithm `L` of `z`. -/
private theorem torusFamilyLogGaugeInv_mk_of_exp_eq {t : Metric.ball (0 : ℂ) (r ^ m)}
    {z : rootsOfUnityBall m r} (hz : rootsOfUnityBall.powMap m r z = t) {L : ℂ}
    (hL : exp L = (z : ℂ)) (e : E) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    torusFamilyLogGaugeInv P l hr (Quotient.mk _ (t, e)) =
      Quotient.mk _ (Quotient.mk _ (z, e + (L / (2 * π * I)) • P t l)) := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  set z' := rootsOfUnityBall.rootMap hr t
  have hz0 : (z : ℂ) ≠ 0 := hL ▸ exp_ne_zero L
  have hpow : (z' : ℂ) ^ m = (z : ℂ) ^ m := by
    rw [← rootsOfUnityBall.coe_powMap, ← rootsOfUnityBall.coe_powMap, hz,
      rootsOfUnityBall.powMap_rootMap]
  have hz'0 : (z' : ℂ) ≠ 0 := fun h ↦ hz0 (pow_eq_zero_iff (NeZero.ne m) |>.1
    (hpow ▸ by rw [h, zero_pow (NeZero.ne m)]))
  obtain ⟨ζ, hζ⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul (NeZero.ne m)).1 hpow
  have hζz : ζ • z' = z := Subtype.ext (by rw [SubMulAction.val_smul, hζ])
  have hexp : exp (log ((ζ : ℂˣ) : ℂ) + log (z' : ℂ)) = exp L := by
    rw [Complex.exp_add, exp_log (ζ : ℂˣ).ne_zero, exp_log hz'0, hL, ← hζ,
      rootsOfUnity.smul_eq_mul]
  symm
  refine Quotient.sound ⟨ζ, ?_⟩
  dsimp only
  rw [logTranslationMulAction_smul_mk, hζz, rootsOfUnityBall.powMap_rootMap, add_assoc,
    ← add_smul, ← add_div, add_comm (log (z' : ℂ)), ← hz, ← powPullbackPeriod_apply P,
    torusFamily_mk_add_div_two_pi_I_smul_eq_of_exp_eq (powPullbackPeriod m r P) l hexp]

private theorem torusFamilyCyclicQuotientProjection_torusFamilyLogGaugeInv
    (y : letI := periodAddAction P
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) :
    torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l)
        (torusFamilyLogGaugeInv P l hr y) =
      ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) := by
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨t, e⟩ := p
    rw [torusFamilyLogGaugeInv_mk, torusFamilyCyclicQuotientProjection_mk,
      torusFamilyProjection_mk, torusFamilyProjection_mk, ← rootsOfUnityBall.coe_powMap,
      rootsOfUnityBall.powMap_rootMap]

/-- **The logarithmic gauge** of the cyclic quotient. Let `Q = X / C_m` be the orbit space of the
normalized pure translation action `TauCeti.logTranslationMulAction` on the family `X` pulled back
along `z ↦ z ^ m`, with coordinate `t = z ^ m`. Over the punctured disc `t ≠ 0`, the map
`[[z, e]] ↦ [z ^ m, e - (log z / 2πi) • P (z ^ m) l]` is an equivalence onto the punctured
family `Y* = {t ≠ 0}` (`TauCeti.torusFamilyLogGaugeEquiv_mk`); it lies over the identity of the
punctured disc (`TauCeti.coe_torusFamilyProjection_torusFamilyLogGaugeEquiv`), and its inverse
sends `[t, e]` to `[[z, e + (log z / 2πi) • P t l]]` for any root `z ^ m = t` and any branch of
the logarithm (`TauCeti.torusFamilyLogGaugeEquiv_symm_mk`). -/
noncomputable def torusFamilyLogGaugeEquiv :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    {q : orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) //
      torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q ≠ 0} ≃
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0} :=
  letI := periodAddAction P
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  { toFun q := ⟨torusFamilyLogGauge P l q.val.out, by
      have h := q.property
      rw [← Quotient.out_eq q.val, torusFamilyCyclicQuotientProjection_mk] at h
      rwa [torusFamilyProjection_torusFamilyLogGauge, rootsOfUnityBall.coe_powMap]⟩
    invFun y := ⟨torusFamilyLogGaugeInv P l hr y.val, by
      rw [torusFamilyCyclicQuotientProjection_torusFamilyLogGaugeInv]
      exact y.property⟩
    left_inv q := by
      obtain ⟨q, hq⟩ := q
      induction q using Quotient.inductionOn with
      | h x =>
        induction x using Quotient.inductionOn with
        | h p =>
          obtain ⟨z, e⟩ := p
          have hz : (z : ℂ) ≠ 0 := by
            simpa only [torusFamilyProjection_mk] using
              mt (torusFamilyCyclicQuotientProjection_eq_zero_iff ..).2 hq
          apply Subtype.ext
          simp only
          rw [torusFamilyLogGauge_out (by rwa [torusFamilyProjection_mk]),
            torusFamilyLogGauge_mk, torusFamilyLogGaugeInv_mk_of_exp_eq P l hr rfl (exp_log hz),
            sub_add_cancel]
    right_inv y := by
      obtain ⟨y, hy⟩ := y
      induction y using Quotient.inductionOn with
      | h p =>
        obtain ⟨t, e⟩ := p
        have hz : (rootsOfUnityBall.rootMap hr t : ℂ) ≠ 0 := by
          rw [torusFamilyProjection_mk] at hy
          intro h
          apply hy
          rw [← rootsOfUnityBall.powMap_rootMap hr t, rootsOfUnityBall.coe_powMap, h,
            zero_pow (NeZero.ne m)]
        apply Subtype.ext
        simp only
        rw [torusFamilyLogGaugeInv_mk_of_exp_eq P l hr (rootsOfUnityBall.powMap_rootMap hr t)
            (exp_log hz), torusFamilyLogGauge_out (by rwa [torusFamilyProjection_mk]),
          torusFamilyLogGauge_mk, rootsOfUnityBall.powMap_rootMap, add_sub_cancel_right] }

/-- The logarithmic gauge on the class of a point over `z ≠ 0`. -/
@[simp] theorem torusFamilyLogGaugeEquiv_mk
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) (hx) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (torusFamilyLogGaugeEquiv P l hr ⟨Quotient.mk _ x, hx⟩ :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) =
      torusFamilyLogGauge P l x := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  exact torusFamilyLogGauge_out (mt (torusFamilyCyclicQuotientProjection_eq_zero_iff ..).2 hx)

/-- **Branch independence of the logarithmic gauge equivalence.** Over `z ≠ 0`, any logarithm `L`
of `z` computes `torusFamilyLogGaugeEquiv` on the class of `[z, e]`. -/
theorem torusFamilyLogGaugeEquiv_mk_of_exp_eq {z : rootsOfUnityBall m r} {L : ℂ}
    (hL : exp L = (z : ℂ)) (e : E) (hz) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (torusFamilyLogGaugeEquiv P l hr ⟨Quotient.mk _ (Quotient.mk _ (z, e)), hz⟩ :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) =
      Quotient.mk _ (rootsOfUnityBall.powMap m r z,
        e - (L / (2 * π * I)) • P (rootsOfUnityBall.powMap m r z) l) :=
  (torusFamilyLogGaugeEquiv_mk P l hr _ hz).trans (torusFamilyLogGauge_mk_of_exp_eq P l hL e)

/-- **The inverse of the logarithmic gauge**, with any root and branch: if `z ^ m = t` and
`exp L = z`, it sends `[t, e]` to the class of `[z, e + (L / 2πi) • P t l]`. -/
theorem torusFamilyLogGaugeEquiv_symm_mk {t : Metric.ball (0 : ℂ) (r ^ m)}
    {z : rootsOfUnityBall m r} (hz : rootsOfUnityBall.powMap m r z = t) {L : ℂ}
    (hL : exp L = (z : ℂ)) (e : E) (ht) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((torusFamilyLogGaugeEquiv P l hr).symm ⟨Quotient.mk _ (t, e), ht⟩ :
        orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
      Quotient.mk _ (Quotient.mk _ (z, e + (L / (2 * π * I)) • P t l)) :=
  torusFamilyLogGaugeInv_mk_of_exp_eq P l hr hz hL e

/-- The logarithmic gauge lies over the identity of the punctured disc: the image of a point of
`Q` with coordinate `t` lies over `t`. -/
@[simp] theorem coe_torusFamilyProjection_torusFamilyLogGaugeEquiv (q) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((torusFamilyProjection P (torusFamilyLogGaugeEquiv P l hr q).val :
      Metric.ball (0 : ℂ) (r ^ m)) : ℂ) =
      torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q.val := by
  obtain ⟨q, hq⟩ := (torusFamilyLogGaugeEquiv P l hr).symm.surjective q
  rw [← hq, Equiv.apply_symm_apply]
  exact (torusFamilyCyclicQuotientProjection_torusFamilyLogGaugeInv P l hr q.val).symm

/-! ### The logarithmic gauge is a homeomorphism -/

section Topology

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (hcont : ∀ l', Continuous fun t ↦ P t l')

include hcont in
/-- The orbit map `D_z × E → Q` of the cyclic quotient is an open quotient map. -/
private theorem isOpenQuotientMap_logTranslationQuotient_mk :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    IsOpenQuotientMap (fun p : rootsOfUnityBall m r × E ↦
      (Quotient.mk _ (Quotient.mk _ p : AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
        orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hcontX : ∀ l', Continuous fun z ↦ powPullbackPeriod m r P z l' :=
    fun l' ↦ continuous_powPullbackPeriod P (hcont l')
  have := continuousConstVAdd_periodAddAction _ hcontX
  have : ContinuousConstSMul (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :=
    continuousConstSMul_torusFamilyAffineMulAction (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) _ _ (powPullbackPeriod_smul_apply P) (logTranslationSection P l)
      (torusFamilyProjection_logTranslationSection P l)
      (logTranslationSection_mul P l) hcontX (fun _ ↦ continuous_snd)
      (fun ζ ↦ continuous_logTranslationSection P (hcont l) ζ)
  exact MulAction.isOpenQuotientMap_quotientMk.comp AddAction.isOpenQuotientMap_quotientMk

include hcont in
/-- The logarithmic gauge is continuous on the punctured part of the cyclic quotient. Near a
point over `z₀ ≠ 0` it is computed with the continuous branch `log z₀ + log (z / z₀)`. -/
private theorem continuousAt_torusFamilyLogGauge_out
    {q₀ : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))}
    (hq₀ : torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q₀ ≠ 0) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ContinuousAt (fun q ↦ torusFamilyLogGauge P l (Quotient.out q)) q₀ := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hΨ := isOpenQuotientMap_logTranslationQuotient_mk P l hcont
  obtain ⟨⟨z₀, e₀⟩, rfl⟩ := hΨ.surjective q₀
  rw [← hΨ.continuousAt_comp_iff]
  have hz₀ : (z₀ : ℂ) ≠ 0 := by
    simpa only [torusFamilyProjection_mk] using
      mt (torusFamilyCyclicQuotientProjection_eq_zero_iff ..).2 hq₀
  -- Near `z₀`, use the continuous branch `L z = log z₀ + log (z / z₀)` of the logarithm.
  let L : ℂ → ℂ := fun z ↦ log z₀ + log (z / z₀)
  have hopen : IsOpen {p : rootsOfUnityBall m r × E | (p.1 : ℂ) ≠ 0} :=
    isOpen_ne_fun (continuous_subtypeVal.comp continuous_fst) continuous_const
  refine ContinuousAt.congr_of_eventuallyEq (f := fun p ↦ Quotient.mk _
      (rootsOfUnityBall.powMap m r p.1,
        p.2 - (L p.1 / (2 * π * I)) • P (rootsOfUnityBall.powMap m r p.1) l)) ?_ ?_
  · have hLc : ContinuousAt (fun p : rootsOfUnityBall m r × E ↦ L p.1) (z₀, e₀) :=
      ContinuousAt.comp (g := L) (contDiffAt_log_add_log_div (n := 0) hz₀).continuousAt
        (continuous_subtypeVal.comp continuous_fst).continuousAt
    have hpow := rootsOfUnityBall.continuous_powMap (m := m) (r := r)
    exact continuous_quotient_mk'.continuousAt.comp ((hpow.comp continuous_fst).continuousAt.prodMk
      (continuousAt_snd.sub ((hLc.div_const _).smul
        ((hcont l).comp (hpow.comp continuous_fst)).continuousAt)))
  · filter_upwards [hopen.mem_nhds hz₀] with p hp
    obtain ⟨z, e⟩ := p
    rw [Function.comp_apply, torusFamilyLogGauge_out (by rwa [torusFamilyProjection_mk]),
      torusFamilyLogGauge_mk_of_exp_eq P l (exp_log_add_log_div hz₀ hp)]

include hcont in
/-- The inverse of the logarithmic gauge is continuous on the punctured family. -/
private theorem continuousAt_torusFamilyLogGaugeInv
    {y₀ : letI := periodAddAction P
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)}
    (hy₀ : ((torusFamilyProjection P y₀ : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0) :
    ContinuousAt (torusFamilyLogGaugeInv P l hr) y₀ := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have := continuousConstVAdd_periodAddAction P hcont
  have hq : IsOpenQuotientMap (Quotient.mk _ :
      Metric.ball (0 : ℂ) (r ^ m) × E →
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) :=
    AddAction.isOpenQuotientMap_quotientMk
  obtain ⟨⟨t₀, e₀⟩, rfl⟩ := hq.surjective y₀
  rw [← hq.continuousAt_comp_iff]
  have ht₀ : (t₀ : ℂ) ≠ 0 := by rwa [torusFamilyProjection_mk] at hy₀
  -- Near `t₀`, use a continuous local `m`-th root `w t` of `t` and a continuous logarithm `L t`.
  obtain ⟨w, L, hw, hL, hLw⟩ :=
    rootsOfUnityBall.exists_contMDiffAt_powMap_eq_and_exp_eq (n := 0) hr ht₀
  have hopen : IsOpen {p : Metric.ball (0 : ℂ) (r ^ m) × E | (p.1 : ℂ) ≠ 0} :=
    isOpen_ne_fun (continuous_subtypeVal.comp continuous_fst) continuous_const
  have hΨ := isOpenQuotientMap_logTranslationQuotient_mk P l hcont
  refine ContinuousAt.congr_of_eventuallyEq (f := fun p ↦ Quotient.mk _ (Quotient.mk _
      (w p.1, p.2 + (L p.1 / (2 * π * I)) • P p.1 l))) ?_ ?_
  · have hLc : ContinuousAt (fun p : Metric.ball (0 : ℂ) (r ^ m) × E ↦ L p.1) (t₀, e₀) :=
      hL.continuousAt.comp continuousAt_fst
    have hwc : ContinuousAt (fun p : Metric.ball (0 : ℂ) (r ^ m) × E ↦ w p.1) (t₀, e₀) :=
      hw.continuousAt.comp continuousAt_fst
    exact hΨ.continuous.continuousAt.comp (hwc.prodMk (continuousAt_snd.add
      ((hLc.div_const _).smul ((hcont l).comp continuous_fst).continuousAt)))
  · filter_upwards [hopen.mem_nhds ht₀] with p hp
    obtain ⟨t, e⟩ := p
    exact torusFamilyLogGaugeInv_mk_of_exp_eq P l hr (hLw t hp).1 (hLw t hp).2 e

include hcont in
private theorem continuous_torusFamilyLogGaugeEquiv :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    Continuous ((logTranslationQuotientNonzeroOpensEquiv P l).trans
      ((torusFamilyLogGaugeEquiv P l hr).trans
        (torusFamilyBallNonzeroOpensEquiv P).symm)) := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  refine continuous_induced_rng.2
    (continuous_iff_continuousAt.2 fun q ↦ ?_)
  have hcomp : Subtype.val ∘ ⇑((logTranslationQuotientNonzeroOpensEquiv P l).trans
        ((torusFamilyLogGaugeEquiv P l hr).trans
          (torusFamilyBallNonzeroOpensEquiv P).symm)) =
      (fun q ↦ torusFamilyLogGauge P l (Quotient.out q)) ∘ Subtype.val := by
    ext q'
    simp only [Function.comp_apply, Equiv.trans_apply, coe_torusFamilyBallNonzeroOpensEquiv_symm]
    dsimp only [torusFamilyLogGaugeEquiv, Equiv.coe_fn_mk]
    rw [coe_logTranslationQuotientNonzeroOpensEquiv]
  rw [hcomp]
  exact (continuousAt_torusFamilyLogGauge_out P l hcont
    ((mem_logTranslationQuotientNonzeroOpens P l q.val).1
      (SetLike.mem_coe.1 q.property))).comp continuousAt_subtypeVal

include hcont in
private theorem continuous_torusFamilyLogGaugeEquiv_symm :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    Continuous ((logTranslationQuotientNonzeroOpensEquiv P l).trans
      ((torusFamilyLogGaugeEquiv P l hr).trans
        (torusFamilyBallNonzeroOpensEquiv P).symm)).symm := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  refine continuous_induced_rng.2
    (continuous_iff_continuousAt.2 fun y ↦ ?_)
  have hcomp : Subtype.val ∘ ⇑((logTranslationQuotientNonzeroOpensEquiv P l).trans
        ((torusFamilyLogGaugeEquiv P l hr).trans
          (torusFamilyBallNonzeroOpensEquiv P).symm)).symm =
      torusFamilyLogGaugeInv P l hr ∘ Subtype.val := by
    ext y'
    simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      coe_logTranslationQuotientNonzeroOpensEquiv_symm]
    dsimp only [torusFamilyLogGaugeEquiv, Equiv.coe_fn_symm_mk]
    rw [coe_torusFamilyBallNonzeroOpensEquiv]
  rw [hcomp]
  exact (continuousAt_torusFamilyLogGaugeInv P l hr hcont
    ((mem_torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal y.val).1
      (SetLike.mem_coe.1 y.property))).comp continuousAt_subtypeVal

include hcont in
/-- **The logarithmic gauge as a homeomorphism.** For continuous periods, the equivalence
`TauCeti.torusFamilyLogGaugeEquiv` between the punctured cyclic quotient `Q*` and the punctured
family `Y*` is a homeomorphism. -/
noncomputable def torusFamilyLogGaugeHomeomorph :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    logTranslationQuotientNonzeroOpens P l ≃ₜ
      torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal :=
  letI := periodAddAction P
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  { toEquiv := (logTranslationQuotientNonzeroOpensEquiv P l).trans
      ((torusFamilyLogGaugeEquiv P l hr).trans
        (torusFamilyBallNonzeroOpensEquiv P).symm)
    continuous_toFun := continuous_torusFamilyLogGaugeEquiv P l hr hcont
    continuous_invFun := continuous_torusFamilyLogGaugeEquiv_symm P l hr hcont }

/-- Coercing `torusFamilyLogGaugeHomeomorph` to the ambient torus family agrees with
`torusFamilyLogGaugeEquiv`. -/
theorem coe_torusFamilyLogGaugeHomeomorph
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      ↥(logTranslationQuotientNonzeroOpens P l)) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (torusFamilyLogGaugeHomeomorph P l hr hcont q :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) =
      (torusFamilyLogGaugeEquiv P l hr
        ⟨q.val, (mem_logTranslationQuotientNonzeroOpens P l q.val).1
          (SetLike.mem_coe.1 q.property)⟩ :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  simp only [torusFamilyLogGaugeHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.trans_apply,
    coe_torusFamilyBallNonzeroOpensEquiv_symm]
  have hq : logTranslationQuotientNonzeroOpensEquiv P l q =
      ⟨q.val, (mem_logTranslationQuotientNonzeroOpens P l q.val).1
        (SetLike.mem_coe.1 q.property)⟩ :=
    Subtype.ext (coe_logTranslationQuotientNonzeroOpensEquiv P l q)
  rw [hq]

/-- Coercing `(torusFamilyLogGaugeHomeomorph).symm` to the ambient cyclic quotient agrees with
`(torusFamilyLogGaugeEquiv).symm`. -/
theorem coe_torusFamilyLogGaugeHomeomorph_symm
    (y : letI := periodAddAction P
      ↥(torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal)) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((torusFamilyLogGaugeHomeomorph P l hr hcont).symm y :
        orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
      ((torusFamilyLogGaugeEquiv P l hr).symm
        ⟨y.val, (mem_torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal y.val).1
          (SetLike.mem_coe.1 y.property)⟩ :
        orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  simp only [torusFamilyLogGaugeHomeomorph, Homeomorph.homeomorph_mk_coe_symm,
    Equiv.symm_trans_apply, Equiv.symm_symm, coe_logTranslationQuotientNonzeroOpensEquiv_symm]
  have hy : torusFamilyBallNonzeroOpensEquiv P y =
      ⟨y.val, (mem_torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal y.val).1
        (SetLike.mem_coe.1 y.property)⟩ :=
    Subtype.ext (coe_torusFamilyBallNonzeroOpensEquiv P y)
  rw [hy]

/-- The logarithmic gauge homeomorphism on the class of a point over `z ≠ 0`. -/
@[simp] theorem torusFamilyLogGaugeHomeomorph_mk
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) (hx) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (torusFamilyLogGaugeHomeomorph P l hr hcont ⟨Quotient.mk _ x, hx⟩ :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) =
      torusFamilyLogGauge P l x := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [coe_torusFamilyLogGaugeHomeomorph]
  exact torusFamilyLogGaugeEquiv_mk P l hr x
    ((mem_logTranslationQuotientNonzeroOpens P l _).1 (SetLike.mem_coe.1 hx))

/-- **Branch independence of the logarithmic gauge homeomorphism.** Over `z ≠ 0`, any logarithm `L`
of `z` computes `torusFamilyLogGaugeHomeomorph` on the class of `[z, e]`. -/
theorem torusFamilyLogGaugeHomeomorph_mk_of_exp_eq {z : rootsOfUnityBall m r} {L : ℂ}
    (hL : exp L = (z : ℂ)) (e : E) (hz) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (torusFamilyLogGaugeHomeomorph P l hr hcont ⟨Quotient.mk _ (Quotient.mk _ (z, e)), hz⟩ :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) =
      Quotient.mk _ (rootsOfUnityBall.powMap m r z,
        e - (L / (2 * π * I)) • P (rootsOfUnityBall.powMap m r z) l) :=
  (torusFamilyLogGaugeHomeomorph_mk P l hr hcont _ hz).trans
    (torusFamilyLogGauge_mk_of_exp_eq P l hL e)

/-- The logarithmic gauge homeomorphism lies over the identity of the punctured disc: the image of
a point of `Q*` with coordinate `t` lies over `t`. -/
@[simp] theorem coe_torusFamilyProjection_torusFamilyLogGaugeHomeomorph
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      ↥(logTranslationQuotientNonzeroOpens P l)) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((torusFamilyProjection P (torusFamilyLogGaugeHomeomorph P l hr hcont q).val :
        Metric.ball (0 : ℂ) (r ^ m)) : ℂ) =
      torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q.val := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [coe_torusFamilyLogGaugeHomeomorph]
  exact coe_torusFamilyProjection_torusFamilyLogGaugeEquiv P l hr _

/-- **The inverse of the logarithmic gauge homeomorphism**, with any root and branch: if
`z ^ m = t` and `exp L = z`, it sends `[t, e]` to the class of `[z, e + (L / 2πi) • P t l]`. -/
theorem torusFamilyLogGaugeHomeomorph_symm_mk {t : Metric.ball (0 : ℂ) (r ^ m)}
    {z : rootsOfUnityBall m r} (hz : rootsOfUnityBall.powMap m r z = t) {L : ℂ}
    (hL : exp L = (z : ℂ)) (e : E) (ht) :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((torusFamilyLogGaugeHomeomorph P l hr hcont).symm ⟨Quotient.mk _ (t, e), ht⟩ :
        orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
      Quotient.mk _ (Quotient.mk _ (z, e + (L / (2 * π * I)) • P t l)) := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [coe_torusFamilyLogGaugeHomeomorph_symm]
  exact torusFamilyLogGaugeEquiv_symm_mk P l hr hz hL e
    ((mem_torusFamilyNonzeroOpens Subtype.val P continuous_subtypeVal _).1 (SetLike.mem_coe.1 ht))

end Topology

end

section QuotientChartedSpace

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Function.Injective (P t))

/-- The quotient atlas `TauCeti.torusFamilyAffineQuotientChartedSpace` specialized to the
normalized pure translation action `TauCeti.logTranslationMulAction`. -/
@[expose, instance_reducible]
noncomputable def logTranslationQuotientChartedSpace
    (hcont : ∀ l', Continuous fun t ↦ P t l') (l : Λ)
    (hfree : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      IsCancelSMul (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ChartedSpace (ModelProd ℂ E)
      (orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :=
  torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    (fun _ _ ↦ AddMonoidHom.id E) (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ)
    (powPullbackPeriod_smul_apply P) (logTranslationSection P l)
    (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun l' ↦ continuous_powPullbackPeriod P (hcont l'))
    (fun _ ↦ continuous_snd)
    (fun ζ ↦ continuous_logTranslationSection P (hcont l) ζ) hfree

end QuotientChartedSpace

end TauCeti
