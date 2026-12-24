/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.DeformationRetract
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.Lattice
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The fundamental group of the cyclic quotient of a logarithmic transform

Let `P` be a continuous family of periods of full lattices in `E` over the disc of radius `r ^ m`,
let `X` be the family over the disc of radius `r` with periods `z ↦ P (z ^ m)`, and let
`Q = X / C_m` be its orbit space under the translation action of the `m`-th roots of unity attached
to a period `l ∈ Λ` (`TauCeti.logTranslationMulAction`). It is the local model of a logarithmic
transform of the family `Y` with periods `P`. Since `Q` retracts onto its multiple fibre
(`TauCeti.logTranslationQuotientHomotopyEquiv`), its fundamental group at any point is the lattice

`π₁(Q) ≃ P₀ Λ + ℤ · P₀ l / m`

of that fibre, where `P₀ = P 0`. This file constructs the isomorphism, computes it on loops from
their lifts to `D_z × E`, and evaluates it on the two families of loops that describe a logarithmic
transform.

* The loops of `X`: the map `X → Q` induces the inclusion of the lattice `P₀ Λ`.
* The loops of the punctured family `Y*`: over the punctured disc, `Q* ≃ Y*` by
  `TauCeti.torusFamilyLogGaugeEquiv`, and the resulting map `Y* → Q` carries the loop with period
  `μ ∈ Λ` which winds `k` times around the puncture to `P₀ μ + k · P₀ l / m`.

So the *meridian*, which winds once around the puncture, goes to the division point `P₀ l / m`, and
`m` times the meridian goes to the period `P₀ l`. With the opposite orientation, `k = -1`, the
meridian goes to `- P₀ l / m`. Modulo `P₀ Λ` this recovers the class of `l` modulo `m Λ`, and no
more (`TauCeti.inv_natCast_smul_sub_mem_range_iff`).

## Main declarations

* `TauCeti.logTranslationQuotientFundamentalGroupEquiv`: the isomorphism
  `π₁(Q, q) ≃* P₀ Λ + ℤ · P₀ l / m`.
* `TauCeti.logTranslationQuotientFundamentalGroupEquiv_fromPath`,
  `TauCeti.logTranslationQuotientFundamentalGroupEquiv_fromPath_of_eq_add`: its value on a loop
  with a given lift to `D_z × E`.
* `TauCeti.logTranslationQuotientFundamentalGroupEquiv_map_mk`: the map induced by `X → Q`.
* `TauCeti.torusFamilyLogGaugeSymmInclusion`: the map `Y* → Q`.
* `TauCeti.torusFamilyPuncturedLoop`: the standard loops of `Y*`.
* `TauCeti.logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyPuncturedLoop`,
  `TauCeti.logTranslationQuotientFundamentalGroupEquiv_map_meridian`: the images of the standard
  loops and of the meridian under `Y* → Q`.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
* F. Bogomolov, Y. Tschinkel, *Special elliptic fibrations*, Section 3, arXiv:math/0303044.
-/

public section

open MulAction Complex ContinuousMap
open scoped Real

namespace TauCeti

/-! ### The fundamental group of the cyclic quotient -/

section FundamentalGroup

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hcont : ∀ l, Continuous fun t ↦ P t l) (hinj : ∀ t, Function.Injective (P t))
  {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0)

/-- **The fundamental group of the cyclic quotient is a lattice.** The fundamental group of the
quotient `Q = X / C_m` at any base point is the lattice `P₀ Λ + ℤ · P₀ l / m` of the multiple
fibre, where `P₀` is the period map at the centre. The isomorphism is induced by the retraction
`TauCeti.logTranslationQuotientHomotopyEquiv` of `Q` onto the multiple fibre. It is computed on
loops by `TauCeti.logTranslationQuotientFundamentalGroupEquiv_fromPath`. -/
noncomputable def logTranslationQuotientFundamentalGroupEquiv
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    FundamentalGroup (orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) q ≃*
      Multiplicative (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  ((logTranslationQuotientHomotopyEquiv P l hcont hinj hu₀).fundamentalGroupMulEquiv q).trans
    ((LinearMap.range (powPullbackPeriod m r P u₀) ⊔
      ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) :
        Submodule ℤ E).toAddSubgroup.orbitRelQuotientFundamentalGroupEquiv _)

/-- `TauCeti.logTranslationQuotientFundamentalGroupEquiv` moves a class to the multiple fibre
`E / (P₀ Λ + ℤ · P₀ l / m)` along the retraction
`TauCeti.logTranslationQuotientRetraction`, and reads the period displacement there. -/
theorem logTranslationQuotientFundamentalGroupEquiv_apply
    {q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))}
    (g : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      FundamentalGroup (orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) q) :
    logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ q g =
      (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) :
          Submodule ℤ E).toAddSubgroup.orbitRelQuotientFundamentalGroupEquiv _
        (FundamentalGroup.map (logTranslationQuotientHomotopyEquiv P l hcont hinj hu₀).toFun
          q g) := by
  rw [logTranslationQuotientFundamentalGroupEquiv, MulEquiv.trans_apply,
    ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_apply]

/-- **The lattice element of a loop.** For a loop in `Q` with a continuous lift `Γ` to `D_z × E`,
the corresponding lattice element is the displacement of the vector of `Γ`, after period parallel
transport to the central fibre. -/
theorem logTranslationQuotientFundamentalGroupEquiv_fromPath
    {q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))}
    (γ : Path q q) (Γ : C(unitInterval, rootsOfUnityBall m r × E))
    (hΓ : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      ∀ s, γ s = Quotient.mk _ (Quotient.mk _ (Γ s))) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ q
        (.fromPath (.mk γ))).toAdd : E) =
      torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r (Γ 1).1)
          (rootsOfUnityBall.powMap m r u₀) (Γ 1).2 -
        torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r (Γ 0).1)
          (rootsOfUnityBall.powMap m r u₀) (Γ 0).2 := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  let Γ' : C(unitInterval, E) :=
    ⟨fun s ↦ torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r (Γ s).1)
        (rootsOfUnityBall.powMap m r u₀) (Γ s).2,
      (continuous_torusFamilyParallelTransport P hinj hcont).comp
        (((rootsOfUnityBall.continuous_powMap.comp (continuous_fst.comp Γ.continuous)).prodMk
          continuous_const).prodMk (continuous_snd.comp Γ.continuous))⟩
  rw [logTranslationQuotientFundamentalGroupEquiv_apply, FundamentalGroup.map_fromPath]
  refine AddSubgroup.orbitRelQuotientFundamentalGroupEquiv_fromPath _ _ Γ' (funext fun s ↦ ?_)
  rw [Path.map_coe, Function.comp_apply, Function.comp_apply, hΓ s,
    logTranslationQuotientHomotopyEquiv_toFun]
  exact (logTranslationQuotientRetraction_mk P l hcont hinj u₀ (Γ s).1 (Γ s).2).symm

/-- If the lift `Γ` of a loop in `Q` ends over a parameter with the same `m`-th power as its
starting parameter `z₀`, and its vector is displaced by `P (z₀ ^ m) μ + k · P (z₀ ^ m) l / m`, then
the loop corresponds to `P₀ μ + k · P₀ l / m`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_fromPath_of_eq_add
    {q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))}
    (γ : Path q q) (Γ : C(unitInterval, rootsOfUnityBall m r × E))
    (hΓ : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      ∀ s, γ s = Quotient.mk _ (Quotient.mk _ (Γ s)))
    (hz : rootsOfUnityBall.powMap m r (Γ 1).1 = rootsOfUnityBall.powMap m r (Γ 0).1)
    {μ : Λ} {k : ℤ} (hv : (Γ 1).2 = (Γ 0).2 + powPullbackPeriod m r P (Γ 0).1 μ +
      k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P (Γ 0).1 l)) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ q
        (.fromPath (.mk γ))).toAdd : E) =
      powPullbackPeriod m r P u₀ μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  rw [logTranslationQuotientFundamentalGroupEquiv_fromPath P l hcont hinj hu₀ γ Γ hΓ, hz, hv,
    torusFamilyParallelTransport_add_powPullbackPeriod, add_assoc, add_sub_cancel_left]

/-- **The map from the family induces the inclusion of the lattice.** The orbit map
`X = (D_z × E) / Λ → Q` carries the loop of `X` whose lift to `D_z × E` ends over its starting
parameter `z₀`, displaced by the period `P (z₀ ^ m) μ`, to the element `P₀ μ` of the sublattice
`P₀ Λ` of `P₀ Λ + ℤ · P₀ l / m`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_map_mk
    {x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)}
    (γ : Path x x) (Γ : C(unitInterval, rootsOfUnityBall m r × E))
    (hΓ : letI := periodAddAction (powPullbackPeriod m r P); ∀ s, γ s = Quotient.mk _ (Γ s))
    (hz : (Γ 1).1 = (Γ 0).1) {μ : Λ}
    (hv : (Γ 1).2 = (Γ 0).2 + powPullbackPeriod m r P (Γ 0).1 μ) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ _
        (FundamentalGroup.map (⟨Quotient.mk _, continuous_quotient_mk'⟩ :
          C(AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E),
            orbitRel.Quotient (rootsOfUnity m ℂ)
              (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))) x
          (.fromPath (.mk γ)))).toAdd : E) = powPullbackPeriod m r P u₀ μ := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [FundamentalGroup.map_fromPath]
  refine (logTranslationQuotientFundamentalGroupEquiv_fromPath_of_eq_add P l hcont hinj hu₀ _ Γ
    (fun s ↦ ?_) (congrArg _ hz) (μ := μ) (k := 0) (by rw [hv, zero_smul, add_zero])).trans
      (by rw [zero_smul, add_zero])
  rw [Path.map_coe, Function.comp_apply, hΓ s]
  rfl

end FundamentalGroup

/-! ### The gauge identification over the punctured disc -/

section Inclusion

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E)
  (l : Λ)
  (hcont : ∀ l, Continuous fun t ↦ P t l) (hr : 0 ≤ r)

/-- **The punctured family inside the cyclic quotient.** The continuous map `Y* → Q` which is the
inverse of the identification `G : Q* ≃ Y*` of `TauCeti.torusFamilyLogGaugeEquiv`, followed by the
inclusion `Q* ⊆ Q`, where `Y` is the family with periods `P` over the disc of radius `r ^ m`. -/
noncomputable def torusFamilyLogGaugeSymmInclusion :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    C({y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0},
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :=
  letI := periodAddAction P
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  ⟨fun y ↦ ((torusFamilyLogGaugeHomeomorph P l hr hcont).symm y).val,
    continuous_subtypeVal.comp (torusFamilyLogGaugeHomeomorph P l hr hcont).symm.continuous⟩

/-- The inclusion of the punctured family is the inverse of the gauge identification. -/
@[simp]
theorem torusFamilyLogGaugeSymmInclusion_apply
    (y : letI := periodAddAction P
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0}) :
    torusFamilyLogGaugeSymmInclusion P l hcont hr y =
      ((torusFamilyLogGaugeEquiv P l hr).symm y).val :=
  congrArg Subtype.val (congrFun (coe_torusFamilyLogGaugeHomeomorph_symm P l hr hcont) y)

end Inclusion

/-! ### Loops in the punctured family -/

section Loop

variable {m : ℕ} {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E)
  (hcont : ∀ l, Continuous fun t ↦ P t l)

/-- The rotated point `t₀ exp (2πi k s)` stays in the disc. -/
private theorem mul_exp_mem_ball {t₀ : ℂ} (ht₀ : t₀ ∈ Metric.ball (0 : ℂ) (r ^ m)) (x : ℝ) :
    t₀ * exp (x * I) ∈ Metric.ball (0 : ℂ) (r ^ m) := by
  rwa [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← mem_ball_zero_iff]

/-- The rotation `s ↦ t₀ exp (2πi k s)` in the punctured disc. -/
private noncomputable def puncturedRotation (t₀ : Metric.ball (0 : ℂ) (r ^ m)) (k : ℤ) :
    C(unitInterval, Metric.ball (0 : ℂ) (r ^ m)) where
  toFun s := ⟨t₀ * exp ((2 * π * k * s : ℝ) * I), mul_exp_mem_ball t₀.property _⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

@[simp]
private theorem puncturedRotation_zero (t₀ : Metric.ball (0 : ℂ) (r ^ m)) (k : ℤ) :
    puncturedRotation t₀ k 0 = t₀ :=
  Subtype.ext (by simp [puncturedRotation])

@[simp]
private theorem puncturedRotation_one (t₀ : Metric.ball (0 : ℂ) (r ^ m)) (k : ℤ) :
    puncturedRotation t₀ k 1 = t₀ := by
  refine Subtype.ext ?_
  have h : ((2 * π * k * (1 : unitInterval) : ℝ) : ℂ) * I = k * (2 * π * I) := by
    push_cast
    ring
  simp only [puncturedRotation, ContinuousMap.coe_mk]
  rw [h, exp_int_mul_two_pi_mul_I, mul_one]

omit [NormedSpace ℂ E] in
/-- A point of the family over the rotated parameter still lies over the punctured disc. -/
private theorem coe_torusFamilyProjection_puncturedRotation_ne_zero
    {t₀ : Metric.ball (0 : ℂ) (r ^ m)} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0)
    (k : ℤ) (s : unitInterval) (v : E) :
    letI := periodAddAction P
    ((torusFamilyProjection P (Quotient.mk _ (puncturedRotation t₀ k s, v)) :
      Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0 := by
  rw [torusFamilyProjection_mk] at hy₀ ⊢
  exact mul_ne_zero hy₀ (exp_ne_zero _)

/-- **The standard loops in the punctured family.** For `t₀ ≠ 0`, a period `μ ∈ Λ` and an integer
`k`, the loop `s ↦ [t(s), v₀ + s P(t(s)) μ]` at `[t₀, v₀]`, where `t(s) = t₀ exp (2πi k s)` winds
`k` times around the puncture. The loop with `μ = 0` and `k = 1` is the *meridian* through
`[t₀, v₀]`, the loop with `μ = 0` and `k = -1` is the meridian with the opposite orientation, and
the loops with `k = 0` are the loops of the fibre over `t₀`. -/
noncomputable def torusFamilyPuncturedLoop {t₀ : Metric.ball (0 : ℂ) (r ^ m)} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0)
    (μ : Λ) (k : ℤ) :
    letI := periodAddAction P
    Path (X := {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0})
      ⟨Quotient.mk _ (t₀, v₀), hy₀⟩ ⟨Quotient.mk _ (t₀, v₀), hy₀⟩ :=
  letI := periodAddAction P
  { toFun s := ⟨Quotient.mk _ (puncturedRotation t₀ k s,
        v₀ + (s : ℝ) • P (puncturedRotation t₀ k s) μ),
      coe_torusFamilyProjection_puncturedRotation_ne_zero P hy₀ k s _⟩
    continuous_toFun := Continuous.subtype_mk (continuous_quotient_mk'.comp <|
      (puncturedRotation t₀ k).continuous.prodMk <| continuous_const.add <|
        continuous_subtypeVal.smul <| (hcont μ).comp (puncturedRotation t₀ k).continuous) _
    source' := by simp
    target' := by
      refine Subtype.ext (Quotient.sound ((mem_orbit_periodAddAction_iff P).2 ?_))
      simp }

/-- The value of the standard loop at `s`, for any point `t` of the disc equal to
`t₀ exp (2πi k s)`. -/
theorem coe_torusFamilyPuncturedLoop_apply {t₀ t : Metric.ball (0 : ℂ) (r ^ m)} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0)
    (μ : Λ) (k : ℤ) (s : unitInterval)
    (ht : (t : ℂ) = t₀ * exp ((2 * π * k * s : ℝ) * I)) :
    letI := periodAddAction P
    (torusFamilyPuncturedLoop P hcont hy₀ μ k s).val =
      Quotient.mk _ (t, v₀ + (s : ℝ) • P t μ) := by
  obtain rfl : t = puncturedRotation t₀ k s := Subtype.ext ht
  rfl

end Loop

/-! ### The meridian -/

section Meridian

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hcont : ∀ l, Continuous fun t ↦ P t l) (hinj : ∀ t, Function.Injective (P t))
  {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0) (hr : 0 ≤ r)

/-- **The map on fundamental groups induced by the gauge identification.** Let `δ` be a loop in the
punctured family `Y*`, written as `δ s = [t s, w s]` with `t s = exp (L s)` for a continuous
logarithm `L`. If the logarithm increases by `k · 2πi` and the vector `w` by the period
`P (t 0) μ`, then the loop `G⁻¹ ∘ δ` in `Q` corresponds to `P₀ μ + k · P₀ l / m`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_map_logGaugeSymmInclusion
    {y : letI := periodAddAction P
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0}}
    (δ : Path y y) (t : C(unitInterval, Metric.ball (0 : ℂ) (r ^ m))) (L : C(unitInterval, ℂ))
    (w : C(unitInterval, E)) (hL : ∀ s, exp (L s) = (t s : ℂ))
    (hδ : letI := periodAddAction P; ∀ s, (δ s).val = Quotient.mk _ (t s, w s))
    {μ : Λ} {k : ℤ} (hLk : L 1 = L 0 + k * (2 * π * I)) (hw : w 1 = w 0 + P (t 0) μ) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ _
        (FundamentalGroup.map (torusFamilyLogGaugeSymmInclusion P l hcont hr) y
          (.fromPath (.mk δ)))).toAdd : E) =
      powPullbackPeriod m r P u₀ μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hm : (m : ℂ) ≠ 0 := NeZero.ne _
  have hpow (s : unitInterval) : exp (L s / m) ^ m = (t s : ℂ) := by
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hm, hL]
  -- The root `z s = exp (L s / m)` of `t s`, with its logarithm `L s / m`.
  let z (s : unitInterval) : rootsOfUnityBall m r := ⟨exp (L s / m), by
    rw [mem_rootsOfUnityBall, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr (NeZero.ne m),
      ← norm_pow, hpow]
    exact mem_ball_zero_iff.1 (t s).property⟩
  have hz (s : unitInterval) : rootsOfUnityBall.powMap m r (z s) = t s :=
    Subtype.ext ((rootsOfUnityBall.coe_powMap _).trans (hpow s))
  let Γ : C(unitInterval, rootsOfUnityBall m r × E) :=
    ⟨fun s ↦ (z s, w s + (L s / m / (2 * π * I)) • P (t s) l), by
      refine (Continuous.subtype_mk (by fun_prop) _).prodMk ?_
      exact w.continuous.add ((by fun_prop : Continuous fun s ↦ L s / m / (2 * π * I)).smul
        ((hcont l).comp t.continuous))⟩
  have ht : t 1 = t 0 := Subtype.ext <| by
    rw [← hL, ← hL, hLk, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [FundamentalGroup.map_fromPath]
  refine logTranslationQuotientFundamentalGroupEquiv_fromPath_of_eq_add P l hcont hinj hu₀ _ Γ
    (fun s ↦ ?_) ((hz 1).trans (ht.trans (hz 0).symm)) ?_
  · have hs : δ s = ⟨Quotient.mk _ (t s, w s), hδ s ▸ (δ s).property⟩ := Subtype.ext (hδ s)
    rw [Path.map_coe, Function.comp_apply, hs, torusFamilyLogGaugeSymmInclusion_apply]
    exact torusFamilyLogGaugeEquiv_symm_mk P l hr (hz s) rfl (w s) _
  · have hc : (L 0 + k * (2 * π * I)) / m / (2 * π * I) =
        L 0 / m / (2 * π * I) + k * (m : ℂ)⁻¹ := by
      field_simp [two_pi_I_ne_zero]
    simp only [Γ, ContinuousMap.coe_mk, powPullbackPeriod_apply, hz, ht, hw, hLk, hc]
    rw [add_smul, mul_smul (k : ℂ), Int.cast_smul_eq_zsmul]
    abel

/-- **The gauge identification on the standard loops.** The standard loop of `Y*` with period `μ`
and winding number `k` is carried by `Y* ≃ Q* ⊆ Q` to `P₀ μ + k · P₀ l / m`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyPuncturedLoop
    {t₀ : Metric.ball (0 : ℂ) (r ^ m)} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0)
    (μ : Λ) (k : ℤ) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ _
        (FundamentalGroup.map (torusFamilyLogGaugeSymmInclusion P l hcont hr) _
          (.fromPath (.mk (torusFamilyPuncturedLoop P hcont hy₀ μ k))))).toAdd : E) =
      powPullbackPeriod m r P u₀ μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  have ht₀ : (t₀ : ℂ) ≠ 0 := by rwa [torusFamilyProjection_mk] at hy₀
  refine logTranslationQuotientFundamentalGroupEquiv_map_logGaugeSymmInclusion P l hcont hinj hu₀ hr
    _ (puncturedRotation t₀ k)
    ⟨fun s ↦ log t₀ + (2 * π * k * s : ℝ) * I, by fun_prop⟩
    ⟨fun s ↦ v₀ + (s : ℝ) • P (puncturedRotation t₀ k s) μ, continuous_const.add <|
      continuous_subtypeVal.smul <| (hcont μ).comp (puncturedRotation t₀ k).continuous⟩
    (fun s ↦ ?_) (fun s ↦ coe_torusFamilyPuncturedLoop_apply P hcont hy₀ μ k s rfl) ?_ ?_
  · simp only [ContinuousMap.coe_mk, puncturedRotation]
    rw [Complex.exp_add, exp_log ht₀]
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one]
    push_cast
    ring
  · simp

/-- **The meridian of the multiple fibre.** The meridian of the punctured family, the loop going
once around the puncture, is carried by `Y* ≃ Q* ⊆ Q` to the division point `P₀ l / m`.
Hence `m` times the meridian is the period `P₀ l`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_map_meridian
    {t₀ : Metric.ball (0 : ℂ) (r ^ m)} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ _
        (FundamentalGroup.map (torusFamilyLogGaugeSymmInclusion P l hcont hr) _
          (.fromPath (.mk (torusFamilyPuncturedLoop P hcont hy₀ 0 1))))).toAdd : E) =
      (m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l := by
  rw [logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyPuncturedLoop, map_zero, zero_add,
    one_smul]

end Meridian

/-- **Division points modulo the lattice.** For an injective additive map `f` into a vector space
over a field of characteristic zero and `m ≠ 0`, the division points `f l / m` and `f l' / m` agree
modulo the image of `f` exactly when `l` and `l'` agree modulo `m`. So the class of the meridian
`P₀ l / m` modulo `P₀ Λ` determines `l` modulo `m Λ`, and nothing more. -/
theorem inv_natCast_smul_sub_mem_range_iff {K Λ E : Type*} [Field K] [CharZero K] [AddCommGroup Λ]
    [AddCommGroup E] [Module K E] {f : Λ →ₗ[ℤ] E} (hf : Function.Injective f) {m : ℕ} (hm : m ≠ 0)
    (l l' : Λ) :
    (m : K)⁻¹ • f l - (m : K)⁻¹ • f l' ∈ LinearMap.range f ↔ ∃ ν, l = l' + m • ν := by
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [← smul_sub, ← map_sub, LinearMap.mem_range]
  refine exists_congr fun ν ↦ ?_
  rw [eq_inv_smul_iff₀ hm', Nat.cast_smul_eq_nsmul, ← map_nsmul, hf.eq_iff, eq_comm,
    sub_eq_iff_eq_add']

end TauCeti
