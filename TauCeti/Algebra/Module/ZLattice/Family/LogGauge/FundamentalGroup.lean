/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.DeformationRetract
public import TauCeti.Algebra.Module.ZLattice.Family.PuncturedLoop
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.Lattice
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The fundamental group of the cyclic quotient of a logarithmic transform

Let `P` be a continuous family of periods of full lattices in `E` over the disc of radius `r ^ m`,
let `X` be the family over the disc of radius `r` with periods `z ↦ P (z ^ m)`, and let
`Q = X / C_m` be its orbit space under the translation action of the `m`-th roots of unity attached
to a period `l ∈ Λ` (`TauCeti.logTranslationMulAction`). When the action is free, `Q` is the local
model of a logarithmic transform of the family `Y` with periods `P`. Since `Q` retracts onto its
multiple fibre (`TauCeti.logTranslationQuotientHomotopyEquiv`), its fundamental group at any point
is the lattice

`π₁(Q) ≃ P₀ Λ + ℤ · P₀ l / m`

of that fibre, where `P₀ = P 0`. This file constructs the isomorphism, computes it on loops from
their lifts to `D_z × E`, and evaluates it on the two families of loops that describe a logarithmic
transform.

* The loops of `X`: the map `X → Q` induces the inclusion of the lattice `P₀ Λ`.
* The loops of the punctured family `Y*`: over the punctured disc, `Q* ≃ Y*` by
  `TauCeti.torusFamilyLogGaugeEquiv`, and the resulting map `Y* → Q` carries the loop with period
  `μ ∈ Λ` which winds `k` times around the puncture to `P₀ μ + k · P₀ l / m`.

So the meridian of the original family `Y`, the loop of `Y*` with `μ = 0` which winds once around
the puncture, goes to the division point `P₀ l / m`, and `m` times this meridian goes to the period
`P₀ l`. With the opposite orientation, `k = -1`, the meridian of `Y` goes to `- P₀ l / m`. This
meridian is not to be confused with a meridian of the central fibre of `Q`, which is trivial in
`π₁(Q)` when it bounds a transverse disc. Modulo `P₀ Λ` the point `P₀ l / m` determines the class of
`l` modulo `m Λ`, and no more (`Function.Injective.inv_natCast_smul_sub_mem_range_iff`).

## Main declarations

* `TauCeti.logTranslationQuotientFundamentalGroupEquiv`: the isomorphism
  `π₁(Q, q) ≃* P₀ Λ + ℤ · P₀ l / m`.
* `TauCeti.logTranslationQuotientFundamentalGroupEquiv_fromPath`,
  `TauCeti.logTranslationQuotientFundamentalGroupEquiv_fromPath_of_eq_add`: its value on a loop
  with a given lift to `D_z × E`.
* `TauCeti.logTranslationQuotientFundamentalGroupEquiv_map_mk`: the map induced by `X → Q`.
* `TauCeti.logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyPuncturedLoop`,
  `TauCeti.logTranslationQuotientFundamentalGroupEquiv_map_meridian`: the images of the standard
  loops `TauCeti.torusFamilyPuncturedLoop` of `Y*`, and of the meridian of `Y`, under the map
  `Y* → Q` (`TauCeti.torusFamilyLogGaugeSymmInclusion`).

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

/-- If the lift `Γ` of a loop in `Q` starts over the parameter `z₀`, and its vector is displaced by
`P (z₀ ^ m) μ + k · P (z₀ ^ m) l / m`, then the loop corresponds to `P₀ μ + k · P₀ l / m`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_fromPath_of_eq_add
    {q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))}
    (γ : Path q q) (Γ : C(unitInterval, rootsOfUnityBall m r × E))
    (hΓ : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      ∀ s, γ s = Quotient.mk _ (Quotient.mk _ (Γ s)))
    {μ : Λ} {k : ℤ} (hv : (Γ 1).2 = (Γ 0).2 + powPullbackPeriod m r P (Γ 0).1 μ +
      k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P (Γ 0).1 l)) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ q
        (.fromPath (.mk γ))).toAdd : E) =
      powPullbackPeriod m r P u₀ μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  -- The endpoints of `Γ` have the same image in `Q`, so their parameters have the same power.
  obtain ⟨_, _, hz, _⟩ := (logTranslationQuotient_mk_eq_mk_iff P l
    (Γ 0).1 (Γ 1).1 (Γ 0).2 (Γ 1).2).1
    ((hΓ 1).symm.trans ((γ.target.trans γ.source.symm).trans (hΓ 0)))
  rw [logTranslationQuotientFundamentalGroupEquiv_fromPath P l hcont hinj hu₀ γ Γ hΓ,
    rootsOfUnityBall.powMap_eq_powMap_of_eq_exp_mul hz, hv,
    torusFamilyParallelTransport_add_powPullbackPeriod, add_assoc, add_sub_cancel_left]

/-- **The map from the family induces the inclusion of the lattice.** The orbit map
`X = (D_z × E) / Λ → Q` carries a loop of `X` whose lift to `D_z × E` starts over the parameter `z₀`
and has its vector displaced by the period `P (z₀ ^ m) μ` to the element `P₀ μ` of the sublattice
`P₀ Λ` of `P₀ Λ + ℤ · P₀ l / m`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_map_mk
    {x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)}
    (γ : Path x x) (Γ : C(unitInterval, rootsOfUnityBall m r × E))
    (hΓ : letI := periodAddAction (powPullbackPeriod m r P); ∀ s, γ s = Quotient.mk _ (Γ s))
    {μ : Λ} (hv : (Γ 1).2 = (Γ 0).2 + powPullbackPeriod m r P (Γ 0).1 μ) :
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
    (fun s ↦ ?_) (μ := μ) (k := 0) (by rw [hv, zero_smul, add_zero])).trans
      (by rw [zero_smul, add_zero])
  rw [Path.map_coe, Function.comp_apply, hΓ s, ContinuousMap.coe_mk]

end FundamentalGroup

/-! ### The map from the punctured family -/

section Punctured

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hcont : ∀ l, Continuous fun t ↦ P t l) (hinj : ∀ t, Function.Injective (P t))
  {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0)

/-- **The map on fundamental groups induced by the gauge identification.** Let `δ` be a loop in the
punctured family `Y*`, written as `δ s = [t s, w s]` with `t s = exp (L s)` for a continuous
logarithm `L`. If the logarithm increases by `k · 2πi` and the vector `w` by the period
`P (t 0) μ`, then the loop `G⁻¹ ∘ δ` in `Q` corresponds to `P₀ μ + k · P₀ l / m`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyLogGaugeSymmInclusion
    {y : letI := periodAddAction P
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0}}
    (δ : Path y y) (t : C(unitInterval, Metric.ball (0 : ℂ) (r ^ m))) (L : C(unitInterval, ℂ))
    (w : C(unitInterval, E)) (hL : ∀ s, exp (L s) = (t s : ℂ))
    (hδ : letI := periodAddAction P; ∀ s, (δ s).val = Quotient.mk _ (t s, w s))
    {μ : Λ} {k : ℤ} (hLk : L 1 = L 0 + k * (2 * π * I)) (hw : w 1 = w 0 + P (t 0) μ) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ _
        (FundamentalGroup.map (torusFamilyLogGaugeSymmInclusion P l
          (rootsOfUnityBall.radius_pos u₀).le hcont) y
          (.fromPath (.mk δ)))).toAdd : E) =
      powPullbackPeriod m r P u₀ μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  let _ := periodAddAction P
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hr : 0 ≤ r := (rootsOfUnityBall.radius_pos u₀).le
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
  rw [FundamentalGroup.map_fromPath]
  refine logTranslationQuotientFundamentalGroupEquiv_fromPath_of_eq_add P l hcont hinj hu₀ _ Γ
    (fun s ↦ ?_) ?_
  · have hs : δ s = ⟨Quotient.mk _ (t s, w s), hδ s ▸ (δ s).property⟩ := Subtype.ext (hδ s)
    rw [Path.map_coe, Function.comp_apply, hs, torusFamilyLogGaugeSymmInclusion_apply]
    exact torusFamilyLogGaugeEquiv_symm_mk P l hr (hz s) rfl (w s) _
  · have ht : t 1 = t 0 := Subtype.ext <| by
      rw [← hL, ← hL, hLk, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    have hc : (L 0 + k * (2 * π * I)) / m / (2 * π * I) =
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
        (FundamentalGroup.map (torusFamilyLogGaugeSymmInclusion P l
          (rootsOfUnityBall.radius_pos u₀).le hcont) _
          (.fromPath (.mk (torusFamilyPuncturedLoop P hy₀ μ (hcont μ) k))))).toAdd : E) =
      powPullbackPeriod m r P u₀ μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  have ht₀ : (t₀ : ℂ) ≠ 0 := by rwa [torusFamilyProjection_mk] at hy₀
  refine logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyLogGaugeSymmInclusion P l hcont
    hinj hu₀ _ (ballRotationLoop t₀ k).toContinuousMap
    ⟨fun s ↦ log t₀ + (2 * π * k * s : ℝ) * I, by fun_prop⟩
    ⟨fun s ↦ v₀ + (s : ℝ) • P (ballRotationLoop t₀ k s) μ, continuous_const.add <|
      continuous_subtypeVal.smul <| (hcont μ).comp (ballRotationLoop t₀ k).continuous⟩
    (fun s ↦ ?_) (fun s ↦ coe_torusFamilyPuncturedLoop_apply P hy₀ μ (hcont μ) k s
      (coe_ballRotationLoop_apply t₀ k s)) ?_ ?_
  · rw [ContinuousMap.coe_mk, Complex.exp_add, exp_log ht₀]
    exact (coe_ballRotationLoop_apply t₀ k s).symm
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one]
    push_cast
    ring
  · simp

/-- **The image of the meridian of the original family.** The meridian of the family `Y`, the loop
of `Y*` going once around the puncture, is carried by the inverse gauge `Y* ≃ Q* ⊆ Q` to the
division point `P₀ l / m`. Hence `m` times this meridian goes to the period `P₀ l`. -/
theorem logTranslationQuotientFundamentalGroupEquiv_map_meridian
    {t₀ : Metric.ball (0 : ℂ) (r ^ m)} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0) :
    ((logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ _
        (FundamentalGroup.map (torusFamilyLogGaugeSymmInclusion P l
          (rootsOfUnityBall.radius_pos u₀).le hcont) _
          (.fromPath (.mk (torusFamilyPuncturedLoop P hy₀ 0 (hcont 0) 1))))).toAdd : E) =
      (m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l := by
  rw [logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyPuncturedLoop, map_zero, zero_add,
    one_smul]

end Punctured

end TauCeti
