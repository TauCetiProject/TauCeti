/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Order.Basic
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.AEStronglyAdapted
public import TauCeti.Probability.Process.TendstoUcp
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# The covariation of two processes

Let `X` and `Y` be processes with values in normed spaces `E` and `F`, and let `B` be a continuous
bilinear map on `E × F`, for instance the inner product of a Hilbert space. A process `V` is the
covariation of `X` and `Y` for `B` if the sums of products of increments

`∑ d, B (X d - X d⁻) (Y d - Y d⁻)`

over the points `d` of a partition of `[⊥, t]`, where `d⁻` is the point before `d`, converge to
`V t` as the partitions become finer and finer, uniformly on compacts in probability. For `X = Y`
and `B` the inner product, `V` is the quadratic variation of `X`. This file defines this property,
`ContinuousLinearMap.IsCovariation`, and proves what follows from the algebra of the sums: the
covariation is unique, depends only on the increments of the two processes, is local and bilinear,
and is compatible with stopping. Exchanging the two processes flips the bilinear map, so that the
covariation is symmetric when `B.flip = B`. The regularity of its paths is studied in
`TauCeti.Probability.Process.Covariation.Path`.

The property does not refer to a filtration, nor to a stochastic integral. For two processes against
which one can integrate, the covariation exists and is given by the integration by parts formula,
see `TauCeti.IsElementaryIntegralExtension.isCovariation`.

## Main definitions

* `ContinuousLinearMap.IsCovariation B X Y P V`: the process `V` is the covariation of `X` and `Y`
  for the continuous bilinear map `B` and the measure `P`.

## Main statements

* `ContinuousLinearMap.IsCovariation.indist`: the covariation is unique up to indistinguishability.
* `ContinuousLinearMap.IsCovariation.ae_forall_apply_eq`: the covariation at `t` depends only on the
  increments of the paths on `[⊥, t]`; the exceptional null set does not depend on `t`.
* `ContinuousLinearMap.IsCovariation.add_left`,
  `ContinuousLinearMap.IsCovariation.const_smul_left` and similar statements: bilinearity.
* `ContinuousLinearMap.IsCovariation.add_add_self`,
  `ContinuousLinearMap.IsCovariation.of_add_add_self`: polarization, that is the relation between
  the covariation of `X` and `Y` and the quadratic variations of `X`, `Y` and `X + Y`.
* `ContinuousLinearMap.IsCovariation.stoppedProcess`: the covariation of stopped processes is the
  stopped covariation, for any random time.
* `ContinuousLinearMap.IsCovariation.aestronglyAdapted`: if `G` is complete, the covariation of a.e.
  strongly adapted processes is a.e. strongly adapted.
* `ContinuousLinearMap.isCovariation_sum_range`: on `ℕ`, the covariation of any two processes is
  `∑ k < n, B (X (k + 1) - X k) (Y (k + 1) - Y k)`.

## Implementation notes

The partition of `[⊥, t]` cut out by a finite set `D` of times consists of the points of `D`
strictly before `t`, and of `t`; the point before `d` is `D.leftStep d`, the largest point of
`insert ⊥ D` strictly before `d`. A sequence `D` of finite sets becomes fine if, for every `t` and
`a < t`, the left step of `D n` at `t` is eventually above `a`. The convergence is asked along all
these sequences. There is one as soon as the topology of the time index is an order topology with a
countable basis (`TauCeti.exists_seq_finset_eventually_le_leftStep`). This is an assumption of the
statements which use the uniqueness of the limit; without such a sequence, every process would be a
covariation.

The convergence is uniform on compacts, and not only at each time: this is what gives access to the
paths of the covariation.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§25–26.
* P. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Springer, 2005,
  Chapter II, §6.

## Provenance

The statements are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne,
files `BrownianMotion/Ito/QuadVariation.lean` and `BrownianMotion/Ito/Covariation.lean` by Rémy
Degenne, where the covariation of two semimartingales is defined by the integration by parts
formula. Here they are proved for any two processes with a covariation, from the convergence of the
sums.
-/

public section

open MeasureTheory Filter Set TauCeti
open scoped Topology

namespace ContinuousLinearMap

variable {ι Ω 𝕜 E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {B : E →L[𝕜] F →L[𝕜] G} {X X' : ι → Ω → E} {Y Y' : ι → Ω → F} {V V' : ι → Ω → G}
  {P P' Q : Measure Ω}

/-- The process `V` is the **covariation** of the processes `X` and `Y`, for the continuous bilinear
map `B`: along every sequence `D` of finite sets of times which becomes fine, the sums of the
`B (X d - X d⁻) (Y d - Y d⁻)` over the points `d` of the partition of `[⊥, t]` cut out by `D n`,
where `d⁻` is the point before `d`, converge to `V` uniformly on compacts in probability. For
`X = Y` and `B` the inner product, `V` is the **quadratic variation** of `X`. -/
def IsCovariation (B : E →L[𝕜] F →L[𝕜] G) (X : ι → Ω → E) (Y : ι → Ω → F) (P : Measure Ω)
    (V : ι → Ω → G) : Prop :=
  ∀ D : ℕ → Finset ι, (∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) →
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      B (X d ω - X ((D n).leftStep d) ω) (Y d ω - Y ((D n).leftStep d) ω)) V

/-- Characterization of the covariation, by definition. -/
theorem isCovariation_iff : IsCovariation B X Y P V ↔
    ∀ D : ℕ → Finset ι, (∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) →
      TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        B (X d ω - X ((D n).leftStep d) ω) (Y d ω - Y ((D n).leftStep d) ω)) V :=
  Iff.rfl

/-! ### Constant processes -/

/-- The covariation with a process which is constant in time is zero. -/
theorem isCovariation_const_left (B : E →L[𝕜] F →L[𝕜] G) (x : Ω → E) (Y : ι → Ω → F)
    (P : Measure Ω) : B.IsCovariation (fun _ ↦ x) Y P 0 := fun D _ ↦
  (tendstoUcp_const 0).congr fun n ↦ ae_of_all _ fun ω t ↦ by simp

/-- The covariation of a process with a process which is constant in time is zero. -/
theorem isCovariation_const_right (B : E →L[𝕜] F →L[𝕜] G) (X : ι → Ω → E) (y : Ω → F)
    (P : Measure Ω) : B.IsCovariation X (fun _ ↦ y) P 0 := fun D _ ↦
  (tendstoUcp_const 0).congr fun n ↦ ae_of_all _ fun ω t ↦ by simp

/-- Two differences are equal if their terms have the same differences with a common term. -/
private lemma sub_eq_sub_of_sub_eq_sub {A : Type*} [AddCommGroup A] {a b c a' b' c' : A}
    (ha : a - c = a' - c') (hb : b - c = b' - c') : a - b = a' - b' := by
  simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·) ha hb

namespace IsCovariation

/-! ### Dependence on the processes and on the measure -/

/-- If `X` and `X'` have the same increments from time `⊥`, up to indistinguishability, and so do
`Y` and `Y'`, then `X'` and `Y'` have the same covariation as `X` and `Y`. -/
theorem congr_of_sub_bot (h : IsCovariation B X Y P V)
    (hX : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ X' t ω - X' ⊥ ω)
    (hY : (fun t ω ↦ Y t ω - Y ⊥ ω) ≡ᵐ[P] fun t ω ↦ Y' t ω - Y' ⊥ ω) :
    IsCovariation B X' Y' P V := fun D hD ↦ (h D hD).congr fun n ↦ by
  filter_upwards [hX, hY] with ω hXω hYω t
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [sub_eq_sub_of_sub_eq_sub (hXω d) (hXω ((D n).leftStep d)),
    sub_eq_sub_of_sub_eq_sub (hYω d) (hYω ((D n).leftStep d))]

/-- Replacing the two processes and their covariation by indistinguishable processes. -/
protected theorem congr (h : IsCovariation B X Y P V) (hX : X ≡ᵐ[P] X') (hY : Y ≡ᵐ[P] Y')
    (hV : V ≡ᵐ[P] V') : IsCovariation B X' Y' P V' := fun D hD ↦
  (h.congr_of_sub_bot (hX.mono fun ω hω t ↦ by simp only [hω])
    (hY.mono fun ω hω t ↦ by simp only [hω]) D hD).congr_right hV

/-- The covariation is the same for every finite measure which is absolutely continuous with respect
to `P`. -/
theorem of_absolutelyContinuous [IsFiniteMeasure Q] (h : IsCovariation B X Y P V) (hQP : Q ≪ P) :
    IsCovariation B X Y Q V :=
  fun D hD ↦ (h D hD).of_absolutelyContinuous hQP

/-! ### Bilinearity -/

/-- Exchanging the two processes exchanges the arguments of the bilinear map. -/
protected theorem flip (h : IsCovariation B X Y P V) : IsCovariation B.flip Y X P V := by
  simpa only [isCovariation_iff, ContinuousLinearMap.flip_apply] using h

/-- For a symmetric bilinear map, the covariation is symmetric. -/
protected theorem symm {B : E →L[𝕜] E →L[𝕜] G} {Y : ι → Ω → E} (hB : B.flip = B)
    (h : IsCovariation B X Y P V) : IsCovariation B Y X P V :=
  hB ▸ h.flip

/-- The covariation is additive in the first process. -/
theorem add_left (h : IsCovariation B X Y P V) (h' : IsCovariation B X' Y P V') :
    IsCovariation B (X + X') Y P (V + V') := fun D hD ↦
  ((h D hD).add (h' D hD)).congr fun n ↦ ae_of_all _ fun ω t ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, add_sub_add_comm, map_add, add_apply]

/-- The covariation is homogeneous in the first process. -/
theorem const_smul_left (h : IsCovariation B X Y P V) (c : 𝕜) :
    IsCovariation B (c • X) Y P (c • V) := fun D hD ↦
  ((h D hD).const_smul c).congr fun n ↦ ae_of_all _ fun ω t ↦ by
    simp only [Pi.smul_apply, Finset.smul_sum, ← smul_sub c (X _ ω), map_smul, smul_apply]

/-- The covariation of the opposite of the first process is the opposite of the covariation. -/
theorem neg_left (h : IsCovariation B X Y P V) : IsCovariation B (-X) Y P (-V) := by
  simpa using h.const_smul_left (-1)

/-- The covariation is compatible with differences in the first process. -/
theorem sub_left (h : IsCovariation B X Y P V) (h' : IsCovariation B X' Y P V') :
    IsCovariation B (X - X') Y P (V - V') := by
  simpa only [sub_eq_add_neg] using h.add_left h'.neg_left

/-- The covariation is additive in the second process. -/
theorem add_right (h : IsCovariation B X Y P V) (h' : IsCovariation B X Y' P V') :
    IsCovariation B X (Y + Y') P (V + V') := by
  simpa only [ContinuousLinearMap.flip_flip] using (h.flip.add_left h'.flip).flip

/-- The covariation is homogeneous in the second process. -/
theorem const_smul_right (h : IsCovariation B X Y P V) (c : 𝕜) :
    IsCovariation B X (c • Y) P (c • V) := by
  simpa only [ContinuousLinearMap.flip_flip] using (h.flip.const_smul_left c).flip

/-- The covariation of the opposite of the second process is the opposite of the covariation. -/
theorem neg_right (h : IsCovariation B X Y P V) : IsCovariation B X (-Y) P (-V) := by
  simpa only [ContinuousLinearMap.flip_flip] using h.flip.neg_left.flip

/-- The covariation is compatible with differences in the second process. -/
theorem sub_right (h : IsCovariation B X Y P V) (h' : IsCovariation B X Y' P V') :
    IsCovariation B X (Y - Y') P (V - V') := by
  simpa only [ContinuousLinearMap.flip_flip] using (h.flip.sub_left h'.flip).flip

section Polarization

variable {B : E →L[𝕜] E →L[𝕜] G} {Y : ι → Ω → E} {U W : ι → Ω → G}

/-- **Quadratic variation of a sum.** For a symmetric bilinear map, if `X` and `Y` have quadratic
variations `V` and `W` and covariation `U`, then `X + Y` has the quadratic variation
`V + 2 U + W`. -/
theorem add_add_self (hB : B.flip = B) (hX : IsCovariation B X X P V)
    (hXY : IsCovariation B X Y P U) (hY : IsCovariation B Y Y P W) :
    IsCovariation B (X + Y) (X + Y) P (V + (2 : 𝕜) • U + W) := by
  convert (hX.add_right hXY).add_left ((hXY.symm hB).add_right hY) using 1
  rw [two_smul]
  abel

/-- **Polarization.** For a symmetric bilinear map, if `X`, `Y` and `X + Y` have quadratic
variations, then `X` and `Y` have a covariation, which is half the difference between the quadratic
variation of `X + Y` and those of `X` and `Y`. -/
theorem of_add_add_self [NeZero (2 : 𝕜)] (hB : B.flip = B) (hX : IsCovariation B X X P V)
    (hY : IsCovariation B Y Y P W) (hXY : IsCovariation B (X + Y) (X + Y) P U) :
    IsCovariation B X Y P ((2 : 𝕜)⁻¹ • (U - V - W)) := fun D hD ↦
  ((((hXY D hD).sub (hX D hD)).sub (hY D hD)).const_smul (2 : 𝕜)⁻¹).congr fun n ↦
    ae_of_all _ fun ω t ↦ by
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ← Finset.sum_sub_distrib,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hsymm (x y : E) : B x y = B y x := by rw [← B.flip_apply, hB]
      rw [inv_smul_eq_iff₀ two_ne_zero]
      simp only [two_smul, add_sub_add_comm, map_add, add_apply]
      rw [hsymm (Y d ω - Y ((D n).leftStep d) ω) (X d ω - X ((D n).leftStep d) ω)]
      abel

end Polarization

/-! ### Stopping -/

/-- **The covariation of stopped processes is the stopped covariation.** The random time need not be
a stopping time, nor be measurable. -/
protected theorem stoppedProcess (h : IsCovariation B X Y P V) (τ : Ω → WithTop ι) :
    IsCovariation B (stoppedProcess X τ) (stoppedProcess Y τ) P (stoppedProcess V τ) := fun D hD ↦
  ((h D hD).stoppedProcess τ).congr fun n ↦ ae_of_all _ fun ω t ↦ by
    simp only [stoppedProcess_apply]
    cases τ ω with
    | top => simp
    | coe u =>
      simp only [← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
      exact ((D n).sum_insert_leftStep_min (φ := fun a b ↦ B (X b ω - X a ω) (Y b ω - Y a ω))
        (by simp) u t).symm

/-! ### Uniqueness and measurability -/

section Topology

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **The covariation is local.** Almost surely, for every `t`: if the paths of `X` and `X'` have
the same increments on `[⊥, t]`, and so do those of `Y` and `Y'`, then the covariation of `X` and
`Y` and that of `X'` and `Y'` coincide at `t`. The covariations may be taken with respect to two
measures, and the conclusion holds almost surely for every measure which is absolutely continuous
with respect to both. -/
theorem ae_forall_apply_eq (h : IsCovariation B X Y P V) (h' : IsCovariation B X' Y' P' V')
    (hP : Q ≪ P) (hP' : Q ≪ P') :
    ∀ᵐ ω ∂Q, ∀ t, (∀ s ≤ t, X s ω - X ⊥ ω = X' s ω - X' ⊥ ω) →
      (∀ s ≤ t, Y s ω - Y ⊥ ω = Y' s ω - Y' ⊥ ω) → V t ω = V' t ω := by
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  have := isCountablyGenerated_atTop_of_eventually_le_leftStep hD
  filter_upwards [(h D hD).ae_forall_apply_eq (h' D hD) hP hP'] with ω hω t hX hY
  refine hω t fun n ↦ Finset.sum_congr rfl fun d hd ↦ ?_
  have hd : d ≤ t := by grind
  have hd' := ((D n).leftStep_le d).trans hd
  rw [sub_eq_sub_of_sub_eq_sub (hX d hd) (hX _ hd'),
    sub_eq_sub_of_sub_eq_sub (hY d hd) (hY _ hd')]

/-- **Uniqueness of the covariation**, up to indistinguishability. -/
protected theorem indist (h : IsCovariation B X Y P V) (h' : IsCovariation B X Y P V') :
    V ≡ᵐ[P] V' :=
  (h.ae_forall_apply_eq h' .rfl .rfl).mono fun _ hω t ↦ hω t (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The covariation almost surely vanishes at the least time. -/
theorem ae_apply_bot (h : IsCovariation B X Y P V) : ∀ᵐ ω ∂P, V ⊥ ω = 0 := by
  filter_upwards [h.ae_forall_apply_eq (isCovariation_const_left B 0 Y P) .rfl .rfl] with ω hω
  exact hω ⊥ (by simp) fun _ _ ↦ rfl

/-- If `G` is complete, the covariation of a.e. strongly adapted processes is a.e. strongly
adapted. -/
protected theorem aestronglyAdapted [CompleteSpace G] {𝓕 : Filtration ι mΩ}
    (h : IsCovariation B X Y P V) (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted V 𝓕 P := by
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  have := isCountablyGenerated_atTop_of_eventually_le_leftStep hD
  refine TendstoUcp.aestronglyAdapted (h.congr hX.indist_mk hY.indist_mk .rfl D hD) fun n ↦
    StronglyAdapted.aestronglyAdapted fun t ↦ ?_
  refine Finset.stronglyMeasurable_fun_sum _ fun d hd ↦ ?_
  have hd : d ≤ t := by grind
  have hd' := ((D n).leftStep_le d).trans hd
  exact B.continuous₂.comp_stronglyMeasurable <|
    ((hX.stronglyAdapted_mk.stronglyMeasurable_le hd).sub
      (hX.stronglyAdapted_mk.stronglyMeasurable_le hd')).prodMk
    ((hY.stronglyAdapted_mk.stronglyMeasurable_le hd).sub
      (hY.stronglyAdapted_mk.stronglyMeasurable_le hd'))

end Topology

end IsCovariation

/-! ### Discrete time -/

/-- **Covariation in discrete time.** On `ℕ`, any two processes have a covariation, the sum of the
products of their increments. -/
theorem isCovariation_sum_range (B : E →L[𝕜] F →L[𝕜] G) (X : ℕ → Ω → E) (Y : ℕ → Ω → F)
    (P : Measure Ω) :
    IsCovariation B X Y P fun n ω ↦
      ∑ k ∈ Finset.range n, B (X (k + 1) ω - X k ω) (Y (k + 1) ω - Y k ω) := by
  intro D hD
  refine tendstoUcp_iff_forall_tendstoInMeasure.2 fun t ↦ ?_
  refine (MeasureTheory.tendstoInMeasure_const _).congr' ?_ .rfl
  -- Eventually, the left step at every `k + 1 ≤ t` is `k`.
  filter_upwards [(Finset.eventually_all (Finset.range t)).2 fun k _ ↦ hD (k + 1) k k.lt_succ_self]
    with n hn
  refine ae_of_all _ fun ω ↦ ?_
  have hstep : ∀ k < t, (D n).leftStep (k + 1) = k := fun k hk ↦
    (Nat.lt_succ_iff.1 (Finset.leftStep_lt k.succ_ne_zero)).antisymm (hn k (Finset.mem_range.2 hk))
  suffices ∀ m ≤ t, ∑ k ∈ Finset.range m, B (X (k + 1) ω - X k ω) (Y (k + 1) ω - Y k ω) =
      ∑ d ∈ insert m ((D n).filter (· < m)),
        B (X d ω - X ((D n).leftStep d) ω) (Y d ω - Y ((D n).leftStep d) ω) from this t le_rfl
  intro m hm
  induction m with
  | zero => simp [Nat.le_zero.1 ((D n).leftStep_le 0)]
  | succ m ih =>
    have h := Finset.sum_insert_leftStep_of_leftStep_le
      (φ := fun a b ↦ B (X b ω - X a ω) (Y b ω - Y a ω)) (hstep m hm).le m.le_succ (by simp)
    rw [Finset.sum_range_succ, ih (m.le_succ.trans hm), h, Finset.sum_insert (by simp),
      hstep m hm, add_comm]
    simp

end ContinuousLinearMap
