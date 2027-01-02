/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Basic API for the complex unit disc

This file collects small API lemmas for Mathlib's `Complex.UnitDisc` and
`Complex.UnitClosedDisc`.

* The `Circle` action on the disc: it fixes the origin and preserves nonzero points
  (`Complex.UnitDisc.circle_smul_zero`, `Complex.UnitDisc.circle_smul_eq_zero`), it is jointly
  continuous, a rotation is determined by its value at any one nonzero point
  (`Complex.UnitDisc.circle_smul_left_injective`), and hence the circle acts faithfully on the
  disc, which is nontrivial.
* Compactness of the disc points of Euclidean norm at most `ρ < 1`
  (`Complex.UnitDisc.isCompact_setOf_norm_le`), and openness of those of norm less than `ρ`
  (`Complex.UnitDisc.isOpen_setOf_norm_lt`). Conversely, every compact subset of the disc lies in
  the disc points of norm less than some `ρ₀ < 1`, and then also below any `ρ` between `ρ₀` and `1`
  (`Complex.UnitDisc.exists_forall_norm_lt_of_isCompact`).
* The inclusion of the open unit disc into `ℂ` is an open embedding
  (`Complex.UnitDisc.isOpenEmbedding_coe`), so the open unit disc is Hausdorff; it is connected
  (`Complex.UnitDisc.instConnectedSpace`) and not compact
  (`Complex.UnitDisc.instNoncompactSpace`); it is contractible, metrizable and paracompact
  (`Complex.UnitDisc.instContractibleSpace`, `Complex.UnitDisc.instParacompactSpace`), so vector
  bundles pulled back to it are trivial. It is homeomorphic to the subtype
  `Metric.ball 0 1` it is a type synonym of (`Complex.UnitDisc.homeomorphBall`). A point outside
  a set of the disc with closed image in `ℂ` is the centre of a round disc missing that set
  (`Complex.UnitDisc.exists_pos_forall_notMem_ball`); in particular every point of the disc is
  isolated from the other points of a finite subset
  (`Complex.UnitDisc.exists_pos_forall_mem_ball_eq`).
* Every point of the closed unit disc is a limit of points of the open disc: its neighbourhood
  filter pulled back to the disc is nontrivial (`Complex.UnitDisc.comap_coe_nhds_neBot`).
* The closed unit disc `Complex.UnitClosedDisc` is a compact, contractible, second countable
  Hausdorff space, homeomorphic to the subtype `Metric.closedBall 0 1` it is a type synonym of
  (`Complex.UnitClosedDisc.homeomorphClosedBall`).
* Transport between a self-map of the bundled disc and a scalar representative `ℂ → ℂ` of it:
  such a representative maps `Metric.ball 0 1` into itself
  (`TauCeti.mapsTo_ball_of_forall_unitDisc_coe_eq`), and bijectively onto itself when the bundled
  map is an equivalence (`TauCeti.bijOn_ball_of_unitDiscEquiv`).
* The slit-plane criterion `TauCeti.one_sub_div_mem_slitPlane` for a disc point and a circle
  point.
-/

public section

open Metric Set
open scoped Complex.UnitDisc

namespace Complex.UnitDisc

/-- Rotating the disc origin by a circle element fixes it. This is the `smul_zero`
normalization for Mathlib's `Circle` action on `Complex.UnitDisc`, which is a bare
`MulAction` and so does not get the generic `smul_zero` simp lemma. -/
@[simp]
lemma circle_smul_zero (u : Circle) : u • (0 : 𝔻) = 0 := by
  ext
  simp

/-- A circle rotation of a disc point vanishes exactly when the point does. This is the
`smul_eq_zero` normalization for Mathlib's `Circle` action on `Complex.UnitDisc`. -/
@[simp]
lemma circle_smul_eq_zero (u : Circle) {z : 𝔻} : u • z = 0 ↔ z = 0 := by
  simp [← coe_eq_zero]

/-- The set of unit-disc points of Euclidean norm at most `ρ < 1` is compact: it is the preimage
of the closed Euclidean ball of radius `ρ`, which the hypothesis `ρ < 1` places inside the open
disc. -/
lemma isCompact_setOf_norm_le {ρ : ℝ} (hρ : ρ < 1) : IsCompact {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ} := by
  convert isEmbedding_coe.isInducing.isCompact_preimage' (isCompact_closedBall (0 : ℂ) ρ) _
  · simp
  · exact fun w hw => ⟨mk w ((mem_closedBall_zero_iff.1 hw).trans_lt hρ), rfl⟩

/-- The set of unit-disc points of Euclidean norm less than `ρ` is open. -/
lemma isOpen_setOf_norm_lt (ρ : ℝ) : IsOpen {z : 𝔻 | ‖(z : ℂ)‖ < ρ} :=
  isOpen_lt continuous_coe.norm continuous_const

/-- Multiplying a unit-disc point by `w` with `‖w‖ < R` lands in the ball of radius `R`
about `0`. -/
theorem mul_coe_mem_ball {w : ℂ} {R : ℝ} (hw : ‖w‖ < R) (z : 𝔻) : w * z ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg w) z.norm_lt_one.le).trans_lt hw

/-- Multiplying a unit-disc point by `w` with `‖w‖ ≤ R` lands in the closed ball of radius `R`
about `0`. -/
theorem mul_coe_mem_closedBall {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (z : 𝔻) :
    w * z ∈ closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg w) z.norm_lt_one.le).trans hw

/-- Scaling the open unit disc by a real `ε > 0` lands in the open ball of radius `ε` itself. -/
theorem ofReal_mul_coe_mem_ball {ε : ℝ} (hε : 0 < ε) (w : 𝔻) :
    (ε * w : ℂ) ∈ ball (0 : ℂ) ε := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  exact mul_lt_of_lt_one_right hε w.norm_lt_one

/-- The vertical disc `w ↦ (p, ε w)` lies in the product of balls `B(p, δ) × B(0, ε)`. -/
theorem mk_mul_coe_mem_ball_prod_ball {P : Type*} [PseudoMetricSpace P] (p : P) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (w : 𝔻) : (p, (ε * w : ℂ)) ∈ ball p δ ×ˢ ball (0 : ℂ) ε :=
  ⟨mem_ball_self hδ, ofReal_mul_coe_mem_ball hε w⟩

/-- A compact subset of `𝔻` lies in the open disc of some radius `0 ≤ ρ₀ < 1` about `0`. The
statement also provides a radius `ρ` strictly between `ρ₀` and `1`, at which to cut off. -/
theorem exists_forall_norm_lt_of_isCompact {K : Set 𝔻} (hK : IsCompact K) :
    ∃ ρ₀ ρ, 0 ≤ ρ₀ ∧ ρ₀ < ρ ∧ ρ < 1 ∧ ∀ z ∈ K, ‖(z : ℂ)‖ < ρ₀ := by
  obtain ⟨ρ₀, hρ₀, hKρ₀⟩ := exists_pos_lt_subset_ball zero_lt_one
    (hK.image continuous_coe).isClosed
    (image_subset_iff.2 fun z _ ↦ mem_ball_zero_iff.2 z.norm_lt_one)
  obtain ⟨ρ, hρ₀ρ, hρ₁⟩ := exists_between hρ₀.2
  exact ⟨ρ₀, ρ, hρ₀.1.le, hρ₀ρ, hρ₁, fun z hz ↦ mem_ball_zero_iff.1 (hKρ₀ ⟨z, hz, rfl⟩)⟩

/-- The inclusion of the open unit disc into `ℂ` is an open embedding. -/
theorem isOpenEmbedding_coe : Topology.IsOpenEmbedding ((↑) : 𝔻 → ℂ) :=
  isOpen_ball.isOpenEmbedding_subtypeVal

/-- A point of the closed unit disc is a limit of points of the open disc: its neighbourhood
filter, pulled back to `𝔻`, is nontrivial. -/
theorem comap_coe_nhds_neBot {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (Filter.comap ((↑) : 𝔻 → ℂ) (nhds w)).NeBot :=
  (mem_closure_iff_comap_neBot (s := ball (0 : ℂ) 1)).1
    (by rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff])

/-- The open unit disc is Hausdorff. -/
instance instT2Space : T2Space 𝔻 :=
  isEmbedding_coe.t2Space

/-- The open unit disc is connected. -/
instance instConnectedSpace : ConnectedSpace 𝔻 :=
  Subtype.connectedSpace (isConnected_ball zero_lt_one)

/-- The open unit disc is not compact: otherwise its image `Metric.ball 0 1` would be a nonempty
clopen subset of `ℂ`, hence all of `ℂ`. -/
instance instNoncompactSpace : NoncompactSpace 𝔻 := by
  refine ⟨fun h ↦ ?_⟩
  have hrange : range ((↑) : 𝔻 → ℂ) = ball (0 : ℂ) 1 :=
    Subset.antisymm (range_subset_iff.2 fun z ↦ mem_ball_zero_iff.2 z.norm_lt_one)
      fun w hw ↦ ⟨mk w (mem_ball_zero_iff.1 hw), rfl⟩
  have hcl : IsClosed (ball (0 : ℂ) 1) := by
    simpa [hrange] using (h.image continuous_coe).isClosed
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 1 :=
    (IsClopen.eq_univ ⟨hcl, isOpen_ball⟩ ⟨0, mem_ball_self one_pos⟩).symm ▸ mem_univ _
  simp at h1

/-- If `K ⊆ 𝔻` has closed image in `ℂ` and `z ∉ K`, some round disc `B(z, R)` misses `K`. -/
theorem exists_pos_forall_notMem_ball {K : Set 𝔻} (hK : IsClosed (((↑) : 𝔻 → ℂ) '' K))
    {z : 𝔻} (hz : z ∉ K) : ∃ R > 0, ∀ w ∈ K, (w : ℂ) ∉ ball (z : ℂ) R := by
  obtain ⟨R, hR, hRK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl (z : ℂ) fun ⟨w, hw, hwz⟩ ↦
    hz (coe_injective hwz ▸ hw)
  exact ⟨R, hR, fun w hw hwb ↦ hRK hwb ⟨w, hw, rfl⟩⟩

/-- Every point `z` of the unit disc has a round neighbourhood `B(z, R)` containing no point of a
finite set `s ⊆ 𝔻` other than `z`. -/
theorem exists_pos_forall_mem_ball_eq (z : 𝔻) (s : Finset 𝔻) :
    ∃ R > 0, ∀ w ∈ s, (w : ℂ) ∈ ball (z : ℂ) R → w = z := by
  classical
  obtain ⟨R, hR, hmiss⟩ := exists_pos_forall_notMem_ball (K := ((s.erase z : Finset 𝔻) : Set 𝔻))
    ((s.erase z).finite_toSet.image _).isClosed (z := z) (by simp)
  exact ⟨R, hR, fun w hw hwb ↦ by_contra fun hwz ↦ hmiss w (by simpa [hwz] using hw) hwb⟩

/-- Circle rotations act jointly continuously on the bundled open unit disc. -/
instance instContinuousSMulCircle : ContinuousSMul Circle 𝔻 :=
  inferInstanceAs <| ContinuousSMul (sphere (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- The open unit disc has more than one point: `0` and `1 / 2` are both in it. -/
instance instNontrivial : Nontrivial 𝔻 :=
  ⟨⟨mk 2⁻¹ (by norm_num), 0, by simp⟩⟩

/-- **A rotation is determined by its value at a single nonzero point of the disc.** Multiplication
by a nonzero complex number is injective, and the disc inherits that from `ℂ`. -/
theorem circle_smul_left_injective {z : 𝔻} (hz : z ≠ 0) :
    Function.Injective fun u : Circle => u • z := fun u v h => by
  simpa [← coe_inj, ← Circle.coe_inj, hz] using h

/-- **The circle acts faithfully on the unit disc.** Only the trivial rotation fixes the whole
disc, because the disc contains a nonzero point. -/
instance instFaithfulSMulCircle : FaithfulSMul Circle 𝔻 where
  eq_of_smul_eq_smul h := by
    obtain ⟨z, hz⟩ := exists_ne (0 : 𝔻)
    exact circle_smul_left_injective hz (h z)

/-- The identity, from the open unit disc to the subtype `ball (0 : ℂ) 1` it is a type synonym
of. -/
noncomputable def homeomorphBall : 𝔻 ≃ₜ ball (0 : ℂ) 1 :=
  Homeomorph.refl _

@[simp]
theorem coe_homeomorphBall (z : 𝔻) : (homeomorphBall z : ℂ) = z :=
  (rfl)

@[simp]
theorem coe_homeomorphBall_symm (z : ball (0 : ℂ) 1) : (homeomorphBall.symm z : ℂ) = z :=
  (rfl)

/-- The open unit disc is contractible, being an open ball. -/
instance instContractibleSpace : ContractibleSpace 𝔻 :=
  have := contractibleSpace_ball (x := (0 : ℂ)) zero_lt_one
  homeomorphBall.contractibleSpace

/-- The open unit disc is metrizable, as a subspace of `ℂ`. -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace 𝔻 :=
  isEmbedding_coe.metrizableSpace

/-- The open unit disc is paracompact, being metrizable. -/
instance instParacompactSpace : ParacompactSpace 𝔻 :=
  letI := TopologicalSpace.metrizableSpaceMetric 𝔻
  inferInstance

end Complex.UnitDisc

namespace Complex.UnitClosedDisc

/-- The identity, from the closed unit disc to the subtype `closedBall (0 : ℂ) 1` it is a type
synonym of. -/
noncomputable def homeomorphClosedBall : 𝕔𝔻 ≃ₜ closedBall (0 : ℂ) 1 :=
  Homeomorph.refl _

@[simp]
theorem coe_homeomorphClosedBall (z : 𝕔𝔻) : (homeomorphClosedBall z : ℂ) = z :=
  (rfl)

@[simp]
theorem coe_homeomorphClosedBall_symm (z : closedBall (0 : ℂ) 1) :
    (homeomorphClosedBall.symm z : ℂ) = z :=
  (rfl)

/-- The closed unit disc is Hausdorff. -/
instance instT2Space : T2Space 𝕔𝔻 :=
  inferInstanceAs <| T2Space (closedBall (0 : ℂ) 1)

/-- The closed unit disc is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology 𝕔𝔻 :=
  inferInstanceAs <| SecondCountableTopology (closedBall (0 : ℂ) 1)

/-- The closed unit disc is compact. -/
instance instCompactSpace : CompactSpace 𝕔𝔻 :=
  inferInstanceAs <| CompactSpace (closedBall (0 : ℂ) 1)

/-- The closed unit disc is contractible, being a closed ball. -/
instance instContractibleSpace : ContractibleSpace 𝕔𝔻 :=
  have := contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  homeomorphClosedBall.contractibleSpace

end Complex.UnitClosedDisc

namespace TauCeti

open Complex

/-- For `w` on the unit circle and `ζ` in the open unit disc, `1 - ζ / w` lies in the slit plane,
since `ζ / w` has norm less than one. -/
theorem one_sub_div_mem_slitPlane (w : Circle) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    1 - ζ / w ∈ slitPlane := by
  rw [sub_eq_add_neg]
  apply mem_slitPlane_of_norm_lt_one
  simpa using hζ

/-- A scalar representative of a self-map of the disc maps the open unit ball into itself. -/
lemma mapsTo_ball_of_forall_unitDisc_coe_eq {e : 𝔻 → 𝔻} {f : ℂ → ℂ}
    (hf : ∀ z : 𝔻, (e z : ℂ) = f z) : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw => by
  lift w to 𝔻 using mem_ball_zero_iff.1 hw
  simpa [← hf] using (e w).norm_lt_one

/-- A self-equivalence of `Complex.UnitDisc`, read through a scalar representative, is a bijection
of `Metric.ball 0 1` onto itself. -/
lemma bijOn_ball_of_unitDiscEquiv (E : 𝔻 ≃ 𝔻) {φ : ℂ → ℂ} (hφ : ∀ z : 𝔻, (E z : ℂ) = φ z) :
    BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  refine ⟨mapsTo_ball_of_forall_unitDisc_coe_eq hφ, fun w₁ h₁ w₂ h₂ h => ?_, fun v hv => ?_⟩
  · lift w₁ to 𝔻 using mem_ball_zero_iff.1 h₁
    lift w₂ to 𝔻 using mem_ball_zero_iff.1 h₂
    simpa [← hφ] using h
  · lift v to 𝔻 using mem_ball_zero_iff.1 hv
    exact ⟨E.symm v, by simpa using (E.symm v).norm_lt_one, by simp [← hφ]⟩

end TauCeti
