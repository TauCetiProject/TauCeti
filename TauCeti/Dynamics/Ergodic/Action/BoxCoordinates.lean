/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Norm
public import TauCeti.Topology.Algebra.GroupAction.LocalBox
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Coordinates on a compact local box

The local inverse of the orbit map is measurable. Add one half to each
split coordinate of a lift. The result lies in the unit interval if
the coordinate vectors on the box have norm at most one half. Outside
the box, every shifted coordinate equals one half.

A point with discrete stabilizer admits a compact local box with small
coordinates. If all scalar differences are below `q⁻ᵏ`, the first `k`
iterates of the quotient of the lifts lie in `L.U`. This bounds the
cost of encoding an orbit segment.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  Proposition 9.3 and its remark, pp. 381–383.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  (L : LocalBox G X)

/-- The inverse on the box, extended by one, is measurable. -/
theorem LocalBox.measurable_lift [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] : Measurable L.lift := by
  let f (g : L.K) := (g : G) • L.center
  have := isCompact_iff_compactSpace.mp L.isCompact_K
  have hf : Continuous f := continuous_subtypeVal.smul continuous_const
  have hi : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact (L.lift_smul p.property).symm.trans ((congrArg L.lift hpq).trans
      (L.lift_smul q.property))
  have he := (hf.isClosedEmbedding hi).measurableEmbedding
  have h : L.lift = Function.extend f Subtype.val (fun _ ↦ 1) := by
    funext x
    by_cases hx : ∃ p, f p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [hi.extend_apply]
      exact L.lift_smul p.property
    · rw [Function.extend_apply' _ _ _ hx]
      refine L.lift_eq_one_of_notMem ?_
      rw [L.mem_domain]
      exact fun ⟨p, hp, he⟩ ↦ hx ⟨⟨p, hp⟩, he⟩
  rw [h]
  exact he.measurable_extend measurable_subtypeVal measurable_const

namespace SplitCoordinates

variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

/-- Around a point with discrete stabilizer there is a box with
compact displacement range and small split coordinates. -/
theorem exists_localBox [IsTopologicalGroup G] [LocallyCompactSpace G]
    (z : X) [DiscreteTopology (MulAction.stabilizer G z)] :
    ∃ L : LocalBox G X, L.center = z ∧ L.K ∈ 𝓝 1 ∧ IsCompact L.U ∧
      ∀ g ∈ L.K, ‖C.coord g‖ ≤ 1 / 2 := by
  obtain ⟨M, hM, hm⟩ := exists_compact_mem_nhds (1 : G)
  have h₁ : {g : G | ‖C.ρ g - 1‖ ≤ 1 / 2} ∈ 𝓝 1 :=
    (C.embedding.continuous.sub continuous_const).norm.continuousAt.eventually
      (ge_mem_nhds (by simp))
  have h₂ : {g : G | ‖C.coord g‖ ≤ 1 / 2} ∈ 𝓝 1 :=
    C.continuous_coord.norm.continuousAt.eventually (ge_mem_nhds (by simp))
  have : NormSMulClass ℤ E :=
    ⟨fun n a ↦ by simpa only [Int.norm_cast_real] using norm_zsmul ℝ n a⟩
  have hp (g : G) (hg : ∀ n : ℕ, g ^ n ∈ M ∩ {y | ‖C.ρ y - 1‖ ≤ 1 / 2} ∩
      {y | ‖C.coord y‖ ≤ 1 / 2}) : g = 1 := by
    apply C.embedding.injective
    rw [map_one]
    exact eq_one_of_forall_norm_pow_sub_one_le one_half_lt_one fun n ↦ by
      rw [← map_pow]
      exact (hg n).1.2
  obtain ⟨L, hz, hk, hu⟩ := LocalBox.exists_of_discrete z (inter_mem (inter_mem hm h₁) h₂) hp
  have hsub : L.U ⊆ M := fun g hg ↦ (hu hg).1.1
  refine ⟨L, hz, hk, hM.of_isClosed_subset L.isClosed_U hsub, ?_⟩
  intro g hg
  have h : g / 1 ∈ L.U := L.small 1 (mem_of_mem_nhds hk) g hg
  rw [div_one] at h
  exact (hu h).2

/-- The `i`-th coordinate of `L.lift x`, shifted by one half. Outside the box the value is
one half. If the coordinate vectors on `L.K` have norm at most one half, the values lie
in the unit interval. -/
noncomputable def scalar (i : ι) (x : X) : ℝ := C.coord (L.lift x) i + 1 / 2

theorem scalar_apply (i : ι) (x : X) : C.scalar L i x = C.coord (L.lift x) i + 1 / 2 := (rfl)

theorem measurable_scalar [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] (i : ι) : Measurable (C.scalar L i) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact ((measurable_pi_apply i).comp (C.continuous_coord.measurable.comp L.measurable_lift)).add
    measurable_const

theorem scalar_mem_Icc (hK : ∀ g ∈ L.K, ‖C.coord g‖ ≤ 1 / 2) (i : ι) (x : X) :
    C.scalar L i x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ L.domain
  · have h := (norm_le_pi_norm (C.coord (L.lift x)) i).trans
      (hK _ (L.lift_spec hx).1)
    rw [Real.norm_eq_abs, abs_le] at h
    rw [scalar, mem_Icc]
    constructor <;> linarith
  · norm_num [scalar, L.lift_eq_one_of_notMem hx]

theorem scalar_sub (i : ι) (x y : X) :
    C.scalar L i y - C.scalar L i x = C.coord (L.lift y) i - C.coord (L.lift x) i := by
  simp [scalar]

/-- The scalar coordinates control every displacement up to the mesh depth. -/
theorem exists_iterate_div_lift_mem_of_abs_scalar_sub_lt [ContinuousInv G] :
    ∃ q : ℕ, 1 < q ∧ ∀ x y : X, ∀ k : ℕ,
      (∀ i, |C.scalar L i y - C.scalar L i x| < ((q : ℝ) ^ k)⁻¹) →
      ∀ j < k, D^[j] (L.lift y / L.lift x) ∈ L.U := by
  obtain ⟨q, hq, h⟩ :=
    C.exists_iterate_div_mem_of_abs_coord_sub_lt (L.isCompact_K.insert 1) L.U_mem_nhds
  have hlift (x : X) : L.lift x ∈ insert 1 L.K := by
    by_cases hx : x ∈ L.domain
    · exact mem_insert_of_mem _ (L.lift_spec hx).1
    · rw [L.lift_eq_one_of_notMem hx]
      exact mem_insert _ _
  refine ⟨q, hq, fun x y k hxy ↦ h _ (hlift x) _ k ?_⟩
  simpa only [C.scalar_sub] using hxy

end SplitCoordinates

end TauCeti
