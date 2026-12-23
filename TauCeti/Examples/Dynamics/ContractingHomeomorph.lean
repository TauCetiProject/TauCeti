/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Dynamics.ContractingHomeomorph
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Topology.Spectral.PatchCriterion

/-!
# Checks for quotients by contracting homeomorphisms

* The identity of `X` is contracting to its fixed points exactly when `X` is quasi-compact. No point
  is moved, so its orbit space is empty.
* A homeomorphism without fixed points is contracting to its fixed points only on the empty space.
* Let `γ (t, x) = (t, p * x)` on `Prop × ℚ_[p]`, where `Prop` is the Sierpiński space. This `γ` is
  contracting to its fixed locus `Prop × {0}`, and the generalizations of each point form a chain.
  So the orbit map on the complement is a covering map with spectral target. The orbit space is not
  Hausdorff, although it is the quotient by a free and properly discontinuous action: the orbit of
  `(True, 1)` specializes to that of `(False, 1)`. So the orbit relation is not closed in the
  product topology.
-/

open Filter Function Set Topology

public section

namespace TauCeti.Examples.ContractingHomeomorph

/-- The identity is contracting to its fixed points exactly on quasi-compact spaces. -/
example {X : Type*} [TopologicalSpace X] :
    (Homeomorph.refl X).IsContractingToFixedPoints ↔ CompactSpace X := by
  have hfix : fixedPoints (Homeomorph.refl X) = univ := fixedPoints_id
  refine ⟨fun h ↦ ⟨hfix ▸ h.isCompact_fixedPoints⟩, fun _ ↦ ⟨hfix ▸ isCompact_univ, ?_, ?_⟩⟩
  · exact fun x U _ hU ↦ .of_forall fun _ ↦ hU (hfix ▸ mem_univ _)
  · exact fun {x} hx ↦ absurd (hfix ▸ mem_univ x) hx

/-- A homeomorphism without fixed points is contracting to its fixed points only on the empty
space. -/
example {X : Type*} [TopologicalSpace X] {γ : X ≃ₜ X} (hγ : γ.IsContractingToFixedPoints)
    (h : fixedPoints γ = ∅) : IsEmpty X :=
  not_nonempty_iff.mp fun _ ↦ hγ.nonempty_fixedPoints.ne_empty h

section Sierpinski

variable (p : ℕ) [Fact p.Prime]

/-- Multiplication by `p` on the second factor of `Prop × ℚ_[p]`. -/
noncomputable def sierpinskiMulP : Prop × ℚ_[p] ≃ₜ Prop × ℚ_[p] :=
  (Homeomorph.refl Prop).prodCongr
    (Homeomorph.mulLeft₀ (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

@[simp]
theorem sierpinskiMulP_apply (q : Prop × ℚ_[p]) : sierpinskiMulP p q = (q.1, p * q.2) := by
  simp [sierpinskiMulP, Prod.map]

/-- The iterates of `sierpinskiMulP p` multiply the second factor by powers of `p`. -/
theorem sierpinskiMulP_iterate_apply (n : ℕ) (q : Prop × ℚ_[p]) :
    (sierpinskiMulP p)^[n] q = (q.1, p ^ n * q.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, sierpinskiMulP_apply, pow_succ', mul_assoc]

/-- The fixed locus of `sierpinskiMulP p` is `Prop × {0}`. -/
theorem fixedPoints_sierpinskiMulP : fixedPoints (sierpinskiMulP p) = univ ×ˢ {0} := by
  have hp : (p : ℚ_[p]) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  ext ⟨t, x⟩
  simp [IsFixedPt, mul_left_eq_self₀, hp]

/-- The `p`-adic numbers form a locally spectral space. -/
theorem isLocallySpectralSpace_padic : IsLocallySpectralSpace ℚ_[p] :=
  isLocallySpectralSpace_iff.mpr fun x ↦ by
    have : CompactSpace (Metric.closedBall x 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall x 1)
    exact ⟨Metric.closedBall x 1, IsUltrametricDist.isOpen_closedBall x one_ne_zero,
      Metric.mem_closedBall_self zero_le_one, spectralSpace_of_zeroDimensionalSpace _⟩

/-- The space `Prop × ℚ_[p]` is locally spectral. -/
theorem isLocallySpectralSpace_sierpinski_prod : IsLocallySpectralSpace (Prop × ℚ_[p]) :=
  have := spectralSpace_prop
  SpectralSpace.isLocallySpectralSpace.prod (isLocallySpectralSpace_padic p)

/-- The space `Prop × ℚ_[p]` is taut. -/
instance : TautSpace (Prop × ℚ_[p]) :=
  have := spectralSpace_prop
  have := (isLocallySpectralSpace_padic p).prespectralSpace
  inferInstance

/-- In the Sierpiński space, `s` specializes to `t` as soon as `t` implies `s`. -/
theorem specializes_prop {s t : Prop} (h : t → s) : s ⤳ t := by
  by_cases ht : t
  · simp [ht, h ht, specializes_rfl]
  · simp [specializes_iff_nhds, ht]

/-- The generalizations of each point of `Prop × ℚ_[p]` form a chain. -/
theorem isChain_sierpinski_prod (q : Prop × ℚ_[p]) : IsChain (· ⤳ ·) {r | r ⤳ q} := by
  rintro ⟨s, x⟩ hx ⟨t, y⟩ hy -
  obtain rfl : x = q.2 := (specializes_prod.mp hx).2.eq
  obtain rfl : y = q.2 := (specializes_prod.mp hy).2.eq
  by_cases hs : s
  · exact .inl ((specializes_prop fun _ ↦ hs).prod specializes_rfl)
  · exact .inr ((specializes_prop fun h ↦ absurd h hs).prod specializes_rfl)

/-- Multiplication by `p` on `Prop × ℚ_[p]` is contracting to its fixed points. -/
theorem isContractingToFixedPoints_sierpinskiMulP :
    (sierpinskiMulP p).IsContractingToFixedPoints where
  isCompact_fixedPoints := by
    have := spectralSpace_prop
    rw [fixedPoints_sierpinskiMulP]
    exact isCompact_univ.prod isCompact_singleton
  eventually_iterate_mem q U hU hfU := by
    have hlim : Tendsto (fun n : ℕ ↦ (q.1, (p : ℚ_[p]) ^ n * q.2)) atTop (𝓝 (q.1, 0)) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Padic.norm_p_lt_one (p := p))).mul_const q.2
    simp_rw [sierpinskiMulP_iterate_apply]
    exact hlim.eventually_mem (hU.mem_nhds (hfU (by simp [fixedPoints_sierpinskiMulP])))
  eventually_symm_iterate_notMem {q} hq U _ hU := by
    obtain ⟨C, hC⟩ := (hU.image continuous_snd).isBounded.exists_norm_le
    have hq0 : 0 < ‖q.2‖ := norm_pos_iff.mpr fun h ↦ hq (by simp [fixedPoints_sierpinskiMulP, h])
    have hlim : Tendsto (fun n : ℕ ↦ ‖(p : ℚ_[p])‖ ^ n * C) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (Padic.norm_p_lt_one (p := p))).mul_const C
    filter_upwards [hlim.eventually_lt_const hq0] with n hn hmem
    have hback := (RightInverse.iterate (sierpinskiMulP p).apply_symm_apply n) q
    rw [sierpinskiMulP_iterate_apply] at hback
    refine hn.not_ge ?_
    calc ‖q.2‖ = ‖(p : ℚ_[p])‖ ^ n * ‖((sierpinskiMulP p).symm^[n] q).2‖ := by
          rw [← norm_pow, ← norm_mul]; exact congrArg (‖·.2‖) hback.symm
      _ ≤ ‖(p : ℚ_[p])‖ ^ n * C := by gcongr; exact hC _ (mem_image_of_mem _ hmem)

/-- The powers of `sierpinskiMulP p` do not change the first coordinate. -/
theorem fst_sierpinskiMulP_zpow_apply (m : ℤ) (q : Prop × ℚ_[p]) :
    ((sierpinskiMulP p ^ m) q).1 = q.1 := by
  have hnat (k : ℕ) (r : Prop × ℚ_[p]) : ((sierpinskiMulP p ^ (k : ℤ)) r).1 = r.1 := by
    rw [zpow_natCast, Homeomorph.coe_pow, sierpinskiMulP_iterate_apply]
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact hnat k q
  · rw [← hnat k, ← Homeomorph.zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply]

/-- The orbit space is spectral, but not Hausdorff. -/
example :
    SpectralSpace (Quotient (MulAction.orbitRel
      (Subgroup.zpowers (sierpinskiMulP p).restrictComplFixedPoints)
      ((fixedPoints (sierpinskiMulP p))ᶜ : Set (Prop × ℚ_[p])))) ∧
    ¬ T2Space (Quotient (MulAction.orbitRel
      (Subgroup.zpowers (sierpinskiMulP p).restrictComplFixedPoints)
      ((fixedPoints (sierpinskiMulP p))ᶜ : Set (Prop × ℚ_[p])))) := by
  let δ := (sierpinskiMulP p).restrictComplFixedPoints
  refine ⟨(isContractingToFixedPoints_sierpinskiMulP p).spectralSpace_quotient
    (isLocallySpectralSpace_sierpinski_prod p), fun _ ↦ ?_⟩
  let a : ((fixedPoints (sierpinskiMulP p))ᶜ : Set (Prop × ℚ_[p])) :=
    ⟨(True, 1), by simp [fixedPoints_sierpinskiMulP]⟩
  let b : ((fixedPoints (sierpinskiMulP p))ᶜ : Set (Prop × ℚ_[p])) :=
    ⟨(False, 1), by simp [fixedPoints_sierpinskiMulP]⟩
  have hab : a ⤳ b :=
    (subtype_specializes_iff _ _).mpr ((specializes_prop fun _ ↦ trivial).prod specializes_rfl)
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := Quotient.exact (hab.map (continuous_quotient_mk'
    (s := MulAction.orbitRel (Subgroup.zpowers δ) _))).eq
  have h : ((sierpinskiMulP p ^ m) b).1 = True :=
    congrArg Prod.fst ((Homeomorph.coe_restrictComplFixedPoints_zpow_apply _ m b).symm.trans
      (congrArg Subtype.val hm))
  rw [fst_sierpinskiMulP_zpow_apply] at h
  exact h.mpr trivial

/-- The orbit map is a covering map, by the chain condition. -/
example : IsCoveringMap (Quotient.mk (MulAction.orbitRel
    (Subgroup.zpowers (sierpinskiMulP p).restrictComplFixedPoints)
    ((fixedPoints (sierpinskiMulP p))ᶜ : Set (Prop × ℚ_[p])))) :=
  ((isContractingToFixedPoints_sierpinskiMulP p).isQuotientCoveringMap
    (isLocallySpectralSpace_sierpinski_prod p) (isChain_sierpinski_prod p)).isCoveringMap

end Sierpinski

end TauCeti.Examples.ContractingHomeomorph
