/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Algebra.DirectSum.Internal
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Elliptic
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# Continuity of the inverse of an elliptic operator

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M` modelled on `ℝⁿ`, `n ≠ 0`. The classical pseudodifferential operators `Γ(E) → Γ(F)` of
order `m` carry the topology of the coefficient and remainder seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`). The inverse of an
elliptic operator of order `m` that is bijective on smooth sections is a classical operator of order
`-m`. This file shows that these operators form an open set and that the inverse, and with it every
integer power, depends continuously on the operator for this topology. So the homogeneous terms of
the local symbols of the inverses of a continuous family, and the remainders of their expansions,
are again continuous in the parameter.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `isOpen_setOf_isSectionClassicalElliptic_and_bijective`: the elliptic operators that are bijective
  on smooth sections form an open set.
* `isUnit_iff`: an operator of order `0` is a unit of the algebra of operators of order `0` exactly
  when it is elliptic and bijective on smooth sections.
* `instIsOpenUnits`: the algebra of operators of order `0` has open units, that is, its units form
  an open set on which inversion is continuous.
* `continuousAt_of_comp_eq_id`: inversion is continuous from the operators of order `m` to those of
  order `-m`.
* `continuous_pow`, `continuous_zpow`: the powers `P ^ k`, of order `k m`, are continuous in `P`,
  for `k : ℕ`, and for `k : ℤ` on the invertible elliptic operators.

## The argument

Bijectivity on smooth sections is bijectivity of the extension `H⁰(M; E) → H^{-m}(M; F)`
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_bijective_iff`), an open condition
since the extension is continuous in the operator for the operator norm. The operators of order `0`
form a ring with a complete metrizable topology for which composition is jointly continuous, and
inversion in such a ring is continuous as soon as the units form a neighbourhood of `1`
(`IsOpenUnits.of_isUnit_mem_nhds_one`). In order `m`, if `Q x` is inverse to `P x`, then
`Q x = (Q x₀ ∘ P x)⁻¹ ∘ Q x₀`, where `Q x₀ ∘ P x` has order `0` and tends to `1` as `x → x₀`.
-/

public section

noncomputable section

open Bundle Filter Module OpenPartialHomeomorph Set TauCeti Topology
open scoped ContDiff Manifold Distributions

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-- **The invertible elliptic operators form an open set.** On a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, the elliptic operators `Γ(E) → Γ(F)` of order `m` that are bijective on smooth sections are
open in the classical pseudodifferential operators of order `m`, for the topology of the coefficient
and remainder seminorms of the local symbols. -/
theorem isOpen_setOf_isSectionClassicalElliptic_and_bijective :
    IsOpen {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m | IsSectionClassicalElliptic m P.val ∧ Function.Bijective P.val} := by
  obtain ⟨_, _, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  have hc := continuous_sectionChartSobolevExtension (V := V) (E := E) (W := W) (F := F) (m := m)
    (hρ := hρ) (b := finBasis ℂ V) (he' := fun i ↦ IsManifold.chart_mem_maximalAtlas _) (φ := φ)
    (hχ := hχ) (b' := finBasis ℂ W) (s := 0) (q := 0 - m) hψ hρψ le_rfl
  convert isOpen_setOf_isSectionClassicalElliptic.inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hc) using 1
  ext P
  refine and_congr_right fun hPe ↦ ?_
  rw [mem_preimage, mem_ofPred_eq, ContinuousLinearMap.isInvertible_iff_bijective,
    hPe.sectionChartSobolevExtension_bijective_iff P.property hψ hρψ hφ hχφ]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] in
/-- Continuity into the operators of order `m` only depends on the value of `m`, not on the way it
is written. -/
private theorem continuous_mk_congr {X : Type*} [TopologicalSpace X]
    {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {m' : ℝ} (h : m = m') {hP : ∀ x, P x ∈ sectionClassicalPseudodifferentialOperators m}
    (hc : Continuous fun x ↦
      (⟨P x, hP x⟩ : sectionClassicalPseudodifferentialOperators (n := n) m)) :
    Continuous fun x ↦
      (⟨P x, h ▸ hP x⟩ : sectionClassicalPseudodifferentialOperators (n := n) m') := by
  subst h
  exact hc

/-- The classical pseudodifferential operators on the sections of `E`, by their order. -/
local notation "Ψ" => sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
  (W := V) (F := E)

/-- Composition of classical pseudodifferential operators of order `0` is jointly continuous. -/
instance instContinuousMul : ContinuousMul (Ψ 0) where
  continuous_mul := continuous_mk_congr (add_zero 0) continuous_comp

/-- An operator of order `0` is invertible in the algebra of classical pseudodifferential operators
of order `0` exactly when it is elliptic and bijective on smooth sections. -/
theorem isUnit_iff {P : Ψ 0} :
    IsUnit P ↔ IsSectionClassicalElliptic 0 P.val ∧ Function.Bijective P.val := by
  constructor
  · rintro ⟨u, rfl⟩
    have h₁ : (↑u⁻¹ : Ψ 0).val ∘ₗ (u : Ψ 0).val = LinearMap.id := congrArg Subtype.val u.inv_mul
    have h₂ : (u : Ψ 0).val ∘ₗ (↑u⁻¹ : Ψ 0).val = LinearMap.id := congrArg Subtype.val u.mul_inv
    refine ⟨(mem_sectionClassicalPseudodifferentialOperators_neg_iff_isSectionClassicalElliptic rfl
      (u : Ψ 0).property h₁).1 (by simp), ?_⟩
    exact Function.bijective_iff_has_inverse.2
      ⟨_, fun s ↦ LinearMap.congr_fun h₁ s, fun s ↦ LinearMap.congr_fun h₂ s⟩
  · rintro ⟨hPe, hPb⟩
    let e := LinearEquiv.ofBijective P.val hPb
    have h₁ : e.symm.toLinearMap ∘ₗ P.val = LinearMap.id :=
      LinearMap.ext fun s ↦ e.symm_apply_apply s
    have h₂ : P.val ∘ₗ e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun s ↦ e.apply_symm_apply s
    have hQ := hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id P.property h₁
    rw [neg_zero] at hQ
    exact ⟨⟨P, ⟨_, hQ⟩, Subtype.ext h₂, Subtype.ext h₁⟩, rfl⟩

/-- **Inversion is continuous in order `0`.** On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, the
algebra of classical pseudodifferential operators of order `0` on the sections of `E` has open
units: its invertible elements form an open set, on which inversion is continuous for the topology
of the coefficient and remainder seminorms of the local symbols. -/
instance instIsOpenUnits : IsOpenUnits (Ψ 0) := by
  have : (uniformity (Ψ 0)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine .of_isUnit_mem_nhds_one ?_
  simp only [isUnit_iff]
  exact isOpen_setOf_isSectionClassicalElliptic_and_bijective.mem_nhds (isUnit_iff.1 isUnit_one)

/-- **Inversion is continuous at every order.** On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let
`P x : Γ(E) → Γ(F)` be classical pseudodifferential operators of order `m` that are continuous in
the parameter `x` at `x₀`, for the topology of the coefficient and remainder seminorms of the local
symbols. If `Q x` are classical pseudodifferential operators of order `-m`, left inverse to `P x`
for `x` near `x₀` and two-sided inverse at `x₀`, then `Q` is continuous at `x₀`. -/
theorem continuousAt_of_comp_eq_id {X : Type*} [TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    {Q : X → sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := V)
      (F := E) (-m)} {x₀ : X} (hP : ContinuousAt P x₀)
    (hQP : ∀ᶠ x in 𝓝 x₀, (Q x).val ∘ₗ (P x).val = LinearMap.id)
    (hPQ : (P x₀).val ∘ₗ (Q x₀).val = LinearMap.id) : ContinuousAt Q x₀ := by
  -- `u x = Q x₀ ∘ P x` has order `0` and tends to `1`, so its inverse in the order `0` operators
  -- tends to `1`; and `Q x = (u x)⁻¹ ∘ Q x₀`.
  let L (A : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) : Ψ 0 :=
    ⟨(Q x₀).val ∘ₗ A.val, by
      rw [← neg_add_cancel m]
      exact comp_mem_sectionClassicalPseudodifferentialOperators (Q x₀).property A.property⟩
  let R (B : Ψ 0) : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F)
        (W := V) (F := E) (-m) :=
    ⟨B.val ∘ₗ (Q x₀).val, by
      simpa only [zero_add] using
        comp_mem_sectionClassicalPseudodifferentialOperators B.property (Q x₀).property⟩
  have hL : Continuous L :=
    continuous_mk_congr (neg_add_cancel m) (continuous_comp.comp (.prodMk_right (Q x₀)))
  have hR : Continuous R :=
    continuous_mk_congr (zero_add (-m)) (continuous_comp.comp (.prodMk_left (Q x₀)))
  have hL₁ : L (P x₀) = 1 := Subtype.ext hQP.self_of_nhds
  have hu : ContinuousAt (fun x ↦ L (P x)) x₀ := hL.continuousAt.comp hP
  have hinv : ContinuousAt (fun x ↦ Ring.inverse (L (P x))) x₀ := by
    refine ContinuousAt.comp (g := Ring.inverse) ?_ hu
    rw [hL₁]
    exact IsOpenUnits.continuousAt_ringInverse 1
  refine (hR.continuousAt.comp hinv).congr ?_
  have hunit : ∀ᶠ x in 𝓝 x₀, IsUnit (L (P x)) :=
    hu.eventually_mem (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds ⟨1, hL₁.symm⟩)
  filter_upwards [hunit, hQP] with x ⟨v, hv⟩ hx
  let w : Ψ 0 :=
    ⟨(Q x).val ∘ₗ (P x₀).val, by
      rw [← neg_add_cancel m]
      exact comp_mem_sectionClassicalPseudodifferentialOperators (Q x).property (P x₀).property⟩
  have hw : w * v = 1 := by
    rw [hv]
    refine Subtype.ext ((LinearMap.comp_assoc _ _ _).trans ?_)
    rw [← LinearMap.comp_assoc (P x).val, hPQ, LinearMap.id_comp, hx]
    rfl
  rw [Function.comp_apply, ← hv, Ring.inverse_unit, Units.inv_eq_of_mul_eq_one_left hw]
  exact Subtype.ext ((LinearMap.comp_assoc _ _ _).trans (by rw [hPQ, LinearMap.comp_id]))

/-- The powers `P x ^ k`, `k : ℕ`, of a continuous family of classical pseudodifferential operators
of order `m` form a continuous family of operators of order `k m`, on a compact manifold. -/
theorem continuous_pow {X : Type*} [TopologicalSpace X]
    {P : X → Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : ∀ x, P x ∈ Ψ m) (hc : Continuous fun x ↦ (⟨P x, hP x⟩ : Ψ m)) (k : ℕ) :
    Continuous fun x ↦ (⟨P x ^ k, pow_mem_sectionClassicalPseudodifferentialOperators (hP x) k⟩ :
      Ψ (k * m)) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact continuous_of_const fun _ _ ↦ rfl
  | succ k ih =>
    simp only [pow_succ]
    exact continuous_mk_congr (m := k * m + m) (by push_cast; ring)
      (continuous_comp.comp (ih.prodMk hc))

/-- **The integer powers of a continuous family.** On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`,
let `A x` be invertible elliptic classical pseudodifferential operators of order `m` on the sections
of `E` that depend continuously on `x`, for the topology of the coefficient and remainder seminorms
of the local symbols. Then for every `k : ℤ` the powers `A x ^ k`, of order `k m`, depend
continuously on `x` for the same topology. In particular the inverses `(A x)⁻¹` do. -/
theorem continuous_zpow {X : Type*} [TopologicalSpace X]
    {A : X → (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ}
    (hA : ∀ x, (A x : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ Ψ m)
    (hAe : ∀ x, IsSectionClassicalElliptic m
      (A x : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯))
    (hc : Continuous fun x ↦ (⟨A x, hA x⟩ : Ψ m)) (k : ℤ) :
    Continuous fun x ↦
      (⟨((A x ^ k : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ) :
          Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (hAe x).coe_zpow_mem_sectionClassicalPseudodifferentialOperators (hA x) k⟩ :
        Ψ (k * m)) := by
  have hl (x : X) : (A x)⁻¹.val ∘ₗ (A x).val = LinearMap.id := (A x).inv_mul
  have hr (x : X) : (A x).val ∘ₗ (A x)⁻¹.val = LinearMap.id := (A x).mul_inv
  have hinv (x : X) := (hAe x).mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id
    (hA x) (hl x)
  have hci : Continuous fun x ↦ (⟨(A x)⁻¹.val, hinv x⟩ : Ψ (-m)) :=
    continuous_iff_continuousAt.2 fun x₀ ↦
      continuousAt_of_comp_eq_id hc.continuousAt (.of_forall hl) (hr x₀)
  cases k with
  | ofNat j =>
    simpa using continuous_mk_congr (m' := ((Int.ofNat j : ℤ) : ℝ) * m) (by simp)
      (continuous_pow hA hc j)
  | negSucc j =>
    simpa only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] using
      continuous_mk_congr (m' := ((Int.negSucc j : ℤ) : ℝ) * m) (by push_cast; ring)
        (continuous_pow hinv hci (j + 1))

end TauCeti.sectionClassicalPseudodifferentialOperators
