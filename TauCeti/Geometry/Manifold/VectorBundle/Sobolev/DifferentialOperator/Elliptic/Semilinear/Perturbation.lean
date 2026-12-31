/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Fredholm.LevelSet.Perturbation
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Quadratic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Generic perturbations of elliptic equations with a quadratic term

Let `L : Γ(V) → Γ(W)` be an elliptic differential operator of positive order on a compact manifold
`M` of dimension `n`, let `Q : V × V → W` be a smooth fibrewise bilinear map and `f` a smooth
section of `W`. The linearization of the equation `L u = Q (u, u) + f` at `u` is the elliptic
operator

`v ↦ L v - Q (u, v) - Q (v, u)`

(`TauCeti.quadraticLinearization`). This file shows that its cokernels are eliminated by generic
small perturbations of `f`, in a class `P` of smooth perturbations which is large enough: at each
solution for `f` itself, the range of the linearization and `P` are assumed to span `Γ(W)`. The
conclusion concerns solutions satisfying a bound `‖u‖_{H^s} ≤ C` with `n < 2 s`; for equations with
an a priori estimate these are all solutions.

In applications there can be a finite-dimensional space `T` of sections which the linearization
misses for a reason that no perturbation in `P` removes. For the Seiberg–Witten equations in Coulomb
gauge these are the constant functions, since the divergence of a vector field has integral zero.
So the statement is made modulo such a space `T`.

The proof applies the abstract theorem for Fredholm equations on a compact set
(`IsCompact.exists_isNowhereDense_forall_surjective_fderiv_add_sum_smul`) to the map
`(u, g) ↦ L u - Q (u, u) + g` from `H^r(V) × T` to `H^(r - l)(W)`, where `l` is the order of `L` and
`n < 2 r < 2 s`. The bounded subsets of `H^s` are relatively compact in `H^r`. By elliptic
regularity the solutions in `H^r` and the solutions of the linearized equations are smooth, so
that the hypotheses and the conclusion only involve smooth sections.

## Main definitions

* `TauCeti.quadraticLinearization`: the operator `v ↦ L v - Q (u, v) - Q (v, u)`.

## Main results

* `TauCeti.IsSectionElliptic.quadraticLinearization`: the linearizations are elliptic.
* `TauCeti.IsSectionElliptic.exists_isNowhereDense_forall_range_quadraticLinearization_sup_eq_top`:
  generic small perturbations in `P` make the linearization onto modulo `T` at all solutions
  satisfying a given bound.

## References

* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.3 (transversality for nonlinear elliptic equations).
-/

public section

noncomputable section

open Bundle Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

section Linearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- **The linearization of a quadratic equation.** The operator `v ↦ L v - Q (u, v) - Q (v, u)` on
smooth sections, the derivative at `u` of `u ↦ L u - Q (u, u)`. -/
def quadraticLinearization (L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯) (u : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯ :=
  L - ((Q.clmApply u).clmApplyLinearMap + (Q.flip.clmApply u).clmApplyLinearMap).restrictScalars ℝ

variable {L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯}
  {Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯}

/-- The linearization on sections. -/
theorem quadraticLinearization_apply (u v : Cₛ^∞⟮I; F, V⟯) :
    quadraticLinearization L Q u v =
      L v - ((Q.clmApply u).clmApply v + (Q.clmApply v).clmApply u) := by
  ext x
  simp [quadraticLinearization]

/-- The value of the linearization at a point. -/
@[simp]
theorem quadraticLinearization_apply_apply (u v : Cₛ^∞⟮I; F, V⟯) (x : M) :
    quadraticLinearization L Q u v x = L v x - (Q x (u x) (v x) + Q x (v x) (u x)) := by
  simp [quadraticLinearization_apply]

end Linearization

namespace IsSectionElliptic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m : ℕ}
  {hL : L ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ (m + 1)}
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯)
  (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [T2Space M] [CompactSpace M] [IsManifold I₀ ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I₀] [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I₀] in
/-- The linearization of a quadratic equation has the order of its linear part `L`. -/
theorem _root_.TauCeti.quadraticLinearization_mem_differentialOperators {m : ℕ}
    (hL : L ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m) :
    TauCeti.quadraticLinearization L Q u ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m :=
  sub_mem hL (differentialOperators_mono (Nat.zero_le m)
    (LinearMap.restrictScalars_mem_differentialOperators_zero _))

omit [CompactSpace M] [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I₀] in
/-- **The linearizations are elliptic**: the operator `v ↦ L v - Q (u, v) - Q (v, u)` differs from
the elliptic operator `L` of positive order by an operator of order zero. -/
theorem quadraticLinearization (hLe : IsSectionElliptic ⟨L, hL⟩) :
    IsSectionElliptic ⟨TauCeti.quadraticLinearization L Q u,
      quadraticLinearization_mem_differentialOperators Q u hL⟩ := by
  have h₀ := neg_mem (LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
    ((Q.clmApply u).clmApplyLinearMap + (Q.flip.clmApply u).clmApplyLinearMap))
  convert hLe.add (Q := ⟨_, differentialOperators_mono (Nat.zero_le _) h₀⟩)
    (differentialOperators_mono (Nat.zero_le m) h₀) using 1
  exact Subtype.ext (sub_eq_add_neg _ _)

section Sobolev

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {r s t : ℝ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  (T : N →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯)

variable (hL) in
/-- The map `(u, g) ↦ L u - Q (u, u) + T g` from `H^r(V) × N` to `H^t(W)`. -/
private def quadraticMap (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h : t + (m + 1 : ℕ) = r)
    (p : A.sobolevSpace r × N) : B.sobolevSpace t :=
  A.sobolevDifferentialOperatorCLM B hL h.le p.1 -
    B.inclusion (by push_cast at h; linarith [m.cast_nonneg (α := ℝ)])
      (A.sobolevBilinOfFinrankLtTwoMulL A B Q hr p.1 p.1) +
    LinearMap.toContinuousLinearMap (B.ofContMDiffSection t ∘ₗ T) p.2

private theorem contDiff_quadraticMap (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (m + 1 : ℕ) = r) : ContDiff ℝ ∞ (quadraticMap hL Q A B T hr h) := by
  have hq : ContDiff ℝ ∞ fun p : A.sobolevSpace r × N ↦
      A.sobolevBilinOfFinrankLtTwoMulL A B Q hr p.1 p.1 :=
    (A.sobolevBilinOfFinrankLtTwoMulL A B Q hr).contDiff_apply_self.comp contDiff_fst
  exact ((ContinuousLinearMap.contDiff _).comp contDiff_fst |>.sub
    ((ContinuousLinearMap.contDiff _).comp hq)).add ((ContinuousLinearMap.contDiff _).comp
      contDiff_snd)

/-- The realization of the linearization at a smooth section between Sobolev spaces. -/
private theorem sobolevDifferentialOperatorCLM_quadraticLinearization
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h : t + (m + 1 : ℕ) = r) (hle : t ≤ r)
    (v : A.sobolevSpace r) :
    A.sobolevDifferentialOperatorCLM B
        (quadraticLinearization_mem_differentialOperators Q u hL) h.le v =
      A.sobolevDifferentialOperatorCLM B hL h.le v -
        B.inclusion hle (A.sobolevBilinOfFinrankLtTwoMulL A B Q hr (A.ofContMDiffSection r u) v +
          A.sobolevBilinOfFinrankLtTwoMulL A B Q hr v (A.ofContMDiffSection r u)) := by
  let q := A.sobolevBilinOfFinrankLtTwoMulL A B Q hr
  let w := A.ofContMDiffSection r u
  refine congrFun ((A.denseRange_ofContMDiffSection r).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous
      (A.sobolevDifferentialOperatorCLM B hL h.le - B.inclusion hle ∘L (q w + q.flip w)))
    (funext fun v ↦ ?_)) v
  simp [q, w, quadraticLinearization_apply]

/-- The derivative of the map at a smooth section is the linearization, extended by `T`. -/
private theorem fderiv_quadraticMap (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (m + 1 : ℕ) = r) (g : N) :
    fderiv ℝ (quadraticMap hL Q A B T hr h) (A.ofContMDiffSection r u, g) =
      (A.sobolevDifferentialOperatorCLM B
        (quadraticLinearization_mem_differentialOperators Q u hL) h.le).coprod
        (LinearMap.toContinuousLinearMap (B.ofContMDiffSection t ∘ₗ T)) := by
  have hle : t ≤ r := by push_cast at h; linarith [m.cast_nonneg (α := ℝ)]
  let q := A.sobolevBilinOfFinrankLtTwoMulL A B Q hr
  let w := A.ofContMDiffSection r u
  have hq : HasFDerivAt (fun p : A.sobolevSpace r × N ↦ q p.1 p.1)
      ((q.flip w + q w) ∘L .fst ℝ _ N) (w, g) :=
    HasFDerivAt.comp (g := fun z ↦ q z z) (w, g)
      (q.hasStrictFDerivAt_apply_self w).hasFDerivAt hasFDerivAt_fst
  have hd := (((A.sobolevDifferentialOperatorCLM B hL h.le).hasFDerivAt.comp (w, g)
    hasFDerivAt_fst).sub ((B.inclusion hle).hasFDerivAt.comp (w, g) hq)).add
      ((LinearMap.toContinuousLinearMap (B.ofContMDiffSection t ∘ₗ T)).hasFDerivAt.comp (w, g)
        hasFDerivAt_snd)
  refine hd.fderiv.trans (ContinuousLinearMap.ext fun p ↦ ?_)
  rw [ContinuousLinearMap.coprod_apply,
    sobolevDifferentialOperatorCLM_quadraticLinearization Q u A B hr h hle, add_comm (q w p.1)]
  rfl

/-- The solutions `(u, 0)` in `H^r × N` with smooth right-hand side are smooth. -/
private theorem exists_ofContMDiffSection_eq_of_quadraticMap_eq
    (hLe : IsSectionElliptic ⟨L, hL⟩) (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (m + 1 : ℕ) = r) {u : A.sobolevSpace r} {f : Cₛ^∞⟮I₀; G, W⟯}
    (hu : quadraticMap hL Q A B T hr h (u, 0) = B.ofContMDiffSection t f) :
    ∃ v, A.ofContMDiffSection r v = u ∧ L v = (Q.clmApply v).clmApply v + f := by
  have hle : t ≤ r := by push_cast at h; linarith [m.cast_nonneg (α := ℝ)]
  have hid : -LinearMap.id ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯
      Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; G, W⟯ 0 :=
    neg_mem (LinearMap.id.restrictScalars_mem_differentialOperators_zero (R := ℝ))
  have hneg (w : B.sobolevSpace r) :
      B.sobolevDifferentialOperatorCLM B hid (by simpa using hle) w = -B.inclusion hle w :=
    congrFun ((B.denseRange_ofContMDiffSection r).equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous (-B.inclusion hle))
      (funext fun v ↦ by simp)) w
  have hu' : A.sobolevDifferentialOperatorCLM B hL h.le u +
      B.sobolevDifferentialOperatorCLM B hid (by simpa using hle)
        (A.sobolevBilinOfFinrankLtTwoMulL A B Q hr u u) = B.ofContMDiffSection t f := by
    rw [hneg, ← sub_eq_add_neg, ← hu]
    simp [quadraticMap]
  have hd := congrArg (B.toDistribution t) hu'
  rw [map_add, SquareChartPartition.toDistribution_sobolevDifferentialOperatorCLM,
    SquareChartPartition.toDistribution_sobolevDifferentialOperatorCLM,
    SquareChartPartition.toDistribution_ofContMDiffSection] at hd
  obtain ⟨v, rfl⟩ := hLe.exists_ofContMDiffSection_eq_of_add_bilin A B Q m.succ_pos hr hd
  refine ⟨v, rfl, B.ofContMDiffSection_injective t ?_⟩
  rw [map_add, ← hu]
  simp [quadraticMap]

/-- The linearization on smooth sections and `T` span if the derivative on Sobolev spaces is
onto. -/
private theorem range_sup_eq_top_of_surjective (hLe : IsSectionElliptic ⟨L, hL⟩)
    (h : t + (m + 1 : ℕ) = r)
    (hs : Surjective ((A.sobolevDifferentialOperatorCLM B
        (quadraticLinearization_mem_differentialOperators Q u hL) h.le).coprod
        (LinearMap.toContinuousLinearMap (B.ofContMDiffSection t ∘ₗ T)))) :
    LinearMap.range (TauCeti.quadraticLinearization L Q u) ⊔ LinearMap.range T = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨⟨w, g⟩, hw⟩ := hs (B.ofContMDiffSection t f)
  have hw' : A.sobolevDifferentialOperatorCLM B
      (quadraticLinearization_mem_differentialOperators Q u hL) h.le w =
      B.ofContMDiffSection t (f - T g) := by
    rw [map_sub, ← hw]
    simp
  obtain ⟨v, -, hv⟩ := (hLe.quadraticLinearization Q u).exists_ofContMDiffSection_eq A B h.le hw'
  exact Submodule.mem_sup.2 ⟨_, ⟨v, rfl⟩, _, ⟨g, rfl⟩, by rw [hv, sub_add_cancel]⟩

/-- At a smooth solution the derivative on Sobolev spaces is Fredholm, and its range spans with the
image of `P` if the range of the linearization on smooth sections spans with `T` and `P`. -/
private theorem isFredholm_and_range_sup_eq_top (hLe : IsSectionElliptic ⟨L, hL⟩)
    (h : t + (m + 1 : ℕ) = r) {P : Submodule ℝ Cₛ^∞⟮I₀; G, W⟯}
    (hs : LinearMap.range (TauCeti.quadraticLinearization L Q u) ⊔ LinearMap.range T ⊔ P = ⊤) :
    ((A.sobolevDifferentialOperatorCLM B
        (quadraticLinearization_mem_differentialOperators Q u hL) h.le).coprod
        (LinearMap.toContinuousLinearMap (B.ofContMDiffSection t ∘ₗ T))).IsFredholm ∧
      ((A.sobolevDifferentialOperatorCLM B
        (quadraticLinearization_mem_differentialOperators Q u hL) h.le).coprod
        (LinearMap.toContinuousLinearMap (B.ofContMDiffSection t ∘ₗ T))).range ⊔
          P.map (B.ofContMDiffSection t) = ⊤ := by
  have hDe := hLe.quadraticLinearization Q u
  refine ⟨(hDe.isFredholm_sobolevDifferentialOperatorCLM A B h).coprod_of_finiteDimensional _, ?_⟩
  obtain ⟨K, hK, hKc⟩ := (codisjoint_iff.2 ((sup_assoc ..).symm.trans hs)).symm.exists_isCompl
  have hc := eq_top_iff.2 <| (hDe.isCompl_range_sobolevDifferentialOperatorCLM_map A B h
    hKc.symm).sup_eq_top.ge.trans (sup_le_sup_left (Submodule.map_mono hK) _)
  rw [Submodule.map_sup, ← sup_assoc] at hc
  refine eq_top_iff.2 (hc.ge.trans (sup_le_sup_right (sup_le ?_ ?_) _))
  · rintro _ ⟨w, rfl⟩
    exact ⟨(w, 0), by simp⟩
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨(0, g), by simp⟩

/-- **Generic perturbations of elliptic equations with a quadratic term.** Let `L` be an elliptic
operator of positive order, `Q : V × V → W` a smooth fibrewise bilinear map and `f` a smooth
section of `W`, on a compact manifold of dimension `n < 2 s`. Let `T` and `P` be spaces of
smooth sections of `W`, with `T` finite-dimensional. Suppose that the range of the linearization
`v ↦ L v - Q (u, v) - Q (v, u)`, `T` and `P` span the space of smooth sections of `W` for each
smooth solution `u` of `L u = Q (u, u) + f`. Then there are finitely many `p i ∈ P` and a nowhere
dense set `Z` of parameters such that, for all small `c ∉ Z` and all smooth solutions `u` of
`L u = Q (u, u) + f + ∑ i, c i • p i` with `‖u‖_{H^s} ≤ C`, the range of the linearization and `T`
span. -/
theorem exists_isNowhereDense_forall_range_quadraticLinearization_sup_eq_top
    (hLe : IsSectionElliptic ⟨L, hL⟩) (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (C : ℝ) {f : Cₛ^∞⟮I₀; G, W⟯} {T P : Submodule ℝ Cₛ^∞⟮I₀; G, W⟯} [FiniteDimensional ℝ T]
    (h : ∀ u, (∀ x, L u x = Q x (u x) (u x) + f x) →
      LinearMap.range (TauCeti.quadraticLinearization L Q u) ⊔ T ⊔ P = ⊤) :
    ∃ (k : ℕ) (p : Fin k → Cₛ^∞⟮I₀; G, W⟯), (∀ i, p i ∈ P) ∧
      ∃ Z : Set (Fin k → ℝ), IsNowhereDense Z ∧ ∀ᶠ c in 𝓝 0, c ∉ Z →
        ∀ u, (∀ x, L u x = Q x (u x) (u x) + (f + ∑ i, c i • p i) x) →
          ‖A.ofContMDiffSection s u‖ ≤ C →
            LinearMap.range (TauCeti.quadraticLinearization L Q u) ⊔ T = ⊤ := by
  -- Work in `H^r` for some `n < 2 r < 2 s`.
  obtain ⟨r, hr, hrs⟩ :=
    exists_between (show (finrank ℝ (CoordinateSpace n) : ℝ) / 2 < s by linarith)
  replace hr : finrank ℝ (CoordinateSpace n) < 2 * r := by linarith
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀) (F := G →L[ℝ] ℝ)
    (V := fun x ↦ W x →L[ℝ] DensityBundle I₀ M x)
  -- Parametrize `T` by a finite-dimensional normed space.
  let e : (Fin (finrank ℝ T) → ℝ) ≃ₗ[ℝ] T := (finBasis ℝ T).equivFun.symm
  let T₀ : (Fin (finrank ℝ T) → ℝ) →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯ := T.subtype ∘ₗ e.toLinearMap
  have hT₀ : LinearMap.range T₀ = T := by simp [T₀, LinearMap.range_comp]
  have ht : r - (m + 1 : ℕ) + (m + 1 : ℕ) = r := sub_add_cancel _ _
  let K₀ : Set (A.sobolevSpace r) := closure (A.inclusion hrs.le '' Metric.closedBall 0 C)
  have hK₀ : IsCompact K₀ :=
    (A.isCompactOperator_inclusion hrs).isCompact_closure_image_closedBall C
  obtain ⟨k, v, hvP, Z, hZ, hc⟩ :=
    (hK₀.prod (isCompact_singleton (x := (0 : Fin (finrank ℝ T) → ℝ))))
      |>.exists_isNowhereDense_forall_surjective_fderiv_add_sum_smul
        (contDiff_quadraticMap Q A B T₀ hr ht) (y := B.ofContMDiffSection _ f)
        (P := P.map (B.ofContMDiffSection _)) (by
          rintro ⟨w, g⟩ ⟨-, rfl : g = 0⟩ hw
          obtain ⟨u, rfl, hu⟩ :=
            exists_ofContMDiffSection_eq_of_quadraticMap_eq Q A B T₀ hLe hr ht hw
          rw [fderiv_quadraticMap]
          exact isFredholm_and_range_sup_eq_top Q u A B T₀ hLe ht
            (hT₀.symm ▸ h u fun x ↦ by simp [hu]))
  choose q hq hqv using hvP
  refine ⟨k, fun i ↦ -q i, fun i ↦ neg_mem (hq i), Z, hZ, hc.mono fun c hc hcZ u hu huC ↦ ?_⟩
  have hu : L u = (Q.clmApply u).clmApply u + (f + ∑ i, c i • -q i) :=
    ContMDiffSection.ext fun x ↦ by rw [hu]; simp
  have hsurj := hc hcZ (A.ofContMDiffSection r u, 0)
    ⟨subset_closure ⟨_, by simpa using huC, by simp⟩, rfl⟩ (by
      have hu' := congrArg (B.ofContMDiffSection (r - (m + 1 : ℕ))) hu
      simp only [map_add, map_sum, map_smul, map_neg, hqv, smul_neg, Finset.sum_neg_distrib] at hu'
      simp [quadraticMap, hu'])
  rw [fderiv_quadraticMap] at hsurj
  exact hT₀ ▸ range_sup_eq_top_of_surjective Q u A B T₀ hLe ht hsurj

end Sobolev

end IsSectionElliptic

end TauCeti
