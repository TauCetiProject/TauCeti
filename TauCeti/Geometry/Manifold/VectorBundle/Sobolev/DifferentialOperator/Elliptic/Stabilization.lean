/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Fredholm.UniversalLevelSet

/-!
# Elliptic operators with additional directions on Sobolev spaces

Let `D : Γ(V) → Γ(W)` be a real elliptic differential operator of order at most `m` on a compact
manifold, and let `R : Γ(U) → Γ(W)` be a further differential operator, not assumed elliptic. The
operator `(v, u) ↦ D v + R u` arises as the total derivative of an elliptic equation whose
parameters vary in the sections of `U`. It is not elliptic, but whether it is onto is still decided
on smooth sections:

`H^(t + m)(V) × H^q(U) → H^t(W)`, `(v, u) ↦ D v + R u`,

is onto exactly when `Γ(V) × Γ(U) → Γ(W)` is
(`TauCeti.IsSectionElliptic.surjective_coprod_sobolevDifferentialOperatorCLM_iff`). It then has a
bounded right inverse, since `D` is Fredholm
(`TauCeti.IsSectionElliptic.hasRightInverse_coprod_sobolevDifferentialOperatorCLM`).

Moreover finitely many smooth directions are enough: there is a finite-dimensional space `N` of
smooth sections of `U`, of the dimension of the cokernel of `D`, on which `R` is injective and for
which `R N` is a complement of the range of `D`
(`TauCeti.IsSectionElliptic.exists_isCompl_range_map_of_surjective_coprod`). By
`TauCeti.IsSectionElliptic.isCompl_range_sobolevDifferentialOperatorCLM_map` the same space `N`
serves for all Sobolev orders.

## Main results

* `TauCeti.IsSectionElliptic.exists_isCompl_range_map_of_surjective_coprod`: finitely many smooth
  directions span a complement of the range.
* `TauCeti.IsSectionElliptic.surjective_coprod_sobolevDifferentialOperatorCLM_iff`: surjectivity on
  Sobolev spaces is surjectivity on smooth sections.
* `TauCeti.IsSectionElliptic.hasRightInverse_coprod_sobolevDifferentialOperatorCLM`: the bounded
  right inverse.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.3 (surjective operators with a Fredholm part).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic regularity and the Fredholm property on a compact manifold).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.IsSectionElliptic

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
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m : ℕ}
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **Finitely many smooth directions suffice.** Let `D : Γ(V) → Γ(W)` be a real elliptic
differential operator on a compact manifold and `R` a linear map from a vector space `Y` to `Γ(W)`
such that every smooth section of `W` is of the form `D v + R y`. Then there is a finite-dimensional
subspace `N` of `Y`, of the dimension of the cokernel of `D`, on which `R` is injective and whose
image is a complement of the range of `D`. -/
theorem exists_isCompl_range_map_of_surjective_coprod (hDe : IsSectionElliptic ⟨D, hD⟩)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {R : Y →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯}
    (hR : Function.Surjective (D.coprod R)) :
    ∃ N : Submodule ℝ Y, FiniteDimensional ℝ N ∧
      finrank ℝ N = finrank ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) ∧
        Set.InjOn R N ∧ IsCompl (LinearMap.range D) (N.map R) := by
  have := finiteDimensional_coker hD hDe
  have hc : Codisjoint (LinearMap.range R) (LinearMap.range D) := by
    rw [codisjoint_comm, codisjoint_iff, ← LinearMap.range_coprod, LinearMap.range_eq_top.2 hR]
  obtain ⟨K, hKR, hK⟩ := hc.exists_isCompl
  let e := Submodule.quotientEquivOfIsCompl _ _ hK.symm
  have : FiniteDimensional ℝ K := e.finiteDimensional
  -- Lift `K` through `R`.
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property R.rangeRestrict (Submodule.inclusion hKR)
    R.surjective_rangeRestrict
  have hRσ (y : K) : R (σ y) = y := congrArg Subtype.val (LinearMap.congr_fun hσ y)
  have hσi : Function.Injective σ := fun y y' h ↦ Subtype.ext (by rw [← hRσ, h, hRσ])
  refine ⟨LinearMap.range σ, inferInstance, (LinearMap.finrank_range_of_inj hσi).trans
    e.finrank_eq.symm, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    rw [hRσ, hRσ] at h
    rw [Subtype.ext h]
  · have : (LinearMap.range σ).map R = K := by
      rw [← LinearMap.range_comp, show R ∘ₗ σ = K.subtype from LinearMap.ext hRσ, K.range_subtype]
    rw [this]
    exact hK.symm

section Sobolev

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {U : M → Type*} [TopologicalSpace (TotalSpace H U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle H U] [VectorBundle ℝ H U] [ContMDiffVectorBundle ∞ H U 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (H →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); H, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {k : ℕ}
  (hR : R ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); H, U⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k)
  {q s t : ℝ}

/-- **Surjectivity with additional directions does not depend on the Sobolev orders.** Let
`D : Γ(V) → Γ(W)` be a real elliptic differential operator of order at most `m` on a compact
manifold and `R : Γ(U) → Γ(W)` a differential operator of order at most `k`, not assumed elliptic.
For `t + k ≤ q`, the operator `(v, u) ↦ D v + R u` is onto from `H^(t + m)(V) × H^q(U)` to `H^t(W)`
exactly when it is onto from `Γ(V) × Γ(U)` to `Γ(W)`. -/
theorem surjective_coprod_sobolevDifferentialOperatorCLM_iff (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m = s) (hk : t + k ≤ q) :
    Function.Surjective ((A.sobolevDifferentialOperatorCLM B hD h.le).coprod
        (C.sobolevDifferentialOperatorCLM B hR hk)) ↔
      Function.Surjective (D.coprod R) := by
  set Dt := A.sobolevDifferentialOperatorCLM B hD h.le
  set Rt := C.sobolevDifferentialOperatorCLM B hR hk
  refine ⟨fun hs f ↦ ?_, fun hs f ↦ ?_⟩
  · -- `D H^s + R Γ(U)` is closed, since `D H^s` is closed of finite codimension, and dense.
    have : FiniteDimensional ℝ (B.sobolevSpace t ⧸ Dt.range) :=
      (hDe.isFredholm_sobolevDifferentialOperatorCLM A B h).finite_coker
    let S := Dt.range ⊔ (LinearMap.range R).map (B.ofContMDiffSection t)
    have hS : IsClosed (S : Set (B.sobolevSpace t)) :=
      Submodule.isClosed_mono_of_finiteDimensional_quotient
        (hDe.isClosed_range_sobolevDifferentialOperatorCLM A B h) le_sup_left
    have hRS (z : C.sobolevSpace q) : Rt z ∈ S :=
      (C.denseRange_ofContMDiffSection q).induction_on (p := fun z ↦ Rt z ∈ S) z
        (hS.preimage Rt.continuous) fun u ↦
          Submodule.mem_sup_right ⟨R u, ⟨u, rfl⟩, by simp [Rt]⟩
    obtain ⟨⟨v, z⟩, hvz⟩ := hs (B.ofContMDiffSection t f)
    obtain ⟨_, ⟨v', rfl⟩, _, ⟨_, ⟨u, rfl⟩, rfl⟩, hu⟩ := Submodule.mem_sup.1 (hRS z)
    -- `D (v + v') = f - R u` is smooth, so `v + v'` is.
    have hvv' : Dt (v + v') = B.ofContMDiffSection t (f - R u) := by
      rw [map_sub, ← hvz, ContinuousLinearMap.coprod_apply, ← hu, map_add, ← add_assoc]
      exact (add_sub_cancel_right _ _).symm
    obtain ⟨w, -, hw⟩ := hDe.exists_ofContMDiffSection_eq A B h.le hvv'
    exact ⟨(w, u), by simp [hw]⟩
  · obtain ⟨N, -, -, -, hN⟩ := hDe.exists_isCompl_range_map_of_surjective_coprod hs
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨_, ⟨u, -, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1
      ((hDe.isCompl_range_sobolevDifferentialOperatorCLM_map A B h hN).sup_eq_top ▸
        Submodule.mem_top (x := f))
    exact ⟨(v, C.ofContMDiffSection q u), by simp [Dt, Rt]⟩

/-- **A bounded right inverse on Sobolev spaces.** Let `D : Γ(V) → Γ(W)` be a real elliptic
differential operator of order at most `m` on a compact manifold and `R : Γ(U) → Γ(W)` a
differential operator of order at most `k`. If every smooth section of `W` is `D v + R u` for smooth
`v` and `u`, then `(v, u) ↦ D v + R u` has a continuous linear right inverse as an operator
`H^(t + m)(V) × H^q(U) → H^t(W)`, for `t + k ≤ q`. -/
theorem hasRightInverse_coprod_sobolevDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m = s) (hk : t + k ≤ q) (hs : Function.Surjective (D.coprod R)) :
    ((A.sobolevDifferentialOperatorCLM B hD h.le).coprod
      (C.sobolevDifferentialOperatorCLM B hR hk)).HasRightInverse :=
  (hDe.isFredholm_sobolevDifferentialOperatorCLM A B h).hasRightInverse_coprod
    ((hDe.surjective_coprod_sobolevDifferentialOperatorCLM_iff A B C hR h hk).2 hs)

end Sobolev

end TauCeti.IsSectionElliptic
