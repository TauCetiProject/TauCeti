/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Fredholm.UniversalLevelSet
import TauCeti.LinearAlgebra.LinearMap.Coprod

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

Moreover finitely many smooth directions are enough: since the cokernel of `D` is finite-dimensional
(`TauCeti.IsSectionElliptic.finiteDimensional_coker`), there is a finite-dimensional space `N` of
smooth sections of `U`, of the dimension of the cokernel of `D`, on which `R` is injective and for
which `R N` is a complement of the range of `D`
(`LinearMap.exists_isCompl_range_map_of_surjective_coprod`). By
`TauCeti.IsSectionElliptic.isCompl_range_sobolevDifferentialOperatorCLM_map` the same space `N`
serves for all Sobolev orders
(`TauCeti.IsSectionElliptic.exists_forall_isCompl_range_sobolevDifferentialOperatorCLM_map`).

Both facts are about spanning: the range of `D` and any space `P` of smooth sections of `W` span on
Sobolev spaces exactly when they span on smooth sections
(`TauCeti.IsSectionElliptic.range_sobolevDifferentialOperatorCLM_sup_map_eq_top_iff`).

## Main results

* `TauCeti.IsSectionElliptic.range_sobolevDifferentialOperatorCLM_sup_map_eq_top_iff`: the range and
  a space of smooth sections span on Sobolev spaces exactly when they span on smooth sections.
* `TauCeti.IsSectionElliptic.exists_forall_isCompl_range_sobolevDifferentialOperatorCLM_map`:
  finitely many smooth directions complement the range in every Sobolev order.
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

/-- **Spanning with smooth sections does not depend on the Sobolev order.** Let `D : Γ(V) → Γ(W)` be
a real elliptic differential operator of order at most `m` on a compact manifold and `P` a space of
smooth sections of `W`, not assumed finite-dimensional. The range of `D : H^(t + m)(V) → H^t(W)` and
the image of `P` span `H^t(W)` exactly when the range of `D` on smooth sections and `P` span
`Γ(W)`. -/
theorem range_sobolevDifferentialOperatorCLM_sup_map_eq_top_iff
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) {P : Submodule ℝ Cₛ^∞⟮I₀; G, W⟯} :
    (A.sobolevDifferentialOperatorCLM B hD h.le).range ⊔ P.map (B.ofContMDiffSection t) = ⊤ ↔
      LinearMap.range D ⊔ P = ⊤ := by
  refine ⟨fun hs ↦ eq_top_iff.2 fun f _ ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨_, ⟨w, rfl⟩, _, ⟨p, hp, rfl⟩, hw⟩ := Submodule.mem_sup.1
      (hs ▸ Submodule.mem_top (x := B.ofContMDiffSection t f))
    -- `D w = f - p` is smooth, so `w` is.
    obtain ⟨v, -, hv⟩ := hDe.exists_ofContMDiffSection_eq A B h.le (f := f - p)
      ((eq_sub_of_add_eq hw).trans (map_sub _ _ _).symm)
    exact Submodule.mem_sup.2 ⟨_, ⟨v, rfl⟩, p, hp, by rw [hv, sub_add_cancel]⟩
  · obtain ⟨K, hK, hKc⟩ := (codisjoint_iff.2 hs).symm.exists_isCompl
    exact eq_top_iff.2 <| (hDe.isCompl_range_sobolevDifferentialOperatorCLM_map A B h
      hKc.symm).sup_eq_top.ge.trans (sup_le_sup_left (Submodule.map_mono hK) _)

omit [FiniteDimensional ℝ H] [ContMDiffVectorBundle ∞ H U 𝓘(ℝ, CoordinateSpace n)] in
/-- **Finitely many smooth directions eliminate the cokernel, in every Sobolev order.** Let
`D : Γ(V) → Γ(W)` be a real elliptic differential operator of order at most `m` on a compact
manifold and `R : Γ(U) → Γ(W)` a linear map such that every smooth section of `W` is `D v + R u`.
There is a space `N` of smooth sections of `U`, of the dimension of the cokernel of `D`, such that
for every real `t` the image `R N` is a complement of the range of `D : H^(t + m)(V) → H^t(W)`. -/
theorem exists_forall_isCompl_range_sobolevDifferentialOperatorCLM_map
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hs : Function.Surjective (D.coprod R)) :
    ∃ N : Submodule ℝ Cₛ^∞⟮I₀; H, U⟯, FiniteDimensional ℝ N ∧
      finrank ℝ N = finrank ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) ∧
      ∀ {t s : ℝ} (h : t + m = s), IsCompl (A.sobolevDifferentialOperatorCLM B hD h.le).range
        ((N.map R).map (B.ofContMDiffSection t)) := by
  have := finiteDimensional_coker hD hDe
  obtain ⟨N, hN, hd, -, hc⟩ := D.exists_isCompl_range_map_of_surjective_coprod R hs
  exact ⟨N, hN, hd, fun h ↦ hDe.isCompl_range_sobolevDifferentialOperatorCLM_map A B h hc⟩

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
  refine ⟨fun hs ↦ ?_, fun hs f ↦ ?_⟩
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
    have hST : S = ⊤ := eq_top_iff.2 fun f _ ↦ by
      obtain ⟨⟨v, z⟩, rfl⟩ := hs f
      exact S.add_mem (Submodule.mem_sup_left ⟨v, rfl⟩) (hRS z)
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod]
    exact (hDe.range_sobolevDifferentialOperatorCLM_sup_map_eq_top_iff A B h).1 hST
  · rw [← LinearMap.range_eq_top, LinearMap.range_coprod] at hs
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1
      ((hDe.range_sobolevDifferentialOperatorCLM_sup_map_eq_top_iff A B h).2 hs ▸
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
