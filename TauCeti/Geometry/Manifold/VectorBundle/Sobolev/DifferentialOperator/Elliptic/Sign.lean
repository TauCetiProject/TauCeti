/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.CanonicalOrientation
import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Equiv

/-!
# The determinant sign of an elliptic operator with complex-linear leading part

Let `V` and `W` be smooth real vector bundles over a closed manifold `M`, with almost complex
structures `J` and `J'` of order zero on their smooth sections. Let `D₁ : Γ(V) → Γ(W)` be an
elliptic operator of order at most `m` intertwining `J` and `J'`, and let `D - D₁` have order less
than `m`. The determinant line of `D : H^(t + m)(V) → H^t(W)` carries the canonical orientation
(`TauCeti.IsSectionElliptic.sobolevCanonicalDetLineOrientation`), and with it a determinant sign,
which is `1` or `-1` if `D` is bijective and `0` otherwise.

The Sobolev spaces depend on the order `t` and on square chart partitions of `V` and `W`. This file
proves that the sign does not. Nor does it depend on the choice of `D₁` among the operators which
are complex linear for `J` and `J'`. So it is an invariant of the operator `D` on smooth sections
together with `J` and `J'`, the *canonical sign* of `D`
(`TauCeti.IsSectionElliptic.canonicalSign`). Other almost complex structures may give another sign.

* *Naturality.* Isomorphisms of bundles which commute with the almost complex structures and
  conjugate `D` to `D'` extend to isomorphisms of Sobolev spaces for any partitions. Canonical
  orientations correspond along them, since the isomorphisms carry some complex-linear reference
  operator for `D` to the given one for `D'`. For the identity isomorphisms this is independence of
  the partitions.
* *Independence of the order.* For `t ≤ t'` the inclusions `H^(t' + m) ⊆ H^(t + m)` and
  `H^t' ⊆ H^t` identify the kernels and cokernels of every operator `D₁ + r (D - D₁)` by elliptic
  regularity, and so identify the canonical orientations.

An elliptic equation is linearized at a solution by such an operator `D`, and an isolated
nondegenerate solution is counted with the canonical sign of `D`. Naturality then says that a
symmetry of the equation preserves the signs of the solutions.

## Main definitions

* `TauCeti.IsSectionElliptic.canonicalSign`: the determinant sign of `D` on smooth sections, in the
  orientation given by the almost complex structures `J` and `J'`.

## Main results

* `TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation`: the sign of the
  canonical orientation of `D : H^(t + m)(V) → H^t(W)` is the canonical sign, for all partitions
  and all `t`.
* `TauCeti.IsSectionElliptic.canonicalSign_eq_zero_iff`: the sign vanishes exactly when `D` is not
  bijective on smooth sections.
* `TauCeti.IsSectionElliptic.canonicalSign_eq_one_of_forall_bijective`: the sign is `1` if every
  operator `D₁ + r (D - D₁)`, `0 ≤ r ≤ 1`, is bijective on smooth sections. In particular it is `1`
  for a bijective complex-linear operator
  (`TauCeti.IsSectionElliptic.canonicalSign_self_eq_one_of_bijective`).
* `TauCeti.IsSectionElliptic.canonicalSign_congr`: independence of the complex-linear reference
  operator, for fixed `J` and `J'`.
* `TauCeti.IsSectionElliptic.canonicalSign_eq_of_conj`: naturality under isomorphisms of bundles.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {D D₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {m k : ℕ} {s t : ℝ}

namespace IsSectionElliptic

variable {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {J' : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {hD₁ : D₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  (hD₁e : IsSectionElliptic ⟨D₁, hD₁⟩)
  (hJ : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 0)
  (hJ' : J'.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ 0)
  (hD₁J : IsComplexLinearMap J J' D₁)
  (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m)
  (hsub : D - D₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k)
  (hk : k < m) (h : t + m = s)

/-! ### The canonical sign -/

/-- **The canonical sign of an elliptic operator with complex-linear leading part.** Let `D₁` be an
elliptic operator of order at most `m` on smooth sections which intertwines almost complex
structures of order zero, and let `D - D₁` have order less than `m`. The canonical sign of `D` is
the sign of the canonical orientation of the determinant line of `D : H^(t + m)(V) → H^t(W)`, for
any square chart partitions and any real `t`
(`TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation`). It is `1` or `-1` if
`D` is bijective on smooth sections and `0` otherwise. -/
def canonicalSign : SignType :=
  (hD₁e.sobolevCanonicalDetLineOrientation
    (exists_squareChartPartition (I := I₀) (F := F →L[ℝ] ℝ)
      (V := fun x ↦ V x →L[ℝ] DensityBundle I₀ M x)).choose_spec.some
    (exists_squareChartPartition (I := I₀) (F := G →L[ℝ] ℝ)
      (V := fun x ↦ W x →L[ℝ] DensityBundle I₀ M x)).choose_spec.some
    hJ hJ' hD₁J hD hsub hk (zero_add (m : ℝ))).detLineSign

/-! ### Naturality -/

section Naturality

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, CoordinateSpace n)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] [∀ x, TopologicalSpace (W' x)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, CoordinateSpace n)]
  (A' : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) (F' →L[ℝ] ℝ)
    (fun x ↦ V' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (G' →L[ℝ] ℝ)
    (fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {D' D₁' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G', W'⟯}
  {k' : ℕ}
  {K : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯}
  {K' : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G', W'⟯}
  {hD₁' : D₁' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G', W'⟯ m}
  (hD₁'e : IsSectionElliptic ⟨D₁', hD₁'⟩)
  (hK : K.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯ 0)
  (hK' : K'.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G', W'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G', W'⟯ 0)
  (hD₁'K : IsComplexLinearMap K K' D₁')
  (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G', W'⟯ m)
  (hsub' : D' - D₁' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G', W'⟯ k')
  (hk' : k' < m)

/-- Naturality of the sign of the canonical orientation on Sobolev spaces. If `e : Γ(V) ≃ Γ(V')`
and `e' : Γ(W) ≃ Γ(W')` are isomorphisms of bundles which intertwine the almost complex structures
and conjugate `D₁` to `D₁'` and `D` to `D'`, then the canonical orientations of the determinant
lines of `D` and `D'` on Sobolev spaces, for any square chart partitions, have the same sign. -/
private theorem detLineSign_sobolevCanonicalDetLineOrientation_eq_of_conj
    (e : Cₛ^∞⟮I₀; F, V⟯ ≃ₗ[C^∞⟮I₀, M; ℝ⟯] Cₛ^∞⟮I₀; F', V'⟯)
    (e' : Cₛ^∞⟮I₀; G, W⟯ ≃ₗ[C^∞⟮I₀, M; ℝ⟯] Cₛ^∞⟮I₀; G', W'⟯)
    (heJ : ∀ u, e (J u) = K (e u)) (heJ' : ∀ w, e' (J' w) = K' (e' w))
    (he₁ : ∀ u, D₁' (e u) = e' (D₁ u)) (he : ∀ u, D' (e u) = e' (D u)) :
    (hD₁'e.sobolevCanonicalDetLineOrientation A' B' hK hK' hD₁'K hD' hsub' hk' h).detLineSign =
      (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h).detLineSign := by
  rw [sobolevCanonicalDetLineOrientation_def, sobolevCanonicalDetLineOrientation_def]
  refine IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_congr
    (E := A.sobolevSpace s) (F := B.sobolevSpace t) (E' := A'.sobolevSpace s)
    (F' := B'.sobolevSpace t) _ _ _ _ _ _ (A.sobolevSpaceMapEquiv A' e s)
    (B.sobolevSpaceMapEquiv B' e' t) (fun u ↦ ?_) (fun w ↦ ?_)
    (ContinuousLinearMap.ext fun u ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_)
  · rw [A.sobolevSpaceComplexStructure_apply hJ (by simp),
      A'.sobolevSpaceComplexStructure_apply hK (by simp)]
    exact (A.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv A' e A A' e hJ hK _ _
      (fun u ↦ (heJ u).symm) u).symm
  · rw [B.sobolevSpaceComplexStructure_apply hJ' (by simp),
      B'.sobolevSpaceComplexStructure_apply hK' (by simp)]
    exact (B.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv B' e' B B' e' hJ' hK' _ _
      (fun u ↦ (heJ' u).symm) w).symm
  · exact A.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv A' e B B' e' hD₁ hD₁' h.le h.le
      he₁ u
  · exact A.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv A' e B B' e' hD hD' h.le h.le he u

omit [CompactSpace M] [FiniteDimensional ℝ G]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ F']
  [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ G']
  [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, CoordinateSpace n)] in
include hD₁e hD hsub hk hD₁'K hsub' hk' in
/-- If `e` and `e'` intertwine the almost complex structures and conjugate `D` to `D'`, then the
operator `D₂` which they conjugate to `D₁'` is a complex-linear reference operator for `D`. It is
elliptic because it differs from `D₁` in lower order. -/
private theorem exists_isSectionElliptic_conj
    (e : Cₛ^∞⟮I₀; F, V⟯ ≃ₗ[C^∞⟮I₀, M; ℝ⟯] Cₛ^∞⟮I₀; F', V'⟯)
    (e' : Cₛ^∞⟮I₀; G, W⟯ ≃ₗ[C^∞⟮I₀, M; ℝ⟯] Cₛ^∞⟮I₀; G', W'⟯)
    (heJ : ∀ u, e (J u) = K (e u)) (heJ' : ∀ w, e' (J' w) = K' (e' w))
    (he : ∀ u, D' (e u) = e' (D u)) :
    ∃ (D₂ : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯)
      (hD₂ : D₂ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m),
      IsSectionElliptic ⟨D₂, hD₂⟩ ∧ IsComplexLinearMap J J' D₂ ∧
        D - D₂ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k' ∧
        ∀ u, D₁' (e u) = e' (D₂ u) := by
  obtain ⟨D₂, hD₂⟩ : ∃ D₂ : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯,
      D₂ = e'.symm.toLinearMap.restrictScalars ℝ ∘ₗ D₁' ∘ₗ e.toLinearMap.restrictScalars ℝ :=
    ⟨_, rfl⟩
  have he₂ (u : Cₛ^∞⟮I₀; F, V⟯) : D₁' (e u) = e' (D₂ u) := by
    rw [hD₂]
    exact (e'.apply_symm_apply _).symm
  have hsub₂ : D - D₂ ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k' := by
    have hconj : D - D₂ =
        e'.symm.toLinearMap.restrictScalars ℝ ∘ₗ (D' - D₁') ∘ₗ
          e.toLinearMap.restrictScalars ℝ := by
      refine LinearMap.ext fun u ↦ e'.injective ?_
      rw [LinearMap.sub_apply, map_sub, ← he, ← he₂]
      exact (e'.apply_symm_apply _).symm
    have h := comp_mem_differentialOperators
      e'.symm.toLinearMap.restrictScalars_mem_differentialOperators_zero
      (comp_mem_differentialOperators hsub'
        e.toLinearMap.restrictScalars_mem_differentialOperators_zero)
    rwa [← hconj, zero_add, add_zero] at h
  have hsub₁ : D₂ - D₁ ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ (max k k') := by
    rw [← sub_sub_sub_cancel_left D₁ D₂ D]
    exact sub_mem (differentialOperators_mono (le_max_left ..) hsub)
      (differentialOperators_mono (le_max_right ..) hsub₂)
  have hD₂m : D₂ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m := by
    rw [← sub_sub_cancel D D₂]
    exact sub_mem hD (differentialOperators_mono hk'.le hsub₂)
  refine ⟨D₂, hD₂m, ?_, (isComplexLinearMap_iff_apply _ _ _).2 fun u ↦ e'.injective ?_, hsub₂, he₂⟩
  · obtain ⟨_, h₂⟩ := hD₁e.exists_isSectionElliptic_add_smul_sub hD₂m hsub₁ (max_lt hk hk') 1
    convert h₂ using 2
    rw [one_smul, add_sub_cancel]
  · rw [← he₂, heJ, (isComplexLinearMap_iff_apply _ _ _).1 hD₁'K, he₂, heJ']

/-- **Naturality of the canonical sign.** If isomorphisms of bundles `e : Γ(V) ≃ Γ(V')` and
`e' : Γ(W) ≃ Γ(W')` intertwine the almost complex structures and conjugate `D` to `D'`, then `D` and
`D'` have the same canonical sign. The complex-linear reference operators `D₁` and `D₁'` need not
correspond. -/
theorem canonicalSign_eq_of_conj
    (e : Cₛ^∞⟮I₀; F, V⟯ ≃ₗ[C^∞⟮I₀, M; ℝ⟯] Cₛ^∞⟮I₀; F', V'⟯)
    (e' : Cₛ^∞⟮I₀; G, W⟯ ≃ₗ[C^∞⟮I₀, M; ℝ⟯] Cₛ^∞⟮I₀; G', W'⟯)
    (heJ : ∀ u, e (J u) = K (e u)) (heJ' : ∀ w, e' (J' w) = K' (e' w))
    (he : ∀ u, D' (e u) = e' (D u)) :
    hD₁'e.canonicalSign hK hK' hD₁'K hD' hsub' hk' =
      hD₁e.canonicalSign hJ hJ' hD₁J hD hsub hk := by
  obtain ⟨D₂, hD₂, hD₂e, hD₂J, hsub₂, he₂⟩ :=
    hD₁e.exists_isSectionElliptic_conj hD hsub hk hD₁'K hsub' hk' e e' heJ heJ' he
  rw [canonicalSign, canonicalSign]
  exact (hD₂e.detLineSign_sobolevCanonicalDetLineOrientation_eq_of_conj _ _ hJ hJ' hD₂J hD hsub₂ hk'
    _ _ _ hD₁'e hK hK' hD₁'K hD' hsub' hk' e e' heJ heJ' he₂ he).trans
    (congrArg Module.Ray.detLineSign (hD₁e.sobolevCanonicalDetLineOrientation_congr _ _ hJ hJ' hD₁J
      hD hsub hk _ hD₂e hD₂J hsub₂ hk')).symm

end Naturality

/-! ### Independence of the Sobolev order -/

/-- For `t ≤ t'` the canonical orientations of `D : H^(t + m) → H^t` and
`D : H^(t' + m) → H^t'` have the same sign. -/
private theorem detLineSign_sobolevCanonicalDetLineOrientation_eq_of_le {s' t' : ℝ}
    (h' : t' + m = s') (htt' : t ≤ t') :
    (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h').detLineSign =
      (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h).detLineSign := by
  have hss' : s ≤ s' := by linarith
  have hDF : (A.sobolevDifferentialOperatorCLM B hD h.le).IsFredholm :=
    (hD₁e.isFredholm_sobolevDifferentialOperatorCLM A B h).of_isCompactOperator_sub
      (A.isCompactOperator_sobolevDifferentialOperatorCLM_sub B hD₁ hD hsub h.le h.le
        (by rw [← h]; gcongr))
  -- Every operator of the segment is elliptic, so it has the regularity property.
  have hreg (r : ℝ) (u : A.sobolevSpace s) (y : B.sobolevSpace t')
      (hu : (A.sobolevDifferentialOperatorCLM B hD₁ h.le +
        r • (A.sobolevDifferentialOperatorCLM B hD h.le -
          A.sobolevDifferentialOperatorCLM B hD₁ h.le)) u = B.inclusion htt' y) :
      ∃ u', A.inclusion hss' u' = u := by
    obtain ⟨hDr, hDre⟩ := hD₁e.exists_isSectionElliptic_add_smul_sub hD hsub hk r
    rw [← A.sobolevDifferentialOperatorCLM_add_smul_sub B r hD₁ hD hDr h.le h.le h.le] at hu
    obtain ⟨u', hu', -⟩ := hDre.exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq A B h.le
      htt' h' hss' hu
    exact ⟨u', hu'⟩
  rw [sobolevCanonicalDetLineOrientation_def, sobolevCanonicalDetLineOrientation_def]
  refine .trans ?_ (congrArg Module.Ray.detLineSign
    (IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation
      (E := A.sobolevSpace s) (F := B.sobolevSpace t) (E' := A.sobolevSpace s')
      (F' := B.sobolevSpace t') (i := A.inclusion hss')
      (j := (B.inclusion htt' : B.sobolevSpace t' →ₗ[ℝ] B.sobolevSpace t))
      _ _ _
      (A.isComplexLinearMap_sobolevDifferentialOperatorCLM B hJ hJ' hD₁ hD₁J h'.le)
      (hD₁e.isFredholm_sobolevDifferentialOperatorCLM A B h')
      (A.isCompactOperator_sobolevDifferentialOperatorCLM_sub B hD₁ hD hsub h'.le h'.le
        (by rw [← h']; gcongr)) hDF
      (fun u ↦ ?_) (fun u ↦ ?_) (A.inclusion_injective hss') (B.inclusion_injective htt')
      (B.denseRange_inclusion _ htt') (fun r _ ↦ hreg r) (fun u ↦ ?_) (fun w ↦ ?_)))
  · exact (ContinuousLinearMap.IsFredholm.detLineSign_map_detLineEquivOfRegularity ..).symm
  · simp
  · simp
  · rw [A.sobolevSpaceComplexStructure_apply hJ (by simp),
      A.sobolevSpaceComplexStructure_apply hJ (by simp)]
    simp
  · rw [B.sobolevSpaceComplexStructure_apply hJ' (by simp),
      B.sobolevSpaceComplexStructure_apply hJ' (by simp)]
    simp

/-! ### The sign on Sobolev spaces -/

/-- **The sign of the canonical orientation does not depend on the Sobolev spaces**: for all square
chart partitions and every real `t`, the canonical orientation of the determinant line of
`D : H^(t + m)(V) → H^t(W)` has the canonical sign of `D`. -/
theorem detLineSign_sobolevCanonicalDetLineOrientation :
    (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h).detLineSign =
      hD₁e.canonicalSign hJ hJ' hD₁J hD hsub hk := by
  refine .trans ?_ (hD₁e.detLineSign_sobolevCanonicalDetLineOrientation_eq_of_conj A B hJ hJ' hD₁J
    hD hsub hk (zero_add (m : ℝ)) _ _ hD₁e hJ hJ' hD₁J hD hsub hk (.refl _ _) (.refl _ _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl).symm
  rcases le_total t 0 with ht | ht
  · exact (hD₁e.detLineSign_sobolevCanonicalDetLineOrientation_eq_of_le A B hJ hJ' hD₁J hD hsub hk
      h _ ht).symm
  · exact hD₁e.detLineSign_sobolevCanonicalDetLineOrientation_eq_of_le A B hJ hJ' hD₁J hD hsub hk
      _ h ht

/-- **The canonical sign vanishes exactly at degenerate operators**, those which are not bijective
on smooth sections. -/
theorem canonicalSign_eq_zero_iff :
    hD₁e.canonicalSign hJ hJ' hD₁J hD hsub hk = 0 ↔ ¬ Function.Bijective D := by
  obtain ⟨hD₁₀, hDe⟩ := hD₁e.exists_isSectionElliptic_add_smul_sub hD hsub hk 1
  have hDe' : IsSectionElliptic ⟨D, hD⟩ := by
    convert hDe using 2
    rw [one_smul, add_sub_cancel]
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := F →L[ℝ] ℝ)
    (V := fun x ↦ V x →L[ℝ] DensityBundle I₀ M x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀) (F := G →L[ℝ] ℝ)
    (V := fun x ↦ W x →L[ℝ] DensityBundle I₀ M x)
  rw [← hD₁e.detLineSign_sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk
    (zero_add (m : ℝ)), Module.Ray.detLineSign_eq_zero_iff]
  exact not_congr (hDe'.bijective_sobolevDifferentialOperatorCLM_iff A B (zero_add (m : ℝ)))

/-- **The canonical sign is `1` along an invertible segment**: if every operator `D₁ + r (D - D₁)`,
`0 ≤ r ≤ 1`, is bijective on smooth sections, the canonical sign of `D` is `1`. -/
theorem canonicalSign_eq_one_of_forall_bijective
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, Function.Bijective (D₁ + r • (D - D₁))) :
    hD₁e.canonicalSign hJ hJ' hD₁J hD hsub hk = 1 := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := F →L[ℝ] ℝ)
    (V := fun x ↦ V x →L[ℝ] DensityBundle I₀ M x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀) (F := G →L[ℝ] ℝ)
    (V := fun x ↦ W x →L[ℝ] DensityBundle I₀ M x)
  rw [← hD₁e.detLineSign_sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk
    (zero_add (m : ℝ))]
  exact hD₁e.detLineSign_sobolevCanonicalDetLineOrientation_of_forall_bijective A B hJ hJ' hD₁J hD
    hsub hk _ hb

/-- **A bijective complex-linear operator has canonical sign `1`.** -/
theorem canonicalSign_self_eq_one_of_bijective
    (hsub : D₁ - D₁ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hb : Function.Bijective D₁) :
    hD₁e.canonicalSign hJ hJ' hD₁J hD₁ hsub hk = 1 :=
  hD₁e.canonicalSign_eq_one_of_forall_bijective hJ hJ' hD₁J hD₁ hsub hk fun r _ ↦ by
    simpa using hb

/-- **The canonical sign does not depend on the complex-linear reference operator**: two elliptic
operators which are complex linear for the same almost complex structures `J` and `J'`, and which
differ from `D` in lower order, give the same sign. -/
theorem canonicalSign_congr {D₂ : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯}
    {hD₂ : D₂ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m}
    (hD₂e : IsSectionElliptic ⟨D₂, hD₂⟩) (hD₂J : IsComplexLinearMap J J' D₂) {k' : ℕ}
    (hsub' : D - D₂ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k')
    (hk' : k' < m) :
    hD₁e.canonicalSign hJ hJ' hD₁J hD hsub hk = hD₂e.canonicalSign hJ hJ' hD₂J hD hsub' hk' := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := F →L[ℝ] ℝ)
    (V := fun x ↦ V x →L[ℝ] DensityBundle I₀ M x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀) (F := G →L[ℝ] ℝ)
    (V := fun x ↦ W x →L[ℝ] DensityBundle I₀ M x)
  rw [← hD₁e.detLineSign_sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk
      (zero_add (m : ℝ)),
    ← hD₂e.detLineSign_sobolevCanonicalDetLineOrientation A B hJ hJ' hD₂J hD hsub' hk'
      (zero_add (m : ℝ)),
    hD₁e.sobolevCanonicalDetLineOrientation_congr A B hJ hJ' hD₁J hD hsub hk _ hD₂e hD₂J hsub' hk']

end IsSectionElliptic

end TauCeti
