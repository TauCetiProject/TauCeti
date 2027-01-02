/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic

/-!
# The canonical orientation of an elliptic operator with complex-linear leading part

Let `V` and `W` be smooth real vector bundles over a closed manifold `M`, with almost complex
structures `J` and `J'` of order zero on their smooth sections. Let `D₁ : Γ(V) → Γ(W)` be an
elliptic operator of order at most `m` intertwining `J` and `J'`, and let `D` differ from `D₁` by an
operator of order less than `m`. On Sobolev spaces `D : H^(t + m)(V) → H^t(W)` is then a compact
perturbation of the complex-linear Fredholm operator `D₁`, and its determinant line carries the
canonical orientation: the complex orientation of `D₁` transported along `D₁ + r (D - D₁)`,
`0 ≤ r ≤ 1` (`TauCeti.IsSectionElliptic.sobolevCanonicalDetLineOrientation`). It does not depend on
the choice of `D₁`
(`TauCeti.IsSectionElliptic.sobolevCanonicalDetLineOrientation_congr`).

The determinant sign of this orientation is `1` as soon as every operator `D₁ + r (D - D₁)`,
`0 ≤ r ≤ 1`, is bijective on smooth sections
(`TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_of_forall_bijective`).
When the index is zero, injectivity on smooth sections is enough
(`TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_of_forall_injective`).
This reduces the computation of the sign with which a nondegenerate solution of an elliptic equation
is counted to a vanishing theorem along a segment of operators on smooth sections.

## Main definitions

* `TauCeti.IsSectionElliptic.sobolevCanonicalDetLineOrientation`: the canonical orientation of the
  determinant line of `D : H^(t + m)(V) → H^t(W)`.

## Main results

* `TauCeti.IsSectionElliptic.sobolevCanonicalDetLineOrientation_congr`: independence of the
  complex-linear reference operator.
* `TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_of_forall_bijective`,
  `TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_of_forall_injective`:
  the sign is `1` along an invertible segment.
* `TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_eq_of_forall_bijective`:
  the sign is constant along segments of invertible operators with the same complex-linear leading
  part.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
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

/-- **The canonical orientation of an elliptic operator with complex-linear leading part.** Let `D₁`
be an elliptic operator of order at most `m` which intertwines almost complex structures `J` and
`J'` of order zero, and let `D - D₁` have order less than `m`. The determinant line of
`D : H^(t + m)(V) → H^t(W)` is oriented by the complex orientation of `D₁`, transported along the
segment of Fredholm operators from `D₁` to `D`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). -/
def sobolevCanonicalDetLineOrientation :
    ContinuousLinearMap.DetLineOrientation (E := A.sobolevSpace s) (F := B.sobolevSpace t)
      (A.sobolevDifferentialOperatorCLM B hD h.le) :=
  IsComplexLinearMap.canonicalDetLineOrientation (E := A.sobolevSpace s) (F := B.sobolevSpace t)
    (A.isComplexLinearMap_sobolevDifferentialOperatorCLM B hJ hJ' hD₁ hD₁J h.le)
    (hD₁e.isFredholm_sobolevDifferentialOperatorCLM A B h)
    (A.isCompactOperator_sobolevDifferentialOperatorCLM_sub B hD₁ hD hsub h.le h.le
      (by rw [← h]; gcongr))

/-- The defining formula of `TauCeti.IsSectionElliptic.sobolevCanonicalDetLineOrientation`: it is
`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation` for the extension of `D` to Sobolev spaces,
as a compact perturbation of the extension of `D₁`. -/
theorem sobolevCanonicalDetLineOrientation_def :
    hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h =
      IsComplexLinearMap.canonicalDetLineOrientation (E := A.sobolevSpace s) (F := B.sobolevSpace t)
        (A.isComplexLinearMap_sobolevDifferentialOperatorCLM B hJ hJ' hD₁ hD₁J h.le)
        (hD₁e.isFredholm_sobolevDifferentialOperatorCLM A B h)
        (A.isCompactOperator_sobolevDifferentialOperatorCLM_sub B hD₁ hD hsub h.le h.le
          (by rw [← h]; gcongr)) :=
  (rfl)

/-- **The canonical orientation does not depend on the complex-linear reference operator.** -/
theorem sobolevCanonicalDetLineOrientation_congr
    {D₂ : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯}
    {hD₂ : D₂ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m}
    (hD₂e : IsSectionElliptic ⟨D₂, hD₂⟩) (hD₂J : IsComplexLinearMap J J' D₂) {k' : ℕ}
    (hsub' : D - D₂ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k')
    (hk' : k' < m) :
    hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h =
      hD₂e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₂J hD hsub' hk' h :=
  IsComplexLinearMap.canonicalDetLineOrientation_congr
    (E := A.sobolevSpace s) (F := B.sobolevSpace t)
    (A.continuous_sobolevSpaceComplexStructure hJ s) _ _ _ _ _ _

/-- **The sign of the canonical orientation is constant along invertible segments.** Let `D` and
`D'` differ from the complex-linear reference operator `D₁` in lower order. If on the Sobolev spaces
`H^(t + m)(V) → H^t(W)` every operator `D + r (D' - D)`, `0 ≤ r ≤ 1`, is bijective, then the
canonical orientations of the determinant lines of `D` and `D'` have the same sign. -/
theorem detLineSign_sobolevCanonicalDetLineOrientation_eq_of_forall_bijective
    {D' : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯}
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m) {k' : ℕ}
    (hsub' : D' - D₁ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k')
    (hk' : k' < m)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, Function.Bijective (A.sobolevDifferentialOperatorCLM B hD h.le +
      r • (A.sobolevDifferentialOperatorCLM B hD' h.le -
        A.sobolevDifferentialOperatorCLM B hD h.le))) :
    (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD' hsub' hk' h).detLineSign =
      (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h).detLineSign := by
  rw [sobolevCanonicalDetLineOrientation_def, sobolevCanonicalDetLineOrientation_def]
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective
    (E := A.sobolevSpace s) (F := B.sobolevSpace t)
    (A.continuous_sobolevSpaceComplexStructure hJ s) _ _ _ _ hb

/-- **The canonical orientation along an invertible segment.** If every operator `D₁ + r (D - D₁)`,
`0 ≤ r ≤ 1`, is bijective on smooth sections, the canonical orientation of the determinant line of
`D : H^(t + m)(V) → H^t(W)` is the one given by bijectivity: its sign is `1`. -/
theorem detLineSign_sobolevCanonicalDetLineOrientation_of_forall_bijective
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, Function.Bijective (D₁ + r • (D - D₁))) :
    (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h).detLineSign = 1 := by
  refine IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective
    (E := A.sobolevSpace s) (F := B.sobolevSpace t) _ _ _ fun r hr ↦ ?_
  obtain ⟨hDr, hDre⟩ := hD₁e.exists_isSectionElliptic_add_smul_sub hsub hk r
  rw [← A.sobolevDifferentialOperatorCLM_add_smul_sub B r hD₁ hD hDr h.le h.le h.le]
  exact (hDre.bijective_sobolevDifferentialOperatorCLM_iff A B h).2 (hb r hr)

/-- **The canonical orientation along an injective segment of index zero.** If
`D : H^(t + m)(V) → H^t(W)` has index zero and every operator `D₁ + r (D - D₁)`, `0 ≤ r ≤ 1`, is
injective on smooth sections, then the sign of the canonical orientation of its determinant line is
`1`. -/
theorem detLineSign_sobolevCanonicalDetLineOrientation_of_forall_injective
    (h₀ : (A.sobolevDifferentialOperatorCLM B hD h.le).index = 0)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Function.Injective (D₁ + r • (D - D₁))) :
    (hD₁e.sobolevCanonicalDetLineOrientation A B hJ hJ' hD₁J hD hsub hk h).detLineSign = 1 := by
  refine hD₁e.detLineSign_sobolevCanonicalDetLineOrientation_of_forall_bijective A B hJ hJ' hD₁J hD
    hsub hk h fun r hr ↦ ?_
  obtain ⟨hDr, hDre⟩ := hD₁e.exists_isSectionElliptic_add_smul_sub hsub hk r
  have := (hDre.isFredholm_sobolevDifferentialOperatorCLM A B h).finite_coker
  refine (hDre.bijective_sobolevDifferentialOperatorCLM_iff A B h).1 <|
    ContinuousLinearMap.bijective_of_injective_of_index_eq_zero _
    ((hDre.injective_sobolevDifferentialOperatorCLM_iff A B h.le).2 (hi r hr)) ?_
  -- All these operators differ from `D₁`, hence from each other, in order at most `k`.
  rw [hD₁e.index_sobolevDifferentialOperatorCLM_eq_of_sub_mem A B hDr (k := k)
    (by simpa using Submodule.smul_mem _ r hsub) hk h,
    ← hD₁e.index_sobolevDifferentialOperatorCLM_eq_of_sub_mem A B hD hsub hk h, h₀]

end IsSectionElliptic

end TauCeti
