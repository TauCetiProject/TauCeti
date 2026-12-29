/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic

/-!
# Orienting elliptic operators which are complex linear to leading order

Let `V`, `W` be smooth real vector bundles over a closed manifold `M`. An almost complex structure
`J` on the real vector space `Γ(V)` which is a differential operator of order zero is a bundle map
`V → V` of square `-1`. It acts on every Sobolev space `H^s(V)`, again with square `-1`
(`TauCeti.SquareChartPartition.sobolevAlmostComplexStructure`), and a differential operator
`D₀ : Γ(V) → Γ(W)` which intertwines two such structures `J`, `J'` is complex linear on Sobolev
spaces (`TauCeti.SquareChartPartition.isComplexLinearMap_sobolevDifferentialOperatorCLM`).

Let `D₀` be elliptic of order `m` and complex linear, and let `D` differ from `D₀` by an operator of
order less than `m`. Then `D - D₀` is compact as an operator `H^(t + m)(V) → H^t(W)`, so
`D₀ + τ (D - D₀)`, `0 ≤ τ ≤ 1`, is a path of Fredholm operators. The complex orientation of the
determinant line of `D₀`, transported along this path, is an orientation of the determinant line of
`D` (`TauCeti.IsSectionElliptic.complexDetLineOrientation`). It does not depend on `D₀`
(`TauCeti.IsSectionElliptic.complexDetLineOrientation_congr`), only on `J` and `J'`. If `D` has
index zero and every operator of the path is injective on smooth sections, the sign of `D` with
respect to this orientation is `1`
(`TauCeti.IsSectionElliptic.detLineSign_complexDetLineOrientation_of_forall_injective`).

## Main definitions

* `TauCeti.SquareChartPartition.sobolevAlmostComplexStructure`: the action of an almost complex
  structure of order zero on a Sobolev space.
* `TauCeti.IsSectionElliptic.complexDetLineOrientation`: the orientation of the determinant line of
  an elliptic operator which differs from a complex-linear one by an operator of lower order.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix A.2 (determinant lines and their orientations).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic operators on a compact manifold).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The smooth sections of `V`. -/
local notation "Γ(V)" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯

/-- The smooth sections of `W`. -/
local notation "Γ(W)" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯

/-! ### Almost complex structures on Sobolev spaces -/

namespace SquareChartPartition

variable [SigmaCompactSpace M]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {J' : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  (hJ : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 0)
  (hJ' : J'.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ 0)

/-- **The almost complex structure on `H^s(V)`** of an almost complex structure on the smooth
sections of `V` which is a differential operator of order zero, that is, a bundle map. -/
def sobolevAlmostComplexStructure (s : ℝ) : AlmostComplexStructure (A.sobolevSpace s) where
  toLinearMap := A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp)
  square_neg := by
    have h : ⇑((A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp)).comp
        (A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp))) =
        ⇑(-ContinuousLinearMap.id ℝ (A.sobolevSpace s)) :=
      (A.denseRange_ofContMDiffSection s).equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) <| funext fun u ↦ by
          simp [J.apply_apply]
    exact LinearMap.ext fun u ↦ congrFun h u

/-- The almost complex structure on `H^s(V)` is the action of the operator `J` of order zero. -/
theorem sobolevAlmostComplexStructure_apply (s : ℝ) (u : A.sobolevSpace s) :
    A.sobolevAlmostComplexStructure hJ s u =
      A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp) u :=
  (rfl)

/-- On smooth sections the almost complex structure on `H^s(V)` is the given one. -/
@[simp]
theorem sobolevAlmostComplexStructure_ofContMDiffSection (s : ℝ) (u : Γ(V)) :
    A.sobolevAlmostComplexStructure hJ s (A.ofContMDiffSection s u) =
      A.ofContMDiffSection s (J u) := by
  simp [sobolevAlmostComplexStructure_apply]

/-- The almost complex structure on `H^s(V)` is continuous. -/
theorem continuous_sobolevAlmostComplexStructure (s : ℝ) :
    Continuous (A.sobolevAlmostComplexStructure hJ s) :=
  (A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp)).continuous

/-- **Complex-linear operators are complex linear on Sobolev spaces.** -/
theorem isComplexLinearMap_sobolevDifferentialOperatorCLM {D : Γ(V) →ₗ[ℝ] Γ(W)} {m : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) m)
    (hC : IsComplexLinearMap J J' D) {s t : ℝ} (h : t + m ≤ s) :
    IsComplexLinearMap (A.sobolevAlmostComplexStructure hJ s)
      (B.sobolevAlmostComplexStructure hJ' t)
      (A.sobolevDifferentialOperatorCLM B hD h : A.sobolevSpace s →ₗ[ℝ] B.sobolevSpace t) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 (congrFun ?_)
  refine (A.denseRange_ofContMDiffSection s).equalizer
    ((ContinuousLinearMap.continuous _).comp (A.continuous_sobolevAlmostComplexStructure hJ s))
    ((B.continuous_sobolevAlmostComplexStructure hJ' t).comp (ContinuousLinearMap.continuous _))
    (funext fun u ↦ ?_)
  simp [(isComplexLinearMap_iff_apply _ _ _).1 hC u]

end SquareChartPartition

/-! ### The orientation of the determinant line -/

namespace IsSectionElliptic

variable [CompactSpace M]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {J' : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  (hJ : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 0)
  (hJ' : J'.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ 0)
  {D₀ D₁ D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m k k' : ℕ}
  {hD₀ : D₀ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  {hD₁ : D₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m) {s t : ℝ}

/-- **The orientation of an elliptic operator which is complex linear to leading order.** Let `D₀`
be an elliptic operator of order at most `m`, complex linear for almost complex structures `J` and
`J'` of order zero, and let `D` differ from `D₀` by an operator of order `k < m`. This is the
complex orientation of the determinant line of `D₀ : H^(t + m)(V) → H^t(W)`, transported to that of
`D` along the segment `D₀ + τ (D - D₀)`, `0 ≤ τ ≤ 1`, of Fredholm operators. It depends on `D₀` only
through `J` and `J'`, by `complexDetLineOrientation_congr`. -/
def complexDetLineOrientation (hDe : IsSectionElliptic ⟨D₀, hD₀⟩) (hC : IsComplexLinearMap J J' D₀)
    (hsub : D - D₀ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) k) (hk : k < m)
    (h : t + m = s) :
    ContinuousLinearMap.DetLineOrientation (E := A.sobolevSpace s) (F := B.sobolevSpace t)
      (A.sobolevDifferentialOperatorCLM B hD h.le) :=
  IsComplexLinearMap.canonicalDetLineOrientation (E := A.sobolevSpace s) (F := B.sobolevSpace t)
    (A.isComplexLinearMap_sobolevDifferentialOperatorCLM B hJ hJ' hD₀ hC h.le)
    (hDe.isFredholm_sobolevDifferentialOperatorCLM A B h)
    (A.isCompactOperator_sobolevDifferentialOperatorCLM_sub B hD₀ hD hsub h.le h.le
      (by rw [← h]; gcongr))

/-- The defining formula of `TauCeti.IsSectionElliptic.complexDetLineOrientation`: it is the
canonical orientation of `D` as a compact perturbation of the complex-linear operator `D₀`. -/
theorem complexDetLineOrientation_def (hDe : IsSectionElliptic ⟨D₀, hD₀⟩)
    (hC : IsComplexLinearMap J J' D₀)
    (hsub : D - D₀ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) k) (hk : k < m)
    (h : t + m = s) :
    hDe.complexDetLineOrientation A B hJ hJ' hD hC hsub hk h =
      IsComplexLinearMap.canonicalDetLineOrientation (E := A.sobolevSpace s) (F := B.sobolevSpace t)
        (A.isComplexLinearMap_sobolevDifferentialOperatorCLM B hJ hJ' hD₀ hC h.le)
        (hDe.isFredholm_sobolevDifferentialOperatorCLM A B h)
        (A.isCompactOperator_sobolevDifferentialOperatorCLM_sub B hD₀ hD hsub h.le h.le
          (by rw [← h]; gcongr)) :=
  (rfl)

/-- **The orientation does not depend on the complex-linear operator**: two elliptic operators `D₀`,
`D₁` which are complex linear for the same almost complex structures, and which both differ from `D`
by operators of lower order, give the same orientation of the determinant line of `D`. -/
theorem complexDetLineOrientation_congr (hDe : IsSectionElliptic ⟨D₀, hD₀⟩)
    (hC : IsComplexLinearMap J J' D₀)
    (hsub : D - D₀ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) k) (hk : k < m)
    (hDe₁ : IsSectionElliptic ⟨D₁, hD₁⟩) (hC₁ : IsComplexLinearMap J J' D₁)
    (hsub₁ : D - D₁ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) k') (hk' : k' < m)
    (h : t + m = s) :
    hDe.complexDetLineOrientation A B hJ hJ' hD hC hsub hk h =
      hDe₁.complexDetLineOrientation A B hJ hJ' hD hC₁ hsub₁ hk' h :=
  IsComplexLinearMap.canonicalDetLineOrientation_congr
    (E := A.sobolevSpace s) (F := B.sobolevSpace t)
    (A.continuous_sobolevAlmostComplexStructure hJ s) _ _ _ _ _ _

/-- **An injective path from a complex-linear operator has sign one.** Let `D` have index zero, and
let every operator `D₀ + τ (D - D₀)`, `0 ≤ τ ≤ 1`, be injective on smooth sections. Then `D` is
invertible, and its sign for the orientation `complexDetLineOrientation` is `1`. -/
theorem detLineSign_complexDetLineOrientation_of_forall_injective
    (hDe : IsSectionElliptic ⟨D₀, hD₀⟩) (hC : IsComplexLinearMap J J' D₀)
    (hsub : D - D₀ ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) k) (hk : k < m)
    (h : t + m = s)
    (hindex : (A.sobolevDifferentialOperatorCLM B hD h.le).index = 0)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Function.Injective (D₀ + τ • (D - D₀))) :
    (hDe.complexDetLineOrientation A B hJ hJ' hD hC hsub hk h).detLineSign = 1 := by
  -- Every operator of the path is elliptic and has index zero.
  have hpath (τ : ℝ) : D₀ + τ • (D - D₀) ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) m :=
    add_mem hD₀ (Submodule.smul_mem _ τ (sub_mem hD hD₀))
  have hsubD (τ : ℝ) : D₀ + τ • (D - D₀) - D₀ ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γ(V) Γ(W) k := by
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ τ hsub
  have hindex₀ (τ : ℝ) : (A.sobolevDifferentialOperatorCLM B (hpath τ) h.le).index = 0 := by
    rw [hDe.index_sobolevDifferentialOperatorCLM_eq_of_sub_mem A B (hpath τ) (hsubD τ) hk h,
      ← hDe.index_sobolevDifferentialOperatorCLM_eq_of_sub_mem A B hD hsub hk h]
    exact hindex
  refine IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective
    (E := A.sobolevSpace s) (F := B.sobolevSpace t) _ _ _ fun τ hτ ↦ ?_
  have heq : A.sobolevDifferentialOperatorCLM B hD₀ h.le +
      τ • (A.sobolevDifferentialOperatorCLM B hD h.le -
        A.sobolevDifferentialOperatorCLM B hD₀ h.le) =
      A.sobolevDifferentialOperatorCLM B (hpath τ) h.le :=
    DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <| by
      ext1 u
      simp
  rw [heq]
  -- An injective Fredholm operator of index zero is bijective.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  have hell : IsSectionElliptic ⟨D₀ + τ • (D - D₀), hpath τ⟩ :=
    hDe.add (Q := ⟨τ • (D - D₀), Submodule.smul_mem _ τ (sub_mem hD hD₀)⟩)
      (Submodule.smul_mem _ τ (differentialOperators_mono (Nat.lt_succ_iff.1 hk) hsub))
  exact ((hell.isFredholm_sobolevDifferentialOperatorCLM A B h
    ).isInvertible_of_injective_of_index_eq_zero
      ((hell.injective_sobolevDifferentialOperatorCLM_iff A B h.le).2 (hinj τ hτ))
        (hindex₀ τ)).bijective

end IsSectionElliptic

end TauCeti
