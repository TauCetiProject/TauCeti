/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.HodgeDecomposition

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The Hodge Laplacian on `L²` forms

On an oriented Riemannian manifold `M` of dimension `m = k + 2 + l`, this file realizes the Hodge
Laplacian `Δ = d d* + d* d` of `(k + 1)`-forms as a partial linear map
`TauCeti.L2Form.hodgeLaplacian o hkl` on the space `L²Ωᵏ⁺¹(M)` of square-integrable forms. It is the
Laplacian `LinearPMap.hodgeLaplacian` of the Hilbert complex formed by the exterior derivative of
compactly supported smooth `k`-forms and the weak exterior derivative of `(k + 1)`-forms, whose
harmonic space is `TauCeti.L2Form.harmonicSpace o hkl`. Explicitly
(`TauCeti.L2Form.hodgeLaplacian_def`),

`Δ = (d*_w)† d*_w + (d_w)† d_w`

with `d_w` the weak exterior derivative and `d*_w` the weak codifferential; their adjoints are the
closures of `d` and of `d*` on compactly supported smooth forms. Its domain consists of the
`L²` forms `ω` with `d*_w ω` in the domain of the closure of `d` and `d_w ω` in the domain of the
closure of `d*` (`TauCeti.L2Form.mem_hodgeLaplacian_domain`).

On an oriented boundaryless manifold:

* `Δ` is self-adjoint (`TauCeti.L2Form.isSelfAdjoint_hodgeLaplacian`) and nonnegative
  (`TauCeti.L2Form.inner_hodgeLaplacian_self_nonneg`), so `-1` lies in its resolvent set
  (`TauCeti.L2Form.neg_one_mem_continuousResolventSet_hodgeLaplacian`);
* its kernel is the `L²` harmonic space of weakly closed and weakly coclosed forms
  (`TauCeti.L2Form.ker_hodgeLaplacian`);
* it extends the Hodge Laplacian `d*d + dd*` of compactly supported smooth forms
  (`TauCeti.L2Form.toL2Form_mem_graph_hodgeLaplacian`, `TauCeti.L2Form.hodgeLaplacian_toL2Form`).

On a compact manifold every smooth form is compactly supported, so `Δ` extends the Hodge Laplacian
of all smooth `(k + 1)`-forms. That its domain consists of the forms of Sobolev class `H²`, and
that its resolvent is compact, are statements of elliptic regularity which are not proved here.
As for the harmonic space, degrees `0` and `m` are not covered by `TauCeti.L2Form.hodgeLaplacian`;
both are treated below.

In degree `0`, in positive dimension `m = l + 1`, the Hodge Laplacian of smooth functions is
`Δ = d* d`. Its `L²` realization is `(d_w)† d_w`, for the weak exterior derivative `d_w` of
functions, whose adjoint is the closure of `d*`. On an oriented boundaryless manifold it is
self-adjoint (`TauCeti.L2Form.isSelfAdjoint_adjointComp_weakExtDeriv`), its kernel consists of the
weakly closed forms (`TauCeti.L2Form.ker_adjointComp_weakExtDeriv`), and it extends `d* d` on
compactly supported smooth forms (`TauCeti.L2Form.toL2Form_mem_graph_adjointComp_weakExtDeriv`).
These statements hold in every degree, for the operator `(d_w)† d_w`; in degree `0` the last one
says that it extends the Hodge Laplacian of compactly supported smooth functions
(`TauCeti.L2Form.toL2Form_mem_graph_adjointComp_weakExtDeriv_zero`).

In the top degree `m = k + 1` there are no `(k + 2)`-forms, and the Hodge Laplacian of smooth top
forms is `Δ = d d*`. Its `L²` realization is `(d*_w)† d*_w`, for the weak codifferential `d*_w` of
`(k + 1)`-forms, whose adjoint is the closure of `d`. On an oriented boundaryless manifold it is
self-adjoint (`TauCeti.L2Form.isSelfAdjoint_adjointComp_weakCodifferential`), its kernel consists
of the weakly coclosed forms (`TauCeti.L2Form.ker_adjointComp_weakCodifferential`), and it extends
`d d*` on compactly supported smooth forms
(`TauCeti.L2Form.toL2Form_mem_graph_adjointComp_weakCodifferential`). These statements hold in
every degree, for the operator `(d*_w)† d*_w`; in the top degree the last one says that it extends
the Hodge Laplacian of compactly supported smooth top forms
(`TauCeti.L2Form.toL2Form_mem_graph_adjointComp_weakCodifferential_top`).

## Main definitions

* `TauCeti.L2Form.hodgeLaplacian`: the Hodge Laplacian on `L²Ωᵏ⁺¹(M)`.

## References

* M. P. Gaffney, *Hilbert space methods in the theory of harmonic integrals*, Trans. Amer. Math.
  Soc. 78 (1955), 426–444.
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §2.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace LinearPMap

namespace TauCeti

namespace L2Form

open compactlySupportedForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacian :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- The **Hodge Laplacian on `L²` forms** of an oriented Riemannian manifold of dimension
`m = k + 2 + l`: the Laplacian `d d* + d* d` on `L²Ωᵏ⁺¹(M)` of the Hilbert complex formed by the
exterior derivative of compactly supported smooth `k`-forms and the weak exterior derivative of
`(k + 1)`-forms. Its first term is the closure of `d` composed with the weak codifferential, and
its second term the closure of `d*` composed with the weak exterior derivative. -/
def hodgeLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m) :
    L2Form I M (k + 1) →ₗ.[ℝ] L2Form I M (k + 1) :=
  LinearPMap.hodgeLaplacian (toL2Operator (compactlySupportedForms.mextDerivₗ I M k))
    (weakExtDeriv o hkl)

/-- The Hodge Laplacian on `L²` forms is `(d*_w)† d*_w + (d_w)† d_w`, for the weak codifferential
`d*_w` and the weak exterior derivative `d_w`. -/
theorem hodgeLaplacian_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m) :
    hodgeLaplacian o hkl =
      (weakCodifferential I M k).adjointComp + (weakExtDeriv o hkl).adjointComp := by
  rw [hodgeLaplacian, LinearPMap.hodgeLaplacian_def, weakCodifferential_def]

/-- An `L²` form `u` lies in the domain of the Hodge Laplacian exactly when `u` lies in the domains
of the weak codifferential `d*_w` and of the weak exterior derivative `d_w`, with `d*_w u` in the
domain of `(d*_w)†` and `d_w u` in the domain of `(d_w)†`. -/
theorem mem_hodgeLaplacian_domain (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m)
    {u : L2Form I M (k + 1)} :
    u ∈ (hodgeLaplacian o hkl).domain ↔
      (∃ h₀ : u ∈ (weakCodifferential I M k).domain,
          weakCodifferential I M k ⟨u, h₀⟩ ∈ (weakCodifferential I M k)†.domain) ∧
        ∃ h₁ : u ∈ (weakExtDeriv o hkl).domain,
          weakExtDeriv o hkl ⟨u, h₁⟩ ∈ (weakExtDeriv o hkl)†.domain := by
  rw [hodgeLaplacian, LinearPMap.mem_hodgeLaplacian_domain, weakCodifferential_def]

variable [T2Space M] [BoundarylessManifold I M]

/-- **The Hodge Laplacian on `L²` forms is self-adjoint** on an oriented boundaryless Riemannian
manifold. -/
theorem isSelfAdjoint_hodgeLaplacian (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l = m) : IsSelfAdjoint (hodgeLaplacian o hkl) :=
  LinearPMap.isSelfAdjoint_hodgeLaplacian (dense_domain_toL2Operator _)
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)

/-- **The Hodge Laplacian on `L²` forms is nonnegative** on an oriented boundaryless Riemannian
manifold: `0 ≤ ⟪Δu, u⟫`. -/
theorem inner_hodgeLaplacian_self_nonneg (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l = m) (u : (hodgeLaplacian o hkl).domain) :
    0 ≤ ⟪hodgeLaplacian o hkl u, (u : L2Form I M (k + 1))⟫_ℝ := by
  have h := LinearPMap.re_inner_hodgeLaplacian_self
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega))
    (dense_domain_weakExtDeriv o hkl) u
  rw [RCLike.re_to_real] at h
  exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_eq h.symm

/-- **`1 + Δ` is invertible**: since the Hodge Laplacian on `L²` forms is self-adjoint and
nonnegative, `-1` lies in its resolvent set, on an oriented boundaryless Riemannian manifold. -/
theorem neg_one_mem_continuousResolventSet_hodgeLaplacian (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l = m) : (-1 : ℝ) ∈ (hodgeLaplacian o hkl).continuousResolventSet :=
  LinearPMap.neg_one_mem_continuousResolventSet_hodgeLaplacian (dense_domain_toL2Operator _)
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega)) (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl) (range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv o hkl)

/-- **The kernel of the Hodge Laplacian on `L²` forms is the `L²` harmonic space** of weakly
closed and weakly coclosed forms, on an oriented boundaryless Riemannian manifold. -/
theorem ker_hodgeLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m) :
    (hodgeLaplacian o hkl).ker = harmonicSpace o hkl := by
  rw [harmonicSpace_def, weakCodifferential_def, ← LinearPMap.harmonicSpace_def]
  exact LinearPMap.ker_hodgeLaplacian
    (isClosable_toL2Operator_mextDerivₗ o (l := l + 1) (by omega))
    (dense_domain_weakExtDeriv o hkl)

/-- On an oriented boundaryless Riemannian manifold, the Hodge Laplacian on `L²` forms extends the
Hodge Laplacian of compactly supported smooth forms: `(α, Δα)` lies on its graph. -/
theorem toL2Form_mem_graph_hodgeLaplacian (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l = m) {l' : ℕ} (hkl' : k + 1 + l' = m)
    (α : compactlySupportedForms I M (k + 1)) :
    (toL2Form I M (k + 1) α, toL2Form I M (k + 1) (compactlySupportedForms.hodgeLaplacian o hkl' α))
      ∈ (hodgeLaplacian o hkl).graph := by
  obtain rfl : l' = l + 1 := by omega
  rw [hodgeLaplacian_def, weakCodifferential_def, weakExtDeriv_def,
    LinearPMap.mem_graph_add_iff]
  -- The two summands send `α` to `dd*α` and `d*dα`, as `L²` forms.
  refine ⟨_, _, toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
      (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl') α,
    toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
      (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α, ?_⟩
  rw [← map_add]
  congr 1
  ext1
  simp only [compactlySupportedForms.coe_hodgeLaplacian,
    SmoothForm.hodgeLaplacian_add_one_add_one o hkl' hkl, Submodule.coe_add, coe_mextDerivₗ,
    coe_codifferential]
  exact add_comm _ _

/-- On an oriented boundaryless Riemannian manifold, the class of a compactly supported smooth
`(k + 1)`-form lies in the domain of the Hodge Laplacian on `L²` forms. -/
theorem toL2Form_mem_domain_hodgeLaplacian (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l = m) (α : compactlySupportedForms I M (k + 1)) :
    toL2Form I M (k + 1) α ∈ (hodgeLaplacian o hkl).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (toL2Form_mem_graph_hodgeLaplacian o hkl (l' := l + 1) (by omega) α)

/-- On an oriented boundaryless Riemannian manifold, the Hodge Laplacian on `L²` forms of the class
of a compactly supported smooth `(k + 1)`-form `α` is the class of `Δα = d*dα + dd*α`. -/
@[simp]
theorem hodgeLaplacian_toL2Form (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m)
    (α : compactlySupportedForms I M (k + 1))
    (h : toL2Form I M (k + 1) α ∈ (hodgeLaplacian o hkl).domain) :
    hodgeLaplacian o hkl ⟨toL2Form I M (k + 1) α, h⟩ =
      toL2Form I M (k + 1)
        (compactlySupportedForms.hodgeLaplacian o (by omega : k + 1 + (l + 1) = m) α) :=
  ((LinearPMap.image_iff h).2 (toL2Form_mem_graph_hodgeLaplacian o hkl _ α)).symm

/-! ### Degree zero -/

/-- **`(d_w)† d_w` is self-adjoint** on an oriented boundaryless Riemannian manifold, for the weak
exterior derivative `d_w` of `k`-forms. In degree `0` it is the Hodge Laplacian `d* d` on `L²`
functions. -/
theorem isSelfAdjoint_adjointComp_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : IsSelfAdjoint (weakExtDeriv o hkl).adjointComp :=
  LinearPMap.isSelfAdjoint_adjointComp _ (isClosed_weakExtDeriv o hkl)
    (dense_domain_weakExtDeriv o hkl)

/-- **The kernel of `(d_w)† d_w` consists of the weakly closed forms**, on an oriented boundaryless
Riemannian manifold. In degree `0` these are the `L²` harmonic functions. -/
theorem ker_adjointComp_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : (weakExtDeriv o hkl).adjointComp.ker = (weakExtDeriv o hkl).ker :=
  LinearPMap.ker_adjointComp (dense_domain_weakExtDeriv o hkl)

/-- On an oriented boundaryless Riemannian manifold, `(d_w)† d_w` extends `d* d` on compactly
supported smooth `k`-forms: `(α, d*dα)` lies on its graph. -/
theorem toL2Form_mem_graph_adjointComp_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    (toL2Form I M k α,
      toL2Form I M k (codifferential o hkl (compactlySupportedForms.mextDerivₗ I M k α))) ∈
      (weakExtDeriv o hkl).adjointComp.graph := by
  rw [weakExtDeriv_def]
  exact toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α

/-- On an oriented boundaryless Riemannian manifold of dimension `m = l + 1`, the Hodge Laplacian
`(d_w)† d_w` on `L²` functions extends the Hodge Laplacian `d* d` of compactly supported smooth
functions: `(f, Δf)` lies on its graph. -/
theorem toL2Form_mem_graph_adjointComp_weakExtDeriv_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + 1 + l = m) (hl' : 0 + (l + 1) = m) (f : compactlySupportedForms I M 0) :
    (toL2Form I M 0 f, toL2Form I M 0 (compactlySupportedForms.hodgeLaplacian o hl' f)) ∈
      (weakExtDeriv o hl).adjointComp.graph := by
  have h : compactlySupportedForms.hodgeLaplacian o hl' f =
      codifferential o hl (compactlySupportedForms.mextDerivₗ I M 0 f) :=
    Subtype.ext (by simp [SmoothForm.hodgeLaplacian_zero_add_one o hl' hl])
  rw [h]
  exact toL2Form_mem_graph_adjointComp_weakExtDeriv o hl f

/-! ### The top degree -/

/-- **`(d*_w)† d*_w` is self-adjoint** on an oriented boundaryless Riemannian manifold, for the weak
codifferential `d*_w` of `(k + 1)`-forms. In the top degree `m = k + 1` it is the Hodge Laplacian
`d d*` on `L²` forms. -/
theorem isSelfAdjoint_adjointComp_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : IsSelfAdjoint (weakCodifferential I M k).adjointComp :=
  LinearPMap.isSelfAdjoint_adjointComp _ isClosed_weakCodifferential
    (dense_domain_weakCodifferential o hkl)

/-- **The kernel of `(d*_w)† d*_w` consists of the weakly coclosed forms**, on an oriented
boundaryless Riemannian manifold. In the top degree these are the `L²` harmonic forms. -/
theorem ker_adjointComp_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    (weakCodifferential I M k).adjointComp.ker = (weakCodifferential I M k).ker :=
  LinearPMap.ker_adjointComp (dense_domain_weakCodifferential o hkl)

/-- On an oriented boundaryless Riemannian manifold, `(d*_w)† d*_w` extends `d d*` on compactly
supported smooth `(k + 1)`-forms: `(α, dd*α)` lies on its graph. -/
theorem toL2Form_mem_graph_adjointComp_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : compactlySupportedForms I M (k + 1)) :
    (toL2Form I M (k + 1) α,
      toL2Form I M (k + 1) (compactlySupportedForms.mextDerivₗ I M k (codifferential o hkl α))) ∈
      (weakCodifferential I M k).adjointComp.graph := by
  rw [weakCodifferential_def]
  exact toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl) α

/-- On an oriented boundaryless Riemannian manifold of dimension `m = k + 1`, the Hodge Laplacian
`(d*_w)† d*_w` on `L²` top forms extends the Hodge Laplacian `d d*` of compactly supported smooth
top forms: `(α, Δα)` lies on its graph. -/
theorem toL2Form_mem_graph_adjointComp_weakCodifferential_top
    (o : Manifold.Orientation I M (Fin m)) (hk : k + 1 + 0 = m)
    (α : compactlySupportedForms I M (k + 1)) :
    (toL2Form I M (k + 1) α, toL2Form I M (k + 1) (compactlySupportedForms.hodgeLaplacian o hk α))
      ∈ (weakCodifferential I M k).adjointComp.graph := by
  have h : compactlySupportedForms.hodgeLaplacian o hk α =
      compactlySupportedForms.mextDerivₗ I M k (codifferential o hk α) :=
    Subtype.ext (by simp [SmoothForm.hodgeLaplacian_add_one_zero o hk])
  rw [h]
  exact toL2Form_mem_graph_adjointComp_weakCodifferential o hk α

end L2Form

end TauCeti
