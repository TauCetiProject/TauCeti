/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The Witten Laplacian on `L²` forms

Let `M` be an oriented Riemannian manifold of dimension `m`, `f` a smooth function on `M` and `t`
a real parameter. On smooth forms, Witten's deformation `d_t = e^{-t f} d e^{t f}` of the exterior
derivative and its formal adjoint `d_t^* = e^{t f} d^* e^{-t f}` give the Witten Laplacian
`Δ_t = d_t^* d_t + d_t d_t^*` (`TauCeti.wittenLaplacian`). This file realizes `Δ_t` as a
self-adjoint operator on the Hilbert space `L²Ωᵏ(M)` of square-integrable `k`-forms, in every
degree `k`, the operator whose spectrum is studied as `t → ∞`. The construction is that of the
Hodge Laplacian on `L²` forms (`TauCeti.L2Form.hodgeLaplacian`), with `d` and `d^*` replaced by
`d_t` and `d_t^*`.

As for `d` and `d^*`, the **weak** Witten operators are adjoints of the smooth operators on
compactly supported forms (`TauCeti.compactlySupportedForms.toL2Operator`):

* `TauCeti.L2Form.weakWittenCodifferential f t k`, the adjoint of `d_t` on compactly supported
  smooth `k`-forms: `d_t^* ω = η` weakly when `⟪η, α⟫ = ⟪ω, d_t α⟫` for every compactly
  supported smooth `k`-form `α`. It needs no orientation.
* `TauCeti.L2Form.weakWittenExtDeriv o f t hkl`, the adjoint of `d_t^*` on compactly supported
  smooth `(k + 1)`-forms: `d_t ω = η` weakly when `⟪η, β⟫ = ⟪ω, d_t^* β⟫` for every compactly
  supported smooth `(k + 1)`-form `β`. It does not depend on the orientation `o`
  (`TauCeti.L2Form.weakWittenExtDeriv_neg_orientation`).

They are closed, and on an oriented boundaryless manifold they are densely defined and extend
`d_t` and `d_t^*` on compactly supported smooth forms, since `d_t^*` is formally adjoint to `d_t`
there (`TauCeti.compactlySupportedForms.inner_toL2Form_wittenExtDerivₗ`). At `t = 0` they are the
weak codifferential and the weak exterior derivative.

The **Witten Laplacian on `L²` forms** `TauCeti.L2Form.wittenLaplacian o f t hkl`, on
`L²Ωᵏ(M)` with `k + l = m`, is

* `(d_{t,w})† d_{t,w}` in degree `0`, with `d_{t,w}` the weak Witten differential;
* `(d^*_{t,w})† d^*_{t,w}` in the top degree, with `d^*_{t,w}` the weak Witten codifferential, whose
  adjoint is the closure of `d_t` on compactly supported smooth forms;
* the sum `(d^*_{t,w})† d^*_{t,w} + (d_{t,w})† d_{t,w}` in between, which is the Laplacian
  `LinearPMap.hodgeLaplacian` of the Hilbert complex formed by `d_t` on compactly supported smooth
  forms and the weak Witten differential;
* zero on a zero-dimensional manifold;

each on its maximal domain. On an oriented boundaryless manifold:

* `Δ_t` is self-adjoint (`TauCeti.L2Form.isSelfAdjoint_wittenLaplacian`) and nonnegative
  (`TauCeti.L2Form.inner_wittenLaplacian_self_nonneg`), so `-1` lies in its resolvent set
  (`TauCeti.L2Form.neg_one_mem_continuousResolventSet_wittenLaplacian`);
* its kernel consists of the `L²` forms annihilated by the weak Witten differential and the weak
  Witten codifferential (`TauCeti.L2Form.ker_wittenLaplacian_add_one_add_one`, with
  `TauCeti.L2Form.ker_wittenLaplacian_zero_add_one` and
  `TauCeti.L2Form.ker_wittenLaplacian_add_one_zero` in degree `0` and the top degree);
* it extends the Witten Laplacian of compactly supported smooth forms
  (`TauCeti.L2Form.toL2Form_mem_graph_wittenLaplacian`, `TauCeti.L2Form.wittenLaplacian_toL2Form`),
  and its quadratic form there is `∫_M ⟨Δ_t α, α⟩ vol`
  (`TauCeti.L2Form.integralTopForm_inner_wittenLaplacian_eq_inner_toL2Form`);
* at `t = 0`, strictly between degree `0` and the top degree, it is the Hodge Laplacian on `L²`
  forms (`TauCeti.L2Form.wittenLaplacian_zero`), and in degree `0` and the top degree it is
  `(d_w)† d_w` and `(d*_w)† d*_w`
  (`TauCeti.L2Form.wittenLaplacian_zero_eq_adjointComp_weakExtDeriv`,
  `TauCeti.L2Form.wittenLaplacian_zero_eq_adjointComp_weakCodifferential`).

On a compact manifold every smooth form is compactly supported, so `Δ_t` extends the Witten
Laplacian of all smooth forms. Elliptic regularity for `Δ_t` is proved in
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Regularity`: its domain lies in
`H²_loc` (`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_wittenLaplacian`), and on a compact
manifold its resolvent is compact (`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`).

## Main definitions

* `TauCeti.L2Form.weakWittenCodifferential`: the weak Witten codifferential
  `L²Ωᵏ⁺¹(M) → L²Ωᵏ(M)`.
* `TauCeti.L2Form.weakWittenExtDeriv`: the weak Witten differential `L²Ωᵏ(M) → L²Ωᵏ⁺¹(M)`.
* `TauCeti.L2Form.wittenLaplacian`: the Witten Laplacian on `L²Ωᵏ(M)`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2 (the deformed differential `d_t`, its adjoint and the Laplacian
  `d_t d_t^* + d_t^* d_t`).
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (the Witten Laplacian as a self-adjoint operator on `L²` forms).
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §2.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace LinearPMap

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [IsManifold I ∞ M] {m k l : ℕ}

open compactlySupportedForms

/-! ### The weak Witten codifferential -/

namespace L2Form

section Codifferential

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **weak Witten codifferential** `L²Ωᵏ⁺¹(M) → L²Ωᵏ(M)` on a Riemannian manifold: the
adjoint of the Witten differential `d_t = e^{-t f} d e^{t f}` of compactly supported smooth
`k`-forms. An `L²` form `ω` has weak Witten codifferential `η` when `⟪η, α⟫ = ⟪ω, d_t α⟫` for
every compactly supported smooth `k`-form `α`. -/
def weakWittenCodifferential (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    L2Form I M (k + 1) →ₗ.[ℝ] L2Form I M k :=
  (toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k))†

/-- The weak Witten codifferential is the adjoint of the Witten differential of compactly
supported smooth forms. -/
theorem weakWittenCodifferential_def (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    weakWittenCodifferential f t k =
      (toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k))† :=
  (rfl)

/-- At `t = 0` the weak Witten codifferential is the weak codifferential. -/
@[simp]
theorem weakWittenCodifferential_zero (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    weakWittenCodifferential f 0 k = weakCodifferential I M k := by
  rw [weakWittenCodifferential_def, compactlySupportedForms.wittenExtDerivₗ_zero,
    weakCodifferential_def]

variable [T2Space M]

/-- The weak Witten codifferential is a closed operator. -/
theorem isClosed_weakWittenCodifferential (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    (weakWittenCodifferential f t k).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain_toL2Operator _)

/-- **The weak Witten codifferential**: `(ω, η)` lies on the graph of the weak Witten
codifferential exactly when `⟪η, α⟫ = ⟪ω, d_t α⟫` for every compactly supported smooth `k`-form
`α`. -/
theorem mem_graph_weakWittenCodifferential_iff (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    {u : L2Form I M (k + 1)} {v : L2Form I M k} :
    (u, v) ∈ (weakWittenCodifferential f t k).graph ↔ ∀ α : compactlySupportedForms I M k,
      ⟪v, toL2Form I M k α⟫_ℝ =
        ⟪u, toL2Form I M (k + 1) (compactlySupportedForms.wittenExtDerivₗ f t k α)⟫_ℝ :=
  mem_graph_adjoint_toL2Operator_iff _

/-- An `L²` form is annihilated by the weak Witten codifferential exactly when it is orthogonal to
the Witten differentials of all compactly supported smooth forms. -/
theorem ker_weakWittenCodifferential (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    (weakWittenCodifferential f t k).ker = (LinearMap.range
      (toL2Form I M (k + 1) ∘ₗ compactlySupportedForms.wittenExtDerivₗ f t k))ᗮ :=
  ker_adjoint_toL2Operator _

end Codifferential

end L2Form

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWitten :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-! ### The weak Witten differential -/

namespace L2Form

/-- The **weak Witten differential** `L²Ωᵏ(M) → L²Ωᵏ⁺¹(M)` on an oriented Riemannian manifold of
dimension `m = k + 1 + l`: the adjoint of the Witten codifferential `d_t^* = e^{t f} d^* e^{-t f}`
of compactly supported smooth `(k + 1)`-forms. An `L²` form `ω` has weak Witten differential `η`
when `⟪η, β⟫ = ⟪ω, d_t^* β⟫` for every compactly supported smooth `(k + 1)`-form `β`. -/
def weakWittenExtDeriv (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + l = m) : L2Form I M k →ₗ.[ℝ] L2Form I M (k + 1) :=
  (toL2Operator (compactlySupportedForms.wittenCodifferential o f t hkl))†

/-- The weak Witten differential is the adjoint of the Witten codifferential of compactly
supported smooth forms. -/
theorem weakWittenExtDeriv_def (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + l = m) :
    weakWittenExtDeriv o f t hkl =
      (toL2Operator (compactlySupportedForms.wittenCodifferential o f t hkl))† :=
  (rfl)

/-- At `t = 0` the weak Witten differential is the weak exterior derivative. -/
@[simp]
theorem weakWittenExtDeriv_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + 1 + l = m) : weakWittenExtDeriv o f 0 hkl = weakExtDeriv o hkl := by
  rw [weakWittenExtDeriv_def, compactlySupportedForms.wittenCodifferential_zero, weakExtDeriv_def]

/-- The weak Witten differential does not depend on the orientation. -/
@[simp]
theorem weakWittenExtDeriv_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    weakWittenExtDeriv (-o) f t hkl = weakWittenExtDeriv o f t hkl := by
  rw [weakWittenExtDeriv_def, compactlySupportedForms.wittenCodifferential_neg_orientation,
    weakWittenExtDeriv_def]

variable [T2Space M]

/-- The weak Witten differential is a closed operator. -/
theorem isClosed_weakWittenExtDeriv (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + l = m) : (weakWittenExtDeriv o f t hkl).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain_toL2Operator _)

/-- **The weak Witten differential**: `(ω, η)` lies on the graph of the weak Witten differential
exactly when `⟪η, β⟫ = ⟪ω, d_t^* β⟫` for every compactly supported smooth `(k + 1)`-form `β`. -/
theorem mem_graph_weakWittenExtDeriv_iff (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) {u : L2Form I M k}
    {v : L2Form I M (k + 1)} :
    (u, v) ∈ (weakWittenExtDeriv o f t hkl).graph ↔ ∀ β : compactlySupportedForms I M (k + 1),
      ⟪v, toL2Form I M (k + 1) β⟫_ℝ =
        ⟪u, toL2Form I M k (compactlySupportedForms.wittenCodifferential o f t hkl β)⟫_ℝ :=
  mem_graph_adjoint_toL2Operator_iff _

/-- An `L²` form is annihilated by the weak Witten differential exactly when it is orthogonal to
the Witten codifferentials of all compactly supported smooth forms. -/
theorem ker_weakWittenExtDeriv (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + l = m) :
    (weakWittenExtDeriv o f t hkl).ker = (LinearMap.range
      (toL2Form I M k ∘ₗ compactlySupportedForms.wittenCodifferential o f t hkl))ᗮ :=
  ker_adjoint_toL2Operator _

end L2Form

/-! ### Adjointness on compactly supported forms -/

namespace compactlySupportedForms

variable [BoundarylessManifold I M] [T2Space M]

/-- **The Witten codifferential is formally adjoint in `L²` to the Witten differential on
compactly supported smooth forms**: on an oriented boundaryless Riemannian manifold,
`⟪d_t α, β⟫ = ⟪α, d_t^* β⟫` in `L²` for compactly supported smooth forms `α` of degree `k` and
`β` of degree `k + 1`. -/
theorem inner_toL2Form_wittenExtDerivₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k)
    (β : compactlySupportedForms I M (k + 1)) :
    ⟪toL2Form I M (k + 1) (wittenExtDerivₗ f t k α), toL2Form I M (k + 1) β⟫_ℝ =
      ⟪toL2Form I M k α, toL2Form I M k (wittenCodifferential o f t hkl β)⟫_ℝ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rw [← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o,
    ← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o, coe_wittenExtDerivₗ,
    coe_wittenCodifferential]
  exact integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t hkl α β
    (.inl α.property)

/-- **The Witten codifferential is formally adjoint in `L²` to the Witten differential on a closed
manifold**: `⟪d_t α, β⟫ = ⟪α, d_t^* β⟫` in `L²` for all smooth forms `α` of degree `k` and `β` of
degree `k + 1`. -/
theorem inner_toL2Form_ofCompactSpace_wittenExtDerivₗ [CompactSpace M]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m)
    (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ (k + 1)) :
    ⟪toL2Form I M (k + 1) (ofCompactSpace I M (k + 1) (TauCeti.wittenExtDerivₗ f t k α)),
        toL2Form I M (k + 1) (ofCompactSpace I M (k + 1) β)⟫_ℝ =
      ⟪toL2Form I M k (ofCompactSpace I M k α),
        toL2Form I M k (ofCompactSpace I M k (TauCeti.wittenCodifferential o f t hkl β))⟫_ℝ := by
  have h := inner_toL2Form_wittenExtDerivₗ o f t hkl (ofCompactSpace I M k α)
    (ofCompactSpace I M (k + 1) β)
  convert h using 4 <;> exact Subtype.ext (by simp)

/-- On an oriented boundaryless manifold, the Witten codifferential of compactly supported smooth
forms is formally adjoint in `L²` to their Witten differential. -/
theorem isFormalAdjoint_toL2Operator_wittenExtDerivₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    (toL2Operator (wittenExtDerivₗ f t k)).IsFormalAdjoint
      (toL2Operator (wittenCodifferential o f t hkl)) :=
  isFormalAdjoint_toL2Operator _ (inner_toL2Form_wittenExtDerivₗ o f t hkl)

end compactlySupportedForms

namespace L2Form

variable [BoundarylessManifold I M] [T2Space M]

/-! ### The weak Witten operators extend the smooth ones -/

/-- On an oriented boundaryless manifold, the weak Witten differential extends the Witten
differential of compactly supported smooth forms. -/
theorem toL2Operator_wittenExtDerivₗ_le_weakWittenExtDeriv (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k) ≤ weakWittenExtDeriv o f t hkl :=
  toL2Operator_le_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm

/-- On an oriented boundaryless manifold, the weak Witten codifferential extends the Witten
codifferential of compactly supported smooth forms. -/
theorem toL2Operator_wittenCodifferential_le_weakWittenCodifferential
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.wittenCodifferential o f t hkl) ≤
      weakWittenCodifferential f t k :=
  toL2Operator_le_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl)

/-- On an oriented boundaryless manifold, the class of a compactly supported smooth form lies in
the domain of the weak Witten differential. -/
theorem toL2Form_mem_domain_weakWittenExtDeriv (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (weakWittenExtDeriv o f t hkl).domain :=
  toL2Form_mem_domain_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm α

/-- On an oriented boundaryless manifold, the class of a compactly supported smooth form lies in
the domain of the weak Witten codifferential. -/
theorem toL2Form_mem_domain_weakWittenCodifferential (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M (k + 1) β ∈ (weakWittenCodifferential f t k).domain :=
  toL2Form_mem_domain_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl) β

/-- On an oriented boundaryless manifold, the weak Witten differential of the class of a
compactly supported smooth form is the class of its Witten differential. -/
@[simp]
theorem weakWittenExtDeriv_toL2Form (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k)
    (h : toL2Form I M k α ∈ (weakWittenExtDeriv o f t hkl).domain) :
    weakWittenExtDeriv o f t hkl ⟨toL2Form I M k α, h⟩ =
      toL2Form I M (k + 1) (compactlySupportedForms.wittenExtDerivₗ f t k α) :=
  adjoint_toL2Operator_toL2Form (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm α h

/-- On an oriented boundaryless manifold, the weak Witten codifferential of the class of a
compactly supported smooth form is the class of its Witten codifferential. -/
theorem weakWittenCodifferential_toL2Form (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1))
    (h : toL2Form I M (k + 1) β ∈ (weakWittenCodifferential f t k).domain) :
    weakWittenCodifferential f t k ⟨toL2Form I M (k + 1) β, h⟩ =
      toL2Form I M k (compactlySupportedForms.wittenCodifferential o f t hkl β) :=
  adjoint_toL2Operator_toL2Form (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl) β h

/-- On an oriented boundaryless manifold, the weak Witten differential is densely defined. -/
theorem dense_domain_weakWittenExtDeriv (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + l = m) :
    Dense ((weakWittenExtDeriv o f t hkl).domain : Set (L2Form I M k)) :=
  dense_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm

/-- On an oriented boundaryless manifold, the weak Witten codifferential is densely defined. -/
theorem dense_domain_weakWittenCodifferential (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    Dense ((weakWittenCodifferential f t k).domain : Set (L2Form I M (k + 1))) :=
  dense_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl)

/-- On an oriented boundaryless manifold, the adjoint of the weak Witten codifferential extends
the Witten differential of compactly supported smooth forms. -/
theorem toL2Operator_wittenExtDerivₗ_le_adjoint_weakWittenCodifferential
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k) ≤
      (weakWittenCodifferential f t k)† :=
  toL2Operator_le_adjoint_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl)

/-- On an oriented boundaryless manifold, the adjoint of the weak Witten differential extends the
Witten codifferential of compactly supported smooth forms. -/
theorem toL2Operator_wittenCodifferential_le_adjoint_weakWittenExtDeriv
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.wittenCodifferential o f t hkl) ≤
      (weakWittenExtDeriv o f t hkl)† :=
  toL2Operator_le_adjoint_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm

/-- On an oriented boundaryless manifold, the Witten differential of compactly supported smooth
forms is closable as an operator on `L²` forms, since its adjoint, the weak Witten
codifferential, is densely defined. -/
theorem isClosable_toL2Operator_wittenExtDerivₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    (toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k)).IsClosable :=
  isClosable_toL2Operator (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl)

/-- On an oriented boundaryless manifold, a compactly supported smooth form is annihilated by the
weak Witten differential exactly when `d_t α = 0`. -/
@[simp]
theorem toL2Form_mem_ker_weakWittenExtDeriv_iff (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (weakWittenExtDeriv o f t hkl).ker ↔
      compactlySupportedForms.wittenExtDerivₗ f t k α = 0 :=
  toL2Form_mem_ker_adjoint_toL2Operator_iff
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm α

/-- On an oriented boundaryless manifold, a compactly supported smooth form is annihilated by the
weak Witten codifferential exactly when `d_t^* β = 0`. -/
theorem toL2Form_mem_ker_weakWittenCodifferential_iff (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M (k + 1) β ∈ (weakWittenCodifferential f t k).ker ↔
      compactlySupportedForms.wittenCodifferential o f t hkl β = 0 :=
  toL2Form_mem_ker_adjoint_toL2Operator_iff
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl) β

/-- **`d_t ∘ d_t = 0` weakly**: on an oriented boundaryless manifold, the weak Witten differential
vanishes on the Witten differentials of compactly supported smooth forms. -/
theorem range_toL2Operator_wittenExtDerivₗ_le_ker_weakWittenExtDeriv
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + 1 + l = m) :
    LinearMap.range (toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k)).toFun ≤
      (weakWittenExtDeriv o f t hkl).ker :=
  range_toL2Operator_le_ker_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm
    (compactlySupportedForms.wittenExtDerivₗ_comp_wittenExtDerivₗ f t k)

/-- On an oriented boundaryless manifold, `(d_{t,w})† d_{t,w}`, for the weak Witten differential
`d_{t,w}`, extends `d_t^* d_t` on compactly supported smooth forms. -/
theorem toL2Form_mem_graph_adjointComp_weakWittenExtDeriv (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    (toL2Form I M k α, toL2Form I M k (compactlySupportedForms.wittenCodifferential o f t hkl
      (compactlySupportedForms.wittenExtDerivₗ f t k α))) ∈
      (weakWittenExtDeriv o f t hkl).adjointComp.graph := by
  rw [weakWittenExtDeriv_def]
  exact toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl).symm α

/-- On an oriented boundaryless manifold, `(d^*_{t,w})† d^*_{t,w}`, for the weak Witten
codifferential `d^*_{t,w}`, extends `d_t d_t^*` on compactly supported smooth forms. -/
theorem toL2Form_mem_graph_adjointComp_weakWittenCodifferential
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m)
    (β : compactlySupportedForms I M (k + 1)) :
    (toL2Form I M (k + 1) β, toL2Form I M (k + 1) (compactlySupportedForms.wittenExtDerivₗ f t k
      (compactlySupportedForms.wittenCodifferential o f t hkl β))) ∈
      (weakWittenCodifferential f t k).adjointComp.graph := by
  rw [weakWittenCodifferential_def]
  exact toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_wittenExtDerivₗ o f t hkl) β

end L2Form

/-! ### The Witten Laplacian on `L²` forms -/

namespace L2Form

/-- The **Witten Laplacian on `L²` forms** of an oriented Riemannian manifold of dimension
`m = k + l`, on `L²Ωᵏ(M)`: `(d_{t,w})† d_{t,w}` in degree `0`, `(d^*_{t,w})† d^*_{t,w}` in the
top degree, and their sum `(d^*_{t,w})† d^*_{t,w} + (d_{t,w})† d_{t,w}` in between, for the weak
Witten differential `d_{t,w}` and the weak Witten codifferential `d^*_{t,w}`, each on its maximal
domain; on a zero-dimensional manifold it is zero. In between it is the Laplacian of the Hilbert
complex formed by the Witten differential of compactly supported smooth forms and the weak Witten
differential. On an oriented boundaryless manifold it is self-adjoint
(`TauCeti.L2Form.isSelfAdjoint_wittenLaplacian`) and extends the Witten Laplacian of compactly
supported smooth forms (`TauCeti.L2Form.toL2Form_mem_graph_wittenLaplacian`). -/
def wittenLaplacian (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    ∀ {k l : ℕ}, k + l = m → L2Form I M k →ₗ.[ℝ] L2Form I M k
  | 0, 0, _ => 0
  | 0, l + 1, hkl => (weakWittenExtDeriv o f t (show 0 + 1 + l = m by omega)).adjointComp
  | k + 1, 0, _ => (weakWittenCodifferential f t k).adjointComp
  | k + 1, l + 1, hkl =>
    LinearPMap.hodgeLaplacian (toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k))
      (weakWittenExtDeriv o f t (show k + 1 + 1 + l = m by omega))

/-- On a zero-dimensional manifold the Witten Laplacian on `L²` functions is zero. -/
@[simp]
theorem wittenLaplacian_zero_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : 0 + 0 = m) : wittenLaplacian o f t hkl = 0 :=
  (rfl)

/-- In positive dimension the Witten Laplacian on `L²` functions is `(d_{t,w})† d_{t,w}`. -/
theorem wittenLaplacian_zero_add_one (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : 0 + (l + 1) = m) :
    wittenLaplacian o f t hkl = (weakWittenExtDeriv o f t (by omega : 0 + 1 + l = m)).adjointComp :=
  (rfl)

/-- In the top degree the Witten Laplacian on `L²` forms is `(d^*_{t,w})† d^*_{t,w}`. -/
theorem wittenLaplacian_add_one_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + 0 = m) :
    wittenLaplacian o f t hkl = (weakWittenCodifferential f t k).adjointComp :=
  (rfl)

/-- Strictly between degree `0` and the top degree the Witten Laplacian on `L²` forms is the
Laplacian of the Hilbert complex formed by the Witten differential of compactly supported smooth
forms and the weak Witten differential. -/
theorem wittenLaplacian_add_one_add_one_eq_linearPMapHodgeLaplacian
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + (l + 1) = m) :
    wittenLaplacian o f t hkl =
      LinearPMap.hodgeLaplacian (toL2Operator (compactlySupportedForms.wittenExtDerivₗ f t k))
        (weakWittenExtDeriv o f t (by omega : k + 1 + 1 + l = m)) :=
  (rfl)

/-- Strictly between degree `0` and the top degree the Witten Laplacian on `L²` forms is
`(d^*_{t,w})† d^*_{t,w} + (d_{t,w})† d_{t,w}`. -/
theorem wittenLaplacian_add_one_add_one (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + (l + 1) = m) :
    wittenLaplacian o f t hkl =
      (weakWittenCodifferential f t k).adjointComp +
        (weakWittenExtDeriv o f t (by omega : k + 1 + 1 + l = m)).adjointComp := by
  rw [wittenLaplacian_add_one_add_one_eq_linearPMapHodgeLaplacian o f t hkl,
    LinearPMap.hodgeLaplacian_def, weakWittenCodifferential_def]

/-- In positive dimension an `L²` function `u` lies in the domain of the Witten Laplacian exactly
when `u` lies in the domain of the weak Witten differential `d_{t,w}` and `d_{t,w} u` lies in the
domain of `(d_{t,w})†`. -/
theorem mem_wittenLaplacian_domain_zero_add_one (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : 0 + (l + 1) = m) {u : L2Form I M 0} :
    u ∈ (wittenLaplacian o f t hkl).domain ↔
      ∃ h : u ∈ (weakWittenExtDeriv o f t (by omega : 0 + 1 + l = m)).domain,
        weakWittenExtDeriv o f t (by omega : 0 + 1 + l = m) ⟨u, h⟩ ∈
          (weakWittenExtDeriv o f t (by omega : 0 + 1 + l = m))†.domain := by
  rw [wittenLaplacian_zero_add_one, LinearPMap.mem_adjointComp_domain]

/-- In the top degree an `L²` form `u` lies in the domain of the Witten Laplacian exactly when `u`
lies in the domain of the weak Witten codifferential `d^*_{t,w}` and `d^*_{t,w} u` lies in the
domain of `(d^*_{t,w})†`. -/
theorem mem_wittenLaplacian_domain_add_one_zero (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + 0 = m) {u : L2Form I M (k + 1)} :
    u ∈ (wittenLaplacian o f t hkl).domain ↔
      ∃ h : u ∈ (weakWittenCodifferential f t k).domain,
        weakWittenCodifferential f t k ⟨u, h⟩ ∈ (weakWittenCodifferential f t k)†.domain := by
  rw [wittenLaplacian_add_one_zero, LinearPMap.mem_adjointComp_domain]

/-- Strictly between degree `0` and the top degree, an `L²` form `u` lies in the domain of the
Witten Laplacian exactly when `u` lies in the domains of the weak Witten codifferential
`d^*_{t,w}` and of the weak Witten differential `d_{t,w}`, with `d^*_{t,w} u` in the domain of
`(d^*_{t,w})†` and `d_{t,w} u` in the domain of `(d_{t,w})†`. -/
theorem mem_wittenLaplacian_domain_add_one_add_one (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + (l + 1) = m) {u : L2Form I M (k + 1)} :
    u ∈ (wittenLaplacian o f t hkl).domain ↔
      (∃ h₀ : u ∈ (weakWittenCodifferential f t k).domain,
          weakWittenCodifferential f t k ⟨u, h₀⟩ ∈ (weakWittenCodifferential f t k)†.domain) ∧
        ∃ h₁ : u ∈ (weakWittenExtDeriv o f t (by omega : k + 1 + 1 + l = m)).domain,
          weakWittenExtDeriv o f t (by omega : k + 1 + 1 + l = m) ⟨u, h₁⟩ ∈
            (weakWittenExtDeriv o f t (by omega : k + 1 + 1 + l = m))†.domain := by
  rw [wittenLaplacian_add_one_add_one_eq_linearPMapHodgeLaplacian,
    LinearPMap.mem_hodgeLaplacian_domain, weakWittenCodifferential_def]

/-- The Witten Laplacian on `L²` forms does not depend on the orientation. -/
@[simp]
theorem wittenLaplacian_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) :
    wittenLaplacian (-o) f t hkl = wittenLaplacian o f t hkl := by
  rcases k with _ | k <;> rcases l with _ | l
  · rfl
  · rw [wittenLaplacian_zero_add_one, wittenLaplacian_zero_add_one,
      weakWittenExtDeriv_neg_orientation]
  · rfl
  · rw [wittenLaplacian_add_one_add_one, wittenLaplacian_add_one_add_one,
      weakWittenExtDeriv_neg_orientation]

/-- **At `t = 0` the Witten Laplacian on `L²` forms is the Hodge Laplacian on `L²` forms**,
strictly between degree `0` and the top degree. -/
@[simp]
theorem wittenLaplacian_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + 1 + (l + 1) = m) :
    wittenLaplacian o f 0 hkl = hodgeLaplacian o (by omega : k + 1 + 1 + l = m) := by
  rw [wittenLaplacian_add_one_add_one o f 0 hkl, hodgeLaplacian_def,
    weakWittenCodifferential_zero, weakWittenExtDeriv_zero]

/-- **At `t = 0` the Witten Laplacian on `L²` functions is the Hodge Laplacian `(d_w)† d_w`**, in
positive dimension. -/
@[simp]
theorem wittenLaplacian_zero_eq_adjointComp_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hl : 0 + (l + 1) = m) :
    wittenLaplacian o f 0 hl = (weakExtDeriv o (by omega : 0 + 1 + l = m)).adjointComp := by
  rw [wittenLaplacian_zero_add_one, weakWittenExtDeriv_zero]

/-- **At `t = 0` the Witten Laplacian on `L²` top forms is the Hodge Laplacian
`(d*_w)† d*_w`.** -/
@[simp]
theorem wittenLaplacian_zero_eq_adjointComp_weakCodifferential
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (hk : k + 1 + 0 = m) :
    wittenLaplacian o f 0 hk = (weakCodifferential I M k).adjointComp := by
  rw [wittenLaplacian_add_one_zero, weakWittenCodifferential_zero]

variable [BoundarylessManifold I M] [T2Space M]

/-- **The Witten Laplacian on `L²` forms is self-adjoint** on an oriented boundaryless Riemannian
manifold, in every degree. -/
theorem isSelfAdjoint_wittenLaplacian (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + l = m) : IsSelfAdjoint (wittenLaplacian o f t hkl) := by
  rcases k with _ | k <;> rcases l with _ | l
  · exact LinearPMap.isSelfAdjoint_zero
  · rw [wittenLaplacian_zero_add_one o f t hkl]
    exact LinearPMap.isSelfAdjoint_adjointComp _ (isClosed_weakWittenExtDeriv o f t _)
      (dense_domain_weakWittenExtDeriv o f t _)
  · rw [wittenLaplacian_add_one_zero o f t hkl]
    exact LinearPMap.isSelfAdjoint_adjointComp _ (isClosed_weakWittenCodifferential f t k)
      (dense_domain_weakWittenCodifferential o f t hkl)
  · have hkl' : k + 1 + 1 + l = m := by omega
    rw [wittenLaplacian_add_one_add_one_eq_linearPMapHodgeLaplacian o f t hkl]
    exact LinearPMap.isSelfAdjoint_hodgeLaplacian (dense_domain_toL2Operator _)
      (isClosable_toL2Operator_wittenExtDerivₗ o f t (l := l + 1) (by omega))
      (isClosed_weakWittenExtDeriv o f t hkl') (dense_domain_weakWittenExtDeriv o f t hkl')
      (range_toL2Operator_wittenExtDerivₗ_le_ker_weakWittenExtDeriv o f t hkl')

/-- **The Witten Laplacian on `L²` forms is nonnegative** on an oriented boundaryless Riemannian
manifold: `0 ≤ ⟪Δ_t u, u⟫`. -/
theorem inner_wittenLaplacian_self_nonneg (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) (u : (wittenLaplacian o f t hkl).domain) :
    0 ≤ ⟪wittenLaplacian o f t hkl u, (u : L2Form I M k)⟫_ℝ := by
  -- After the case split `wittenLaplacian` reduces to its defining branch, as recorded by
  -- `wittenLaplacian_zero_zero`, `wittenLaplacian_zero_add_one` and `wittenLaplacian_add_one_zero`.
  rcases k with _ | k <;> rcases l with _ | l
  · exact (inner_zero_left _).ge
  · have h := LinearPMap.re_inner_adjointComp_nonneg (dense_domain_weakWittenExtDeriv o f t _) u
    rw [RCLike.re_to_real] at h
    exact h
  · have h := LinearPMap.re_inner_adjointComp_nonneg
      (dense_domain_weakWittenCodifferential o f t hkl) u
    rw [RCLike.re_to_real] at h
    exact h
  · have h := LinearPMap.re_inner_hodgeLaplacian_self
      (isClosable_toL2Operator_wittenExtDerivₗ o f t (l := l + 1) (by omega))
      (dense_domain_weakWittenExtDeriv o f t (show k + 1 + 1 + l = m by omega)) u
    rw [RCLike.re_to_real] at h
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_eq h.symm

/-- **`1 + Δ_t` is invertible**: since the Witten Laplacian on `L²` forms is self-adjoint and
nonnegative, `-1` lies in its resolvent set, on an oriented boundaryless Riemannian manifold. -/
theorem neg_one_mem_continuousResolventSet_wittenLaplacian (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) :
    (-1 : ℝ) ∈ (wittenLaplacian o f t hkl).continuousResolventSet := by
  simpa using (isSelfAdjoint_wittenLaplacian o f t hkl).ofReal_mem_continuousResolventSet_of_lt
    (γ := 0) (t := -1) (fun u ↦ by simpa using inner_wittenLaplacian_self_nonneg o f t hkl u)
    (by norm_num)

/-- **The kernel of the Witten Laplacian on `L²` functions** is the kernel of the weak Witten
differential, on an oriented boundaryless Riemannian manifold of positive dimension. -/
theorem ker_wittenLaplacian_zero_add_one (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : 0 + (l + 1) = m) :
    (wittenLaplacian o f t hkl).ker =
      (weakWittenExtDeriv o f t (by omega : 0 + 1 + l = m)).ker := by
  rw [wittenLaplacian_zero_add_one o f t hkl,
    LinearPMap.ker_adjointComp (dense_domain_weakWittenExtDeriv o f t _)]

/-- **The kernel of the Witten Laplacian on `L²` forms of top degree** is the kernel of the weak
Witten codifferential, on an oriented boundaryless Riemannian manifold. -/
theorem ker_wittenLaplacian_add_one_zero (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + 0 = m) :
    (wittenLaplacian o f t hkl).ker = (weakWittenCodifferential f t k).ker := by
  rw [wittenLaplacian_add_one_zero o f t hkl,
    LinearPMap.ker_adjointComp (dense_domain_weakWittenCodifferential o f t hkl)]

/-- **The kernel of the Witten Laplacian on `L²` forms** consists of the forms annihilated by both
the weak Witten differential and the weak Witten codifferential, strictly between degree `0` and
the top degree, on an oriented boundaryless Riemannian manifold. -/
theorem ker_wittenLaplacian_add_one_add_one (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + (l + 1) = m) :
    (wittenLaplacian o f t hkl).ker =
      (weakWittenExtDeriv o f t (by omega : k + 1 + 1 + l = m)).ker ⊓
        (weakWittenCodifferential f t k).ker := by
  rw [wittenLaplacian_add_one_add_one_eq_linearPMapHodgeLaplacian o f t hkl,
    LinearPMap.ker_hodgeLaplacian (isClosable_toL2Operator_wittenExtDerivₗ o f t (l := l + 1)
      (by omega)) (dense_domain_weakWittenExtDeriv o f t _),
    LinearPMap.harmonicSpace_def, weakWittenCodifferential_def]

/-- On an oriented boundaryless Riemannian manifold, the Witten Laplacian on `L²` forms extends
the Witten Laplacian of compactly supported smooth forms: `(α, Δ_t α)` lies on its graph. -/
theorem toL2Form_mem_graph_wittenLaplacian (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) (α : compactlySupportedForms I M k) :
    (toL2Form I M k α, toL2Form I M k (compactlySupportedForms.wittenLaplacian o f t hkl α)) ∈
      (wittenLaplacian o f t hkl).graph := by
  rcases k with _ | k <;> rcases l with _ | l
  · have h : compactlySupportedForms.wittenLaplacian o f t hkl α = 0 :=
      Subtype.ext (by simp)
    rw [wittenLaplacian_zero_zero, h, map_zero]
    exact (LinearPMap.image_iff (Submodule.mem_top (x := toL2Form I M 0 α))).1
      (by simp [LinearPMap.zero_apply])
  · have hkl' : 0 + 1 + l = m := by omega
    have h : compactlySupportedForms.wittenLaplacian o f t hkl α =
        compactlySupportedForms.wittenCodifferential o f t hkl'
          (compactlySupportedForms.wittenExtDerivₗ f t 0 α) :=
      Subtype.ext (by simp [TauCeti.wittenLaplacian_zero_add_one o f t hkl hkl'])
    rw [wittenLaplacian_zero_add_one o f t hkl, h]
    exact toL2Form_mem_graph_adjointComp_weakWittenExtDeriv o f t hkl' α
  · have h : compactlySupportedForms.wittenLaplacian o f t hkl α =
        compactlySupportedForms.wittenExtDerivₗ f t k
          (compactlySupportedForms.wittenCodifferential o f t hkl α) :=
      Subtype.ext (by simp [TauCeti.wittenLaplacian_add_one_zero o f t hkl])
    rw [wittenLaplacian_add_one_zero o f t hkl, h]
    exact toL2Form_mem_graph_adjointComp_weakWittenCodifferential o f t hkl α
  · have hkl' : k + 1 + 1 + l = m := by omega
    have hkl'' : k + 1 + (l + 1) = m := by omega
    rw [wittenLaplacian_add_one_add_one o f t hkl, LinearPMap.mem_graph_add_iff]
    refine ⟨_, _, toL2Form_mem_graph_adjointComp_weakWittenCodifferential o f t hkl'' α,
      toL2Form_mem_graph_adjointComp_weakWittenExtDeriv o f t hkl' α, ?_⟩
    rw [← map_add]
    congr 1
    ext1
    simp only [Submodule.coe_add, compactlySupportedForms.coe_wittenExtDerivₗ,
      compactlySupportedForms.coe_wittenCodifferential, compactlySupportedForms.coe_wittenLaplacian,
      TauCeti.wittenLaplacian_add_one_add_one o f t hkl hkl']
    exact add_comm _ _

/-- On an oriented boundaryless Riemannian manifold, the class of a compactly supported smooth
form lies in the domain of the Witten Laplacian on `L²` forms. -/
theorem toL2Form_mem_domain_wittenLaplacian (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (wittenLaplacian o f t hkl).domain :=
  LinearPMap.mem_domain_of_mem_graph (toL2Form_mem_graph_wittenLaplacian o f t hkl α)

/-- On an oriented boundaryless Riemannian manifold, the Witten Laplacian on `L²` forms of the
class of a compactly supported smooth form `α` is the class of `Δ_t α`. -/
@[simp]
theorem wittenLaplacian_toL2Form (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + l = m) (α : compactlySupportedForms I M k)
    (h : toL2Form I M k α ∈ (wittenLaplacian o f t hkl).domain) :
    wittenLaplacian o f t hkl ⟨toL2Form I M k α, h⟩ =
      toL2Form I M k (compactlySupportedForms.wittenLaplacian o f t hkl α) :=
  ((LinearPMap.image_iff h).2 (toL2Form_mem_graph_wittenLaplacian o f t hkl α)).symm

/-- On an oriented boundaryless Riemannian manifold, the quadratic form `∫_M ⟨Δ_t α, α⟩ vol` of
the Witten Laplacian at a compactly supported smooth form `α` is the quadratic form
`⟪Δ_t [α], [α]⟫` of the Witten Laplacian on `L²` forms at the class of `α`. -/
theorem integralTopForm_inner_wittenLaplacian_eq_inner_toL2Form
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m)
    (α : compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((TauCeti.wittenLaplacian o f t hkl α).val x) ((α : SmoothForm I M ℝ k).val x) •
          riemannianVolumeForm o x) =
      ⟪wittenLaplacian o f t hkl
          ⟨toL2Form I M k α, toL2Form_mem_domain_wittenLaplacian o f t hkl α⟩,
        toL2Form I M k α⟫_ℝ := by
  rw [wittenLaplacian_toL2Form,
    ← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o,
    ← compactlySupportedForms.coe_wittenLaplacian]

end L2Form

end TauCeti
