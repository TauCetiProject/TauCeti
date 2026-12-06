/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Twist
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# Gluing local isomorphisms of symplectic toric manifolds across the interior of the polytope

Let a torus `G` act on two symplectic manifolds `(M₁, σ₁)` and `(M₂, σ₂)` with moment maps `μ₁`
and `μ₂`, where `M₁` is a symplectic toric manifold: compact, connected, with an effective action
and `dim M₁ = 2 dim G`. Call a map `Φ : M₁ → M₂` a *local isomorphism over* an open set `U ⊆ 𝔤*`
when at every point of `μ₁⁻¹(U)` it is smooth, pulls `σ₂` back to `σ₁`, commutes with the action
and satisfies `μ₂ ∘ Φ = μ₁`. Delzant's classification proves uniqueness by building local
isomorphisms over the pieces of a cover of the moment polytope `Δ = conv μ₁(M₁)` and gluing them.
This file proves the gluing step for two pieces whose overlap lies in the interior of `Δ`.

**Comparison over the overlap.** Let `Φ` be a local isomorphism over `U`, and let `Ψ` be a partial
diffeomorphism which is one on its source. If `W ⊆ U` is open, star-convex and contained in the
interior of `Δ`, and the target of `Ψ` contains `μ₂⁻¹(W)`, then `Ψ⁻¹ ∘ Φ` is an automorphism of
`M₁` over `W`. Such an automorphism is a moment twist `x ↦ exp (k (μ₁ x)) • x`
(`TauCeti.momentTwist`) by the gradient `k` of a smooth function `F` on `W`, by the classification
of automorphisms over the free part
(`exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`). So `Φ = Ψ ∘ φ_k` over `W`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eqOn_comp_momentTwist`).

**Cutting off the twist.** Multiplying `F` by a smooth function which is `1` near a closed subset
`K ⊆ W` and vanishes outside a closed subset of `W` gives a function on all of `𝔤*` whose gradient
`k'` is smooth, equal to `k` near `K` and zero outside a closed subset of `W`
(`TauCeti.exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed`, in
`TauCeti.Analysis.Calculus.DifferentialForm.Gradient`). Its moment twist `φ_k'` is
defined on all of `M₁`, preserves `σ₁` and `μ₁`, commutes with the action, agrees with `φ_k` over
`K` and is the identity off `μ₁⁻¹(W)`.

**The gluing.** Let `Ψ` also be a local isomorphism over `V`, with `W = U ∩ V`, and let `A ⊆ U`
and `B ⊆ V` be closed. Shrink `U` and `V` to open neighbourhoods `A'` of `A` and `B'` of `B` with
closures in `U` and `V`, and take `K = cl A' ∩ cl B'`. The map `Θ` equal to `Φ` over `A'` and to
`Ψ ∘ φ_k'` elsewhere is, near every point over `A' ∪ B'`, equal to `Φ` or to `Ψ ∘ φ_k'`, since the
two agree over `A' ∩ B' ⊆ K`. Hence `Θ` is a local isomorphism over the neighbourhood `A' ∪ B'` of
`A ∪ B` which equals `Φ` near `A` and `Ψ` near `B \ U`
(`exists_gluing_of_inter_subset_interior_convexHull_range`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`).

The overlap must lie in the interior of `Δ`, where the action is free and every automorphism over
a star-convex set is a moment twist. Over the boundary of `Δ` the action has nontrivial
stabilizers, and comparing two local isomorphisms there needs the local models over the faces.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eqOn_comp_momentTwist`: two local
  isomorphisms of a symplectic toric manifold differ by a moment twist by a gradient over a
  star-convex open subset of the interior of the polytope.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_eqOn_eqOn_of_eqOn_inter`: two maps which
  are local isomorphisms over open sets `P` and `Q` of `𝔤*` and agree over `P ∩ Q` glue to a local
  isomorphism over `P ∪ Q`.
* `exists_gluing_of_inter_subset_interior_convexHull_range`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: two local isomorphisms whose overlap is a
  star-convex subset of the interior of the polytope glue to one over a neighbourhood of any
  closed sets inside their domains.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 28–29.
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Gluing local isomorphisms of symplectic toric manifolds -/

namespace SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂]
  [MulAction G M₂]
  {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Two local isomorphisms differ by a moment twist over the interior of the polytope.** Let a
torus `G` act smoothly and effectively on a compact connected symplectic manifold `(M₁, σ₁)`
without boundary, preserving `σ₁`, with moment map `μ₁` and `dim M₁ = 2 dim G`, and let `W` be an
open star-convex subset of the interior of its moment polytope. Let `Φ : M₁ → M₂` be smooth,
`G`-equivariant, pull `σ₂` back to `σ₁` and satisfy `μ₂ ∘ Φ = μ₁` over `W`, and let `Ψ` be a
partial diffeomorphism with these properties on its source, whose target contains `μ₂⁻¹(W)`.
Then there are smooth `k : 𝔤* → 𝔤` and `F` on `W` with `dF_c = (b ↦ b (k c))` such
that `Φ x = Ψ (exp (k (μ₁ x)) • x)` over `W`. -/
theorem exists_hasFDerivAt_eqOn_comp_momentTwist (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    {W : Set (StrongDual ℝ E)} (hW : IsOpen W) {c₀ : StrongDual ℝ E} (hWc : StarConvex ℝ c₀ W)
    (hWΔ : W ⊆ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ E)))) {Φ : M₁ → M₂}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ x)
    (hΦσ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W →
      ∀ v w : TangentSpace 𝓘(ℝ, E₁) x, SmoothBundleForm.eval₂ σ₂ (Φ x)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x w) =
          SmoothBundleForm.eval₂ σ₁ x v w)
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W → μ₂ (Φ x) = μ₁ x)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨt : (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.target)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hΨσ : ∀ x ∈ Ψ.source, ∀ v w : TangentSpace 𝓘(ℝ, E₁) x,
      SmoothBundleForm.eval₂ σ₂ (Ψ x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x v)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x w) = SmoothBundleForm.eval₂ σ₁ x v w)
    (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) :
    ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k W ∧
      ContDiffOn ℝ ∞ F W ∧
      (∀ c ∈ W, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      EqOn Φ (Ψ ∘ momentTwist I G μ₁ k)
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' W) := by
  -- Over `W`, `Φ` lands in the target of `Ψ`, so `K = Ψ⁻¹ ∘ Φ` is an automorphism of `M₁`.
  have hri {y : M₂} (hy : y ∈ Ψ.target) : Ψ (Ψ.symm y) = y := Ψ.right_inv hy
  have hli {x : M₁} (hx : x ∈ Ψ.source) : Ψ.symm (Ψ x) = x := Ψ.left_inv hx
  have ht {x : M₁} (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W) :
      Φ x ∈ Ψ.target :=
    hΨt (by simpa only [mem_preimage, hμΦ x hx] using hx)
  have hs {x : M₁} (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W) :
      Ψ.symm (Φ x) ∈ Ψ.source :=
    Ψ.map_target (ht hx)
  have hd {x : M₁} (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W) :
      MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) Ψ.symm (Φ x) :=
    Ψ.symm.mdifferentiableAt (by simp) (ht hx)
  -- `K` is symplectic: `Ψ` pulls `σ₂` back to `σ₁` and its differential undoes that of `Ψ⁻¹`.
  have hKσ (x : M₁) (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W)
      (v w : TangentSpace 𝓘(ℝ, E₁) x) :
      SmoothBundleForm.eval₂ σ₁ ((Ψ.symm ∘ Φ) x)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Ψ.symm ∘ Φ) x v)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Ψ.symm ∘ Φ) x w) =
      SmoothBundleForm.eval₂ σ₁ x v w := by
    have hΦd := (hΦ x hx).mdifferentiableAt (by simp)
    rw [mfderiv_comp x (hd hx) hΦd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, comp_apply, ← hΨσ _ (hs hx),
      Ψ.mfderiv_apply_mfderiv_symm_apply (by simp) (ht hx),
      Ψ.mfderiv_apply_mfderiv_symm_apply (by simp) (ht hx), hri (ht hx), hΦσ x hx]
  -- `K` is equivariant: `Ψ⁻¹` is equivariant on the target, since `Ψ` is on the source.
  have hKg (x : M₁) (hx : (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W)
      (g : G) : (Ψ.symm ∘ Φ) (g • x) = g • (Ψ.symm ∘ Φ) x := by
    simp only [comp_apply]
    obtain ⟨hgs, hgΨ⟩ := hΨg g _ (hs hx)
    rw [hri (ht hx)] at hgΨ
    rw [hΦg x hx, ← hgΨ, hli hgs]
  obtain ⟨k, F, hk, hFs, hF, hEq⟩ :=
    exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range h₁ hσ₁ hdim₁ hW hWc
      hWΔ (Φ := Ψ.symm ∘ Φ)
      (fun x hx ↦ (Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds (ht hx))).comp x
        (hΦ x hx)) hKσ hKg
      (fun x hx ↦ by rw [comp_apply, ← hμΨ _ (hs hx), hri (ht hx), hμΦ x hx])
  refine ⟨k, F, hk, hFs, hF, fun x hx ↦ ?_⟩
  rw [comp_apply, ← hEq hx, comp_apply, hri (ht hx)]

omit [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G] [T2Space M₁] [CompactSpace M₁]
  [PreconnectedSpace M₁] [FaithfulSMul G M₁] [MulAction G M₂] in
/-- A partial diffeomorphism `Ψ` pulling `σ₂` back to `σ₁`, composed with the moment twist of a
smooth gradient `k` on all of `𝔤*`, is smooth and pulls `σ₂` back to `σ₁` at every `x` whose twist
lies in the source of `Ψ`. -/
private theorem contMDiffAt_comp_momentTwist_and_eval₂ (h₁ : σ₁.HamiltonianTorusData μ₁)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨσ : ∀ x ∈ Ψ.source, ∀ v w : TangentSpace 𝓘(ℝ, E₁) x,
      SmoothBundleForm.eval₂ σ₂ (Ψ x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x v)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x w) = SmoothBundleForm.eval₂ σ₁ x v w)
    {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hF : ∀ c, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) {x : M₁}
    (hx : momentTwist I G μ₁ k x ∈ Ψ.source) :
    ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ (Ψ ∘ momentTwist I G μ₁ k) x ∧
      ∀ v w : TangentSpace 𝓘(ℝ, E₁) x, SmoothBundleForm.eval₂ σ₂ ((Ψ ∘ momentTwist I G μ₁ k) x)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) (Ψ ∘ momentTwist I G μ₁ k) x v)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) (Ψ ∘ momentTwist I G μ₁ k) x w) =
          SmoothBundleForm.eval₂ σ₁ x v w := by
  have hT : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (momentTwist I G μ₁ k) x :=
    contMDiffAt_momentTwist (n := ⊤)
      h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.contMDiffAt hk.contDiffAt
  refine ⟨(Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hx)).comp x hT, fun v w ↦ ?_⟩
  rw [mfderiv_comp x (Ψ.mdifferentiableAt (by simp) hx) (hT.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, comp_apply, hΨσ _ hx,
    h₁.eval₂_mfderiv_momentTwist_of_hasFDerivAt (Eventually.of_forall hF)
      (hk.differentiable (by simp) _)]

omit [I.Boundaryless] [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [T2Space M₁] [CompactSpace M₁] [PreconnectedSpace M₁] [FaithfulSMul G M₁] in
/-- Two maps `Φ₁` and `Φ₂` which are smooth, pull `σ₂` back to `σ₁`, commute with the action and
intertwine the moment maps over open sets `P` and `Q` of `𝔤*`, and agree over `P ∩ Q`, glue to a
map with these properties over `P ∪ Q`, equal to `Φ₁` over `P` and to `Φ₂` over `Q \ P`. -/
theorem exists_eqOn_eqOn_of_eqOn_inter (h₁ : σ₁.HamiltonianTorusData μ₁)
    {P Q : Set (StrongDual ℝ E)} (hP : IsOpen P) {Φ₁ Φ₂ : M₁ → M₂}
    (hΦ₁ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ P →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ₁ x ∧
      (∀ v w : TangentSpace 𝓘(ℝ, E₁) x, SmoothBundleForm.eval₂ σ₂ (Φ₁ x)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ₁ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ₁ x w) =
          SmoothBundleForm.eval₂ σ₁ x v w) ∧ (∀ g : G, Φ₁ (g • x) = g • Φ₁ x) ∧ μ₂ (Φ₁ x) = μ₁ x)
    (hQ : IsOpen Q)
    (hΦ₂ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ Q →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ₂ x ∧
      (∀ v w : TangentSpace 𝓘(ℝ, E₁) x, SmoothBundleForm.eval₂ σ₂ (Φ₂ x)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ₂ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ₂ x w) =
          SmoothBundleForm.eval₂ σ₁ x v w) ∧ (∀ g : G, Φ₂ (g • x) = g • Φ₂ x) ∧ μ₂ (Φ₂ x) = μ₁ x)
    (hagree : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ P →
      (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ Q → Φ₁ x = Φ₂ x) :
    ∃ Θ : M₁ → M₂, (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ P ∪ Q →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x ∧
      (∀ v w : TangentSpace 𝓘(ℝ, E₁) x, SmoothBundleForm.eval₂ σ₂ (Θ x)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Θ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Θ x w) =
          SmoothBundleForm.eval₂ σ₁ x v w) ∧ (∀ g : G, Θ (g • x) = g • Θ x) ∧ μ₂ (Θ x) = μ₁ x) ∧
      EqOn Θ Φ₁ ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' P) ∧
      EqOn Θ Φ₂
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' (Q \ P)) := by
  classical
  set p : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x) with hp
  have hpc : Continuous p := h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  have hpg (g : G) (x : M₁) : p (g • x) = p x := by simp only [hp, h₁.apply_smul_eq]
  set Θ : M₁ → M₂ := fun x ↦ if p x ∈ P then Φ₁ x else Φ₂ x with hΘ
  -- Near a point over `P`, `Θ = Φ₁`; near a point over `Q \ P`, `Θ = Φ₂`, as `Φ₁ = Φ₂` over
  -- `P ∩ Q`.
  have hloc (x : M₁) (hx : p x ∈ P ∪ Q) :
      (Θ =ᶠ[𝓝 x] Φ₁ ∧ p x ∈ P) ∨ (Θ =ᶠ[𝓝 x] Φ₂ ∧ p x ∈ Q) := by
    by_cases hxP : p x ∈ P
    · exact .inl ⟨eventually_of_mem (hpc.continuousAt.preimage_mem_nhds (hP.mem_nhds hxP))
        fun y (hy : p y ∈ P) ↦ by simp only [hΘ, hy, ↓reduceIte], hxP⟩
    refine .inr ⟨eventually_of_mem (hpc.continuousAt.preimage_mem_nhds
      (hQ.mem_nhds (hx.resolve_left hxP))) fun y (hy : p y ∈ Q) ↦ ?_, hx.resolve_left hxP⟩
    by_cases hyP : p y ∈ P
    · simp only [hΘ, hyP, ↓reduceIte, hagree y hyP hy]
    · simp only [hΘ, hyP, ↓reduceIte]
  refine ⟨Θ, fun x hx ↦ ⟨?_, fun v w ↦ ?_, fun g ↦ ?_, ?_⟩,
    fun x (hx : p x ∈ P) ↦ by simp only [hΘ, hx, ↓reduceIte],
    fun x (hx : p x ∈ Q \ P) ↦ by simp only [hΘ, hx.2, ↓reduceIte]⟩
  · rcases hloc x hx with ⟨hE, hxP⟩ | ⟨hE, hxQ⟩
    exacts [(hΦ₁ x hxP).1.congr_of_eventuallyEq hE, (hΦ₂ x hxQ).1.congr_of_eventuallyEq hE]
  · rcases hloc x hx with ⟨hE, hxP⟩ | ⟨hE, hxQ⟩ <;> rw [hE.mfderiv_eq, hE.eq_of_nhds]
    exacts [(hΦ₁ x hxP).2.1 v w, (hΦ₂ x hxQ).2.1 v w]
  -- Equivariance and the moment map are pointwise, and `g • x` lies over the same point as `x`.
  · by_cases hxP : p x ∈ P
    · simp only [hΘ, hpg, hxP, ↓reduceIte, (hΦ₁ x hxP).2.2.1]
    · simp only [hΘ, hpg, hxP, ↓reduceIte, (hΦ₂ x (hx.resolve_left hxP)).2.2.1]
  · by_cases hxP : p x ∈ P
    · simp only [hΘ, hxP, ↓reduceIte, (hΦ₁ x hxP).2.2.2]
    · simp only [hΘ, hxP, ↓reduceIte, (hΦ₂ x (hx.resolve_left hxP)).2.2.2]

/-- **Gluing two local isomorphisms of a symplectic toric manifold across the interior of the
polytope.** Let a torus `G` act smoothly and effectively on a compact connected symplectic manifold
`(M₁, σ₁)` without boundary, preserving `σ₁`, with moment map `μ₁` and `dim M₁ = 2 dim G`. Let
`U` and `V` be open subsets of `𝔤*` whose intersection is star-convex and contained in the
interior of the moment polytope. Let `Φ : M₁ → M₂` be smooth, `G`-equivariant, pull `σ₂` back to
`σ₁` and satisfy `μ₂ ∘ Φ = μ₁` over `U`, and let `Ψ` be a partial diffeomorphism with these
properties on its source, which contains `μ₁⁻¹(V)`, and whose target contains `μ₂⁻¹(U ∩ V)`.

Then for closed sets `A ⊆ U` and `B ⊆ V` there is a map `Θ : M₁ → M₂` with these properties over
an open neighbourhood `O` of `A ∪ B` which equals `Φ` over an open neighbourhood `O_A` of `A` and
`Ψ` over an open neighbourhood `O_B` of `B \ U`. -/
theorem exists_gluing_of_inter_subset_interior_convexHull_range
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) {U V : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hV : IsOpen V) {c₀ : StrongDual ℝ E} (hUVc : StarConvex ℝ c₀ (U ∩ V))
    (hUVΔ : U ∩ V ⊆ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ E)))) {Φ : M₁ → M₂}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ U →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Φ x)
    (hΦσ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ U →
      ∀ v w : TangentSpace 𝓘(ℝ, E₁) x, SmoothBundleForm.eval₂ σ₂ (Φ x)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x w) =
          SmoothBundleForm.eval₂ σ₁ x v w)
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ U → μ₂ (Φ x) = μ₁ x)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨs : (fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' V ⊆ Ψ.source)
    (hΨt : (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' (U ∩ V) ⊆
      Ψ.target)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hΨσ : ∀ x ∈ Ψ.source, ∀ v w : TangentSpace 𝓘(ℝ, E₁) x,
      SmoothBundleForm.eval₂ σ₂ (Ψ x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x v)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x w) = SmoothBundleForm.eval₂ σ₁ x v w)
    (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) {A B : Set (StrongDual ℝ E)} (hA : IsClosed A)
    (hB : IsClosed B) (hAU : A ⊆ U) (hBV : B ⊆ V) :
    ∃ (Θ : M₁ → M₂) (O O_A O_B : Set (StrongDual ℝ E)), IsOpen O ∧ A ∪ B ⊆ O ∧ IsOpen O_A ∧
      A ⊆ O_A ∧ IsOpen O_B ∧ B \ U ⊆ O_B ∧
      (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O →
        ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x) ∧
      (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O →
        ∀ v w : TangentSpace 𝓘(ℝ, E₁) x, SmoothBundleForm.eval₂ σ₂ (Θ x)
          (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Θ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Θ x w) =
            SmoothBundleForm.eval₂ σ₁ x v w) ∧
      (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O →
        ∀ g : G, Θ (g • x) = g • Θ x) ∧
      (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O → μ₂ (Θ x) = μ₁ x) ∧
      EqOn Θ Φ ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' O_A) ∧
      EqOn Θ Ψ ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' O_B) := by
  set p : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  -- Over `U ∩ V`, `Φ = Ψ ∘ φ_k` for the gradient `k` of a smooth `F`.
  obtain ⟨k, F, hk, -, hF, hEq⟩ := h₁.exists_hasFDerivAt_eqOn_comp_momentTwist hσ₁ hdim₁
    (hU.inter hV) hUVc hUVΔ (fun x hx ↦ hΦ x hx.1) (fun x hx ↦ hΦσ x hx.1)
    (fun x hx ↦ hΦg x hx.1) (fun x hx ↦ hμΦ x hx.1) Ψ hΨt hΨg hΨσ hμΨ
  -- Shrink `U` and `V` to neighbourhoods `A'` of `A` and `B'` of `B`, and cut `k` off to a
  -- gradient `k'` on `𝔤*` equal to `k` over `cl A' ∩ cl B'` and to `0` off a closed `D ⊆ U ∩ V`.
  obtain ⟨A', hA', hAA', hA'U⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨B', hB', hBB', hB'V⟩ := normal_exists_closure_subset hB hV hBV
  obtain ⟨k', F', N, D, -, hKN, hD, hDW, hk', hF', hkN, hk'D⟩ :=
    exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed (hU.inter hV)
      (isClosed_closure.inter isClosed_closure) (inter_subset_inter hA'U hB'V) hk hF
  set T := momentTwist I G μ₁ k'
  have hTapp (x : M₁) :
      T x = mulInvariantExp (I := I) (G := G) (k' (p x) : GroupLieAlgebra I G) • x :=
    momentTwist_apply μ₁ k' x
  have hpT (x : M₁) : p (T x) = p x :=
    congrArg LinearMap.toContinuousLinearMap (apply_momentTwist_eq h₁.apply_smul_eq k' x)
  have hTs {x : M₁} (hx : p x ∈ V) : T x ∈ Ψ.source := hΨs (mem_preimage.2 ((hpT x).symm ▸ hx))
  have hTg (g : G) (x : M₁) : T (g • x) = g • T x := momentTwist_smul h₁.apply_smul_eq k' g x
  -- `Φ` over `A'` and `Ψ ∘ T` over `B'` agree over `A' ∩ B'`, so they glue.
  obtain ⟨Θ, hΘ, hΘA, hΘB⟩ := exists_eqOn_eqOn_of_eqOn_inter h₁ hA' (Φ₁ := Φ) (Φ₂ := Ψ ∘ T)
    (fun x hx ↦ ⟨hΦ x (hA'U (subset_closure hx)), hΦσ x (hA'U (subset_closure hx)),
      hΦg x (hA'U (subset_closure hx)), hμΦ x (hA'U (subset_closure hx))⟩) hB'
    (fun x hx ↦ ⟨(contMDiffAt_comp_momentTwist_and_eval₂ h₁ Ψ hΨσ hk' hF'
        (hTs (hB'V (subset_closure hx)))).1,
      (contMDiffAt_comp_momentTwist_and_eval₂ h₁ Ψ hΨσ hk' hF' (hTs (hB'V (subset_closure hx)))).2,
      fun g ↦ by rw [comp_apply, comp_apply, hTg, (hΨg g _ (hTs (hB'V (subset_closure hx)))).2],
      by rw [comp_apply, hμΨ _ (hTs (hB'V (subset_closure hx))),
        apply_momentTwist_eq h₁.apply_smul_eq]⟩)
    (fun x hxA hxB ↦ by
      rw [hEq ⟨hA'U (subset_closure hxA), hB'V (subset_closure hxB)⟩, comp_apply, comp_apply,
        momentTwist_apply, hTapp, hkN (hKN ⟨subset_closure hxA, subset_closure hxB⟩)])
  refine ⟨Θ, A' ∪ B', A', B' ∩ (closure A')ᶜ ∩ Dᶜ, hA'.union hB', union_subset_union hAA' hBB',
    hA', hAA', (hB'.inter isClosed_closure.isOpen_compl).inter hD.isOpen_compl,
    fun c hc ↦ ⟨⟨hBB' hc.1, fun h ↦ hc.2 (hA'U h)⟩, fun h ↦ hc.2 (hDW h).1⟩,
    fun x hx ↦ (hΘ x hx).1, fun x hx ↦ (hΘ x hx).2.1, fun x hx ↦ (hΘ x hx).2.2.1,
    fun x hx ↦ (hΘ x hx).2.2.2, hΘA, fun x hx ↦ ?_⟩
  -- Off `cl A'` and off `D`, `Θ = Ψ ∘ T` and `T` is the identity.
  rw [hΘB ⟨hx.1.1, fun h ↦ hx.1.2 (subset_closure h)⟩, comp_apply]
  exact congrArg Ψ (momentTwist_apply_of_eq_zero (hk'D _ hx.2))

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
