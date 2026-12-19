/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LinearBundleAction.Connector

/-!
# Invariance of the minimal coupling form

Let `V → M` be a smooth real vector bundle of finite rank, with a smooth field `Ω` of bilinear
forms on its fibres and a smooth two-form `σ` on `M`, and let a group `G` act on `M`, and on `V` by
fibrewise linear isomorphisms `Φ g y : V (g⁻¹ • y) ≃L V y` covering this action
(`TauCeti.LinearBundleAction`), smoothly on the total space. The element `g⁻¹` acts on the total
space by `a_g : v ↦ (Φ g (π v))⁻¹ v`. For a smooth connection `∇` on `V`, Sternberg's minimal
coupling form is `ω_∇ = π^* σ + dλ_∇`, with primitive `λ_w(ξ) = Ω(w, K ξ) / 2` for the connector
`K` of `∇` (`CovariantDerivative.minimalCouplingForm`).

This file shows that the construction is equivariant. If `∇` is invariant under `g` and the fibre
maps `Φ g y` preserve `Ω`, then the connector intertwines the action
(`TauCeti.LinearBundleAction.connector_mfderiv_inv_smul`), so

* `a_g` preserves the primitive: `a_g^* λ_∇ = λ_∇`
  (`CovariantDerivative.mpullback_minimalCouplingPrimitive_inv_smul`), since
  `λ_(a_g w)(d(a_g) ξ) = Ω((Φ g y)⁻¹ w, (Φ g y)⁻¹ (K ξ)) / 2 = Ω(w, K ξ) / 2`;
* if moreover `g` preserves `σ`, then `a_g` preserves the minimal coupling form:
  `a_g^* ω_∇ = ω_∇` (`CovariantDerivative.mpullback_minimalCouplingForm_inv_smul`), because the
  exterior derivative commutes with pullback and `π ∘ a_g = (g⁻¹ •) ∘ π`.

For a smooth action of a compact Lie group preserving `Ω`, the Haar average of any smooth
connection is a smooth invariant connection
(`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`). Its minimal
coupling form is therefore invariant under every element preserving `σ`
(`CovariantDerivative.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul`).
For a symplectic submanifold of fixed points of a compact symmetry group, the symplectic normal
bundle `(V, Ω)` carries the isotropy representation, which is linear on the fibres and preserves
`Ω`. The minimal coupling form of an invariant connection is then an invariant model form near the
zero section, the form against which the minimal coupling normal form
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm`) compares the ambient
symplectic form. No compatibility `∇Ω = 0` and no nondegeneracy of `Ω` or `σ` is needed.

## Main results

* `CovariantDerivative.mpullback_minimalCouplingPrimitive_inv_smul`: an invariant connection and
  an invariant `Ω` give an invariant minimal coupling primitive.
* `CovariantDerivative.mpullback_minimalCouplingForm_inv_smul`: if `σ` is invariant as well, the
  minimal coupling form is invariant.
* `CovariantDerivative.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul`:
  a smooth action of a compact Lie group preserving `Ω` admits a smooth invariant connection
  whose minimal coupling form is invariant under every element preserving `σ`.

## References

* S. Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
* V. Guillemin, E. Lerman and S. Sternberg, *Symplectic fibrations and multiplicity diagrams*,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative

open TauCeti

section Invariant

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {Ω : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
  (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x)))
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
  (Φ : LinearBundleAction ℝ F V G)
  (hΦ : ∀ g : G, ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    fun v : TotalSpace F V ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))

include hΦ in
/-- **The minimal coupling primitive of an invariant connection is invariant.** Let every
element `g` of `G` act smoothly on the total space through `a_g : v ↦ (Φ g (π v))⁻¹ v`, let `∇` be
invariant under one such `g`,
`∇ (g • s) y = Φ g y ∘ ∇ s (g⁻¹ • y) ∘ d(g⁻¹ •)_y` for sections `s` differentiable at `g⁻¹ • y`, and
let the fibre maps `Φ g y` preserve `Ω`. Then `a_g` pulls the minimal coupling primitive back to
itself. -/
theorem mpullback_minimalCouplingPrimitive_inv_smul (g : G)
    (hinv : ∀ {s : Π x : M, V x} {y : M}, MDiffAt (T% s) (g⁻¹ • y) →
      cov (fun z ↦ Φ g z (s (g⁻¹ • z))) y =
        (Φ g y : V (g⁻¹ • y) →L[ℝ] V y) ∘L cov s (g⁻¹ • y) ∘L
          mfderiv I I (fun z : M ↦ g⁻¹ • z) y)
    (hΩinv : ∀ (y : M) (u v : V (g⁻¹ • y)), Ω y (Φ g y u) (Φ g y v) = Ω (g⁻¹ • y) u v) :
    SmoothForm.mpullback _ (hΦ g) (cov.minimalCouplingPrimitive Ω hΩ) =
      cov.minimalCouplingPrimitive Ω hΩ := by
  ext w v
  have hK := Φ.connector_mfderiv_inv_smul (fun k ↦ (hΦ k).mdifferentiable (by simp))
    (cov.isCovariantDerivativeOn (s := univ)) g hinv (mem_univ _) (mem_univ _) (v 0)
  rw [SmoothForm.mpullback_apply, minimalCouplingPrimitive_apply, minimalCouplingPrimitive_apply]
  dsimp only
  rw [hK, ← hΩinv, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

include hΦ in
/-- **The minimal coupling form of an invariant connection is invariant.** Let every element `g`
of `G` act smoothly on the total space through `a_g : v ↦ (Φ g (π v))⁻¹ v`, let `∇` be invariant
under one such `g`, let the fibre
maps `Φ g y` preserve `Ω`, and let `g⁻¹ •` pull `σ` back to itself. Then `a_g` pulls the minimal
coupling form `π^* σ + dλ_∇` back to itself. -/
theorem mpullback_minimalCouplingForm_inv_smul (g : G)
    (hinv : ∀ {s : Π x : M, V x} {y : M}, MDiffAt (T% s) (g⁻¹ • y) →
      cov (fun z ↦ Φ g z (s (g⁻¹ • z))) y =
        (Φ g y : V (g⁻¹ • y) →L[ℝ] V y) ∘L cov s (g⁻¹ • y) ∘L
          mfderiv I I (fun z : M ↦ g⁻¹ • z) y)
    (hΩinv : ∀ (y : M) (u v : V (g⁻¹ • y)), Ω y (Φ g y u) (Φ g y v) = Ω (g⁻¹ • y) u v)
    {σ : SmoothTwoForm I M} (hg : ContMDiff I I ∞ fun y : M ↦ g⁻¹ • y)
    (hσ : SmoothForm.mpullback _ hg σ = σ) :
    SmoothForm.mpullback _ (hΦ g) (cov.minimalCouplingForm Ω hΩ σ) =
      cov.minimalCouplingForm Ω hΩ σ := by
  rw [minimalCouplingForm_def, map_add, ← SmoothForm.mextDerivₗ_mpullback,
    cov.mpullback_minimalCouplingPrimitive_inv_smul hΩ Φ hΦ g hinv hΩinv,
    SmoothForm.mpullback_mpullback,
    -- The projection of `a_g v` is `g⁻¹ • π v`.
    SmoothForm.mpullback_congr ((contMDiff_proj V).comp (hΦ g)) (hg.comp (contMDiff_proj V)) rfl,
    ← SmoothForm.mpullback_mpullback TotalSpace.proj _ (contMDiff_proj V) hg, hσ]

end Invariant

section Existence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {Ω : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
  (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x)))
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G] [T2Space G] [MulAction G M] (Φ : LinearBundleAction ℝ F V G)

/-- **Invariant minimal coupling forms exist.** Let a compact Lie group `G` act smoothly on a
smooth real vector bundle `V` of finite rank, over a σ-compact Hausdorff manifold, by fibrewise
linear isomorphisms `Φ g y` preserving the field `Ω` of bilinear forms on the fibres. Then some
smooth connection `∇` on `V` is invariant under the action: for every `g` and every section `s`
differentiable at `g⁻¹ • y`, `∇ (g • s) y = Φ g y ∘ ∇ s (g⁻¹ • y) ∘ d(g⁻¹ •)_y`. Moreover, for
every two-form `σ` on the base, its minimal coupling form `π^* σ + dλ_∇` is pulled back to itself
by the action `a_g : v ↦ (Φ g (π v))⁻¹ v` of every `g⁻¹` whose action on the base preserves `σ`. -/
theorem exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul
    (hΦ : ContMDiff (IG.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      fun q : G × TotalSpace F V ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
    (hΩinv : ∀ (g : G) (y : M) (u v : V (g⁻¹ • y)),
      Ω y (Φ g y u) (Φ g y v) = Ω (g⁻¹ • y) u v) :
    ∃ (cov : CovariantDerivative I F V) (_ : ContMDiffCovariantDerivative cov ∞),
      (∀ (g : G) {s : Π x, V x} {y : M}, MDiffAt (T% s) (g⁻¹ • y) →
        cov (fun z ↦ Φ g z (s (g⁻¹ • z))) y =
          (Φ g y : V (g⁻¹ • y) →L[ℝ] V y) ∘L cov s (g⁻¹ • y) ∘L
            mfderiv I I (fun z : M ↦ g⁻¹ • z) y) ∧
      ∀ (g : G) (σ : SmoothTwoForm I M) (hg : ContMDiff I I ∞ fun y : M ↦ g⁻¹ • y)
        (ha : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          fun v : TotalSpace F V ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd)),
        SmoothForm.mpullback _ hg σ = σ →
          SmoothForm.mpullback _ ha (cov.minimalCouplingForm Ω hΩ σ) =
            cov.minimalCouplingForm Ω hΩ σ := by
  obtain ⟨cov, hcov, hinv⟩ := Φ.exists_contMDiffCovariantDerivative_smul_section hΦ
  exact ⟨cov, hcov, hinv, fun g σ hg _ hσ ↦ cov.mpullback_minimalCouplingForm_inv_smul hΩ Φ
    (fun _ ↦ hΦ.comp (contMDiff_const.prodMk contMDiff_id)) g (hinv g) (hΩinv g) hg hσ⟩

end Existence

end CovariantDerivative
