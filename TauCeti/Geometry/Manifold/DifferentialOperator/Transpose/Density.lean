/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Existence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Density
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The density transpose of a differential operator

Let `V` and `W` be smooth real vector bundles of finite rank over a manifold `M`, and let
`|Λ|` be the density line of `M` (`TauCeti.DensityBundle`). The *dual-density bundle* of `V` is
`V* ⊗ |Λ| = Hom(V, |Λ|)`: a section `σ` of it pairs with a section `s` of `V` to the density
`x ↦ σ x (s x)`, whose integral `∫ σ(s)` (`TauCeti.integralDensity`) needs no measure, metric or
orientation. A linear operator `Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` is a **density transpose** of
`P : Γ(V) → Γ(W)` (`LinearMap.IsDensityTranspose`) when

`∫ σ(P s) = ∫ (Q σ)(s)`

for all smooth sections `s` of `V` and `σ` of `Hom(W, |Λ|)`, one of which has compact support.
This is the operator through which `P` acts on distributional sections of `V`, which are
functionals on the compactly supported sections of `Hom(V, |Λ|)`
(`TauCeti.BundleDistribution`). Unlike the formal adjoint (`LinearMap.IsFormalAdjoint`) it uses no
fibre metric and no measure.

This file proves that, on a σ-compact Hausdorff manifold without boundary, every differential
operator `P : Γ(V) → Γ(W)` of order at most `m`, in Grothendieck's sense
(`TauCeti.differentialOperators`), has a density transpose, which is again a differential operator
of order at most `m` (`LinearMap.exists_isDensityTranspose_of_mem_differentialOperators`). It is
unique (`LinearMap.IsDensityTranspose.unique`), and `LinearMap.densityTranspose P` picks it.
Density transposition reverses composition (`LinearMap.densityTranspose_comp`).

## Construction

Choose a smooth Riemannian metric on `M`, with Riemannian density `ρ` and volume measure `dV`
(`TauCeti.riemannianDensity`, `TauCeti.riemannianVolume`), and smooth fibre metrics `g` on `V` and
`h` on `W`. The fibre isomorphism `v ↦ (w ↦ g(v, w) ρ)` of `V` onto `Hom(V, |Λ|)` is smooth, and it
turns the pairing of densities into the inner product: `∫ (v ↦ g(t, v) ρ)(s) = ∫ g(t, s) dV`
(`TauCeti.integral_riemannianVolume_eq_integralDensity`). Under these isomorphisms a formal adjoint
of `P` for `g`, `h` and `dV`, a differential operator of order at most `m`
(`LinearMap.formalAdjoint_riemannianVolume_mem_differentialOperators`), becomes a density
transpose of `P`. The same identification reduces uniqueness to the fundamental lemma for sections
(`ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero`).

## Main definitions

* `LinearMap.IsDensityTranspose P Q`: `Q` is a density transpose of `P`.
* `LinearMap.densityTranspose P`: the density transpose of `P`, if there is one, and `0` otherwise.

## Main results

* `LinearMap.exists_isDensityTranspose_of_mem_differentialOperators`: a differential operator of
  order at most `m` has a density transpose of order at most `m`.
* `LinearMap.IsDensityTranspose.unique`: density transposes are unique.
* `LinearMap.IsDensityTranspose.comp`, `LinearMap.densityTranspose_comp`: density transposition
  reverses composition.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities, and the transpose of a differential operator on a
  manifold).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Chapter 16
  (densities).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle F'' U] [VectorBundle ℝ F'' U]

/-! ### Density transposes -/

/-- A linear operator `Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` is a *density transpose* of
`P : Γ(V) → Γ(W)` if `∫ σ(P s) = ∫ (Q σ)(s)` for all smooth sections `s` of `V` and `σ` of the
dual-density bundle `Hom(W, |Λ|)` one of which has compact support. The integrals are integrals of
densities (`TauCeti.integralDensity`), with no choice of measure or metric. -/
def IsDensityTranspose (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯)
    (Q : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) : Prop :=
  ∀ s σ, IsCompact s.tsupport ∨ IsCompact σ.tsupport →
    integralDensity (fun x ↦ σ x (P s x)) = integralDensity (fun x ↦ Q σ x (s x))

open Classical in
/-- The density transpose of a linear operator `P : Γ(V) → Γ(W)`: an operator
`Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` with `∫ σ(P s) = ∫ (Q σ)(s)` whenever `s` or `σ` has compact
support (`LinearMap.IsDensityTranspose`), if there is one, and `0` otherwise. On a σ-compact
Hausdorff manifold it is unique (`LinearMap.IsDensityTranspose.unique`), and without boundary every
differential operator has one
(`LinearMap.isDensityTranspose_densityTranspose_of_mem_differentialOperators`). -/
def densityTranspose (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) :
    Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ :=
  if h : ∃ Q, P.IsDensityTranspose Q then h.choose else 0

variable {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
  {Q Q₁ Q₂ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯}

/-- Unfolding `LinearMap.IsDensityTranspose`: `Q` is a density transpose of `P` if and only if
`∫ σ(P s) = ∫ (Q σ)(s)` whenever `s` or `σ` has compact support. -/
theorem isDensityTranspose_iff : P.IsDensityTranspose Q ↔
    ∀ s σ, IsCompact s.tsupport ∨ IsCompact σ.tsupport →
      integralDensity (fun x ↦ σ x (P s x)) = integralDensity (fun x ↦ Q σ x (s x)) :=
  Iff.rfl

/-- Integration by parts against a density transpose: if `Q` is a density transpose of `P`, then
`∫ σ(P s) = ∫ (Q σ)(s)` whenever `s` or `σ` has compact support. -/
theorem IsDensityTranspose.integralDensity_eq (h : P.IsDensityTranspose Q)
    (s : Cₛ^∞⟮I; F, V⟯) (σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯)
    (hsσ : IsCompact s.tsupport ∨ IsCompact σ.tsupport) :
    integralDensity (fun x ↦ σ x (P s x)) = integralDensity (fun x ↦ Q σ x (s x)) :=
  h s σ hsσ

/-- An operator without a density transpose has density transpose `0` by convention. -/
theorem densityTranspose_eq_zero_of_not_exists (h : ¬∃ Q, P.IsDensityTranspose Q) :
    P.densityTranspose = 0 := by
  simp only [densityTranspose, h, ↓reduceDIte]

/-- If `P` has a density transpose, then `LinearMap.densityTranspose P` is one. -/
theorem IsDensityTranspose.isDensityTranspose_densityTranspose (h : P.IsDensityTranspose Q) :
    P.IsDensityTranspose P.densityTranspose := by
  have h' : ∃ Q, P.IsDensityTranspose Q := ⟨Q, h⟩
  simp only [densityTranspose, h', ↓reduceDIte]
  exact h'.choose_spec

/-- **Density transposition reverses composition.** If `Q` is a density transpose of `P` and `S`
one of `R`, and neither `P` nor `S` enlarges supports, then `Q ∘ S` is a density transpose of
`R ∘ P`. -/
theorem IsDensityTranspose.comp {R : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯}
    {S : Cₛ^∞⟮I; F'' →L[ℝ] ℝ, fun x ↦ U x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯}
    (hR : R.IsDensityTranspose S) (hP : P.IsDensityTranspose Q)
    (hPs : ∀ s, (P s).tsupport ⊆ s.tsupport) (hSs : ∀ σ, (S σ).tsupport ⊆ σ.tsupport) :
    (R ∘ₗ P).IsDensityTranspose (Q ∘ₗ S) := fun s σ hsσ ↦
  (hR (P s) σ (hsσ.imp (·.of_isClosed_subset (P s).isClosed_tsupport (hPs s)) _root_.id)).trans
    (hP s (S σ) (hsσ.imp _root_.id (·.of_isClosed_subset (S σ).isClosed_tsupport (hSs σ))))

/-! ### The dual-density bundle of a bundle with a fibre metric -/

section DualDensity

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {μ : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯}

/-- The fibre map `v ↦ (w ↦ g(v, w) μ)` from `V` to its dual-density bundle. -/
private def dualDensityMap (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) (x : M) :
    V x →ₗ[ℝ] (V x →L[ℝ] DensityBundle I M x) where
  toFun v := (scalarDualDensityEquiv μ hμ x 1).comp (g.inner x v)
  map_add' v w := by rw [map_add, ContinuousLinearMap.comp_add]
  map_smul' c v := by rw [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
private theorem dualDensityMap_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (v w : V x) :
    dualDensityMap g hμ x v w = g.inner x v w • μ x := by
  simp [dualDensityMap, scalarDualDensityEquiv_apply_apply]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- A fibre metric and a density without zeros identify each fibre of `V` with its dual densities:
the map is injective, since `g(v, v) > 0` for `v ≠ 0`, between spaces of the same dimension. -/
private theorem bijective_dualDensityMap (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) : Function.Bijective (dualDensityMap g hμ x) := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional ℝ ℝ (DensityBundle I M) x
  have : FiniteDimensional ℝ (V x →L[ℝ] DensityBundle I M x) :=
    (toContinuousLinearMap : (V x →ₗ[ℝ] DensityBundle I M x) ≃ₗ[ℝ] _).finiteDimensional
  have hinj : Function.Injective (dualDensityMap g hμ x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv₀ ↦ ?_
    have h := DFunLike.congr_fun hv v
    rw [dualDensityMap_apply_apply, zero_apply, smul_eq_zero, or_iff_left (hμ x)] at h
    exact (g.pos x v hv₀).ne' h
  have hrank : finrank ℝ (V x) = finrank ℝ (V x →L[ℝ] DensityBundle I M x) := by
    rw [← (toContinuousLinearMap : (V x →ₗ[ℝ] DensityBundle I M x) ≃ₗ[ℝ] _).finrank_eq,
      finrank_linearMap, VectorBundle.finrank_eq ℝ ℝ (DensityBundle I M) x, finrank_self,
      mul_one]
  exact ⟨hinj, (injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- A fibre metric `g` and a density `μ` without zeros identify `V` with its dual-density bundle:
`v ↦ (w ↦ g(v, w) μ)`. -/
private def dualDensityEquiv (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0)
    (x : M) : V x ≃L[ℝ] (V x →L[ℝ] DensityBundle I M x) :=
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  (LinearEquiv.ofBijective _ (bijective_dualDensityMap g hμ x)).toContinuousLinearEquiv

omit [ContMDiffVectorBundle ∞ F V I] in
private theorem dualDensityEquiv_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (v w : V x) :
    dualDensityEquiv g hμ x v w = g.inner x v w • μ x := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  rw [dualDensityEquiv, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply,
    dualDensityMap_apply_apply]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- The identification of `V` with its dual-density bundle is smooth on total spaces. -/
private theorem contMDiff_dualDensityEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ fun p : TotalSpace F V ↦
      TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] DensityBundle I M x) p.proj
        (dualDensityEquiv g hμ p.proj p.snd) := by
  -- `v ↦ g(v, ·)` is a smooth bundle map into the dual bundle, and post-composing with the
  -- smooth family of maps `t ↦ t μ` from the trivial line to the density line is smooth.
  have hg := (TauCeti.contMDiff_hom_bundle_iff (fun x ↦ g.inner x)).1 g.contMDiff
  have hψ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ fun p : TotalSpace ℝ (Trivial M ℝ) ↦
      TotalSpace.mk' ℝ (E := DensityBundle I M) p.proj
        (scalarDualDensityEquiv μ hμ p.proj 1 p.snd) :=
    (TauCeti.contMDiff_hom_bundle_iff (fun x ↦ scalarDualDensityEquiv μ hμ x 1)).1
      ((contMDiff_scalarDualDensityEquiv hμ).comp
        (Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_const⟩))
  refine ((TauCeti.contMDiff_clm_bundle_postcomp (fun x ↦ scalarDualDensityEquiv μ hμ x 1)
    hψ).comp hg).congr fun p ↦ ?_
  have h : dualDensityEquiv g hμ p.proj p.snd =
      (scalarDualDensityEquiv μ hμ p.proj 1).comp (g.inner p.proj p.snd) := by
    ext w
    simp [dualDensityEquiv_apply_apply]
  simp only [Function.comp_apply, h]

/-- The identification of the smooth sections of `V` with those of its dual-density bundle. -/
private def dualDensitySectionEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) :
    Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ :=
  ContMDiffSection.mapEquiv (fun x ↦ (dualDensityEquiv g hμ x).toLinearEquiv)
    (contMDiff_dualDensityEquiv g hμ) (by
      simpa only [ContinuousLinearEquiv.coe_symm_toLinearEquiv] using
        contMDiff_bundle_symm _ (contMDiff_dualDensityEquiv g hμ))

omit [ContMDiffVectorBundle ∞ F V I] in
private theorem dualDensitySectionEquiv_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (t : Cₛ^∞⟮I; F, V⟯) (x : M) (v : V x) :
    dualDensitySectionEquiv g hμ t x v = g.inner x (t x) v • μ x := by
  simp [dualDensitySectionEquiv, dualDensityEquiv_apply_apply]

omit [ContMDiffVectorBundle ∞ F V I] in
private theorem dualDensitySectionEquiv_mem_differentialOperators
    (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) :
    (dualDensitySectionEquiv g hμ).toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ 0 := by
  rw [dualDensitySectionEquiv, ContMDiffSection.mapEquiv_toLinearMap]
  exact mapLinearMap_mem_differentialOperators_zero _ _

omit [ContMDiffVectorBundle ∞ F V I] in
private theorem dualDensitySectionEquiv_symm_mem_differentialOperators
    (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) :
    (dualDensitySectionEquiv g hμ).symm.toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ Cₛ^∞⟮I; F, V⟯ 0 := by
  simp only [dualDensitySectionEquiv, ContMDiffSection.mapEquiv_symm,
    ContMDiffSection.mapEquiv_toLinearMap]
  exact mapLinearMap_mem_differentialOperators_zero _ _

omit [ContMDiffVectorBundle ∞ F V I] in
private theorem tsupport_dualDensitySectionEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (t : Cₛ^∞⟮I; F, V⟯) :
    (dualDensitySectionEquiv g hμ t).tsupport = t.tsupport := by
  simp [dualDensitySectionEquiv]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
/-- Transport of sections to the copy of `V` carrying the metric `g` is linear over the smooth
functions. -/
private theorem contMDiffSectionEquiv_mem_differentialOperators
    (g : ContinuousRiemannianMetric F V) :
    (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) g).toLinearMap ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, WithFiberMetric g⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun f s ↦ by
    ext x
    simp [WithFiberMetric.contMDiffSectionEquiv_apply, ContMDiffSection.smul_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
private theorem contMDiffSectionEquiv_symm_mem_differentialOperators
    (g : ContinuousRiemannianMetric F V) :
    (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) g).symm.toLinearMap ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, WithFiberMetric g⟯ Cₛ^∞⟮I; F, V⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun f s ↦ by
    ext x
    simp [WithFiberMetric.contMDiffSectionEquiv_symm_apply, ContMDiffSection.smul_apply]

end DualDensity

/-! ### Transfer to a Riemannian volume -/

section Riemannian

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

-- The Riemannian density of degree `dim M` is a section of the density line `DensityBundle I M`.
local instance : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable (I M) in
/-- The Riemannian density, as a smooth section of the density line. -/
private def riemannianDensitySection : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯ :=
  ⟨fun x ↦ riemannianDensity I M (finrank ℝ E) x, contMDiff_riemannianDensity⟩

private theorem riemannianDensitySection_ne_zero (x : M) : riemannianDensitySection I M x ≠ 0 :=
  riemannianDensity_ne_zero x

variable [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Writing a section of the dual-density bundle as `g(t, ·) ρ`, for the Riemannian density `ρ`,
its pairing with `s` integrates to `∫ g(t, s) dV`. -/
private theorem integralDensity_dualDensitySectionEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    {t s : Cₛ^∞⟮I; F, V⟯} (h : IsCompact t.tsupport ∨ IsCompact s.tsupport) :
    integralDensity (fun x ↦ dualDensitySectionEquiv g riemannianDensitySection_ne_zero t x (s x)) =
      ∫ x, ⟪WithFiberMetric.contMDiffSectionEquiv g.toContinuousRiemannianMetric t x,
        WithFiberMetric.contMDiffSectionEquiv g.toContinuousRiemannianMetric s x⟫
        ∂riemannianVolume I M := by
  set e := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) g.toContinuousRiemannianMetric
  have hc : IsCompact (e t).tsupport ∨ IsCompact (e s).tsupport := by
    simpa [e, WithFiberMetric.tsupport_contMDiffSectionEquiv] using h
  rw [integral_riemannianVolume_eq_integralDensity (m := finrank ℝ E)
    (ContMDiffSection.continuous_inner (e t) (e s)) (ContMDiffSection.hasCompactSupport_inner hc)]
  congr 1
  funext x
  simp [e, dualDensitySectionEquiv_apply_apply, riemannianDensitySection]

variable [T2Space M]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Under the identification of `V` with its dual-density bundle by a fibre metric and the
Riemannian density, the uniqueness of density transposes is the fundamental lemma for sections. -/
private theorem IsDensityTranspose.unique_of_contMDiffRiemannianMetric
    (gV : ContMDiffRiemannianMetric I ∞ F V) (h₁ : P.IsDensityTranspose Q₁)
    (h₂ : P.IsDensityTranspose Q₂) : Q₁ = Q₂ := by
  ext σ : 1
  set ΦV := dualDensitySectionEquiv gV riemannianDensitySection_ne_zero
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gV.toContinuousRiemannianMetric
  suffices eV (ΦV.symm (Q₁ σ)) - eV (ΦV.symm (Q₂ σ)) = 0 by simpa [sub_eq_zero] using this
  refine ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero
    (μ := riemannianVolume I M) fun s hs ↦ ?_
  obtain ⟨s, rfl⟩ := eV.surjective s
  have hs' : IsCompact s.tsupport := by
    simpa [eV, WithFiberMetric.tsupport_contMDiffSectionEquiv] using hs
  -- Both pairings are `∫ σ(P s)`, by the defining identity of a density transpose.
  have key (Q : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) (h : P.IsDensityTranspose Q) :
      ∫ x, ⟪eV s x, eV (ΦV.symm (Q σ)) x⟫ ∂riemannianVolume I M =
        integralDensity (fun x ↦ σ x (P s x)) := by
    rw [h s σ (.inl hs'), ← ΦV.apply_symm_apply (Q σ),
      integralDensity_dualDensitySectionEquiv gV (.inr hs'), LinearEquiv.symm_apply_apply]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, inner_sub_right]
  rw [integral_sub (ContMDiffSection.integrable_inner (.inl hs))
    (ContMDiffSection.integrable_inner (.inl hs)), key Q₁ h₁, key Q₂ h₂, sub_self]

variable [FiniteDimensional ℝ F'] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)]

omit [ContMDiffVectorBundle ∞ F V I] [T2Space M] in
/-- Under the identifications of `V` and `W` with their dual-density bundles by fibre metrics and
the Riemannian density, a formal adjoint `A` of `P` for the Riemannian volume, read on the copies of
`V` and `W` carrying the metrics, is a density transpose of `P`. -/
private theorem isDensityTranspose_of_isFormalAdjoint (gV : ContMDiffRiemannianMetric I ∞ F V)
    (gW : ContMDiffRiemannianMetric I ∞ F' W) (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    {A : Cₛ^∞⟮I; F', WithFiberMetric gW.toContinuousRiemannianMetric⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F, WithFiberMetric gV.toContinuousRiemannianMetric⟯}
    (hAs : ∀ t, (A t).tsupport ⊆ t.tsupport)
    (hA : ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint A
      (riemannianVolume I M)) :
    P.IsDensityTranspose ((dualDensitySectionEquiv gV riemannianDensitySection_ne_zero).toLinearMap
      ∘ₗ (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap ∘ₗ A ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ
      (dualDensitySectionEquiv gW riemannianDensitySection_ne_zero).symm.toLinearMap) := by
  set ΦW := dualDensitySectionEquiv gW riemannianDensitySection_ne_zero
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gV.toContinuousRiemannianMetric
  set eW := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gW.toContinuousRiemannianMetric
  intro s σ hsσ
  obtain ⟨t, rfl⟩ := ΦW.surjective σ
  have ht : IsCompact s.tsupport ∨ IsCompact t.tsupport := by
    simpa only [ΦW, tsupport_dualDensitySectionEquiv] using hsσ
  have hAt : IsCompact (eV.symm (A (eW t))).tsupport ∨ IsCompact s.tsupport := by
    refine ht.symm.imp (fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) ?_)
      _root_.id
    simpa [eV, eW, WithFiberMetric.tsupport_contMDiffSectionEquiv_symm,
      WithFiberMetric.tsupport_contMDiffSectionEquiv] using hAs (eW t)
  have hPs : IsCompact t.tsupport ∨ IsCompact (P s).tsupport :=
    ht.symm.imp _root_.id fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) (hP s)
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [integralDensity_dualDensitySectionEquiv gW hPs,
    integralDensity_dualDensitySectionEquiv gV hAt, LinearEquiv.apply_symm_apply]
  calc ∫ x, ⟪eW t x, eW (P s) x⟫ ∂riemannianVolume I M
      = ∫ x, ⟪(eW.toLinearMap ∘ₗ P ∘ₗ eV.symm.toLinearMap) (eV s) x, eW t x⟫
          ∂riemannianVolume I M := by
        simp [real_inner_comm]
    _ = ∫ x, ⟪eV s x, A (eW t) x⟫ ∂riemannianVolume I M :=
        hA.integral_inner_eq
          (by simpa [eV, eW, WithFiberMetric.tsupport_contMDiffSectionEquiv] using ht)
    _ = ∫ x, ⟪A (eW t) x, eV s x⟫ ∂riemannianVolume I M := by
        simp [real_inner_comm]

variable [I.Boundaryless] [ContMDiffVectorBundle ∞ F' W I]

/-- A formal adjoint for the Riemannian volume, read through fibre metrics and the Riemannian
density, gives a density transpose of the same order. -/
private theorem exists_isDensityTranspose_of_contMDiffRiemannianMetric
    (gV : ContMDiffRiemannianMetric I ∞ F V) (gW : ContMDiffRiemannianMetric I ∞ F' W) {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
        Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ m,
      P.IsDensityTranspose Q := by
  -- `P` read on the copies of `V` and `W` carrying the metrics, and its formal adjoint.
  have hP' := comp_mem_differentialOperators
    (contMDiffSectionEquiv_mem_differentialOperators (I := I) gW.toContinuousRiemannianMetric)
    (comp_mem_differentialOperators hP (contMDiffSectionEquiv_symm_mem_differentialOperators
      (I := I) gV.toContinuousRiemannianMetric))
  rw [add_zero, zero_add] at hP'
  have hA := formalAdjoint_riemannianVolume_mem_differentialOperators hP'
  refine ⟨_, ?_, isDensityTranspose_of_isFormalAdjoint gV gW
    (tsupport_differentialOperators_section_apply_subset hP)
    (tsupport_differentialOperators_section_apply_subset hA)
    (isFormalAdjoint_formalAdjoint_riemannianVolume_of_mem_differentialOperators hP')⟩
  simpa using comp_mem_differentialOperators
    (dualDensitySectionEquiv_mem_differentialOperators gV riemannianDensitySection_ne_zero)
    (comp_mem_differentialOperators (contMDiffSectionEquiv_symm_mem_differentialOperators _)
      (comp_mem_differentialOperators hA
        (comp_mem_differentialOperators (contMDiffSectionEquiv_mem_differentialOperators _)
          (dualDensitySectionEquiv_symm_mem_differentialOperators gW
            riemannianDensitySection_ne_zero))))

end Riemannian

/-! ### Existence and uniqueness -/

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- To prove a statement, it suffices to prove it for an arbitrary smooth Riemannian metric on `M`
and the Borel σ-algebra. -/
private theorem of_forall_riemannianBundle {p : Prop}
    (h : ∀ [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
      [MeasurableSpace M] [BorelSpace M], p) : p := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  borelize M
  exact h

/-- **Uniqueness of density transposes.** On a σ-compact Hausdorff manifold, a linear operator
between smooth sections of vector bundles of finite rank has at most one density transpose. -/
theorem IsDensityTranspose.unique (h₁ : P.IsDensityTranspose Q₁) (h₂ : P.IsDensityTranspose Q₂) :
    Q₁ = Q₂ := by
  have := VectorBundle.isTopologicalAddGroup ℝ F V
  have := VectorBundle.continuousSMul ℝ F V
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  exact of_forall_riemannianBundle (I := I) (M := M)
    (IsDensityTranspose.unique_of_contMDiffRiemannianMetric gV h₁ h₂)

/-- A density transpose of `P` is `LinearMap.densityTranspose P`. -/
theorem IsDensityTranspose.densityTranspose_eq (h : P.IsDensityTranspose Q) :
    P.densityTranspose = Q :=
  h.isDensityTranspose_densityTranspose.unique h

/-- If `P` has a density transpose, then `LinearMap.densityTranspose P` is characterized as the
density transpose of `P`. -/
theorem IsDensityTranspose.densityTranspose_eq_iff (h : P.IsDensityTranspose Q) :
    P.densityTranspose = Q₁ ↔ P.IsDensityTranspose Q₁ := by
  rw [h.densityTranspose_eq]
  exact ⟨fun h' ↦ h' ▸ h, h.unique⟩

variable [I.Boundaryless] [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]

/-- **Density transposes of differential operators.** On a σ-compact Hausdorff manifold without
boundary, every differential operator of order at most `m` between smooth vector bundles of finite
rank has a density transpose, again a differential operator of order at most `m`. -/
theorem exists_isDensityTranspose_of_mem_differentialOperators {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
        Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ m,
      P.IsDensityTranspose Q := by
  have := VectorBundle.isTopologicalAddGroup ℝ F V
  have := VectorBundle.continuousSMul ℝ F V
  have := VectorBundle.isTopologicalAddGroup ℝ F' W
  have := VectorBundle.continuousSMul ℝ F' W
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  obtain ⟨gW⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F') (E := W)
  exact of_forall_riemannianBundle (I := I) (M := M)
    (exists_isDensityTranspose_of_contMDiffRiemannianMetric gV gW hP)

/-- `LinearMap.densityTranspose P` is a density transpose of a differential operator `P`. -/
theorem isDensityTranspose_densityTranspose_of_mem_differentialOperators {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.IsDensityTranspose P.densityTranspose :=
  (exists_isDensityTranspose_of_mem_differentialOperators hP).choose_spec.2
    |>.isDensityTranspose_densityTranspose

/-- The density transpose of a differential operator of order at most `m` has order at most
`m`. -/
theorem densityTranspose_mem_differentialOperators {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.densityTranspose ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ m := by
  obtain ⟨Q, hQ, h⟩ := exists_isDensityTranspose_of_mem_differentialOperators hP
  rwa [h.densityTranspose_eq]

/-- **Density transposition reverses composition.** For differential operators `P : Γ(V) → Γ(W)`
and `R : Γ(W) → Γ(U)`, the density transpose of `R ∘ P` is `Pᵗ ∘ Rᵗ`. -/
theorem densityTranspose_comp [FiniteDimensional ℝ F''] [ContMDiffVectorBundle ∞ F'' U I]
    {R : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯} {m k : ℕ}
    (hR : R ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F'', U⟯ k)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    (R ∘ₗ P).densityTranspose = P.densityTranspose ∘ₗ R.densityTranspose :=
  ((isDensityTranspose_densityTranspose_of_mem_differentialOperators hR).comp
    (isDensityTranspose_densityTranspose_of_mem_differentialOperators hP)
    (tsupport_differentialOperators_section_apply_subset hP)
    (tsupport_differentialOperators_section_apply_subset
      (densityTranspose_mem_differentialOperators hR))).densityTranspose_eq

end LinearMap
