/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smoothness of a family of connections is tested on finitely many sections

A family `∇ᵖ` of connections on a smooth vector bundle `V → M` is smooth
(`TauCeti.Manifold.IsSmoothConnectionFamily`) when the sections `∇ᵖ_X σ` are jointly smooth in the
parameter and the point of `M` for all smooth vector fields `X` and sections `σ`. Over a compact
manifold this file reduces the condition to finitely many pairs `(X_a, w_k)` that depend on neither
the family nor its members
(`TauCeti.Manifold.exists_forall_isSmoothConnectionFamily_iff`).

The vector fields `X_a` and the sections `w_k` are finite Parseval frames
(`IsCompact.exists_sum_inner_smul_apply_eq`) for auxiliary metrics. With smooth coefficients
`X = ∑ₐ ξₐ X_a` and `σ = ∑ₖ fₖ w_k`, the Leibniz rule gives

`∇ᵖ_X σ = ∑ₖ (fₖ ∑ₐ ξₐ ∇ᵖ_{X_a} w_k + (X fₖ) w_k)`,

in which only the sections `∇ᵖ_{X_a} w_k` depend on `p`.

The finiteness matters for families that are only continuous in the parameter: the finitely many
sections `∇ᵖ_{X_a} w_k` are a point of a product of finitely many copies of the space of smooth
sections of `V`, which is metrizable, although the condition on all `X` and `σ` involves uncountably
many of them.

## Main results

* `TauCeti.Manifold.exists_forall_isSmoothConnectionFamily_iff`: the finite test for smooth families
  of connections.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (connections in local frames).
-/

public section

open Bundle Set CovariantDerivative
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- Over a compact manifold, the smooth sections of a bundle of finite rank are the combinations,
with smooth coefficients, of finitely many of them. -/
private theorem exists_forall_eq_sum_smul [CompactSpace M] :
    ∃ (N : ℕ) (s : Fin N → Cₛ^∞⟮I; F, V⟯), ∀ σ : Π x : M, V x, CMDiff ∞ (T% σ) →
      ∃ f : Fin N → M → ℝ, (∀ i, CMDiff ∞ (f i)) ∧ σ = ∑ i, f i • ⇑(s i) := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ F V := instIsContMDiffRiemannianBundle g
  obtain ⟨N, s, -, hs⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := I) (M := M) (n := ∞)
    (F := F) (V := V)
  refine ⟨N, s, fun σ hσ ↦ ⟨fun i x ↦ inner ℝ (s i x) (σ x),
    fun i ↦ (s i).contMDiff.inner_bundle hσ, funext fun x ↦ ?_⟩⟩
  simpa using (hs x (mem_univ x) (σ x)).symm

variable (I F V J P) in
/-- **Smoothness of a family of connections is tested on finitely many sections.** Over a compact
manifold `M` there are finitely many smooth vector fields `X_a` and smooth sections `w_k` of `V`
such that a family `∇ᵖ` of connections on `V` is smooth exactly when the sections `∇ᵖ_{X_a} w_k` are
jointly smooth in the parameter and the point of `M`. -/
theorem exists_forall_isSmoothConnectionFamily_iff [CompactSpace M] :
    ∃ (N K : ℕ) (X : Fin N → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (w : Fin K → Cₛ^∞⟮I; F, V⟯), ∀ cov : P → CovariantDerivative I F V,
        IsSmoothConnectionFamily J cov ↔ ∀ a k, ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
          fun q : P × M ↦ TotalSpace.mk' F q.2 (cov q.1 (w k) q.2 (X a q.2)) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨N, X, hX⟩ := exists_forall_eq_sum_smul (I := I) (F := E)
    (V := (TangentSpace I : M → Type _))
  obtain ⟨K, w, hw⟩ := exists_forall_eq_sum_smul (I := I) (F := F) (V := V)
  refine ⟨N, K, X, w, fun cov ↦ ⟨fun h a k ↦ h.contMDiff_apply (X a).contMDiff (w k).contMDiff,
    fun h ↦ ⟨fun Z σ hZ hσ ↦ ?_⟩⟩⟩
  obtain ⟨ξ, hξ, hZξ⟩ := hX Z hZ
  obtain ⟨f, hf, rfl⟩ := hw σ hσ
  have hdf (k) : CMDiff ∞ (fun x ↦ mvfderiv I (f k) x (Z x)) :=
    contMDiffOn_univ.1 ((hf k).contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
      hZ.contMDiffOn (by simp))
  -- The Leibniz rule for `σ = ∑ₖ fₖ wₖ` and `Z = ∑ₐ ξₐ Xₐ`.
  refine (ContMDiff.sum_sectionAlong (b := Prod.snd) Finset.univ
    (fun k (q : P × M) ↦ f k q.2 • ∑ a, ξ a q.2 • cov q.1 (w k) q.2 (X a q.2) +
      mvfderiv I (f k) q.2 (Z q.2) • w k q.2) contMDiff_snd fun k _ ↦
      (((hf k).comp contMDiff_snd).smul_totalSpace
        (ContMDiff.sum_sectionAlong (b := Prod.snd) Finset.univ
          (fun a (q : P × M) ↦ ξ a q.2 • cov q.1 (w k) q.2 (X a q.2)) contMDiff_snd fun a _ ↦
            ((hξ a).comp contMDiff_snd).smul_totalSpace (h a k))).add_sectionAlong
      (((hdf k).comp contMDiff_snd).smul_totalSpace ((w k).contMDiff.comp contMDiff_snd))).congr
    fun q ↦ ?_
  have hwd (k) : MDiffAt (T% (fun x ↦ w k x)) q.2 := (w k).contMDiff.mdifferentiable (by simp) q.2
  have hfd (k) : MDiffAt (f k) q.2 := (hf k).mdifferentiable (by simp) q.2
  rw [(cov q.1).isCovariantDerivativeOnUniv.sum fun k _ ↦ (hfd k).smul_section (hwd k), sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [(cov q.1).isCovariantDerivativeOnUniv.leibniz_apply (hwd k) (hfd k)]
  congr 2
  simp [hZξ]

end TauCeti.Manifold
