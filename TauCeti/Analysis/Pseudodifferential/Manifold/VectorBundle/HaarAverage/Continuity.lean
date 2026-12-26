/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Classical
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Continuity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Averages
import TauCeti.Geometry.Diffeomorphism.Action
import TauCeti.Geometry.Manifold.VectorBundle.FiberMap
import TauCeti.Topology.VectorBundle.Dual

/-!
# Conjugates of a pseudodifferential operator by a compact group depend continuously on the group

Let `M` be a compact manifold of positive dimension, `E` and `F` smooth complex vector bundles of
finite rank over `M`, and let a compact Lie group `G` act smoothly on `M`, `E` and `F`. An element
`g ∈ G` moves a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` to its
conjugate `g ∘ P ∘ g⁻¹`, which is a classical pseudodifferential operator of order `m`. This file
proves that `g ↦ g ∘ P ∘ g⁻¹` is continuous for the topology of the classical pseudodifferential
operators of order `m`, in which the symbols of all matrix entries in all charts converge in every
coefficient and remainder seminorm. In particular the principal symbols and all lower-order terms
of the conjugates depend continuously on `g`, in the `C^∞` topology.

As in `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Classical`, the action
is given by diffeomorphisms `ρ g` of `M` and by fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` smooth in trivializations jointly in `g` and the point, and the
conjugate is `s ↦ Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))`, where `σ_g s` is the section with
`(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`.

* `TauCeti.exists_continuousMap_sectionClassicalPseudodifferentialOperators_forall_apply_eq`: the
  conjugates of `P` form a continuous map from `G` to the classical pseudodifferential operators of
  order `m`;
* `exists_continuousMap_sectionClassicalPseudodifferentialOperators_of_isContMDiff`, in the
  namespace `TauCeti`: the same for smooth isometric actions `Φ` on `E` and `Ψ` on `F`
  (`TauCeti.IsometricBundleAction`), where the conjugate `Q g` satisfies `(Q g) (g · u) = g · P u`.

## The argument

For fixed `s` and `x` the vector `(g ∘ P ∘ g⁻¹) s (x)` depends continuously on `g`, because `P` maps
smooth families of sections to continuous families. The average of the conjugates over any finite
measure on `G` is a classical pseudodifferential operator of order `m`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral`). The
closed graph theorem and the Montel property of the classical symbols turn these two facts into
continuity in every seminorm
(`continuous_of_forall_exists_apply_eq_integral`, in the namespace
`TauCeti.sectionClassicalPseudodifferentialOperators`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (the conjugates of an operator by a compact group depend
  continuously on the group element, so that they can be averaged).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] {m : ℝ}

section FibreMaps

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
    fun p : G × M ↦ (ρ p.1).symm p.2)
  (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
          (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
        {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
  (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
          (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
  (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
  (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))

include hρ hΨ hσ in
omit [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The section `σ_g s`, with `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`, is smooth jointly in `g` and the
point. -/
private theorem contMDiff_totalSpaceMk_moved_section (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 s z.2) := by
  have h := contMDiff_totalSpaceMk_apply_of_forall_contMDiffOn (A := fun p : G × M ↦ Ψ p.1 p.2)
    (f := Prod.snd) (h := fun p : G × M ↦ (ρ p.1).symm p.2)
    (fun t _ t' _ v ↦ (hΨ t t' v).mono fun p hp ↦ hp.symm) hρ (s := fun p ↦ s p.2)
    (s.contMDiff.comp contMDiff_snd)
  -- `(g, x) ↦ ρ g x` is smooth, being `(g, x) ↦ (ρ g⁻¹)⁻¹ x`.
  have hρ' : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ ρ p.1 p.2 :=
    (hρ.comp (((contMDiff_inv IG ∞).comp contMDiff_fst).prodMk contMDiff_snd)).congr fun p ↦ by
      simp only [Function.comp_apply, map_inv]
      rfl
  refine (h.comp (contMDiff_fst.prodMk hρ')).congr fun z ↦ ?_
  simp only [Function.comp_apply, ← hσ]
  exact congrArg (fun y ↦ TotalSpace.mk' V y (σ z.1 s y)) ((ρ z.1).symm_apply_apply z.2).symm

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]

include hρ hΦ hΨ hσ in
/-- The values of the conjugates of a pseudodifferential operator depend continuously on the group
element. -/
private theorem continuous_conjugate_apply
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    Continuous fun g ↦ Φ g x (P (σ g s) ((ρ g).symm x)) := by
  have hρx : Continuous fun g : G ↦ (g, x) := continuous_id.prodMk continuous_const
  have hv := (continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators hP
    (IY := IG) (u := fun g ↦ σ g s) (contMDiff_totalSpaceMk_moved_section hρ hΨ σ hσ s)).comp
      (continuous_id.prodMk (hρ.continuous.comp hρx))
  have h := contMDiff_totalSpaceMk_apply_of_forall_contMDiffOn (n := 0) (IN := IG)
    (I₁ := 𝓘(ℝ, CoordinateSpace n)) (I₂ := 𝓘(ℝ, CoordinateSpace n)) (A := fun g : G ↦ Φ g x)
    (f := fun g : G ↦ (ρ g).symm x) (h := fun _ ↦ x)
    (fun t _ t' _ w ↦ contMDiffOn_zero_iff.2
      ((hΦ t t' w).continuousOn.comp hρx.continuousOn fun _ hg ↦ hg))
    contMDiff_const (contMDiff_zero_iff.2 hv)
  exact (FiberBundle.totalSpaceMk_isInducing W F x).continuous_iff.2 h.continuous

variable [NeZero n] [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G] [CompactSpace G]

include hρ hΦ hΨ hσ in
/-- **Conjugation continuity.** Let `M` be a compact manifold of positive dimension, `E` and `F`
smooth complex vector bundles of finite rank over `M`, and let a compact Lie group `G` act on `M` by
diffeomorphisms `ρ g`, with fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}`, all smooth jointly in `g` and the point. Let `σ g s` be the section
of `E` with `(σ g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, the conjugates

`(Q g) s (x) = Φ_g(x) (P (σ g s) ((ρ g)⁻¹ x))`

are classical pseudodifferential operators of order `m`, and `g ↦ Q g` is continuous in every
coefficient and remainder seminorm of the symbols of their matrix entries. -/
theorem exists_continuousMap_sectionClassicalPseudodifferentialOperators_forall_apply_eq
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : C(G, sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m), ∀ g s x, (Q g).val s x = Φ g x (P (σ g s) ((ρ g).symm x)) := by
  borelize G
  have hcont := continuous_conjugate_apply hρ hΦ hΨ σ hσ hP
  have havg (ν : Measure G) [IsFiniteMeasure ν] :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral ν hρ hΦ hΨ σ
      hσ hP
  -- The conjugate by `g` is the average over the point mass at `g`.
  have hQ (g : G) : ∃ Q : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m, ∀ s x, Q.val s x = Φ g x (P (σ g s) ((ρ g).symm x)) := by
    obtain ⟨Q, hQm, hQ⟩ := havg (.dirac g)
    refine ⟨⟨Q, hQm⟩, fun s x ↦ ?_⟩
    have := separatingDual_fiber (𝕜 := ℂ) (F := W) (V := F) x
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ ?_
    rw [(hQ s x φ).2, integral_dirac]
  choose Q hQ using hQ
  open sectionClassicalPseudodifferentialOperators in
  refine ⟨⟨Q, continuous_of_forall_exists_apply_eq_integral (fun s x φ ↦ ?_) fun ν _ ↦ ?_⟩, hQ⟩
  · simp only [hQ]
    exact φ.continuous.comp (hcont s x)
  · obtain ⟨A, hAm, hA⟩ := havg ν
    exact ⟨⟨A, hAm⟩, fun s x φ ↦ by simp only [hQ, (hA s x φ).2]⟩

end FibreMaps

section IsometricAction

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
  [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G] [CompactSpace G]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [MulAction G M] [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}

/-- **Conjugation continuity for a smooth isometric action.** Let a compact Lie group `G` act
smoothly on a compact manifold `M` of positive dimension, and by smooth isometric actions `Φ` on `E`
and `Ψ` on `F`. For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, there is
a continuous map `Q` from `G` to the classical pseudodifferential operators of order `m` such that
`Q g = g ∘ P ∘ g⁻¹`: if `v = g · u` for smooth sections `u`, `v` of `E`, then
`(Q g) v = g · P u`. -/
theorem exists_continuousMap_sectionClassicalPseudodifferentialOperators_of_isContMDiff
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : C(G, sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m), ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ x, v x = Φ g x (u (g⁻¹ • x))) → ∀ x, (Q g).val v x = Ψ g x (P u (g⁻¹ • x)) := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  -- Move smooth sections of `E` by `g⁻¹`.
  choose σ hσ using fun g u ↦ hΦ.exists_contMDiffSection_apply_eq g⁻¹ u
  -- For `ρ = Diffeomorph.smulMonoidHom _ ∞ G M`, by definition `ρ g` is the map `g • ·` and
  -- `(ρ g).symm x` is `g⁻¹ • x`.
  obtain ⟨Q, hQ⟩ := exists_continuousMap_sectionClassicalPseudodifferentialOperators_forall_apply_eq
    (IG := IG) (ρ := Diffeomorph.smulMonoidHom 𝓘(ℝ, CoordinateSpace n) ∞ G M)
    (Φ := fun g x ↦ (Ψ g x).toContinuousLinearMap)
    (Ψ := fun g x ↦ ((Φ.linearIsometryEquiv g x).symm.toContinuousLinearEquiv :
      E x →L[ℂ] E (g⁻¹ • x)))
    (contMDiff_inv_smul IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (IsometricBundleAction.isContMDiff_iff.1 hΨ) hΦ.contMDiffOn_linearIsometryEquiv_symm σ
    (fun g u x ↦ (hσ g u _).trans (Φ.linearIsometryEquiv_symm_apply_section g u x).symm) hP
  refine ⟨Q, fun g u v hv x ↦ (hQ g v x).trans ?_⟩
  -- Moving `v = g · u` back by `g⁻¹` gives `u`.
  have huv : σ g v = u := ContMDiffSection.ext fun y ↦ by
    have key : ∀ k : G, k = 1 → Φ k y (u (k⁻¹ • y)) = u y := by
      rintro k rfl
      exact Φ.map_one u y
    rw [hσ, hv, ← Φ.map_mul g⁻¹ g u y, key _ (inv_mul_cancel g)]
  rw [huv]
  rfl

end IsometricAction

end TauCeti
