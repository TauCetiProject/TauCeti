/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Diffeomorph
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
public import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.JointContinuity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.TrivialLineBundle

/-!
# Pushforwards of pseudodifferential operators by a compact group are jointly continuous

Let `M` be a `σ`-compact manifold of positive dimension on which a compact Lie group `G` acts
smoothly by diffeomorphisms `ρ g`. The pushforward `(ρ g)_* P : u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹` of a
classical pseudodifferential operator `P` of order `m` on `C^∞(M, ℂ)` is one of order `m`. This file
proves that it depends continuously on `g` and `P` in the topology of the classical
pseudodifferential operators of order `m`, in which the chart symbols converge in every coefficient
and remainder seminorm.

* `TauCeti.continuous_uncurry_pushforwardOperator_classicalPseudodifferentialOperators`:
  `(g, P) ↦ (ρ g)_* P` is continuous;
* `TauCeti.continuous_pushforwardOperator_classicalPseudodifferentialOperators`: the special case
  of a fixed operator `P`;
* `TauCeti.exists_continuous_seminorm_forall_pushforwardOperator_le`: every continuous seminorm of
  `(ρ g)_* P` is bounded, uniformly in `g`, by a continuous seminorm of `P`;
* `TauCeti.exists_continuousLinearMap_apply_eq_integral_pushforwardOperator`: averaging the
  pushforwards over a finite measure on `G` is a continuous linear map.

The functions on `M` are the sections of the trivial line bundle, and the operators on functions
are those on this bundle, with the same topology
(`TauCeti.classicalPseudodifferentialOperators.trivialLineBundleCLE`). The statements are thus
special cases of those for operators between vector bundles, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.JointContinuity`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (the conjugates of an operator by a compact group depend
  continuously on the group element, so that they can be averaged).
-/

public section

noncomputable section

open Bundle Diffeomorph MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {m : ℝ}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

/-- The identity maps from the fibres of the trivial line bundle over `f p` to those over `h p` are
smooth in trivializations. -/
private theorem contMDiffOn_trivial_id {f h : G × M → M}
    (t : Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [MemTrivializationAtlas t]
    (t' : Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [MemTrivializationAtlas t'] (w : ℂ)
    (S : Set (G × M)) :
    ContMDiffOn (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      (fun p ↦ t'.continuousLinearMapAt ℂ (h p)
        ((ContinuousLinearMap.id ℂ ℂ : Bundle.Trivial M ℂ (f p) →L[ℂ] Bundle.Trivial M ℂ (h p))
          (t.symmL ℂ (f p) w))) S := by
  obtain rfl := Bundle.Trivial.eq_trivialization M ℂ t
  obtain rfl := Bundle.Trivial.eq_trivialization M ℂ t'
  refine (contMDiffOn_const (c := w)).congr fun p _ ↦ ?_
  simp

/-- An action on `M` by diffeomorphisms `ρ g` moves the sections of the trivial line bundle: the
section `σ g s` is `s ∘ ρ g`, and the maps `Φ g x` and `Ψ g y` between the fibres are the identity
of `ℂ`, which is smooth in trivializations. -/
private theorem exists_fibreMaps_trivial [Group G]
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)) :
    ∃ (Φ : ∀ (g : G) (x : M), Bundle.Trivial M ℂ ((ρ g).symm x) →L[ℂ] Bundle.Trivial M ℂ x)
      (Ψ : ∀ (g : G) (y : M), Bundle.Trivial M ℂ y →L[ℂ] Bundle.Trivial M ℂ ((ρ g).symm y))
      (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯ →
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯),
      (∀ (t : Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [MemTrivializationAtlas t]
        (t' : Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [MemTrivializationAtlas t'] (w : ℂ),
          ContMDiffOn (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
            (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
              (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
            {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet}) ∧
      (∀ (t : Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [MemTrivializationAtlas t]
        (t' : Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [MemTrivializationAtlas t'] (v : ℂ),
          ContMDiffOn (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
            (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
              (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
            {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet}) ∧
      (∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) ∧ (∀ g x (w : ℂ), Φ g x w = w) ∧
      ∀ g s, σ g s = ContMDiffSection.trivialEquiv.symm
        ((ρ g).compRightComplexAlgEquiv (ContMDiffSection.trivialEquiv s)) :=
  ⟨fun _ _ ↦ .id ℂ ℂ, fun _ _ ↦ .id ℂ ℂ, _, fun t _ t' _ w ↦ contMDiffOn_trivial_id t t' w _,
    fun t _ t' _ w ↦ contMDiffOn_trivial_id t t' w _, fun g s y ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ ↦ rfl⟩

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [Group G] [LieGroup I ∞ G] [CompactSpace G] [T2Space G] [FiniteDimensional ℝ E]
  [I.Boundaryless] [NeZero n]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
    fun p : G × M ↦ (ρ p.1).symm p.2)

include hρ in
/-- **Conjugation is jointly continuous.** Let a compact Lie group `G` act on a `σ`-compact manifold
`M` of positive dimension by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth. The
pushforward `(ρ g)_* P`, `u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹`, of a classical pseudodifferential operator `P`
of order `m` on the complex-valued smooth functions on `M` depends continuously on the pair `(g, P)`
in the topology of the classical pseudodifferential operators of order `m`. -/
theorem continuous_uncurry_pushforwardOperator_classicalPseudodifferentialOperators :
    Continuous fun p : G × classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      (⟨(ρ p.1).pushforwardOperator p.2,
        pushforwardOperator_mem_classicalPseudodifferentialOperators (ρ p.1) p.2.property⟩ :
          classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  let e := classicalPseudodifferentialOperators.trivialLineBundleCLE (n := n) (M := M) (m := m)
  obtain ⟨Φ, Ψ, σ, hΦ, hΨ, hσ, hΦ', hσ'⟩ := exists_fibreMaps_trivial (I := I) ρ
  obtain ⟨T, hTc, hT⟩ :=
    sectionClassicalPseudodifferentialOperators.exists_continuousLinearMap_forall_apply_eq
      (m := m) hρ hΦ hΨ hσ
  refine (e.symm.continuous.comp (hTc.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)))).congr fun p ↦ ?_
  refine Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦ ?_
  simp [e, hT, hΦ', hσ']

include hρ in
/-- **Conjugation continuity.** For a classical pseudodifferential operator `P` of order `m` on the
complex-valued smooth functions on `M`, the pushforward `(ρ g)_* P`, `u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹`, by
a smooth action `ρ` of a compact Lie group depends continuously on `g` in the topology of the
classical pseudodifferential operators of order `m`. -/
theorem continuous_pushforwardOperator_classicalPseudodifferentialOperators
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    Continuous fun g ↦ (⟨(ρ g).pushforwardOperator P,
      pushforwardOperator_mem_classicalPseudodifferentialOperators (ρ g) hP⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  (continuous_uncurry_pushforwardOperator_classicalPseudodifferentialOperators hρ).comp
    (.prodMk_left ⟨P, hP⟩)

include hρ in
/-- **Uniform seminorm bounds for conjugation.** Let a compact Lie group `G` act smoothly on `M` by
diffeomorphisms `ρ g`. For every continuous seminorm `p` on the classical pseudodifferential
operators of order `m`, such as a coefficient or remainder seminorm of a chart symbol, there is a
continuous seminorm `q` with `p ((ρ g)_* P) ≤ q P` for all `g ∈ G` and all `P`. -/
theorem exists_continuous_seminorm_forall_pushforwardOperator_le
    {p : Seminorm ℂ (classicalPseudodifferentialOperators (n := n) (M := M) m)}
    (hp : Continuous p) :
    ∃ q : Seminorm ℂ (classicalPseudodifferentialOperators (n := n) (M := M) m), Continuous q ∧
      ∀ g (P : classicalPseudodifferentialOperators m), p ⟨(ρ g).pushforwardOperator P,
        pushforwardOperator_mem_classicalPseudodifferentialOperators (ρ g) P.property⟩ ≤ q P := by
  let T (g : G) : classicalPseudodifferentialOperators (n := n) (M := M) m →ₗ[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) m :=
    { toFun P := ⟨(ρ g).pushforwardOperator P,
        pushforwardOperator_mem_classicalPseudodifferentialOperators (ρ g) P.property⟩
      map_add' P P' := by ext; simp
      map_smul' c P := by ext; simp }
  have hT : Continuous fun z : G × classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      T z.1 z.2 :=
    continuous_uncurry_pushforwardOperator_classicalPseudodifferentialOperators hρ
  obtain ⟨q, hq, hpq⟩ :=
    Seminorm.exists_continuous_forall_comp_le (𝕜 := ℂ)
      (E := classicalPseudodifferentialOperators (n := n) (M := M) m) (isCompact_univ (X := G))
      (T := T) hT.continuousOn hp
  exact ⟨q, hq, fun g ↦ hpq g (mem_univ g)⟩

include hρ in
/-- **Averaging is continuous.** Let a compact Lie group `G` act smoothly on `M` by diffeomorphisms
`ρ g`, and let `ν` be a finite measure on `G`, such as a Haar measure. There is a continuous linear
map `A` from the classical pseudodifferential operators of order `m` to themselves such that `A P`
is the average of the pushforwards of `P`: `(A P) u (x) = ∫ ((ρ g)_* P) u (x) dν(g)`. In particular
every continuous seminorm of the average is bounded by a continuous seminorm of `P`. -/
theorem exists_continuousLinearMap_apply_eq_integral_pushforwardOperator [MeasurableSpace G]
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν] :
    ∃ A : classicalPseudodifferentialOperators (n := n) (M := M) m →L[ℂ]
        classicalPseudodifferentialOperators (n := n) (M := M) m, ∀ P u x,
      Integrable (fun g ↦ (ρ g).pushforwardOperator P.val u x) ν ∧
        (A P).val u x = ∫ g, (ρ g).pushforwardOperator P.val u x ∂ν := by
  let e := classicalPseudodifferentialOperators.trivialLineBundleCLE (n := n) (M := M) (m := m)
  obtain ⟨Φ, Ψ, σ, hΦ, hΨ, hσ, hΦ', hσ'⟩ := exists_fibreMaps_trivial (I := I) ρ
  obtain ⟨A, hA⟩ :=
    sectionClassicalPseudodifferentialOperators.exists_continuousLinearMap_forall_apply_eq_integral
      (m := m) hρ hΦ hΨ hσ ν
  refine ⟨e.symm.toContinuousLinearMap ∘L A ∘L e.toContinuousLinearMap, fun P u x ↦ ?_⟩
  simpa [e, hΦ', hσ'] using hA (e P) (ContMDiffSection.trivialEquiv.symm u) x (.id ℂ ℂ)

end TauCeti
