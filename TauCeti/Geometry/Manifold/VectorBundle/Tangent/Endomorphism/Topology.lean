/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Continuity of fibrewise operations on tangent endomorphisms

Let `g` be a binary operation on the endomorphisms `E →L[ℝ] E` of the model space that commutes
with conjugation by linear automorphisms, as algebraic expressions in endomorphisms do, and that is
`Cⁿ` on an open set `O` stable under conjugation. Applied in every fibre of the tangent endomorphism
bundle `End(TM)`, it sends two `Cⁿ` sections `A` and `B` with `(A x, B x) ∈ O` at every point to the
section `x ↦ g (A x, B x)`, which is `Cⁿ` by `ContMDiffAt.comp₂_hom_bundle`. This file proves that
this section depends continuously on `A` and `B` for the compact derivative topology
`ContMDiffSection.frameTopology` of any covering frame system, when the model space is locally
compact (`ContMDiffSection.continuous_frameTopology_of_apply_eq_hom`): the operation is a Nemytskii
operator on sections.

In the frames of the trivializations of `End(TM)` at the points of `M`, the coefficients of a
section are the conjugates of its values by the trivializations of the tangent bundle, so the
coefficients of `x ↦ g (A x, B x)` are `g` applied to those of `A` and `B`. The continuity then
follows from the continuity of superposition operators in the weak Whitney topology
(`ContMDiffMap.continuous_of_apply_eq_of_contDiffOn`), and the independence of the topology from
the covering frames (`ContMDiffSection.frameTopology_eq_of_covers`).

## Main results

* `ContMDiffSection.continuous_frameTopology_of_apply_eq_hom`: a conjugation-equivariant fibrewise
  operation on two continuous families of `Cⁿ` sections of `End(TM)` gives a continuous family.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞}
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- Reading a tangent endomorphism in the trivialization of `End(TM)` at `x₀` is conjugation by
the trivialization of the tangent bundle at `x₀`. -/
private theorem trivializationAt_hom_apply_snd {x₀ y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (C : TangentSpace I y →L[ℝ] TangentSpace I y) :
    (trivializationAt (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀
      ⟨y, C⟩).2 =
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y
        hy).conjContinuousAlgEquiv C := by
  rw [hom_trivializationAt_apply]
  exact ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hy C

/-- **Fibrewise operations on tangent endomorphisms are continuous.** Let
`g : (E →L[ℝ] E) × (E →L[ℝ] E) → E →L[ℝ] E` commute with conjugation by linear automorphisms and
be `Cⁿ` on an open set `O` stable under conjugation, and let the model space be locally compact.
For continuous families `A p` and `B p` of `Cⁿ` sections of `End(TM)` with `(A p x, B p x) ∈ O`
everywhere, a family of `Cⁿ` sections `S p` with `S p x = g (A p x, B p x)` is continuous for the
compact derivative topology of a covering frame system. -/
theorem continuous_frameTopology_of_apply_eq_hom [LocallyCompactSpace E]
    (hcover : ∀ x, ∃ i, x ∈ U i)
    {g : (E →L[ℝ] E) × (E →L[ℝ] E) → E →L[ℝ] E} {O : Set ((E →L[ℝ] E) × (E →L[ℝ] E))}
    (hO : IsOpen O) (hg : ContDiffOn ℝ n g O)
    (hOL : ∀ (L : E ≃L[ℝ] E) (a b : E →L[ℝ] E), (a, b) ∈ O →
      (L.conjContinuousAlgEquiv a, L.conjContinuousAlgEquiv b) ∈ O)
    (hgL : ∀ (L : E ≃L[ℝ] E) (a b : E →L[ℝ] E),
      L.conjContinuousAlgEquiv (g (a, b)) =
        g (L.conjContinuousAlgEquiv a, L.conjContinuousAlgEquiv b))
    {X : Type*} [TopologicalSpace X]
    {A B S : X → ContMDiffSection I (E →L[ℝ] E) n
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous A → Continuous B → (∀ p x, (A p x, B p x) ∈ O) →
      (∀ p x, S p x = g (A p x, B p x)) → Continuous S := by
  intro _ hA hB hAB hS
  -- Pass to the frames of the trivializations at the points of `M`.
  let T (x : M) :=
    trivializationAt (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
  let U' (x : M) : Opens M := ⟨(T x).baseSet, (T x).open_baseSet⟩
  have hU' : ∀ x, (U' x : Set M) ⊆ (T x).baseSet := fun _ ↦ subset_rfl
  have htop : frameTopology (I := I) (n := n) e U hU = frameTopology (I := I) (n := n) T U' hU' :=
    frameTopology_eq_of_covers e U hU hcover T U' hU'
      fun x ↦ ⟨x, Opens.mem_mk.mpr (FiberBundle.mem_baseSet_trivializationAt' x)⟩
  have hA' : @Continuous _ _ _ (frameTopology (I := I) (n := n) T U' hU') A := htop ▸ hA
  have hB' : @Continuous _ _ _ (frameTopology (I := I) (n := n) T U' hU') B := htop ▸ hB
  -- The local instance is the frame topology of `e`; replace it by that of `T`.
  change @Continuous _ _ _ (frameTopology (I := I) (n := n) e U hU) S
  rw [htop]
  let _ := frameTopology (I := I) (n := n) T U' hU'
  refine (continuous_frameTopology_iff_frameCoordinates T U' hU').mpr fun x₀ ↦ ?_
  have hbase (y : U' x₀) : (y : M) ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    have hy := hU' x₀ y.property
    simp only [T, hom_trivializationAt_baseSet, Set.mem_inter_iff, and_self] at hy
    exact hy
  -- The coefficients of `S p` are `g` applied to those of `A p` and `B p`.
  refine ContMDiffMap.continuous_of_apply_eq_of_contDiffOn hO hg
    (f := fun p ↦ ((T x₀).frameCoordinates (hU' x₀) (A p)).prodMkSpace
      ((T x₀).frameCoordinates (hU' x₀) (B p)))
    ((ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney I (U' x₀)).comp
      (((continuous_frameCoordinates T U' hU' x₀).comp hA').prodMk
        ((continuous_frameCoordinates T U' hU' x₀).comp hB'))) (fun p y ↦ ?_) (fun p y ↦ ?_)
  · simp only [ContMDiffMap.prodMkSpace_apply, Bundle.Trivialization.frameCoordinates_apply, T,
      trivializationAt_hom_apply_snd (hbase y)]
    exact hOL _ _ _ (hAB p y)
  · simp only [ContMDiffMap.prodMkSpace_apply, Bundle.Trivialization.frameCoordinates_apply, T,
      trivializationAt_hom_apply_snd (hbase y), hS p y]
    exact (trivializationAt_hom_apply_snd (hbase y) _).trans (hgL _ _ _)

end ContMDiffSection
