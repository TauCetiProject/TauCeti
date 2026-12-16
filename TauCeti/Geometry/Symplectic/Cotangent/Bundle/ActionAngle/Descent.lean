/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Basic
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.RegularValue

/-!
# Regularity of actions that factor through a projection

Let `Φ : M → T*Tⁿ` be a map into the cotangent bundle of the torus and `π : M → B` a projection.
Suppose its actions `I = TauCeti.CotangentBundle.torusActions` satisfy `I ∘ Φ = a ∘ π`.
We study the induced map `a : B → ℝⁿ`.

* `TauCeti.CotangentBundle.isOpenMap_of_actionAngle` establishes openness of `a` when `Φ` is open
  and `π` is a continuous surjection.
* `Topology.IsQuotientMap.not_exists_actionAngle_of_compactSpace` rules out such a factorization
  for a continuous open `Φ` with at least one action and a quotient map onto a nonempty compact
  base. The image of `a` would be both open and compact.
* `Manifold.IsSubmersion.contMDiffAt_of_actionAngle` and
  `Manifold.IsSubmersion.contMDiff_of_actionAngle` give `C^n` regularity of `a` on the image of
  a `C^n` submersion with boundaryless source model, hence on the whole base for a surjection,
  provided `Φ` is `C^n`.
* `Manifold.IsSubmersionAt.finiteDimensional_of_actionAngle` recovers finite-dimensional
  models for both manifolds from a local diffeomorphism and a submersion at a single point.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {M B : Type*} {π : M → B}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a : B → ι → ℝ}
  {Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
  (hΦa : ∀ y, torusActions p (Φ y) = a (π y))

include hΦa in
/-- The factorization of the actions, written as an equality of maps for composition rules. -/
theorem torusActions_comp_eq_of_actionAngle : torusActions p ∘ Φ = a ∘ π :=
  funext hΦa

variable [TopologicalSpace M] [TopologicalSpace B]

include hΦa in
/-- If the actions of an open map into the torus cotangent bundle factor through a continuous
surjection, the induced action map on the base is open. -/
theorem isOpenMap_of_actionAngle (hπ : Continuous π)
    (hsurj : Surjective π) (hopen : IsOpenMap Φ) : IsOpenMap a := by
  refine IsOpenMap.of_comp hπ hsurj ?_
  rw [← torusActions_comp_eq_of_actionAngle p hΦa]
  exact (isSubmersion_torusActions (ι := ι) p).isOpenMap.comp hopen

/-- **No action–angle coordinates over a compact base.** For a quotient map onto a nonempty
compact base, the actions of a continuous open map cannot descend to the base if there is at
least one action. Their range would be both open and compact in a positive-dimensional vector
space. This applies in particular to every surjective submersion with boundaryless source. -/
theorem _root_.Topology.IsQuotientMap.not_exists_actionAngle_of_compactSpace [CompactSpace B]
    [Nonempty B] [Nonempty ι] (hπ : Topology.IsQuotientMap π) :
    ¬ ∃ (a : B → ι → ℝ)
      (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)),
      Continuous Φ ∧ IsOpenMap Φ ∧ ∀ y, torusActions p (Φ y) = a (π y) := by
  rintro ⟨a, Φ, hΦc, hΦo, hΦa⟩
  have ha : Continuous a := by
    rw [hπ.continuous_iff, ← torusActions_comp_eq_of_actionAngle p hΦa]
    exact (contMDiff_torusActions (ι := ι) p).continuous.comp hΦc
  have hopen := isOpenMap_of_actionAngle p hΦa hπ.continuous hπ.surjective hΦo
  have hc := isCompact_range ha
  exact hc.ne_univ (IsClopen.eq_univ ⟨hc.isClosed, hopen.isOpen_range⟩ (range_nonempty a))

variable {E H F H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [ChartedSpace H' B]

omit [DecidableEq ι] in
/-- A local diffeomorphism to the torus cotangent bundle at `x` gives a locally compact open
neighbourhood of `x`, so the source model is finite-dimensional. The normal form of a submersion
at `x` then exhibits the base model as a quotient. Both maps may have regularity zero. -/
theorem _root_.Manifold.IsSubmersionAt.finiteDimensional_of_actionAngle {n k : ℕ∞ω} {x : M}
    (hπ : Manifold.IsSubmersionAt I J n π x)
    (hΦ : IsLocalDiffeomorphAt I
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) k Φ x) :
    FiniteDimensional ℝ E ∧ FiniteDimensional ℝ F := by
  let φ := hΦ.localInverse.toOpenPartialHomeomorph
  let U : TopologicalSpace.Opens M := ⟨φ.target, φ.open_target⟩
  have : Nonempty U := ⟨⟨x, hΦ.localInverse_mem_target⟩⟩
  have : LocallyCompactSpace φ.source := φ.open_source.locallyCompactSpace
  have : LocallyCompactSpace U :=
    φ.toHomeomorphSourceTarget.symm.isOpenEmbedding.locallyCompactSpace
  have hE := FiniteDimensional.of_locallyCompact_manifold (M := U) I
  let h := hπ.isSubmersionAtOfComplement_complement
  exact ⟨hE, FiniteDimensional.of_surjective h.projection.toLinearMap
    (fun v ↦ ⟨h.equiv.symm (v, 0), by simp⟩)⟩

variable [I.Boundaryless] {n : ℕ∞} (hπ : Manifold.IsSubmersion I J n π) (hsurj : Surjective π)
  (hΦm : ContMDiff I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
    𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) n Φ)

include hπ hΦa hΦm

/-- If the actions of a `C^n` map `Φ` factor through a `C^n` submersion `π` with boundaryless
source model, the induced actions are `C^n` at each point in the image of `π`. -/
theorem _root_.Manifold.IsSubmersion.contMDiffAt_of_actionAngle (b : B) (hb : b ∈ range π) :
    ContMDiffAt J 𝓘(ℝ, ι → ℝ) n a b := by
  obtain ⟨y, rfl⟩ := hb
  refine ((hπ.isSubmersionAt y).contMDiffAt_comp_iff le_rfl).1 ?_
  rw [← torusActions_comp_eq_of_actionAngle p hΦa]
  exact ((contMDiff_torusActions (ι := ι) p).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).comp hΦm y

include hsurj in
/-- If the actions of a `C^n` map factor through a surjective `C^n` submersion with boundaryless
source model, the induced map on the base is `C^n`. -/
theorem _root_.Manifold.IsSubmersion.contMDiff_of_actionAngle : ContMDiff J 𝓘(ℝ, ι → ℝ) n a :=
  fun b ↦ hπ.contMDiffAt_of_actionAngle p hΦa hΦm b (hsurj b)

end TauCeti.CotangentBundle
