/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Euclidean
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Quasiregular.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Measure.EuclideanOpens
import TauCeti.Geometry.Manifold.Sobolev.Map.Euclidean

/-!
# Quasiregular maps of Euclidean domains as maps of manifolds

Let `E` be a real inner product space of finite dimension `n ≥ 1` with an orientation `o`, and let
`Ω ⊆ E` be open. Give `Ω` and `E` the flat metric and the constant orientation `o`. The restriction
of `f : E → E` to the open submanifold `Ω` is a `K`-quasiregular map of oriented Riemannian
manifolds (`TauCeti.IsKQuasiregularMap`) exactly when `f` satisfies the Euclidean condition
`TauCeti.IsQuasiregularOn K Ω f`: `1 ≤ K`, and `f` is continuous on `Ω` and has a weak derivative
`Du` there with `‖Du‖ⁿ` locally integrable and `‖Du‖ⁿ ≤ K det Du` almost everywhere
(`TauCeti.isKQuasiregularMap_opens_iff`). Hence the restriction is quasiregular exactly when
`TauCeti.IsQuasiregularOn K Ω f` holds for some `K` (`TauCeti.isQuasiregularMap_opens_iff`). The
Euclidean condition does not mention `o`, so the manifold condition does not depend on the
orientation used on both sides (`TauCeti.isKQuasiregularMap_opens_congr_orientation`).

As a check, the fold `(x₁, …, xₙ) ↦ (|x₁|, x₂, …, xₙ)` is not quasiregular on any open set meeting
`{x₁ < 0}` (`TauCeti.not_isQuasiregularMap_opens_fold`).

## References

* O. Martio, S. Rickman and J. Väisälä, *Definitions for quasiregular mappings*, Definition 2.20.
-/

public section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Manifold RealInnerProductSpace TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [NeZero n] {Ω : Opens E} {K : ℝ} {f : E → E}

/-- **Agreement with the Euclidean definition.** For the flat metric and one constant orientation
of `E` on both sides, the restriction of `f` to the open submanifold `Ω` is `K`-quasiregular as a
map of oriented Riemannian manifolds exactly when `f` is Euclidean `K`-quasiregular on `Ω`. -/
theorem isKQuasiregularMap_opens_iff (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) :
    IsKQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω)
        (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn) K (f ∘ ((↑) : Ω → E)) ↔
      IsQuasiregularOn K Ω f := by
  have hfin : finrank ℝ E = n := by rw [← hn, Fintype.card_fin]
  -- With a weak derivative `Du` given, both sides are conditions on `Du`.
  have key (Du : E → E →L[ℝ] E) (hDu : HasWeakFDerivOn volume Ω f Du) :
      IsKQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω)
        (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn) K (f ∘ ((↑) : Ω → E)) ↔
      IsQuasiregularOn K Ω f := by
    have hm : AEStronglyMeasurable Du (volume.restrict (Ω : Set E)) :=
      hDu.locallyIntegrableOn_deriv.aestronglyMeasurable
    have hLp : MemLpLoc n Ω Du ↔ LocallyIntegrableOn (fun x ↦ ‖Du x‖ ^ finrank ℝ E) Ω volume := by
      rw [hfin]
      exact memLpLoc_natCast_iff_locallyIntegrableOn_norm_pow Ω.isOpen.isLocallyClosed hm n
    have hS : IsSobolevMap 𝓘(ℝ, E) 𝓘(ℝ, E) n (f ∘ ((↑) : Ω → E)) ↔
        ContinuousOn f Ω ∧ LocallyIntegrableOn (fun x ↦ ‖Du x‖ ^ finrank ℝ E) Ω volume := by
      rw [isSobolevMap_opens_iff_memW1pLoc, ← hLp]
      exact and_congr_right fun hf ↦ ⟨fun h ↦ h.memLpLoc_of_hasWeakFDerivOn hDu,
        fun h ↦ hf.memW1pLoc_iff.2 ⟨Du, hDu, h⟩⟩
    rw [isKQuasiregularMap_iff ((hasWeakMFDerivMap_opens_iff fun _ ↦ rfl).2 hDu),
      isQuasiregularOn_iff hDu, hS, and_assoc, ← Manifold.ae_opens_coe_iff volume]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      Filter.eventually_congr (.of_forall fun x ↦ ?_)
    rw [hfin]
    exact iff_of_eq (congrArg₂ (fun a b : ℝ ↦ a ^ n ≤ K * b)
      (Manifold.norm_clm_tangentSpace_open_vectorSpace x (f x) (Du x))
      (orientedJacobian_opens_eq_det o hn x (f x) (Du x : E →ₗ[ℝ] E)))
  constructor
  · intro h
    obtain ⟨-, Du, hDu, -⟩ := isSobolevMap_opens_iff.1 h.isSobolevMap
    exact (key Du hDu).1 h
  · intro h
    obtain ⟨Du, hDu⟩ := h.exists_hasWeakFDerivOn
    exact (key Du hDu).2 h

/-- For the flat metric and one constant orientation of `E` on both sides, the restriction of `f` to
the open submanifold `Ω` is quasiregular as a map of oriented Riemannian manifolds exactly when `f`
is Euclidean `K`-quasiregular on `Ω` for some `K`. -/
theorem isQuasiregularMap_opens_iff (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) :
    IsQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω)
        (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn) (f ∘ ((↑) : Ω → E)) ↔
      ∃ K, IsQuasiregularOn K Ω f :=
  isQuasiregularMap_iff.trans (exists_congr fun _ ↦ isKQuasiregularMap_opens_iff o hn)

/-- Quasiregularity of a map of a Euclidean domain does not depend on the constant orientation of
`E` used on both sides. -/
theorem isKQuasiregularMap_opens_congr_orientation (o o' : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) :
    IsKQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω)
        (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn) K (f ∘ ((↑) : Ω → E)) ↔
      IsKQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o' hn).restrict Ω)
        (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o' hn) K (f ∘ ((↑) : Ω → E)) :=
  (isKQuasiregularMap_opens_iff o hn).trans (isKQuasiregularMap_opens_iff o' hn).symm

/-- **The fold is not quasiregular.** For a unit vector `u`, the fold
`x ↦ x + (|⟪u, x⟫| - ⟪u, x⟫) u`, which is `(x₁, …, xₙ) ↦ (|x₁|, x₂, …, xₙ)` for `u = e₁`, is not a
quasiregular map of any open submanifold `Ω` meeting `{⟪u, x⟫ < 0}`. -/
theorem not_isQuasiregularMap_opens_fold (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) {u : E} (hu : ‖u‖ = 1)
    (hΩ : ((Ω : Set E) ∩ {x | ⟪u, x⟫ < 0}).Nonempty) :
    ¬ IsQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω)
      (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn)
      ((fun x ↦ x + (|⟪u, x⟫| - ⟪u, x⟫) • u) ∘ ((↑) : Ω → E)) := by
  rw [isQuasiregularMap_iff]
  rintro ⟨_, h⟩
  exact not_isQuasiregularOn_fold hu hΩ ((isKQuasiregularMap_opens_iff o hn).1 h)

end TauCeti
