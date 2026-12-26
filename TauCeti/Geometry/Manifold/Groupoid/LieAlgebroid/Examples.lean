/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Geometry.Manifold.Groupoid.LieAlgebroid.Basic

/-!
# The Lie algebroids of the unit groupoid and the pair groupoid

This file computes the vector bundle and the anchor of the Lie algebroid of a Lie groupoid
(`TauCeti.IsLieGroupoid.lieAlgebroidFiber`, `TauCeti.IsLieGroupoid.lieAlgebroidAnchor`) in the two
extreme cases.

* If the source map is a local diffeomorphism, the Lie algebroid is zero
  (`TauCeti.IsLieGroupoid.lieAlgebroidFiber_eq_bot`). This applies to the unit groupoid of a
  manifold.
* The pair groupoid `M × M ⇉ M` has Lie algebroid `TM`: its anchor `A_x → T_x M` is a linear
  isomorphism at every point (`TauCeti.PairGroupoid.bijective_lieAlgebroidAnchor`).

## Main results

* `TauCeti.IsLieGroupoid.lieAlgebroidFiber_eq_bot`: a Lie groupoid whose source map is a local
  diffeomorphism has zero Lie algebroid.
* `TauCeti.UnitGroupoid.lieAlgebroidFiber_eq_bot`: the unit groupoid has zero Lie algebroid.
* `TauCeti.PairGroupoid.bijective_lieAlgebroidAnchor`: the anchor of the pair groupoid is bijective
  on fibres.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 3.5.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Étale groupoids and the unit groupoid -/

namespace IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]

/-- **The Lie algebroid of an étale groupoid is zero.** If the source map is a local diffeomorphism
at the unit `1_x`, the fibre of the Lie algebroid at `x` is zero. -/
theorem lieAlgebroidFiber_eq_bot {n : ℕ∞ω} (hn : n ≠ 0) {x : C}
    (h : IsLocalDiffeomorphAt J I n (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩) :
    lieAlgebroidFiber I J x = ⊥ := by
  rw [lieAlgebroidFiber_def, ← h.mfderivToContinuousLinearEquiv_coe hn]
  exact LinearMap.ker_eq_bot.2 (h.mfderivToContinuousLinearEquiv hn).injective

end IsLieGroupoid

/-- **The Lie algebroid of the unit groupoid of a manifold is zero.** -/
theorem UnitGroupoid.lieAlgebroidFiber_eq_bot {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : Discrete M) :
    IsLieGroupoid.lieAlgebroidFiber I I x = ⊥ :=
  IsLieGroupoid.lieAlgebroidFiber_eq_bot I I one_ne_zero (isLocalDiffeomorph_source _)

/-! ### The pair groupoid -/

/-- **The Lie algebroid of the pair groupoid of a manifold is its tangent bundle**: the anchor is a
linear isomorphism from the fibre at `x` to the tangent space at `x`. -/
theorem PairGroupoid.bijective_lieAlgebroidAnchor {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] (x : Codiscrete M) :
    Function.Bijective (IsLieGroupoid.lieAlgebroidAnchor I (I.prod I) (Codiscrete M) x) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hrank : finrank ℝ (IsLieGroupoid.lieAlgebroidFiber I (I.prod I) x) =
      finrank ℝ (TangentSpace I x) := by
    rw [IsLieGroupoid.finrank_lieAlgebroidFiber, finrank_prod, Nat.add_sub_cancel]
    exact (finrank_tangentSpace x).symm
  -- An arrow is determined by its target and its source, so a tangent vector killed by `dt` and
  -- `ds` is zero.
  have hinj : Function.Injective
      (IsLieGroupoid.lieAlgebroidAnchor I (I.prod I) (Codiscrete M) x) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ Subtype.ext ?_
    let c := objectDiffeomorph I ∞ M
    have ht := (IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M)).mdifferentiable
      (by simp) ⟨x, x, 𝟙 x⟩
    have hs := (IsLieGroupoid.contMDiff_source I (I.prod I) (Codiscrete M)).mdifferentiable
      (by simp) ⟨x, x, 𝟙 x⟩
    have hc := c.mdifferentiable (by simp) x
    have harrow : ⇑(arrowDiffeomorph I ∞ M) =
        fun b ↦ ((c ∘ Quiver.Total.right) b, (c ∘ Quiver.Total.left) b) := by
      ext1 b
      simp [c]
    refine ((arrowDiffeomorph I ∞ M).mfderivToContinuousLinearEquiv (by simp)
      ⟨x, x, 𝟙 x⟩).injective ?_
    rw [ZeroMemClass.coe_zero, map_zero, ← ContinuousLinearEquiv.coe_coe,
      Diffeomorph.mfderivToContinuousLinearEquiv_coe, harrow,
      (hc.comp _ ht).mfderiv_prod (hc.comp _ hs)]
    rw [IsLieGroupoid.lieAlgebroidAnchor_apply] at ha
    let v : TangentSpace (I.prod I) (⟨x, x, 𝟙 x⟩ : Quiver.Total (Codiscrete M)) := a
    refine Prod.ext ?_ ?_
    · refine (DFunLike.congr_fun (mfderiv_comp _ hc ht) v).trans ?_
      exact (congrArg (mfderiv I I c x) ha).trans (map_zero (mfderiv I I c x))
    · refine (DFunLike.congr_fun (mfderiv_comp _ hc hs) v).trans ?_
      exact (congrArg (mfderiv I I c x)
        (IsLieGroupoid.mfderiv_source_coe_lieAlgebroidFiber a)).trans (map_zero (mfderiv I I c x))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (IsLieGroupoid.lieAlgebroidAnchor I (I.prod I) (Codiscrete M) x).toLinearMap)).1 hinj⟩

end TauCeti
