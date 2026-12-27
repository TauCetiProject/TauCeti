/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Geometry.Manifold.Groupoid.LieAlgebroid.Basic
import TauCeti.LinearAlgebra.Prod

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
* `TauCeti.PairGroupoid.bijective_mfderiv_source_prod_target`: for the pair groupoid, `(ds, dt)` is
  a linear isomorphism at every arrow.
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

namespace PairGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An arrow of the pair groupoid is a pair of objects, its source and its target; so at every arrow
the differentials of the source and target maps form a linear isomorphism `(ds, dt)`. -/
theorem bijective_mfderiv_source_prod_target (a : Quiver.Total (Codiscrete M)) :
    Function.Bijective
      ((mfderiv (I.prod I) I
          (Quiver.Total.left : Quiver.Total (Codiscrete M) → Codiscrete M) a).prod
        (mfderiv (I.prod I) I
          (Quiver.Total.right : Quiver.Total (Codiscrete M) → Codiscrete M) a)) := by
  let D : Quiver.Total (Codiscrete M) ≃ₘ^1⟮I.prod I, I.prod I⟯ Codiscrete M × Codiscrete M :=
    ((arrowDiffeomorph I 1 M).trans (Diffeomorph.prodComm I I M M 1)).trans
      ((objectDiffeomorph I 1 M).symm.prodCongr (objectDiffeomorph I 1 M).symm)
  have hD : ⇑D = fun b ↦ (b.left, b.right) := funext fun b ↦ by simp [D]
  obtain ⟨hs, ht⟩ : ContMDiff (I.prod I) I 1
      (Quiver.Total.left : Quiver.Total (Codiscrete M) → Codiscrete M) ∧
      ContMDiff (I.prod I) I 1 (Quiver.Total.right : Quiver.Total (Codiscrete M) → Codiscrete M) :=
    contMDiff_arrows_iff.1 contMDiff_id
  rw [← mfderiv_prodMk (hs.mdifferentiable one_ne_zero a) (ht.mdifferentiable one_ne_zero a)]
  have hbij := (D.mfderivToContinuousLinearEquiv one_ne_zero a).bijective
  rw [← ContinuousLinearEquiv.coe_coe, D.mfderivToContinuousLinearEquiv_coe one_ne_zero] at hbij
  rwa [hD] at hbij

/-- **The Lie algebroid of the pair groupoid of a manifold is its tangent bundle**: the anchor is a
linear isomorphism from the fibre at `x` to the tangent space at `x`. -/
theorem bijective_lieAlgebroidAnchor [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] (x : Codiscrete M) :
    Function.Bijective (IsLieGroupoid.lieAlgebroidAnchor I (I.prod I) (Codiscrete M) x) := by
  rw [IsLieGroupoid.lieAlgebroidAnchor_eq_domRestrict, IsLieGroupoid.lieAlgebroidFiber_def]
  exact LinearMap.bijective_domRestrict_of_bijective_prod
    (bijective_mfderiv_source_prod_target I ⟨x, x, 𝟙 x⟩)

end PairGroupoid

end TauCeti
