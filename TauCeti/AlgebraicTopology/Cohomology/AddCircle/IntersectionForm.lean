/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle

import TauCeti.Geometry.Sphere.Circle

/-!
# The intersection form of `(ℝ / Tℤ) × M`

Let `M` be a compact connected oriented manifold of dimension `2p + 1` with `p + 1` even, and `k`
an ordered field over which `Hᵖ⁺¹(M; k)` and `Hᵖ(M; k)` are finite dimensional. For `T > 0` the
product `X = (ℝ / Tℤ) × M` is a closed manifold of dimension `2p + 2`. For any homological
orientation of `X`, and any manifold structure on it, this file shows that the cup pairing on
`Hᵖ⁺¹(X; k)` against the fundamental class `[X]_k` has both indices of inertia equal to
`dim Hᵖ(M; k)`
(`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver`,
`TauCeti.HomologicalOrientation.sigNeg_singularCupPairing_addCircle_prod_fundamentalClassOver`).

For a closed connected oriented three-manifold `Y` with finite-dimensional real cohomology,
`k = ℝ` and `p = 1`, this is `b₂⁺(X) = b₂⁻(X) = b₁(Y)` for the real intersection form of
`X = (ℝ / Tℤ) × Y`, for either orientation of `X`. For `T = 1` this is the four-manifold
`(ℝ / ℤ)_s × Y` on which the Seiberg–Witten invariants of a product with a circle are computed.

The circle `ℝ / Tℤ` is homeomorphic to the unit circle `S¹ ⊆ ℝ²`, through the complex unit circle
(`AddCircle.homeomorphSphere`), so `X` is homeomorphic to `S¹ × M`. The computation for manifolds
homeomorphic to `Sᵈ⁺¹ × M`
(`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph`)
then applies with `d = 0`.

**The integral form is even.** With integer coefficients, the intersection form of a closed oriented
four-manifold `X` (`TauCeti.HomologicalOrientation.intersectionForm`) is even as soon as a
homeomorphism `X ≅ (ℝ / Tℤ) × Y` carries the fundamental class of `X` to a cross product
`[ℝ / Tℤ] × y`: every class of `H₂(X; ℤ)` is Poincaré dual to a class pulled back from
`(ℝ / Tℤ) × Y`, whose cup square against `[ℝ / Tℤ] × y` is even
(`TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross`). This gives
`TauCeti.HomologicalOrientation.even_intersectionForm_self_of_iso`, and for the product
`(ℝ / Tℤ) × N` with a closed oriented three-manifold `N` and the product orientation,
`TauCeti.HomologicalOrientation.even_intersectionForm_self_addCircle_prod`. So `(ℝ / Tℤ) × N` has
no class of square `-1`. When `N` is moreover connected with finite-dimensional real cohomology,
the real cup pairing of `(ℝ / Tℤ) × N` against `[X]_ℝ` has `b₂⁺ = b₁(N)` by the results above.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.30 and Proposition 3.38.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  (T : ℝ) [Fact (0 < T)] {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] {p : ℕ}
  (o : HomologicalOrientation M E (p + p + 1)) (hn : finrank ℝ E = p + p + 1)
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' (AddCircle T × M)]
  (oX : HomologicalOrientation (AddCircle T × M) E' (p + p + 1 + 1))
  (hX : finrank ℝ E' = p + p + 1 + 1)

include o hn in
/-- **The positive index of inertia of the intersection form of `(ℝ / Tℤ) × M`.** For a compact
connected oriented manifold `M` of dimension `2p + 1` with `p + 1` even, an ordered field `k` over
which `Hᵖ⁺¹(M; k)` and `Hᵖ(M; k)` are finite dimensional, and any homological orientation of
`(ℝ / Tℤ) × M`, the cup pairing on `Hᵖ⁺¹((ℝ / Tℤ) × M; k)` against the fundamental class over `k`
has positive index of inertia `dim Hᵖ(M; k)`. For a closed connected oriented three-manifold `Y`
with finite-dimensional real cohomology, `k = ℝ` and `p = 1`, this is
`b₂⁺((ℝ / Tℤ) × Y) = b₁(Y)`. -/
theorem sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver (hp : Even (p + 1))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + 1))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of (AddCircle T × M)).singularCupPairing k (p := p + 1) (q := p + 1) (by omega)
        (oX.fundamentalClassOver hX k))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) :=
  o.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph (d := 0) hn oX hX
    ((AddCircle.homeomorphSphere (Fact.out : 0 < T).ne').prodCongr (Homeomorph.refl M)) hp

include o hn in
/-- **The negative index of inertia of the intersection form of `(ℝ / Tℤ) × M`.** Under the
hypotheses of
`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver`,
the cup pairing on `Hᵖ⁺¹((ℝ / Tℤ) × M; k)` against the fundamental class over `k` has negative
index of inertia `dim Hᵖ(M; k)`. For a closed connected oriented three-manifold `Y` with
finite-dimensional real cohomology, `k = ℝ` and `p = 1`, this is `b₂⁻((ℝ / Tℤ) × Y) = b₁(Y)`. -/
theorem sigNeg_singularCupPairing_addCircle_prod_fundamentalClassOver (hp : Even (p + 1))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + 1))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of (AddCircle T × M)).singularCupPairing k (p := p + 1) (q := p + 1) (by omega)
        (oX.fundamentalClassOver hX k))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) :=
  o.sigNeg_singularCupPairing_fundamentalClassOver_of_homeomorph (d := 0) hn oX hX
    ((AddCircle.homeomorphSphere (Fact.out : 0 < T).ne').prodCongr (Homeomorph.refl M)) hp

/-! ### The integral intersection form is even -/

section Even

open AlgebraicTopology

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cup pairing uses the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  (o : HomologicalOrientation X E 4) (hn : finrank ℝ E = 4) {T : ℝ} [Fact (0 < T)]

/-- **The intersection form of `(ℝ / Tℤ) × Y` is even.** Let `X` be a closed oriented
four-manifold and `g : X ≅ (ℝ / Tℤ) × Y` a homeomorphism carrying the integral fundamental class
of `X` to a cross product `[ℝ / Tℤ] × y` with a class `y ∈ H₃(Y; ℤ)`. Then every class
`x ∈ H₂(X; ℤ)` has even square `x · x` in the intersection form of `X`. In particular `X` has no
class of square `-1`. -/
theorem even_intersectionForm_self_of_iso {Y : TopCat.{0}}
    (g : TopCat.of X ≅ TopCat.of (AddCircle T) ⊗ Y)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (hg : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        g.hom).hom (o.intFundamentalClass hn) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) Y 1 3 4 rfl
        (AddCircle.fundamentalClass T) y)
    (x : secondHomology X) :
    Even (o.intersectionForm hn rfl x x) := by
  obtain ⟨e, rfl⟩ := (o.secondPoincareDualEquiv hn rfl).surjective x
  -- Every class of `X` is pulled back along `g` from `(ℝ / Tℤ) × Y`.
  obtain ⟨e', rfl⟩ : ∃ e', (TopCat.singularCohomologyMap g.hom 2).hom e' = e :=
    ⟨(TopCat.singularCohomologyMap g.inv 2).hom e, by
      rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, g.hom_inv_id,
        TopCat.singularCohomologyMap_id, ModuleCat.id_apply]⟩
  rw [intersectionForm_secondPoincareDualEquiv, TopCat.singularCupPairing_naturality,
    hg.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)]
  exact TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross _ _

variable {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [ChartedSpace (ℝ × F) (AddCircle T × N)]

/-- **The intersection form of `(ℝ / Tℤ) × N` is even.** For a closed oriented three-manifold `N`,
give `(ℝ / Tℤ) × N` the product of the orientation of the circle whose fundamental class is the
circuit class `[ℝ / Tℤ]` with the orientation `oN` of `N`, for any charted space structure modelled
on `ℝ × F`. Then every class `x ∈ H₂((ℝ / Tℤ) × N; ℤ)` has even square. Reversing `oN` reverses
the product orientation (`TauCeti.HomologicalOrientation.prod_neg`), so this covers both
orientations of the product when `N` is connected. -/
theorem even_intersectionForm_self_addCircle_prod (oN : HomologicalOrientation N F 3)
    (hN : finrank ℝ F = 3) (x : secondHomology (AddCircle T × N)) :
    Even ((HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation T).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        oN).intersectionForm (by rw [finrank_prod, hN]; simp) rfl x x) := by
  -- The identity homeomorphism of `(ℝ / Tℤ) × N` is the product `𝟙 × 𝟙` of continuous maps whose
  -- action on homology is computed by `AddCircle.map_prodMap_intFundamentalClass_prod`.
  obtain ⟨g, hg⟩ : ∃ g : TopCat.of (AddCircle T × N) ≅ TopCat.of (AddCircle T) ⊗ TopCat.of N,
      g.hom = (TopCat.ofHom ((ContinuousMap.id (AddCircle T)).prodMap (ContinuousMap.id N)) :
        TopCat.of (AddCircle T × N) ⟶ TopCat.of (AddCircle T) ⊗ TopCat.of N) :=
    ⟨TopCat.isoOfHomeo (Homeomorph.refl _), rfl⟩
  refine even_intersectionForm_self_of_iso _ _ g (oN.intFundamentalClass hN) ?_ x
  rw [hg]
  refine (AddCircle.map_prodMap_intFundamentalClass_prod T oN hN (ContinuousMap.id N)).trans ?_
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.id_apply]

end Even

end TauCeti.HomologicalOrientation
