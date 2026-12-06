/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Cap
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

**Cross classes.** Let `N` be a closed oriented three-manifold and give `X = (ℝ / Tℤ) × N` the
product orientation, with integral fundamental class `[ℝ / Tℤ] × [N]`. The Poincaré dual in `X`
of a class `pr₂^* ψ` pulled back from `N` is the cross product of the circle with the Poincaré
dual of `ψ` in `N`, with the plus sign of cross and cap:
`PD_X(pr₂^* ψ) = [ℝ / Tℤ] × PD_N(ψ)` (`TauCeti.HomologicalOrientation.`
`uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod`).
Since Poincaré duality on `N` is onto `H₁(N; ℤ)`, every cross class `[ℝ / Tℤ] × c` is such a
Poincaré dual, and pairing it with a second cross class `[ℝ / Tℤ] × c'` evaluates `pr₂^* ψ` on
`[ℝ / Tℤ] × c'`, which vanishes because the projection to `N` kills that class. So the summand
`[ℝ / Tℤ] × H₁(N; ℤ)` of `H₂(X; ℤ)` is isotropic for the intersection form
(`TauCeti.HomologicalOrientation.`
`intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod`).
For a surface diffeomorphism `φ` and `N` the mapping torus `Y_φ` with a homological orientation,
the classes `[ℝ / ℤ] × [γ]` of the tori over closed orbits `γ`
(`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass`) are such cross classes, so they have square
zero and pair to zero with each other and with the Poincaré dual of every class pulled back from
`Y_φ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.30 and Proposition 3.38, and Section 3.B (cross products and their cap
  products).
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

/-! ### Cross classes -/

section Cross

open AlgebraicTopology

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cap and cup products use the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {T : ℝ} [Fact (0 < T)] {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [ChartedSpace (ℝ × F) (AddCircle T × N)] (oN : HomologicalOrientation N F 3)
  (hN : finrank ℝ F = 3)

/-- **The Poincaré dual of a pulled-back class on `(ℝ / Tℤ) × N`.** For a closed oriented
three-manifold `N`, give `(ℝ / Tℤ) × N` the product of the orientation of the circle whose
fundamental class is the circuit class `[ℝ / Tℤ]` with the orientation `oN` of `N`. For every
`ψ ∈ H²(N; ℤ)`, the Poincaré dual of `pr₂^* ψ`, read with chain coefficients `ℤ`, is the cross
product `[ℝ / Tℤ] × PD_N(ψ)` of the circuit class with the Poincaré dual `[N] ⌢ ψ` of `ψ` in `N`. -/
theorem uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod
    (ψ : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).hom.hom
        ((HomologicalOrientation.prod (by simp)
          ((-AddCircle.orientation T).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
            oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.snd : C(AddCircle T × N, N))) 2 ψ)) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 1 2 rfl
        (AddCircle.fundamentalClass T)
        ((TopCat.of N).singularCapLinearMap ℤ (p := 2) (q := 1) rfl (oN.intFundamentalClass hN)
          ψ) := by
  rw [uliftIntHomologyIso_hom_secondPoincareDualEquiv, poincareDualEquiv_apply]
  -- The fundamental class of the product is `[ℝ / Tℤ] × [N]`.
  have hX := AddCircle.map_prodMap_intFundamentalClass_prod T oN hN (ContinuousMap.id N)
  -- The product of the two identities is the identity of `TopCat.of (AddCircle T × N)`.
  have hid : (TopCat.ofHom ((ContinuousMap.id (AddCircle T)).prodMap (ContinuousMap.id N)) :
      TopCat.of (AddCircle T × N) ⟶ TopCat.of (AddCircle T) ⊗ TopCat.of N) = 𝟙 _ := rfl
  rw [hid, TopCat.ofHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ModuleCat.id_apply, ModuleCat.id_apply] at hX
  have hcap := TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle
    (p := T) (TopCat.of N) (j := 2) (q := 1) (m := 2) (n := 4) rfl rfl (oN.intFundamentalClass hN) ψ
  rw [even_two.neg_one_pow, one_smul] at hcap
  rw [hX]
  -- `hcap` lives on `TopCat.of (AddCircle T) ⊗ TopCat.of N`, with its cartesian projection.
  -- This is `TopCat.of (AddCircle T × N)` with `TopCat.ofHom ContinuousMap.snd`, but only after
  -- unfolding the monoidal structure of `TopCat`, which rewriting with
  -- `TopCat.singularHomologyCrossBilinear_apply` does not see.
  change (TopCat.of (AddCircle T) ⊗ TopCat.of N).singularCapLinearMap ℤ (p := 2) (q := 2) rfl
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 3 4 rfl
        (AddCircle.fundamentalClass T) (oN.intFundamentalClass hN))
      (TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle T)) (TopCat.of N)) 2 ψ) = _
  refine (congrArg (fun z ↦ (TopCat.of (AddCircle T) ⊗ TopCat.of N).singularCapLinearMap ℤ
      (p := 2) (q := 2) rfl z (TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle T)) (TopCat.of N)) 2 ψ))
    (TopCat.singularHomologyCrossBilinear_apply ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 3 4 rfl
      (AddCircle.fundamentalClass T) (oN.intFundamentalClass hN))).trans (hcap.trans ?_)
  exact (TopCat.singularHomologyCrossBilinear_apply ℤ (TopCat.of (AddCircle T)) (TopCat.of N)
    1 1 2 rfl (AddCircle.fundamentalClass T)
    ((TopCat.of N).singularCapLinearMap ℤ (p := 2) (q := 1) rfl (oN.intFundamentalClass hN) ψ)).symm

/-- **The cross summand of `H₂((ℝ / Tℤ) × N; ℤ)` is isotropic.** For a closed oriented
three-manifold `N` and the product orientation of `(ℝ / Tℤ) × N` of
`TauCeti.HomologicalOrientation.`
`uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod`, any two
classes `x` and `y` of `H₂((ℝ / Tℤ) × N; ℤ)` which, read with chain coefficients `ℤ`, are
cross products `[ℝ / Tℤ] × c` and `[ℝ / Tℤ] × c'` with classes of `H₁(N; ℤ)` have intersection
number `x · y = 0`. In particular every such class has square zero. -/
theorem intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod
    {x y : secondHomology (AddCircle T × N)}
    {c c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of N)}
    (hx : (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).hom.hom x =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 1 2 rfl
        (AddCircle.fundamentalClass T) c)
    (hy : (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).hom.hom y =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 1 2 rfl
        (AddCircle.fundamentalClass T) c') :
    (HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation T).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        oN).intersectionForm (by rw [finrank_prod, hN]; simp) rfl x y = 0 := by
  -- `c` is the Poincaré dual in `N` of a class `ψ`, so `x` is the Poincaré dual of `pr₂^* ψ`.
  obtain ⟨ψ, rfl⟩ := (oN.bijective_singularCapLinearMap_intFundamentalClass hN
    (p := 2) (q := 1) rfl).2 c
  obtain rfl : x = (HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation T).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.snd : C(AddCircle T × N, N))) 2 ψ) :=
    (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).toLinearEquiv.injective
      (hx.trans
        (uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod
          oN hN ψ).symm)
  -- So `x · y = ⟨pr₂^* ψ, [ℝ / Tℤ] × c'⟩`, which vanishes since `pr₂` kills `[ℝ / Tℤ] × c'`.
  rw [intersectionForm_secondPoincareDualEquiv_left, hy]
  exact TopCat.singularKronecker_singularCohomologyMap_snd_singularHomologyCrossBilinear_eq_zero
    (n := 2) rfl one_ne_zero ψ _ c'

end Cross

end TauCeti.HomologicalOrientation
