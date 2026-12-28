/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Lefschetz
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.SquareZeroTorus
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorus.Label

/-!
# Taubes's invariant count on a symplectic suspension is the zeta function

Let `φ` be a diffeomorphism of a compact surface `M` preserving a closed nondegenerate two-form `σ`,
and let `X_φ = (ℝ / ℤ)_s × Y_φ` be its symplectic suspension, with an almost complex structure `J`
of block form whose vertical restriction is tamed by the vertical form. This file computes Taubes's
weighted count `Gr_J(A)` of embedded curves of the closed four-manifold `X_φ`
(`TauCeti.SmoothAlmostComplexStructure.taubesCount`) in the cross classes `χ c = -[ℝ / ℤ] × c`,
without points: these classes have index `A · A - κ · A = 0`.

In `taubesCount` nothing about the suspension is chosen by hand. The four-manifold is oriented by
`J`, a square-zero torus of the resulting intersection form has the weight of the label that the
determinant signs of its twisted normal operators define, and every other embedded curve has its
incidence sign, in multiplicity one. For a class `χ c` every component of a configuration is an
orbit torus `(ℝ / ℤ) × γ` over a closed orbit, which is a square-zero torus for the orientation by
`J` (`TauCeti.SmoothMappingTorus.range_orbitTorus_mem_squareZeroTorusImages`), and its label is the
one its linearized return map prescribes when the vertical restriction of `J` does not depend on `s`
along it (`TauCeti.SmoothMappingTorus.embeddedTorusWeight_range_orbitTorus_of_block`). So the counts
of `TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount` and
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Lefschetz`, which hold for all weights with
these values on the orbit tori, compute `Gr_J`.

The Poincaré dual in `X_φ` of a class `pr₂^* ψ` pulled back from `Y_φ`, for the orientation of `X_φ`
by `J`, is `-χ (PD_Y(ψ))` for the orientation of `Y_φ` given by `dt` and `σ`. So `Gr_J` in this
class is the coefficient of the zeta function at `-PD_Y(ψ)`.

These are counts at a block almost complex structure whose orbit tori have nondegenerate labels.
They are not a statement about the counts at a generic `J`.

## Main results

* `TauCeti.SmoothMappingTorus.taubesCount_circleCrossHom_eq_coeff_eulerProduct`: `Gr_J(χ c)` is the
  coefficient at `c` of the integral Euler product of the closed orbits.
* `TauCeti.SmoothMappingTorus.intCast_taubesCount_circleCrossHom_eq_coeff_orbitZeta`: it is the
  coefficient at `c` of the zeta function of the closed orbits.
* `TauCeti.SmoothMappingTorus.intCast_taubesCount_secondPoincareDualEquiv_eq_coeff_orbitZeta`:
  `Gr_J(PD_X(pr₂^* ψ))` is the coefficient at `-PD_Y(ψ)` of the zeta function.
* `TauCeti.SmoothMappingTorus.finsum_taubesCount_circleCrossHom_eq_coeff_lefschetzZeta_of_le`:
  summed over the classes `c` of a given time period, `Gr_J(χ c)` is a coefficient of the Lefschetz
  zeta function.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
-/

public section

open Bundle Function Module Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

-- `taubesCount` is defined for manifolds charted on the model vector space. These read the product
-- model and the product charts of the suspension in the normed space `ℝ × (ℝ × E)`.
attribute [local instance low] chartedSpaceOfModelProd
attribute [local instance] boundaryless_prod_of_boundaryless isManifold_prod_chartedSpaceOfModelProd

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm φ σ hσ)) q v (J q v))

include hJs hJV hJtame in
/-- The fibre form `σ` is symplectic when a block almost complex structure has vertical restriction
tamed by `ω_v`: it is closed because the fibre is a surface, and nondegenerate by tameness. -/
private theorem isSymplectic_of_block (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) : σ.IsSymplectic :=
  ⟨SmoothForm.isClosed_of_finrank_le (finrank_eq_two_of_finrank_prod_prod hW).le σ,
    isNondegenerate_suspensionForm_iff.1
      (tames_suspensionForm_of_block hJV hJs hJtame).isNondegenerate⟩

variable [I.Boundaryless]
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  (hW : finrank ℝ (ℝ × (ℝ × E)) = 4)

include hJs hJtame in
/-- **The weight of an orbit torus in Taubes's count.** Let `φ` be a diffeomorphism of a compact
surface preserving a two-form `σ`, and let `J` be an almost complex structure on
`X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical restriction tamed by `ω_v`, so that `σ`
is nondegenerate. Let `x` be a point of least period `d > 0`, let `D = d(φ^[d])_x`, and suppose that
the vertical restriction of `J` does not depend on `s` along the orbit torus of `x`. For the
intersection form of `X_φ` oriented by `J` and all signs `ε` of the ordinary components, the orbit
torus of `x` has the torus weights `w_(±, i)`, with sign `+` if `det (1 - D) > 0` and `-` otherwise,
and `i = 1` if `det (1 + D) < 0`, `i = 0` otherwise. -/
theorem embeddedCurveWeight_range_orbitTorus_of_block {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x)
    (hd : 0 < d) (hmin : minimalPeriod φ x = d)
    (hJx : ∀ s t, verticalFamily J hJV ((s, t), x) = verticalFamily J hJV ((0, t), x))
    (ε : Set (UnitAddCircle × SmoothMappingTorus φ) → ℤ) :
    embeddedCurveWeight J hW
        (((J.orientation hW).toHomologicalOrientation hW).intersectionForm hW rfl) ε
        (range (orbitTorus φ hx)) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩)))
        (if LinearMap.det (LinearMap.id + fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩) < 0
          then 1 else 0) := by
  rw [← embeddedTorusWeight_range_orbitTorus_of_block hJs hJV hJtame hW hx hd hmin hJx]
  exact funext <| embeddedCurveWeight_of_mem <| range_orbitTorus_mem_squareZeroTorusImages hx hd
    hmin (tames_suspensionForm_of_block hJV hJs hJtame) hW fun y _ ↦ hJs y

variable {P : Type*} [IsEmpty P] (y : P → UnitAddCircle × SmoothMappingTorus φ)
  {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ z ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = z)

section AllPeriods

variable (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N)
  (hJx : ∀ i s t, verticalFamily J hJV ((s, t), x i) = verticalFamily J hJV ((0, t), x i))

include hJs hJtame hd hmin hrep hφ hJx in
/-- **Taubes's invariant count in the class `χ c` is a coefficient of the Euler product of the
closed orbits.** Let `φ` be a diffeomorphism of a compact surface which preserves a two-form
`σ` and is nondegenerate up to every period, and let `J` be an almost complex structure on
`X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical restriction tamed by `ω_v`, so that `σ`
is a symplectic form. Let `x i` be points of least periods `d i > 0`, one on each periodic orbit of
`φ`, and suppose that along the orbit torus of each `x i` the vertical restriction of `J` does not
depend on `s`. Then for every class `c ∈ H₁(Y_φ; ℤ)`, torsion classes included, Taubes's count
(`TauCeti.SmoothAlmostComplexStructure.taubesCount`) without points of the class
`χ c = -[ℝ / ℤ] × c` is the coefficient at `c` of the Euler product
`∏ᵢ (1 - σ' i e^[γ_(x i)]) ^ (-(ε i σ' i))`, with `D i = d(φ^[d i])_(x i)`,
`ε i = sgn det (1 - D i)` and `σ' i = -1` if `det (1 + D i) < 0`, `σ' i = 1` otherwise. -/
theorem taubesCount_circleCrossHom_eq_coeff_eulerProduct
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    J.taubesCount hW y (circleCrossHom φ c) =
      (eulerProduct (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (fun i ↦ if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then -1 else 1)
          (fun i ↦ -(SignType.sign (LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)) *
            if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then -1 else 1))).coeff c :=
  (J.taubesCount_of_isEmpty hW y _).trans <|
    configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct hJs hJV
      hJtame hxd hφ hd hmin hrep (fun i ↦ embeddedCurveWeight_range_orbitTorus_of_block hJs hJV
        hJtame hW (hxd i) (hd i) (hmin i) (hJx i) _) (finrank_eq_two_of_finrank_prod_prod hW)
      (isSymplectic_of_block hJs hJV hJtame hW).isClosed
      (isSymplectic_of_block hJs hJV hJtame hW).isNondegenerate c

include hJs hJtame hd hmin hrep hφ hJx in
/-- **Taubes's invariant count in the class `χ c` is a coefficient of the zeta function.** Under the
hypotheses of `TauCeti.SmoothMappingTorus.taubesCount_circleCrossHom_eq_coeff_eulerProduct`, over
any `ℚ`-algebra `K` and for every class `c ∈ H₁(Y_φ; ℤ)`, Taubes's count without points of the
class `χ c` is the coefficient at `c` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)`. -/
theorem intCast_taubesCount_circleCrossHom_eq_coeff_orbitZeta
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (J.taubesCount hW y (circleCrossHom φ c) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c :=
  (congrArg _ (J.taubesCount_of_isEmpty hW y _)).trans <|
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
      hJs hJV hJtame hxd hφ hd hmin hrep (fun i ↦ embeddedCurveWeight_range_orbitTorus_of_block hJs
        hJV hJtame hW (hxd i) (hd i) (hmin i) (hJx i) _)
      (finrank_eq_two_of_finrank_prod_prod hW)
      (isSymplectic_of_block hJs hJV hJtame hW).isClosed
      (isSymplectic_of_block hJs hJV hJtame hW).isNondegenerate K c

include hJs hJtame hd hmin hrep hφ hJx in
/-- **Taubes's invariant count in the Poincaré dual of a pulled-back class is a coefficient of the
zeta function.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.taubesCount_circleCrossHom_eq_coeff_eulerProduct`, orient `Y_φ` by `dt`
followed by the symplectic orientation of `σ`, and `X_φ` by `J`. Then over any `ℚ`-algebra `K` and
for every class `ψ ∈ H²(Y_φ; ℤ)`, torsion classes included, Taubes's count without points of the
class `PD_X(pr₂^* ψ)` is the coefficient at `-PD_Y(ψ)` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)`. -/
theorem intCast_taubesCount_secondPoincareDualEquiv_eq_coeff_orbitZeta
    (hσn : σ.IsNondegenerate) (K : Type*) [CommRing K] [Algebra ℚ K]
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (J.taubesCount hW y
        (((J.orientation hW).toHomologicalOrientation hW).secondPoincareDualEquiv hW rfl
          (TopCat.singularCohomologyMap (TopCat.ofHom
            (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
              2 ψ)) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff
        (-(TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2) (q := 1) rfl
          (((orientation φ (hσn.orientation (finrank_eq_two_of_finrank_prod_prod hW))
            (hσn.isOrientationPreservingAt_orientation (finrank_eq_two_of_finrank_prod_prod hW) hσn
              (finrank_eq_two_of_finrank_prod_prod hW) φ.contMDiff hσ)).toHomologicalOrientation
                (n := 2) (by simp [finrank_eq_two_of_finrank_prod_prod hW])).intFundamentalClass
                  (by simp [finrank_eq_two_of_finrank_prod_prod hW])) ψ) := by
  have hE := finrank_eq_two_of_finrank_prod_prod hW
  -- The orbit tori have the prescribed weights for the orientation by `J`, which is a product.
  have hw i := embeddedCurveWeight_range_orbitTorus_of_block hJs hJV hJtame hW (hxd i) (hd i)
    (hmin i) (hJx i) fun S ↦ J.pointIncidenceSign hW y S
  rw [J.taubesCount_of_isEmpty hW y]
  rw [toHomologicalOrientation_orientation_eq_prod_of_tames
    (tames_suspensionForm_of_block hJV hJs hJtame) hσn hW] at hw ⊢
  exact intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta hJs hJV hJtame _
    (by rw [finrank_prod, finrank_self, hE]) hxd hφ hd hmin hrep hw hE
    (SmoothForm.isClosed_of_finrank_le hE.le σ) hσn K ψ

end AllPeriods

include hJs hJtame hxd hd hmin hrep in
/-- **Taubes's invariant count on a suspension, summed over a period, is the Lefschetz zeta
function.** Let `φ` be a diffeomorphism of a compact surface which preserves a two-form `σ`, is
nondegenerate up to period `T` and is homotopic to a continuous map `f`, and let `J` be an almost
complex structure on `X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical restriction tamed
by `ω_v`, so that `σ` is a symplectic form. Let `x i` be points of least periods `d i > 0`, one on
each periodic orbit of `φ`, and suppose that along the orbit torus of each `x i` with `d i ≤ T` the
vertical restriction of `J` does not depend on `s`. Then over a field `k` of characteristic zero,
for every `a ≤ T`, the sum of Taubes's counts without points of the classes `χ c = -[ℝ / ℤ] × c`,
over the classes `c ∈ H₁(Y_φ; ℤ)` of time period `a`, is the coefficient of `tᵃ` in the Lefschetz
zeta function `exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`. For `φ` nondegenerate up to every period,
`T = a` gives every coefficient. -/
theorem finsum_taubesCount_circleCrossHom_eq_coeff_lefschetzZeta_of_le
    (k : Type) [Field k] [Algebra ℚ k] {f : C(M, M)}
    (hf : (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic f)
    {T : ℕ} (hφT : IsNondegenerateUpToPeriod I φ T)
    (hJx : ∀ i, d i ≤ T → ∀ s t,
      verticalFamily J hJV ((s, t), x i) = verticalFamily J hJV ((0, t), x i))
    {a : ℕ} (ha : a ≤ T) :
    ∑ᶠ c ∈ intTimePeriodHom φ ⁻¹' {(a : ℤ)}, (J.taubesCount hW y (circleCrossHom φ c) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) := by
  simp only [J.taubesCount_of_isEmpty hW y]
  exact finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le hJs
    hJV hJtame hxd hd hmin hrep (finrank_eq_two_of_finrank_prod_prod hW)
      (isSymplectic_of_block hJs hJV hJtame hW).isClosed
      (isSymplectic_of_block hJs hJV hJtame hW).isNondegenerate k hf hφT
      (fun i hi ↦ embeddedCurveWeight_range_orbitTorus_of_block hJs hJV hJtame hW (hxd i) (hd i)
        (hmin i) (hJx i hi) _) ha

end TauCeti.SmoothMappingTorus
