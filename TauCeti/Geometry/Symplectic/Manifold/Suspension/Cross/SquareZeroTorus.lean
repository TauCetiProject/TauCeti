/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Weight
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.PoincareDual
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorus.NormalFrame
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.SymplecticOrientation
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.FramedTorus

/-!
# Orbit tori are square-zero tori for the orientation by `J`

Let `φ` be a diffeomorphism of a surface `M`, `Y_φ` its mapping torus and
`X_φ = (ℝ / ℤ)_s × Y_φ`. Taubes's count of embedded curves in a closed almost complex
four-manifold `(X, J)` uses the intersection form of `X` for its orientation by `J`, and admits
multiplicities above one exactly on the square-zero tori of this form
(`TauCeti.squareZeroTorusImages`, `TauCeti.embeddedCurveWeight`). This file shows that the embedded
orbit tori `(ℝ / ℤ) × γ` of `X_φ` are such tori.

* **Genus.** The orbit torus of a point `x` of least period `d` is a pseudoholomorphic embedding of
  the Riemann surface `ℂ ⧸ (ℤ + d i ℤ)` for every `J` sending `∂_s` to the suspension vector field
  along it, so its image has genus one.
* **Square.** The classes of the orbit tori are isotropic for the intersection form of every product
  orientation of `X_φ`
  (`TauCeti.SmoothMappingTorus.intersectionForm_embeddedCurveClass_range_orbitTorus_eq_zero`).
* **Orientation.** If `Ω = ds ∧ dt + σ_v` tames `J`, the orientation of `X_φ` by `J` is the
  symplectic orientation of `Ω`, that is, the orientation of the circle followed by the one of
  `Y_φ` given by `dt` and `σ`. The homological orientation of this smooth product is minus the
  homological product, by the Koszul sign of a circle and a three-manifold. The sign is absorbed by
  the circle, whose circuit class `[ℝ / ℤ]` is the fundamental class of the reversed orientation. So
  the orientation by `J` is the homological product of the orientation with fundamental class
  `[ℝ / ℤ]` and the one of `Y_φ`, which is the product orientation used for the Poincaré duals of
  pulled-back classes in `TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.PoincareDual`.

## Main results

* `TauCeti.SmoothMappingTorus.orientation_eq_prod_of_tames`,
  `TauCeti.SmoothMappingTorus.toHomologicalOrientation_orientation_eq_prod_of_tames`: the smooth and
  the homological orientation of `X_φ` by a tamed `J` are product orientations.
* `TauCeti.SmoothMappingTorus.exists_range_eq_range_orbitTorus_and_genus_eq_one`: an orbit torus is
  the image of an embedded pseudoholomorphic curve of genus one.
* `TauCeti.SmoothMappingTorus.range_orbitTorus_mem_squareZeroTorusImages_prod`,
  `TauCeti.SmoothMappingTorus.range_orbitTorus_mem_squareZeroTorusImages`: it is a square-zero torus
  for every product orientation, and for the orientation by a tamed `J`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and their multiplicities).
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158 (the tori of the periodic orbits of a surface map).
-/

public section

noncomputable section

open Function Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

/-! ### The orientation by a tamed almost complex structure -/

section Orientation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  (hJ : (suspensionForm φ σ hσ).Tames J) (hσn : σ.IsNondegenerate) (hE : finrank ℝ E = 2)
  (hW : finrank ℝ (ℝ × (ℝ × E)) = 4)

include hJ in
/-- **The orientation of a symplectic suspension by a tamed almost complex structure.** For a
surface map `φ` preserving a nondegenerate form `σ` and an almost complex structure `J` on
`X_φ = (ℝ / ℤ)_s × Y_φ` tamed by `Ω = ds ∧ dt + σ_v`, the orientation of `X_φ` by `J` is the
positive orientation of the circle followed by the orientation of `Y_φ` given by `dt` and the
symplectic orientation of `σ`. -/
theorem orientation_eq_prod_of_tames :
    J.orientation hW = (AddCircle.orientation 1).prod (orientation φ (hσn.orientation hE)
      (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ)) :=
  (hJ.orientation_eq hW).symm.trans (orientation_suspensionForm hσn hE)

variable [I.Boundaryless] [ChartedSpace (ℝ × E) (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × (ℝ × E)) (UnitAddCircle × SmoothMappingTorus φ)]

include hJ in
/-- **The homological orientation of a symplectic suspension by a tamed almost complex structure.**
For a surface map `φ` preserving a nondegenerate form `σ` and an almost complex structure `J` on
`X_φ = (ℝ / ℤ)_s × Y_φ` tamed by `Ω = ds ∧ dt + σ_v`, the homological orientation of `X_φ` by `J` is
the product of the orientation of the circle whose fundamental class is the circuit class `[ℝ / ℤ]`,
which is the reversal of the positive one, with the orientation of `Y_φ` given by `dt` and `σ`. The
reversal is the Koszul sign between smooth and homological products of a circle and a
three-manifold. -/
theorem toHomologicalOrientation_orientation_eq_prod_of_tames :
    (J.orientation hW).toHomologicalOrientation hW =
      HomologicalOrientation.prod (by simp)
        ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        ((orientation φ (hσn.orientation hE)
          (hσn.isOrientationPreservingAt_orientation hE hσn hE
            φ.contMDiff hσ)).toHomologicalOrientation (n := 2)
              (by rw [finrank_prod, finrank_self, hE])) := by
  rw [orientation_eq_prod_of_tames hJ hσn hE hW, Manifold.Orientation.toHomologicalOrientation_neg,
    HomologicalOrientation.neg_prod]
  exact Manifold.Orientation.toHomologicalOrientation_prod_of_odd (m := 0) (n := 2) (by simp)
    (by rw [finrank_prod, finrank_self, hE]) hW _ _ (by decide)

end Orientation

/-! ### Orbit tori are square-zero tori -/

section OrbitTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x) (hd : 0 < d)
  (hmin : minimalPeriod φ x = d)
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}

include hd hmin in
/-- **Orbit tori have genus one.** Let `x` be a periodic point of `φ` of least period `d > 0`, and
let `J` send `∂_s` to the suspension vector field `T` along the orbit torus of `x`. Then the image
`(ℝ / ℤ) × γ` of the orbit torus is the image of an embedded pseudoholomorphic curve of genus one,
parametrized by `ℂ ⧸ (ℤ + d i ℤ)`. -/
theorem exists_range_eq_range_orbitTorus_and_genus_eq_one
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = range (orbitTorus φ hx) ∧
      RiemannSurface.genus C.carrier = 1 := by
  have : Fact (0 < (d : ℝ)) := ⟨Nat.cast_pos.2 hd⟩
  obtain ⟨C, hC⟩ := isEmbeddedPseudoholomorphicImage_iff.1
    (isEmbeddedPseudoholomorphicImage_range_orbitTorus hx hmin hJ)
  have hhol : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ rectangularLattice 1 d)) J
      (orbitTorusUniformization hx hmin) := by
    rw [← periodicTorus_eq_orbitTorus] at hJ
    rw [coe_orbitTorusUniformization, ← periodicTorus_eq_orbitTorus]
    exact ((isPseudoholomorphic_periodicTorus_iff hx).2 hJ).comp
      (isPseudoholomorphic_rectangularLatticeQuotientAddEquiv 1 d)
  exact ⟨C, hC, C.genus_eq_one_iff_exists_range_eq.2 ⟨rectangularLattice 1 d, inferInstance,
    inferInstance, orbitTorusUniformization hx hmin, hhol,
    (range_orbitTorusUniformization hx hmin).trans hC.symm⟩⟩

variable [CompactSpace M]

include hd hmin in
/-- **Orbit tori are square-zero tori for product orientations.** Let `x` be a periodic point of `φ`
of least period `d > 0`, and let `J` send `∂_s` to the suspension vector field `T` along the orbit
torus of `x`. For a homological orientation of the closed three-manifold `Y_φ` and the product
orientation of `X_φ = (ℝ / ℤ) × Y_φ`, the image of the orbit torus is a square-zero torus of `J`. -/
theorem range_orbitTorus_mem_squareZeroTorusImages_prod {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F (SmoothMappingTorus φ)]
    [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
    (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    range (orbitTorus φ hx) ∈ squareZeroTorusImages J
      ((HomologicalOrientation.prod (by simp)
        ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
          oN).intersectionForm (by rw [finrank_prod, hN]; simp) rfl) :=
  have : Fact (0 < (d : ℝ)) := ⟨Nat.cast_pos.2 hd⟩
  mem_squareZeroTorusImages.2 ⟨exists_range_eq_range_orbitTorus_and_genus_eq_one hx hd hmin hJ,
    intersectionForm_embeddedCurveClass_range_orbitTorus_eq_zero oN hN hx hx hmin hmin
      fun y hy ↦ hJ y (hy.elim id id)⟩

variable [ChartedSpace (ℝ × E) (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × (ℝ × E)) (UnitAddCircle × SmoothMappingTorus φ)]
  {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

include hd hmin in
/-- **Orbit tori are square-zero tori for the orientation by `J`.** Let `φ` be a diffeomorphism of a
compact surface preserving a nondegenerate two-form `σ`, let `x` be a periodic point of `φ` of least
period `d > 0`, and let `J` be an almost complex structure on `X_φ = (ℝ / ℤ)_s × Y_φ` tamed by
`Ω = ds ∧ dt + σ_v` which sends `∂_s` to the suspension vector field `T` along the orbit torus of
`x`. Then the image of the orbit torus is a square-zero torus of `J`, for the intersection form of
`X_φ` oriented by `J`. -/
theorem range_orbitTorus_mem_squareZeroTorusImages (hJΩ : (suspensionForm φ σ hσ).Tames J)
    (hσn : σ.IsNondegenerate) (hW : finrank ℝ (ℝ × (ℝ × E)) = 4)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    range (orbitTorus φ hx) ∈ squareZeroTorusImages J
      (((J.orientation hW).toHomologicalOrientation hW).intersectionForm hW rfl) := by
  have hE : finrank ℝ E = 2 := by
    simp only [finrank_prod, finrank_self] at hW
    omega
  rw [toHomologicalOrientation_orientation_eq_prod_of_tames hJΩ hσn hE hW]
  exact range_orbitTorus_mem_squareZeroTorusImages_prod hx hd hmin _
    (by rw [finrank_prod, finrank_self, hE]) hJ

end OrbitTorus

end TauCeti.SmoothMappingTorus
