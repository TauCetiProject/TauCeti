/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.Immersion.ModelChange
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent

/-!
# The two-torus as a Riemann surface

For positive periods `p` and `q`, the torus `ℝ / pℤ × ℝ / qℤ` with its standard almost complex
structure `a ∂_s + b ∂_t ↦ -b ∂_s + a ∂_t`
(`TauCeti.SmoothAlmostComplexStructure.addCircleProd p q`) is the complex torus `ℂ ⧸ Λ` of the
rectangular lattice `Λ = pℤ + qiℤ` (`TauCeti.rectangularLattice p q`). Concretely,
`z ↦ ([Re z], [Im z])` induces an additive isomorphism
`ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ` (`TauCeti.rectangularLatticeQuotientAddEquiv`), which is a `C^n`
diffeomorphism for every `n`, analytic included
(`TauCeti.rectangularLatticeQuotientDiffeomorph`), and which is pseudoholomorphic from the complex
structure of `ℂ ⧸ Λ` to the standard structure of the torus
(`TauCeti.isPseudoholomorphic_rectangularLatticeQuotientAddEquiv`). Both directions are read
through the covering maps `ℂ → ℂ ⧸ Λ` and `ℝ × ℝ → ℝ / pℤ × ℝ / qℤ`, which are local
diffeomorphisms; along them the isomorphism is the real-linear identification
`ℂ ≃ ℝ × ℝ`, `z ↦ (Re z, Im z)`, which carries multiplication by `i` to `(a, b) ↦ (-b, a)`.

So the torus `ℝ / pℤ × ℝ / qℤ` carries an honest Riemann surface structure, compact and
connected, compatible with its standard almost complex structure. Being homeomorphic to the
product of two circles, this Riemann surface has genus one
(`TauCeti.genus_rectangularLatticeQuotient`). This is what turns a torus
parametrized by real circle coordinates into an embedded pseudoholomorphic curve in the sense of
`TauCeti.EmbeddedPseudoholomorphicCurve`, whose parametrizing surfaces are Riemann surfaces: an
injective `C¹` immersion `u : ℝ / pℤ × ℝ / qℤ → X` that is pseudoholomorphic for the standard
structure becomes the embedded curve `u ∘ (ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.ofAddCircleProd`), and its image is an embedded
pseudoholomorphic image (`TauCeti.IsPseudoholomorphic.isEmbeddedPseudoholomorphicImage_range`),
a possible component of a configuration of curves. The orbit tori `(s, t) ↦ (s, [t, x])` of a
symplectic suspension are of this kind.

The lattice, the isomorphism and the diffeomorphism are set up in
`TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic`; this file adds the
complex structure.

## Main definitions

* `TauCeti.EmbeddedPseudoholomorphicCurve.ofAddCircleProd`: an injective pseudoholomorphic
  immersion of the torus as an embedded pseudoholomorphic curve.

## Main results

* `TauCeti.isPseudoholomorphic_rectangularLatticeQuotientAddEquiv`: the isomorphism is
  pseudoholomorphic.
* `TauCeti.genus_rectangularLatticeQuotient`: the Riemann surface `ℂ ⧸ (pℤ + qiℤ)` has genus one.
* `TauCeti.IsPseudoholomorphic.isEmbeddedPseudoholomorphicImage_range`: the image of an injective
  pseudoholomorphic immersion of the torus is an embedded pseudoholomorphic image.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (tori `ℂ ⧸ Λ` as Riemann surfaces).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (almost complex structures and the standard structure of the plane).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- **The torus `ℝ / pℤ × ℝ / qℤ` is the Riemann surface `ℂ ⧸ (pℤ + qiℤ)`.** The isomorphism
`[z] ↦ ([Re z], [Im z])` is pseudoholomorphic from the complex structure of `ℂ ⧸ (pℤ + qiℤ)` to the
standard almost complex structure `a ∂_s + b ∂_t ↦ -b ∂_s + a ∂_t` of the torus. -/
theorem isPseudoholomorphic_rectangularLatticeQuotientAddEquiv :
    IsPseudoholomorphic
      (ofComplexManifold ℂ (ℂ ⧸ rectangularLattice p q))
      (addCircleProd p q) (rectangularLatticeQuotientAddEquiv p q) := by
  refine isPseudoholomorphic_iff.2 fun x ↦ ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The covering map of `ℂ ⧸ Λ` is holomorphic and a local diffeomorphism, so it suffices that
  -- the composite with it, `z ↦ ([Re z], [Im z])`, is pseudoholomorphic.
  have hmk : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ)
      (ofComplexManifold ℂ (ℂ ⧸ rectangularLattice p q))
      (((↑) : ℂ → ℂ ⧸ rectangularLattice p q)) z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      (((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := ∞)
        ).contMDiff.mdifferentiable (by simp) z)
  refine (((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := ∞) z
    ).isPseudoholomorphicAt_comp_iff hmk).1 ?_
  rw [rectangularLatticeQuotientAddEquiv_comp_mk]
  exact (isPseudoholomorphic_iff.1 (isPseudoholomorphic_prodMap_coe p q) _).comp
    (isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM z)

/-- **The complex torus `ℂ ⧸ (pℤ + qiℤ)` has genus one.** Through `[z] ↦ ([Re z], [Im z])` it is
homeomorphic to the product of the circles `ℝ / pℤ` and `ℝ / qℤ`, whose Euler characteristic is
`0`. -/
@[simp]
theorem genus_rectangularLatticeQuotient :
    RiemannSurface.genus (ℂ ⧸ rectangularLattice p q) = 1 := by
  have (i : Fin 2) : NeZero (![p, q] i) := by
    fin_cases i
    · exact ⟨(Fact.out : 0 < p).ne'⟩
    · exact ⟨(Fact.out : 0 < q).ne'⟩
  let e : (ℂ ⧸ rectangularLattice p q) ≃ₜ ∀ i, AddCircle (![p, q] i) :=
    (rectangularLatticeQuotientDiffeomorph p q 0).toHomeomorph.trans
      (Homeomorph.piFinTwo fun i ↦ AddCircle (![p, q] i)).symm
  rw [e.toHomotopyEquiv.genus_eq, RiemannSurface.genus_torus]

/-! ### Embedded pseudoholomorphic tori -/

section Curve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {p q}
  {u : AddCircle p × AddCircle q → X}

omit [IsManifold I ∞ X] in
/-- Reparametrizing an immersion `u` of the torus `ℝ / pℤ × ℝ / qℤ` by
`ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ` gives an immersion of `ℂ ⧸ (pℤ + qiℤ)`, modelled on `ℂ` as a
real space. -/
theorem isImmersion_comp_rectangularLatticeQuotientAddEquiv {n : ℕ∞ω}
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I n u) :
    Manifold.IsImmersion 𝓘(ℝ, ℂ) I n (u ∘ rectangularLatticeQuotientAddEquiv p q) := by
  rw [← coe_rectangularLatticeQuotientDiffeomorph p q n]
  refine Manifold.IsImmersionOfComplement.isImmersion (F := hu.complement) fun x ↦ ?_
  -- The diffeomorphism changes the model from `ℂ` to `ℝ × ℝ`, by the identification
  -- `z ↦ (Re z, Im z)` of the model spaces.
  refine isImmersionAtOfComplement_comp_diffeomorph_of_image_range_eq Complex.equivRealProdCLM
    ?_ (rectangularLatticeQuotientDiffeomorph p q n) le_rfl
    (hu.isImmersionOfComplement_complement _)
  rw [ModelWithCorners.range_eq_univ, ModelWithCorners.range_eq_univ, image_univ]
  exact Complex.equivRealProdCLM.surjective.range_eq

/-- **An embedded pseudoholomorphic torus.** An injective `C¹` immersion `u` of the torus
`ℝ / pℤ × ℝ / qℤ` which is pseudoholomorphic for the standard structure
`a ∂_s + b ∂_t ↦ -b ∂_s + a ∂_t` is an embedded pseudoholomorphic curve, parametrized by the
Riemann surface `ℂ ⧸ (pℤ + qiℤ)` through `[z] ↦ u([Re z], [Im z])`. -/
@[expose] def EmbeddedPseudoholomorphicCurve.ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u) : EmbeddedPseudoholomorphicCurve J where
  carrier := ℂ ⧸ rectangularLattice p q
  toFun := u ∘ rectangularLatticeQuotientAddEquiv p q
  isImmersion := isImmersion_comp_rectangularLatticeQuotientAddEquiv hu
  injective := hinj.comp (rectangularLatticeQuotientAddEquiv p q).injective
  isPseudoholomorphic := hhol.comp (isPseudoholomorphic_rectangularLatticeQuotientAddEquiv p q)

/-- The embedded pseudoholomorphic curve of an injective pseudoholomorphic immersion `u` of the
torus is parametrized by `[z] ↦ u([Re z], [Im z])` on `ℂ ⧸ (pℤ + qiℤ)`. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.toFun_ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u) :
    (EmbeddedPseudoholomorphicCurve.ofAddCircleProd hu hinj hhol).toFun =
      u ∘ rectangularLatticeQuotientAddEquiv p q :=
  (rfl)

/-- The embedded pseudoholomorphic curve of an injective pseudoholomorphic immersion `u` of the
torus has the image of `u`. -/
theorem EmbeddedPseudoholomorphicCurve.range_toFun_ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u) :
    range (EmbeddedPseudoholomorphicCurve.ofAddCircleProd hu hinj hhol).toFun = range u := by
  rw [toFun_ofAddCircleProd]
  exact (rectangularLatticeQuotientAddEquiv p q).surjective.range_comp u

/-- **The image of an embedded pseudoholomorphic torus.** The image of an injective `C¹` immersion
of the torus `ℝ / pℤ × ℝ / qℤ` which is pseudoholomorphic for its standard almost complex structure
is an embedded pseudoholomorphic image. -/
theorem IsPseudoholomorphic.isEmbeddedPseudoholomorphicImage_range
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u)
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u) :
    IsEmbeddedPseudoholomorphicImage J (range u) :=
  isEmbeddedPseudoholomorphicImage_iff.2 ⟨.ofAddCircleProd hu hinj hhol,
    EmbeddedPseudoholomorphicCurve.range_toFun_ofAddCircleProd _ _ _⟩

end Curve

end TauCeti
