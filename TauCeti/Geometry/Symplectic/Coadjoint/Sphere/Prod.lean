/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Prod
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.DoubleCover

/-!
# The coadjoint orbits of `SU(2) × SU(2)` as products of spheres

Let `φ = TauCeti.SU2.toSO3 : SU(2) → SO(3)` be the double cover and `dφ` its differential at the
identity, a linear isomorphism `𝔰𝔲(2) ≃ 𝔰𝔬(3)`. For `r ≠ 0` and a point `x₀` of the unit sphere
`S² ⊂ ℝ³`, write `ν_(r x₀)` for the functional on `𝔰𝔬(3)` attached to `r x₀`
(`TauCeti.specialOrthogonalThreeDualEquiv`). The coadjoint orbit of `ν_(r x₀) ∘ dφ` in `SU(2)` is
the sphere `S²` with the multiple `r σ` of its area form `σ`
(`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), and the coadjoint orbit of a product of Lie groups
is the product of the coadjoint orbits of the factors
(`Module.Dual.coadjointOrbitProdDiffeomorph`).

This file combines the two for the group `SU(2) × SU(2)`. The dual of its Lie algebra is
`𝔰𝔲(2)* × 𝔰𝔲(2)*` (`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`), and for `r, r' ≠ 0` and
`x₀, x₀' ∈ S²` the coadjoint orbit of the covector `(ν_(r x₀) ∘ dφ, ν_(r' x₀') ∘ dφ)` is the
product of two spheres:

* the map `[(g, h)] ↦ (φ(g) x₀, φ(h) x₀')` is a diffeomorphism from the coadjoint orbit onto
  `S² × S²` (`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph`), equivariant along `φ × φ`
  (`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_smul`);
* it carries the orbit map `[(g, h)] ↦ Ad*_(g, h) (ν_(r x₀) ∘ dφ, ν_(r' x₀') ∘ dφ)` to
  `(x, y) ↦ (ν_(r x) ∘ dφ, ν_(r' y) ∘ dφ)`
  (`TauCeti.SU2.comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereProdDiffeomorph`),
  so the coadjoint orbit consists of the pairs of functionals on the spheres of radii `|r|` and
  `|r'|` (`TauCeti.SU2.range_orbitMap_coadjointRepresentation_prod`);
* it pulls the sum `pr₁^* (r σ) + pr₂^* (r' σ)` of the KKS forms of the two coadjoint spheres back
  to the Kirillov–Kostant–Souriau form of the covector
  (`TauCeti.SU2.mpullback_coadjointOrbitSphereProdDiffeomorph_prod_smul_sphereAreaForm`).

So `(S² × S², r σ ⊕ r' σ)` is symplectomorphic to the coadjoint orbit, equivariantly for
`SU(2) × SU(2)`.
The symplectic part follows from the general statement for products of models of coadjoint orbits,
`Module.Dual.mpullback_coadjointOrbitProdDiffeomorph_trans_prodCongrOfModels_prod`.

## Main definitions

* `TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph`: the diffeomorphism
  `[(g, h)] ↦ (φ(g) x₀, φ(h) x₀')` from the coadjoint orbit of
  `(ν_(r x₀) ∘ dφ, ν_(r' x₀') ∘ dφ)` in `SU(2) × SU(2)` onto `S² × S²`.

## Main results

* `TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_mk`,
  `TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_symm_smul`,
  `TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_smul`: its values, its inverse and its
  equivariance along `φ × φ`.
* `TauCeti.SU2.comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereProdDiffeomorph`: it
  carries the orbit map to `(x, y) ↦ (ν_(r x) ∘ dφ, ν_(r' y) ∘ dφ)`.
* `TauCeti.SU2.range_orbitMap_coadjointRepresentation_prod`: the coadjoint orbit is the set of
  these pairs.
* `TauCeti.SU2.mpullback_coadjointOrbitSphereProdDiffeomorph_prod_smul_sphereAreaForm`: it pulls
  the product `r σ ⊕ r' σ` of the KKS forms of the spheres back to the KKS form.

## Implementation notes

`coadjointOrbitSphereProdDiffeomorph_mk`, `coadjointOrbitSphereProdDiffeomorph_symm_smul` and
`coadjointOrbitSphereProdDiffeomorph_smul` are deliberately not `@[simp]`. The type arguments of the
coercion in their statements contain the coadjoint covector several times, so they have over a
hundred thousand discrimination-tree keys. As simp lemmas they turned the per-module simp summary in
the olean into a chain of 98,953 cells, which made the olean about sixteen times larger and every
importing module's simp set larger with it. The `leantar` bundled with Lean v4.37.0-rc1 recurses
along such a chain and overflows its stack when the build cache is packed or unpacked; the one
bundled with v4.37.0-rc2 runs on a thread with a 1 GiB stack, but the size cost remains. Pass them
to `simp` by name.

The same problem was fixed for F₄ in
[Tau Ceti PR #46031](https://github.com/TauCetiProject/TauCeti/pull/46031) and
[Tau Ceti PR #46080](https://github.com/TauCetiProject/TauCeti/pull/46080); this module's case is
[Tau Ceti issue #53982](https://github.com/TauCetiProject/TauCeti/issues/53982).

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Springer,
  1999, Sections 9.2 and 14.2 (`SU(2)` and its coadjoint orbits).
-/

public section

noncomputable section

open Function Metric Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The differential of the double cover at the identity, as a linear map. -/
local notation "dφ" => ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap toSO3 I₂ I₃)

/-- The model space of `SU(2) × SU(2)`. -/
local notation "I₂₂" => ModelWithCorners.prod I₂ I₂

/-- The coadjoint stabilizers in `SU(2) × SU(2)`. -/
local notation "Stab₂" => Representation.stabilizer (Lie.coadjointRepresentation ℝ I₂₂ (SU2 × SU2))

/-- The functional `ν_(r x) ∘ dφ` on the Lie algebra of `SU(2)`. -/
local notation "ν[" r ", " x "]" =>
  LinearMap.comp (specialOrthogonalThreeDualEquiv (r • ofLp (x : ℝ³))) dφ

/-- The covector `(ν, ν')` of `SU(2) × SU(2)`. -/
local notation "ν₂[" ν ", " ν' "]" => groupLieAlgebraDualProdDualEquivDual ℝ I₂ SU2 I₂ SU2 (ν, ν')

variable {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (x₀ x₀' : S²)

/-- **The coadjoint orbit of `(ν_(r x₀) ∘ dφ, ν_(r' x₀') ∘ dφ)` in `SU(2) × SU(2)` as `S² × S²`**:
the diffeomorphism `[(g, h)] ↦ (φ(g) x₀, φ(h) x₀')`, for `r, r' ≠ 0`. It is the diffeomorphism
of the coadjoint orbit of a product onto the product of the coadjoint orbits
(`Module.Dual.coadjointOrbitProdDiffeomorph`) followed by the product of the two identifications
of the coadjoint orbits of `SU(2)` with `S²` (`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`). -/
def coadjointOrbitSphereProdDiffeomorph :
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I₂₂ (Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]))
      ((𝓡 2).prod (𝓡 2)) ((SU2 × SU2) ⧸ Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]) (S² × S²) ∞ :=
  (Module.Dual.coadjointOrbitProdDiffeomorph ν[r, x₀] ν[r', x₀']).trans
    ((coadjointOrbitSphereDiffeomorph hr x₀).prodCongrOfModels
      (coadjointOrbitSphereDiffeomorph hr' x₀'))

/-- The diffeomorphism is the diffeomorphism of the coadjoint orbit of a product onto the product
of the coadjoint orbits, followed by the two identifications of coadjoint orbits of `SU(2)` with
`S²`. -/
theorem coe_coadjointOrbitSphereProdDiffeomorph :
    ⇑(coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀') =
      Prod.map (coadjointOrbitSphereDiffeomorph hr x₀) (coadjointOrbitSphereDiffeomorph hr' x₀') ∘
        Module.Dual.coadjointOrbitProdDiffeomorph ν[r, x₀] ν[r', x₀'] :=
  (Diffeomorph.coe_trans _ _).trans (by rw [Diffeomorph.coe_prodCongrOfModels])

/-- The diffeomorphism sends the coset of `(g, h)` to the pair of rotated points
`(φ(g) • x₀, φ(h) • x₀')`. -/
theorem coadjointOrbitSphereProdDiffeomorph_mk (g : SU2 × SU2) :
    coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' g = (toSO3 g.1 • x₀, toSO3 g.2 • x₀') := by
  rw [coe_coadjointOrbitSphereProdDiffeomorph, Function.comp_apply,
    Module.Dual.coadjointOrbitProdDiffeomorph_mk, Prod.map_apply,
    coadjointOrbitSphereDiffeomorph_mk, coadjointOrbitSphereDiffeomorph_mk]

/-- The inverse of the diffeomorphism sends the pair `(φ(g) • x₀, φ(h) • x₀')` to the coset of
`(g, h)`. -/
theorem coadjointOrbitSphereProdDiffeomorph_symm_smul (g h : SU2) :
    (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀').symm (toSO3 g • x₀, toSO3 h • x₀') =
      ((g, h) : SU2 × SU2) := by
  rw [← coadjointOrbitSphereProdDiffeomorph_mk hr hr' x₀ x₀' (g, h), Diffeomorph.symm_apply_apply]

/-- **The diffeomorphism is equivariant** along the product `φ × φ` of double covers: it sends
`(g, h) • y` to `(φ(g) • x, φ(h) • x')`, where `(x, x')` is the image of `y`. -/
theorem coadjointOrbitSphereProdDiffeomorph_smul (g : SU2 × SU2)
    (y : (SU2 × SU2) ⧸ Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]) :
    coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' (g • y) =
      (toSO3 g.1 • (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).1,
        toSO3 g.2 • (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).2) := by
  induction y using QuotientGroup.induction_on with | H k =>
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitSphereProdDiffeomorph_mk,
    Prod.fst_mul, Prod.snd_mul, map_mul, mul_smul]

/-- **The diffeomorphism intertwines the orbit maps.** The point `y` of the coadjoint orbit is the
covector `(ν_(r x) ∘ dφ, ν_(r' x') ∘ dφ)` of its image `(x, x')` in `S² × S²`: the orbit map
`[(g, h)] ↦ Ad*_(g, h) (ν_(r x₀) ∘ dφ, ν_(r' x₀') ∘ dφ)` becomes the parametrization
`(x, x') ↦ (ν_(r x) ∘ dφ, ν_(r' x') ∘ dφ)` of a product of coadjoint spheres. -/
theorem comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereProdDiffeomorph
    (y : (SU2 × SU2) ⧸ Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]) :
    ν₂[ν[r, (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).1],
        ν[r', (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).2]] =
      (Lie.coadjointRepresentation ℝ I₂₂ (SU2 × SU2)).orbitMap
        ν₂[ν[r, x₀], ν[r', x₀']] y := by
  rw [Module.Dual.orbitMap_groupLieAlgebraDualProdDualEquivDual,
    coe_coadjointOrbitSphereProdDiffeomorph, Function.comp_apply, Prod.map_fst, Prod.map_snd,
    comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph,
    comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph]

/-- **The coadjoint orbits of `SU(2) × SU(2)` are products of spheres.** The coadjoint orbit of
`(ν_(r x₀) ∘ dφ, ν_(r' x₀') ∘ dφ)` consists of the covectors `(ν_(r x) ∘ dφ, ν_(r' x') ∘ dφ)` for
`x, x' ∈ S²`. For `r = 0` the first sphere collapses to the point `0`, and likewise for `r' = 0`. -/
theorem range_orbitMap_coadjointRepresentation_prod :
    Set.range ((Lie.coadjointRepresentation ℝ I₂₂ (SU2 × SU2)).orbitMap
        ν₂[ν[r, x₀], ν[r', x₀']]) =
      Set.range fun p : S² × S² ↦ ν₂[ν[r, p.1], ν[r', p.2]] := by
  rw [Module.Dual.range_orbitMap_groupLieAlgebraDualProdDualEquivDual,
    range_orbitMap_coadjointRepresentation, range_orbitMap_coadjointRepresentation,
    ← Set.range_prodMap, ← Set.range_comp]
  rfl

/-- **The coadjoint orbit of `SU(2) × SU(2)` is `S² × S²` with the sum of the KKS forms.** The
diffeomorphism `[(g, h)] ↦ (φ(g) x₀, φ(h) x₀')` pulls the product form
`pr₁^* (r σ) + pr₂^* (r' σ)` of the KKS forms of the two coadjoint spheres back to the
Kirillov–Kostant–Souriau form of `(ν_(r x₀) ∘ dφ, ν_(r' x₀') ∘ dφ)`: it is a symplectomorphism
from the coadjoint orbit onto `(S² × S², r σ ⊕ r' σ)`. -/
theorem mpullback_coadjointOrbitSphereProdDiffeomorph_prod_smul_sphereAreaForm :
    SmoothForm.mpullback (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀')
        (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀').contMDiff
        (SmoothTwoForm.prod (r • sphereAreaForm) (r' • sphereAreaForm)) =
      Module.Dual.coadjointOrbitForm ν₂[ν[r, x₀], ν[r', x₀']] :=
  Module.Dual.mpullback_coadjointOrbitProdDiffeomorph_trans_prodCongrOfModels_prod _ _ _ _
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr x₀)
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr' x₀')

end TauCeti.SU2
