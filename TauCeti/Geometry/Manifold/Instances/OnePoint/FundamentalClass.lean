/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Hurewicz
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube

/-!
# The fundamental class of the Riemann sphere and the standard sphere

The second homology `H₂(OnePoint ℂ; ℤ)` of the Riemann sphere has two distinguished generators:
the fundamental class `[S²]` of the orientation of its complex structure
(`TauCeti.complexFundamentalClass`), and the Hurewicz class of the standard sphere
`TauCeti.riemannSphereSquare` (`TauCeti.zmultiples_hurewiczIntHom_riemannSphereSquare`). The first
is the class with which the classes of maps from compact Riemann surfaces, such as the class
`TauCeti.normalizationClass` of a stable map, are formed; the second is the class on which areas
and first Chern numbers of spheres are computed through `π₂`. This file shows that they are equal:
read with integer coefficients, `[S²]` is the Hurewicz class of the standard sphere
(`TauCeti.uliftIntIso_complexFundamentalClass_eq`). Pushing forward along a continuous map
`v : OnePoint ℂ → X`, the class `v_*[S²]` of `v` with its complex orientation is the Hurewicz class
of the sphere `v_*[riemannSphereSquare]` in `π₂(X, v ∞)`
(`TauCeti.uliftIntIso_mapFundamentalClass_eq`). So the first Chern number `2` of the Riemann sphere
and its area, both computed on the standard sphere
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_apply_mk_riemannSphereSquare`), are values
on `[S²]`.

Both classes generate `H₂(OnePoint ℂ; ℤ) ≅ ℤ`, so they agree up to sign, and the sign is read off
in the local homology `H₂(OnePoint ℂ, OnePoint ℂ ∖ {0})` at the point `0`, where the fundamental
class restricts to the local orientation of the complex structure. As a map of pairs
`(I², ∂I²) → (OnePoint ℂ, OnePoint ℂ ∖ {0})`, the standard sphere is homotopic to the affine map
`y ↦ (2 y₀ - 1) + (2 y₁ - 1) i`, the affine map `y ↦ 2 y - 1` of the cube onto `[-1, 1]²` followed
by `x ↦ x₀ + x₁ i`. The first carries the generator of `H₂(I², ∂I²)` to the local generator of the
standard orientation of `ℝ²`, and the second carries the standard orientation of `ℝ²` to the
orientation `Complex.orientation` of `ℂ` given by the basis `(1, i)`. So the Hurewicz class of the
standard sphere restricts at `0` to the local generator selected by the complex orientation, in
every coefficient object (`TauCeti.hurewicz_riemannSphereSquare_comp_singularHomologyπ`), and with
integer coefficients this is the local orientation of the complex structure.

## Main results

* `TauCeti.hurewicz_riemannSphereSquare_comp_singularHomologyπ`: in the local homology at `0`, the
  Hurewicz class of the standard sphere is the generator selected by the complex orientation.
* `TauCeti.uliftIntIso_complexFundamentalClass_eq`: the fundamental class of the Riemann sphere is
  the Hurewicz class of the standard sphere.
* `TauCeti.uliftIntIso_mapFundamentalClass_eq`: the class `v_*[S²]` of every map `v` of the Riemann
  sphere is its Hurewicz class.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2 (local degree), Section 3.3 (fundamental classes
  of closed orientable manifolds) and Section 4.2 (the Hurewicz map).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup Module OnePoint Set
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

/-! ### The Euclidean plane read as `ℂ` -/

/-- The standard basis of the Euclidean plane `EuclideanSpace ℝ (ULift (Fin 2))`, whose orientation
is `TauCeti.stdULiftOrientation 1`. -/
private abbrev stdULiftBasis : Basis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
  ((EuclideanSpace.basisFun (ULift.{0} (Fin 2)) ℝ).reindex Equiv.ulift).toBasis

/-- The Euclidean plane read as `ℂ`, through `x ↦ x₀ + x₁ i`: the linear equivalence sending the
standard basis to the basis `(1, i)` of `ℂ`. -/
private def euclideanComplexEquiv : EuclideanSpace ℝ (ULift.{0} (Fin 2)) ≃L[ℝ] ℂ :=
  (stdULiftBasis.equiv Complex.basisOneI (Equiv.refl _)).toContinuousLinearEquiv

private theorem euclideanComplexEquiv_apply (x : EuclideanSpace ℝ (ULift.{0} (Fin 2))) :
    euclideanComplexEquiv x = x ⟨0⟩ + x ⟨1⟩ * Complex.I := by
  have hb (i : Fin 2) : euclideanComplexEquiv (stdULiftBasis i) = Complex.basisOneI i :=
    Basis.equiv_apply _ _ _ _
  have h0 : euclideanComplexEquiv (EuclideanSpace.single ⟨0⟩ 1) = 1 := by simpa using hb 0
  have h1 : euclideanComplexEquiv (EuclideanSpace.single ⟨1⟩ 1) = Complex.I := by simpa using hb 1
  conv_lhs => rw [← stdULiftBasis.sum_repr x]
  simp [Fin.sum_univ_two, h0, h1, mul_comm]

/-- The Euclidean plane read as `ℂ` carries the standard orientation to `Complex.orientation`. -/
private theorem map_complexOrientation_euclideanComplexEquiv_symm :
    Complex.orientation.map (Fin 2) euclideanComplexEquiv.symm.toLinearEquiv =
      stdULiftOrientation.{0} 1 := by
  have h : Complex.basisOneI.map euclideanComplexEquiv.symm.toLinearEquiv = stdULiftBasis := by
    simp [euclideanComplexEquiv, Basis.equiv_symm, Basis.map_equiv]
  rw [Complex.orientation, ← Basis.orientation_map, h]

variable {C : Type*} [Category C] [Limits.HasCoproducts.{0} C] [Abelian C] (R : C)

/-- The local homology isomorphism of `ℂ` at `0` selected by `Complex.orientation`, inverted, is the
standard local generator of the Euclidean plane carried to `ℂ` by `x ↦ x₀ + x₁ i`. -/
private theorem localHomologyIso_complexOrientation_inv :
    (Complex.orientation.localHomologyIso R Complex.finrank_real_complex).inv =
      (stdULiftLocalHomologyIso.{0} R 1).inv ≫
        TopPair.singularHomologyMap euclideanComplexEquiv.complZeroPairIso.hom R 2 := by
  rw [Orientation.localHomologyIso_eq R _ _ euclideanComplexEquiv.symm,
    map_complexOrientation_euclideanComplexEquiv_symm]
  simp [ContinuousLinearEquiv.complZeroPairIso_symm]

/-! ### The standard sphere near the centre of the square -/

/-- Shrinking the square towards its centre by a factor `s ∈ [0, 1]` moves each coordinate `y i`
to `1 / 2 + (y i - 1 / 2) s`. -/
private theorem coe_cubeScale_apply {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (y : Fin 2 → I)
    (i : Fin 2) : ((cubeScale s y i : I) : ℝ) = 1 / 2 + ((y i : ℝ) - 1 / 2) * s :=
  cubeScale_apply_coe hs₀ (by nlinarith [cubeRadius_nonneg y, cubeRadius_le_one y]) i

private theorem squareCenterOffset_cubeScale {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (y : Fin 2 → I) : squareCenterOffset (cubeScale s y) = (s : ℂ) * squareCenterOffset y := by
  apply Complex.ext <;> simp [coe_cubeScale_apply hs₀ hs₁] <;> ring

/-- Shrinking the square by `1 / 2` lands in its interior. -/
private theorem cubeScale_half_notMem (y : Fin 2 → I) :
    cubeScale (1 / 2) y ∉ Cube.boundary (Fin 2) := by
  rintro ⟨i, hi | hi⟩ <;> have h := congrArg Subtype.val hi <;>
    rw [coe_cubeScale_apply (by norm_num) (by norm_num)] at h <;> norm_num at h <;>
    linarith [unitInterval.nonneg (y i), unitInterval.le_one (y i)]

/-- Shrinking the boundary of the square towards the centre never reaches the centre, so the
standard sphere sends it away from `0`. -/
private theorem riemannSphereSquare_cubeScale_ne {y : Fin 2 → I} (hy : y ∈ Cube.boundary (Fin 2))
    (t : I) : riemannSphereSquare (cubeScale ((1 + t) / 2) y) ≠ ((0 : ℂ) : OnePoint ℂ) := by
  have ht : (0 : ℝ) < (1 + t) / 2 := by linarith [unitInterval.nonneg t]
  by_cases h : cubeScale ((1 + t) / 2) y ∈ Cube.boundary (Fin 2)
  · rw [riemannSphereSquare_apply_of_mem h]
    exact infty_ne_coe 0
  · rw [riemannSphereSquare_apply_of_notMem h, Ne, coe_eq_coe,
      squareCenterOffset_cubeScale ht.le (by linarith [unitInterval.le_one t])]
    have hr := Real.sqrt_pos.2 (one_sub_cubeRadius_sq_pos h)
    exact div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne')
      (squareCenterOffset_ne_zero_of_mem hy))) (Complex.ofReal_ne_zero.2 hr.ne')

/-- The radial factor of the standard sphere on the square shrunk by `1 / 2`. -/
private def shrinkScale (y : Fin 2 → I) : ℝ :=
  (√(1 - cubeRadius (cubeScale (1 / 2) y) ^ 2))⁻¹

private theorem shrinkScale_pos (y : Fin 2 → I) : 0 < shrinkScale y :=
  inv_pos.2 (Real.sqrt_pos.2 (one_sub_cubeRadius_sq_pos (cubeScale_half_notMem y)))

private theorem continuous_shrinkScale : Continuous shrinkScale :=
  (continuous_const.sub ((continuous_cubeRadius.comp (continuous_cubeScale.comp
    (continuous_const.prodMk continuous_id))).pow 2)).sqrt.inv₀
      fun y ↦ (Real.sqrt_pos.2 (one_sub_cubeRadius_sq_pos (cubeScale_half_notMem y))).ne'

/-- On the square shrunk by `1 / 2`, the standard sphere is the positive multiple
`TauCeti.shrinkScale y` of the offset from the centre. -/
private theorem riemannSphereSquare_cubeScale_half (y : Fin 2 → I) :
    riemannSphereSquare (cubeScale (1 / 2) y) =
      (((shrinkScale y : ℂ) * squareCenterOffset y : ℂ) : OnePoint ℂ) := by
  rw [riemannSphereSquare_apply_of_notMem (cubeScale_half_notMem y),
    squareCenterOffset_cubeScale (by norm_num) (by norm_num), shrinkScale, Complex.ofReal_inv]
  push_cast
  congr 1
  ring

/-- The map `y ↦ 2 c` of the square to the Riemann sphere, for the offset `c` from the centre. -/
private def squareAffine : C(ULift.{0} (I^(Fin 2)), OnePoint ℂ) :=
  ⟨fun y ↦ ((2 * squareCenterOffset y.down : ℂ) : OnePoint ℂ), by fun_prop⟩

/-- The standard sphere on the square shrunk by `1 / 2`. -/
private def squareShrinkSphere : C(ULift.{0} (I^(Fin 2)), OnePoint ℂ) :=
  ⟨fun y ↦ riemannSphereSquare (cubeScale (1 / 2) y.down), (map_continuous riemannSphereSquare).comp
    (continuous_cubeScale.comp (continuous_const.prodMk continuous_uliftDown))⟩

/-- The standard sphere, on the lifted square. -/
private def squareSphere : C(ULift.{0} (I^(Fin 2)), OnePoint ℂ) :=
  ⟨fun y ↦ riemannSphereSquare y.down, by fun_prop⟩

/-- Straightening the radial factor: the straight line from `2 c` to `TauCeti.shrinkScale y • c`
in `ℂ`. -/
private def squareAffineHomotopy : squareAffine.Homotopy squareShrinkSphere where
  toFun p := (((((1 - p.1 : ℝ) * 2 + p.1 * shrinkScale p.2.down : ℝ) : ℂ) *
    squareCenterOffset p.2.down : ℂ) : OnePoint ℂ)
  continuous_toFun := by
    have := continuous_shrinkScale
    fun_prop
  map_zero_left y := by simp [squareAffine]
  map_one_left y := by
    simp only [squareShrinkSphere, ContinuousMap.coe_mk, riemannSphereSquare_cubeScale_half]
    simp

/-- Shrinking the square towards its centre. -/
private def squareShrinkHomotopy : squareShrinkSphere.Homotopy squareSphere where
  toFun p := riemannSphereSquare (cubeScale ((1 + p.1) / 2) p.2.down)
  continuous_toFun := (map_continuous riemannSphereSquare).comp (continuous_cubeScale.comp
    (((continuous_const.add (continuous_subtypeVal.comp continuous_fst)).div_const 2).prodMk
      (continuous_uliftDown.comp continuous_snd)))
  map_zero_left y := by norm_num [squareShrinkSphere]
  map_one_left y := by norm_num [squareSphere]

/-- The point `0` of the Riemann sphere, the image of the centre of the square. -/
private abbrev zeroPt : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)

private theorem mapsTo_squareAffine :
    MapsTo squareAffine (ULift.down ⁻¹' Cube.boundary (Fin 2)) {zeroPt}ᶜ := fun _ hy h ↦
  mul_ne_zero two_ne_zero (squareCenterOffset_ne_zero_of_mem hy) (coe_injective h)

private theorem mapsTo_squareSphere :
    MapsTo squareSphere (ULift.down ⁻¹' Cube.boundary (Fin 2)) {zeroPt}ᶜ := fun _ hy h ↦
  infty_ne_coe (0 : ℂ) ((riemannSphereSquare_apply_of_mem hy).symm.trans h)

/-- **The standard sphere near the centre of the square.** As maps of pairs
`(I², ∂I²) → (OnePoint ℂ, OnePoint ℂ ∖ {0})`, the standard sphere and the affine map `y ↦ 2 c`
induce the same map on relative homology. -/
private theorem singularHomologyMap_squareSphere_eq :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom squareSphere)
        mapsTo_squareSphere) R 2 =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom squareAffine)
        mapsTo_squareAffine) R 2 := by
  refine ((TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom squareShrinkSphere)
    (g₁ := TopCat.ofHom squareSphere) squareShrinkHomotopy
    fun τ y hy ↦ riemannSphereSquare_cubeScale_ne hy τ).congr_singularHomologyMap R 2).symm.trans
    ((TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom squareAffine)
    (g₁ := TopCat.ofHom squareShrinkSphere) squareAffineHomotopy
    fun τ y hy h ↦ ?_).congr_singularHomologyMap R 2).symm
  · have hc := squareCenterOffset_ne_zero_of_mem hy
    have hs := shrinkScale_pos y.down
    -- The coefficient `(1 - τ) 2 + τ s` of the offset is positive.
    have hpos : 0 < (1 - (τ : ℝ)) * 2 + τ * shrinkScale y.down := by
      rcases eq_or_lt_of_le (unitInterval.le_one τ) with h1 | h1
      · simpa [h1] using hs
      · nlinarith [mul_nonneg (unitInterval.nonneg τ) hs.le]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') hc (coe_injective h)

private theorem mapsTo_infty : MapsTo (𝟙 (TopCat.of (OnePoint ℂ))) {∞} {zeroPt}ᶜ := by
  rintro _ rfl
  exact infty_ne_coe 0

/-- The standard sphere, as a map of pairs into `(OnePoint ℂ, OnePoint ℂ ∖ {0})`. -/
private theorem toCubeBoundaryPairHom_riemannSphereSquare_comp :
    GenLoop.toCubeBoundaryPairHom riemannSphereSquare ≫ TopPair.ofSubsetMap (𝟙 _) mapsTo_infty =
      TopPair.ofSubsetMap (TopCat.ofHom squareSphere) mapsTo_squareSphere := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext y
  simp only [squareSphere, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
  exact GenLoop.toCubeBoundaryPairHom_fst_apply riemannSphereSquare y

/-- The affine map `y ↦ 2 c` of the square is the affine map of the cube onto `[-1, 1]²`, read in
`ℂ` through `x ↦ x₀ + x₁ i`. -/
private theorem ofSubsetMap_squareAffine :
    TopPair.ofSubsetMap (TopCat.ofHom squareAffine) mapsTo_squareAffine =
      cubeBoundaryPairToComplZero.{0} 2 ≫ euclideanComplexEquiv.complZeroPairIso.hom ≫
        TopPair.ofSubsetMap (TopCat.ofHom ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩)
          (B' := ({zeroPt}ᶜ : Set (TopCat.of (OnePoint ℂ))))
          (fun _ hz h ↦ hz (coe_injective h)) := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext y
  simp only [squareAffine, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  erw [TopPair.ofSubsetMap_fst_apply, ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply,
    TopPair.ofSubsetMap_fst_apply]
  simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk]
  congr 1
  -- The point of `[-1, 1]²` is typed in the ambient space of the pair, which is the Euclidean
  -- plane only after unfolding `TopPair.ofSubset`.
  erw [euclideanComplexEquiv_apply, cubeBoundaryPairToComplZero_fst_apply_ofLp,
    cubeBoundaryPairToComplZero_fst_apply_ofLp]
  apply Complex.ext <;> simp <;> ring

/-- Read in `(OnePoint ℂ, OnePoint ℂ ∖ {0})`, the Hurewicz class of the standard sphere is the image
of the generator of `H₂(I², ∂I²; R)`. -/
private theorem hurewicz_riemannSphereSquare_comp_singularHomologyπ_eq_cube :
    GenLoop.hurewicz R riemannSphereSquare ≫
      (TopPair.ofSubset ({zeroPt}ᶜ : Set (TopCat.of (OnePoint ℂ)))).singularHomologyπ R 2 =
        (singularHomologyCubeBoundaryPairIso R 2).inv ≫ TopPair.singularHomologyMap
          (GenLoop.toCubeBoundaryPairHom riemannSphereSquare ≫
            TopPair.ofSubsetMap (𝟙 _) mapsTo_infty) R 2 := by
  rw [← TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id R mapsTo_infty,
    TopPair.singularHomologyMap_comp]
  have e := GenLoop.hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom_assoc R
    riemannSphereSquare (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) mapsTo_infty) R 2)
  -- `singularHomologyIsoOfSubsetSingleton` is the quotient map `singularHomologyπ`, whose source
  -- is the homology of `OnePoint ℂ` only up to unfolding, and `2` is `1 + 1`.
  erw [singularHomologyIsoOfSubsetSingleton_hom] at e
  exact e

/-- **The Hurewicz class of the standard sphere in the local homology at `0`.** In the local
homology `H₂(OnePoint ℂ, OnePoint ℂ ∖ {0}; R)` of the Riemann sphere at `0`, for any coefficient
object `R`, the Hurewicz class of the standard sphere `TauCeti.riemannSphereSquare` is the image of
the generator of `H₂(ℂ, ℂ ∖ {0}; R)` selected by the orientation `Complex.orientation` of `ℂ`. -/
theorem hurewicz_riemannSphereSquare_comp_singularHomologyπ :
    GenLoop.hurewicz R riemannSphereSquare ≫
        (TopPair.ofSubset ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (TopCat.of (OnePoint ℂ)))
          ).singularHomologyπ R 2 =
      (Complex.orientation.localHomologyIso R Complex.finrank_real_complex).inv ≫
        localHomologyMap R ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩ (S := {0})
          (T := {((0 : ℂ) : OnePoint ℂ)}) (fun _ h ↦ coe_injective h) 2 := by
  rw [hurewicz_riemannSphereSquare_comp_singularHomologyπ_eq_cube,
    toCubeBoundaryPairHom_riemannSphereSquare_comp, singularHomologyMap_squareSphere_eq,
    ofSubsetMap_squareAffine, localHomologyIso_complexOrientation_inv,
    TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
    ← singularHomologyCubeBoundaryPairIso_inv_comp_singularHomologyMap_cubeBoundaryPairToComplZero,
    Category.assoc, Category.assoc]
  -- The last map is the map of local homology induced by the inclusion `ℂ → OnePoint ℂ`.
  exact congrArg (fun φ ↦ _ ≫ _ ≫ _ ≫ φ) (localHomologyMap_def R _ _ 2).symm

/-! ### The fundamental class -/

/-- Read with integer coefficients, the local orientation of the complex structure of the Riemann
sphere at `0` is the image of the generator of `H₂(ℂ, ℂ ∖ {0}; ℤ)` selected by
`Complex.orientation`. -/
private theorem uliftIntSingularHomologyIso_hom_complexHomologicalOrientation_zero :
    (TopPair.uliftIntSingularHomologyIso _ 2).hom
        (complexHomologicalOrientation (OnePoint ℂ) zeroPt).val =
      localHomologyMap (ModuleCat.of ℤ ℤ) ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩ (S := {0})
        (T := {zeroPt}) (fun _ h ↦ coe_injective h) 2
        ((Complex.orientation.localHomologyIso (ModuleCat.of ℤ ℤ)
          Complex.finrank_real_complex).inv 1) := by
  set j : C(ℂ, OnePoint ℂ) := ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩
  have hj0 : j ⁻¹' {zeroPt} ⊆ {0} := fun _ h ↦ coe_injective h
  -- In the affine chart, the inclusion `ℂ → OnePoint ℂ` is the identity.
  have hj : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hj0 2
      ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source 0) Complex.orientation (n := 1)
        Complex.finrank_real_complex).val =
      (affineChart.localOrientationOfOrientedChart (x := zeroPt) (by simp [affineChart_source])
        Complex.orientation (n := 1) Complex.finrank_real_complex).val :=
    OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart Complex.orientation
      Complex.finrank_real_complex j (OpenPartialHomeomorph.refl ℂ) affineChart
      (OpenPartialHomeomorph.mem_refl_source 0) _
      (Filter.Eventually.of_forall fun z ↦ affineChart_coe z) hj0
  -- Changing the coefficients commutes with the map induced by the inclusion.
  have hnat : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hj0 2 ≫
      (TopPair.uliftIntSingularHomologyIso _ 2).hom =
        (TopPair.uliftIntSingularHomologyIso _ 2).hom ≫
          localHomologyMap (ModuleCat.of ℤ ℤ) j hj0 2 := by
    rw [localHomologyMap_def, localHomologyMap_def]
    exact TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom _ 2
  -- Changing the coefficients carries the generator selected by `Complex.orientation` to the one
  -- selected with coefficients `ℤ`.
  have hcoeff : (TopPair.uliftIntSingularHomologyIso _ 2).hom
      ((Complex.orientation.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ))
        Complex.finrank_real_complex).inv 1) =
      (Complex.orientation.localHomologyIso (ModuleCat.of ℤ ℤ)
        Complex.finrank_real_complex).inv 1 := by
    rw [TopPair.uliftIntSingularHomologyIso_hom, ← ConcreteCategory.comp_apply,
      Orientation.localHomologyIso_inv_coefficient_naturality, ConcreteCategory.comp_apply,
      uliftIntIso_hom_apply, ULift.one_down]
  rw [complexHomologicalOrientation_apply_of_mem_maximalAtlas (k := 1) affineChart_mem_maximalAtlas
    (by simp [affineChart_source]), ← hj,
    ← Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl,
    ← Orientation.localHomologyIso_inv_one, ← ConcreteCategory.comp_apply, hnat,
    ConcreteCategory.comp_apply, hcoeff]

/-- **The fundamental class of the Riemann sphere is the Hurewicz class of the standard sphere.**
Read with integer coefficients, the fundamental class `[S²]` of the complex orientation of
`OnePoint ℂ` is the Hurewicz class of the standard sphere `TauCeti.riemannSphereSquare`. -/
theorem uliftIntIso_complexFundamentalClass_eq :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of (OnePoint ℂ))).hom (complexFundamentalClass (OnePoint ℂ)) =
      hurewiczIntHom (OnePoint ℂ) ∞ 1
        (Additive.ofMul (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞)) := by
  set o := complexHomologicalOrientation (OnePoint ℂ)
  set P := TopPair.ofSubset ({zeroPt}ᶜ : Set (TopCat.of (OnePoint ℂ)))
  -- The Hurewicz class is a multiple `d • [S²]` of the integral fundamental class.
  obtain ⟨d, hd⟩ := (o.intFundamentalClassEquiv Complex.finrank_real_complex).surjective
    (hurewiczIntHom (OnePoint ℂ) ∞ 1 (Additive.ofMul ⟦riemannSphereSquare⟧))
  rw [HomologicalOrientation.intFundamentalClassEquiv_apply] at hd
  -- Both classes restrict at `0` to the local orientation `o 0`, read with coefficients `ℤ`.
  have hF : P.singularHomologyπ (ModuleCat.of ℤ ℤ) 2
      (o.intFundamentalClass Complex.finrank_real_complex) =
        (TopPair.uliftIntSingularHomologyIso P 2).hom (o zeroPt).val := by
    rw [← HomologicalOrientation.uliftIntHomologyIso_hom_fundamentalClass]
    refine (TopPair.uliftIntSingularHomologyIso_hom_singularHomologyπ_apply P 2 _).symm.trans ?_
    rw [← singularHomologyToLocalHomology_eq_singularHomologyπ,
      HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
  have hH : P.singularHomologyπ (ModuleCat.of ℤ ℤ) 2
      (hurewiczIntHom (OnePoint ℂ) ∞ 1 (Additive.ofMul ⟦riemannSphereSquare⟧)) =
        (TopPair.uliftIntSingularHomologyIso P 2).hom (o zeroPt).val := by
    have h := congrArg (fun φ ↦ φ.hom (1 : ℤ))
      (hurewicz_riemannSphereSquare_comp_singularHomologyπ (ModuleCat.of ℤ ℤ))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [hurewiczIntHom_mk]
    exact h.trans uliftIntSingularHomologyIso_hom_complexHomologicalOrientation_zero.symm
  -- So `(d - 1) • o 0 = 0`, and `d = 1` since `o 0` generates the local homology freely.
  have hc : (TopPair.uliftIntSingularHomologyIso P 2).hom (o zeroPt).val =
      d • (TopPair.uliftIntSingularHomologyIso P 2).hom (o zeroPt).val :=
    calc _ = P.singularHomologyπ (ModuleCat.of ℤ ℤ) 2
          (hurewiczIntHom (OnePoint ℂ) ∞ 1 (Additive.ofMul ⟦riemannSphereSquare⟧)) := hH.symm
      _ = d • P.singularHomologyπ (ModuleCat.of ℤ ℤ) 2
          (o.intFundamentalClass Complex.finrank_real_complex) := by
        rw [← hd]
        exact map_zsmul (P.singularHomologyπ (ModuleCat.of ℤ ℤ) 2).hom d _
      _ = _ := by rw [hF]
  have h0 : (d - 1) • (o zeroPt).val = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (TopPair.uliftIntSingularHomologyIso P 2).hom).1
    rw [map_zsmul, map_zero, sub_zsmul, one_zsmul, ← hc, add_neg_cancel]
  have hd1 : d - 1 = 0 := (o.localOrientationEquiv Complex.finrank_real_complex zeroPt).injective
    (((o.localOrientationEquiv_apply _ _ _).trans h0).trans (map_zero _).symm)
  rw [← hd, sub_eq_zero.1 hd1, one_smul, HomologicalOrientation.intFundamentalClass_def,
    complexFundamentalClass_def]

/-- **The class of a map of the Riemann sphere is its Hurewicz class.** For every continuous map
`v : OnePoint ℂ → X`, the class `v_*[S²]` of `v` for the complex orientation of the Riemann sphere,
read with integer coefficients, is the Hurewicz class of the sphere
`v_*[riemannSphereSquare] ∈ π₂(X, v ∞)`. -/
theorem uliftIntIso_mapFundamentalClass_eq {X : Type} [TopologicalSpace X]
    (v : C(OnePoint ℂ, X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app (TopCat.of X)).hom
        ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
          Complex.finrank_real_complex v) =
      hurewiczIntHom X (v ∞) 1
        (Additive.ofMul (map v rfl (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞))) := by
  rw [HomologicalOrientation.map_uliftIntIso_mapFundamentalClass,
    HomologicalOrientation.intFundamentalClass_def, ← complexFundamentalClass_def,
    uliftIntIso_complexFundamentalClass_eq]
  exact (hurewiczIntHom_map v rfl _).symm

end TauCeti
