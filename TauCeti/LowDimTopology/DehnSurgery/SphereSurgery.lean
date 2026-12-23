/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.Normed.Module.Ball.LinearIsometry
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.LowDimTopology.DehnSurgery.Filling
public import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
public import TauCeti.Topology.Surgery.Basic
public import TauCeti.Topology.Surgery.Reparametrize
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Surgery on a framed knot is a Dehn filling

A solid torus neighbourhood `Φ : D² × S¹ → X` of a knot is a framed circle: read as
`(x, y) ↦ Φ (y, x)` on `S¹ × D²` (`TauCeti.solidTorusFramedSphere`), it is a framed sphere in the
sense of `TauCeti.SphereSurgery`, with `k = 1` and `q = 2`. Its exterior is the knot exterior
(`TauCeti.sphereExterior_solidTorusFramedSphere`). Surgery along it glues in `D² × S¹` by
`(x, y) ↦ Φ (y, x)` on the boundary torus, which sends the meridian `∂D² × {y}` of the glued-in
solid torus to the longitude `x ↦ Φ (y, x)` of `Φ`. So a surgery along this framed
circle is a Dehn filling of the knot exterior along the longitude of `Φ`, glued by the exchange
of the two circle factors (`TauCeti.SphereSurgery.toDehnFilling`). This is how general-dimension
surgery specializes to integral Dehn surgery on a framed knot in a `3`-manifold.

Reflecting the meridian-disc parameter by `SolidTorus.conjDisc` reverses the neighbourhood's
orientation at the core. `SphereSurgery.reparametrizeConjDiscToDehnFilling` reads the same surgery
result as a Dehn filling for the oppositely oriented neighbourhood, along its own longitude.
Exterior points are unchanged, while the filling solid torus is reparameterized by
`(u, w) ↦ (u, conj w)`.

## Main definitions

* `TauCeti.solidTorusFramedSphere Φ`: the framed circle `S¹ × D² → X` of a solid torus
  neighbourhood.
* `TauCeti.SphereSurgery.toDehnFilling`: a surgery along it, as a Dehn filling along the longitude
  of `Φ`.
* `TauCeti.SphereSurgery.reparametrizeConjDiscToDehnFilling`: the same surgery result, read as a
  Dehn filling along the longitude of `Φ ∘ SolidTorus.conjDisc`.

## Main results

* `TauCeti.SphereSurgery.toDehnFilling_value_fillingSlope`: the actual gluing slope has value
  equal to the neighbourhood framing number in the preferred framing.
* `TauCeti.sphereExterior_solidTorusFramedSphere`: the exterior of the framed circle is the knot
  exterior.
* `TauCeti.SphereSurgery.reparametrizeConjDiscToDehnFilling_gluing`: the reflected filling
  uses the same exchange of boundary-circle factors.
* `TauCeti.SphereSurgery.reparametrizeConjDiscToDehnFilling_exteriorEmbedding_apply` and
  `TauCeti.SphereSurgery.reparametrizeConjDiscToDehnFilling_solidTorusEmbedding_apply`: exterior
  points are unchanged, while the filling solid torus is reparameterized by
  `(u, w) ↦ (u, conj w)` in the original surgery result.

## References

* W. P. Thurston, *The Geometry and Topology of Three-Manifolds*, electronic version 1.1
  (March 2002), Section 4.5, pp. 56–57 (the meridian/longitude coordinates of a filling).
* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Chapter 9, Sections 9F and 9G (integral
  surgery along a framed knot is the Dehn filling along the framing curve).
-/

public section

noncomputable section

open Set Topology Metric

namespace TauCeti

section FramedSphere

variable {X : Type*}

/-- The framed circle `S¹ × D² → X` of a solid torus neighbourhood `Φ : D² × S¹ → X`:
`(x, y) ↦ Φ (y, x)`. -/
def solidTorusFramedSphere (Φ : SolidTorus → X)
    (p : sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : X :=
  Φ (p.2, Circle.homeomorphSphere.symm p.1)

/-- The framed circle of `Φ` is `(x, y) ↦ Φ (y, x)`. -/
@[simp]
theorem solidTorusFramedSphere_apply (Φ : SolidTorus → X)
    (p : sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    solidTorusFramedSphere Φ p = Φ (p.2, Circle.homeomorphSphere.symm p.1) :=
  (rfl)

variable {Φ : SolidTorus → X}

/-- The framed circle of an injective map of the solid torus is injective. -/
theorem solidTorusFramedSphere_injective (hΦ : Function.Injective Φ) :
    Function.Injective (solidTorusFramedSphere Φ) := fun p p' hp ↦ by
  have h' := hΦ hp
  exact Prod.ext (Circle.homeomorphSphere.symm.injective (congrArg Prod.snd h'))
    (congrArg Prod.fst h')

/-- The exterior of the framed circle of a map of the solid torus is its knot exterior. -/
theorem sphereExterior_solidTorusFramedSphere :
    sphereExterior (solidTorusFramedSphere Φ) = knotExterior (Φ := Φ) := by
  refine Set.ext fun x ↦ ?_
  rw [mem_sphereExterior, mem_knotExterior, not_iff_not]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.2, Circle.homeomorphSphere.symm p.1), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(Circle.homeomorphSphere p.2, p.1), hp, by simp⟩

end FramedSphere

/-- On the boundary torus, the identification of the solid torus with `D² × S¹ ⊆ ℂ × ℂ` is the
boundary inclusion of `D² × S¹`. -/
theorem SolidTorus.homeomorphBallSphere_boundaryInclusion (q : Circle × Circle) :
    SolidTorus.homeomorphBallSphere (SolidTorus.boundaryInclusion q) =
      ballSphereBoundaryInclusion (Circle.homeomorphSphere q.1, Circle.homeomorphSphere q.2) :=
  Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

namespace SphereSurgery

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {Y : Type*} [TopologicalSpace Y]

/-- **Surgery on a framed knot is a Dehn filling.** A surgery along the framed circle of a solid
torus neighbourhood `Φ` is a Dehn filling of the knot exterior along the longitude of `Φ`: the
glued-in `D² × S¹` is the filling solid torus, glued by the exchange of the two circle factors,
which carries its meridian to the longitude of `Φ`. -/
def toDehnFilling (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    DehnFilling h h.framedBoundaryTorus.longitude Y where
  exteriorEmbedding :=
    S.exteriorEmbedding ∘ Homeomorph.setCongr sphereExterior_solidTorusFramedSphere.symm
  isClosedEmbedding_exteriorEmbedding := S.isClosedEmbedding_exteriorEmbedding.comp
    (Homeomorph.setCongr sphereExterior_solidTorusFramedSphere.symm).isClosedEmbedding
  solidTorusEmbedding := S.ballSphereEmbedding ∘ SolidTorus.homeomorphBallSphere
  isClosedEmbedding_solidTorusEmbedding :=
    S.isClosedEmbedding_ballSphereEmbedding.comp SolidTorus.homeomorphBallSphere.isClosedEmbedding
  gluing := Homeomorph.prodComm Circle Circle
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    -- The boundary point `Φ (q.2, q.1)` of the knot exterior is the boundary point
    -- `φ (q.1, q.2)` of the exterior of the framed circle; `Homeomorph.setCongr` does not move
    -- points, so the underlying points are compared directly.
    have hx : Homeomorph.setCongr sphereExterior_solidTorusFramedSphere.symm
        (h.exteriorBoundaryInclusion (Homeomorph.prodComm Circle Circle q)) =
          sphereExteriorBoundaryInclusion (solidTorusFramedSphere_injective h.isEmbedding.injective)
            (Circle.homeomorphSphere q.1, Circle.homeomorphSphere q.2) :=
      Subtype.ext <| (h.coe_exteriorBoundaryInclusion_apply _).trans <| by
        rw [coe_sphereExteriorBoundaryInclusion_apply, solidTorusFramedSphere_apply]
        exact congrArg Φ (Prod.ext (Subtype.ext (by simp)) (by simp))
    rw [Function.comp_apply, hx, S.exteriorEmbedding_sphereExteriorBoundaryInclusion,
      Function.comp_apply, SolidTorus.homeomorphBallSphere_boundaryInclusion]
  range_union_range := by
    rw [range_comp, range_comp, Homeomorph.range_coe, Homeomorph.range_coe, image_univ, image_univ,
      S.range_union_range]
  range_inter_range_subset := by
    rw [range_comp, range_comp, Homeomorph.range_coe, Homeomorph.range_coe, image_univ, image_univ]
    refine S.range_inter_range_subset.trans ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨(Circle.homeomorphSphere.symm q.1, Circle.homeomorphSphere.symm q.2), ?_⟩
    simp only [Function.comp_apply, SolidTorus.homeomorphBallSphere_boundaryInclusion,
      Homeomorph.apply_symm_apply]
  fillingSlope_gluing := h.fillingSlope_prodComm

/-- The Dehn filling of a surgery embeds the knot exterior as the exterior of the framed
circle. -/
@[simp]
theorem toDehnFilling_exteriorEmbedding_apply (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (x : knotExterior (Φ := Φ)) :
    (S.toDehnFilling h).exteriorEmbedding x =
      S.exteriorEmbedding ⟨x, sphereExterior_solidTorusFramedSphere.symm ▸ x.property⟩ :=
  (rfl)

/-- The filling solid torus of the Dehn filling of a surgery is its glued-in `D² × S¹`. -/
@[simp]
theorem toDehnFilling_solidTorusEmbedding_apply (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (p : SolidTorus) :
    (S.toDehnFilling h).solidTorusEmbedding p =
      S.ballSphereEmbedding (p.1, Circle.homeomorphSphere p.2) := by
  simp only [toDehnFilling, Function.comp_apply, SolidTorus.homeomorphBallSphere_apply]

/-- The Dehn filling of a surgery glues the boundary tori by exchanging the circle factors. -/
@[simp]
theorem toDehnFilling_gluing (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    (S.toDehnFilling h).gluing = Homeomorph.prodComm Circle Circle :=
  (rfl)

/-! ### The integral surgery coefficient -/

/-- Surgery along the framed circle of a neighbourhood of framing number `n` has coefficient
`n` in the preferred framing: its actual gluing sends the filling meridian to the neighbourhood
longitude `λ = λ₀ + n μ`. The result space is the original surgery result `Y`. -/
theorem toDehnFilling_value_fillingSlope
    (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (h₁ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
    (h₂ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X))) :
    (h.preferredFramedBoundaryTorus h₁ h₂).value
        (h.fillingSlope (S.toDehnFilling h).gluing) =
      ((h.framingNumber h₁ h₂ : ℚ) : OnePoint ℚ) := by
  rw [toDehnFilling_gluing, IsSolidTorusNeighborhood.fillingSlope_prodComm,
    IsSolidTorusNeighborhood.preferredFramedBoundaryTorus,
    FramedBoundaryTorus.value_shiftLongitude, FramedBoundaryTorus.value_longitude]
  simp

end SphereSurgery

end TauCeti

namespace TauCeti

open scoped ComplexConjugate

/-! ### Reflecting the meridian disc before Dehn filling -/

private noncomputable def conjDiscTube :=
  (Homeomorph.refl (sphere (0 : ℂ) 1)).prodCongr
    Complex.conjLIE.unitClosedBallIsometryEquiv.toHomeomorph

private noncomputable def conjDiscReplacement :=
  (Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr
    Complex.conjLIE.unitSphereIsometryEquiv.toHomeomorph

private noncomputable def conjDiscSeam :=
  (Homeomorph.refl (sphere (0 : ℂ) 1)).prodCongr
    Complex.conjLIE.unitSphereIsometryEquiv.toHomeomorph

-- All reflected piece coordinates are fixed here, before any seam or filling consumer.
private theorem conjDiscTube_apply (p : sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    conjDiscTube p = (p.1, ⟨conj (p.2 : ℂ), by
      simpa only [mem_closedBall_zero_iff, Complex.norm_conj] using p.2.property⟩) := by
  rw [conjDiscTube, Homeomorph.coe_prodCongr, Prod.map_apply', Homeomorph.refl_apply]
  exact congrArg (Prod.mk p.1) (Subtype.ext (by
    simp only [IsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.coe_unitClosedBallIsometryEquiv_apply, Complex.conjLIE_apply]))

-- The complete sphere-conjugation product formula is shared by replacement and seam.
private theorem conjSphere_prodCongr_apply {A : Type*} [TopologicalSpace A]
    (p : A × sphere (0 : ℂ) 1) :
    (Homeomorph.refl A).prodCongr
        Complex.conjLIE.unitSphereIsometryEquiv.toHomeomorph p =
      (p.1, ⟨conj (p.2 : ℂ), by
        simpa only [mem_sphere_zero_iff_norm, Complex.norm_conj] using p.2.property⟩) := by
  rw [Homeomorph.coe_prodCongr, Prod.map_apply', Homeomorph.refl_apply]
  exact congrArg (Prod.mk p.1) (Subtype.ext (by
    simp only [IsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, Complex.conjLIE_apply]))

private theorem conjDiscReplacement_apply (p : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    conjDiscReplacement p = (p.1, ⟨conj (p.2 : ℂ), by
      simpa only [mem_sphere_zero_iff_norm, Complex.norm_conj] using p.2.property⟩) := by
  exact conjSphere_prodCongr_apply p

private theorem conjDiscSeam_apply (q : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    conjDiscSeam q = (q.1, ⟨conj (q.2 : ℂ), by
      simpa only [mem_sphere_zero_iff_norm, Complex.norm_conj] using q.2.property⟩) := by
  exact conjSphere_prodCongr_apply q

private theorem conjDiscTube_boundary (q : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    conjDiscTube (sphereBallBoundaryInclusion q) =
      sphereBallBoundaryInclusion (conjDiscSeam q) := by
  rw [conjDiscTube_apply, conjDiscSeam_apply]
  apply Prod.ext
  · simp only [sphereBallBoundaryInclusion_fst]
  · apply Subtype.ext
    simp only [coe_sphereBallBoundaryInclusion_snd]

private theorem conjDiscReplacement_boundary (q : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    conjDiscReplacement (ballSphereBoundaryInclusion q) =
      ballSphereBoundaryInclusion (conjDiscSeam q) := by
  rw [conjDiscReplacement_apply, conjDiscSeam_apply]
  apply Prod.ext
  · apply Subtype.ext
    simp only [coe_ballSphereBoundaryInclusion_fst]
  · simp only [ballSphereBoundaryInclusion_snd]

/-- Reflecting the meridian disc of the actual solid torus neighbourhood conjugates the
entire disc parameter of its framed circle. -/
theorem solidTorusFramedSphere_comp_conjDisc_apply {X : Type*} (Φ : SolidTorus → X)
    (p : sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc) p =
      Φ (⟨conj (p.2 : ℂ), by
        simpa only [mem_closedBall_zero_iff, Complex.norm_conj] using p.2.property⟩,
        Circle.homeomorphSphere.symm p.1) := by
  rw [solidTorusFramedSphere_apply, Function.comp_apply]
  apply congrArg Φ
  apply Prod.ext
  · exact Subtype.ext (SolidTorus.coe_conjDisc_fst
      (p.2, Circle.homeomorphSphere.symm p.1))
  · exact SolidTorus.conjDisc_snd (p.2, Circle.homeomorphSphere.symm p.1)

private theorem conjDiscFraming_eq {X : Type*} (Φ : SolidTorus → X) :
    solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc) =
      solidTorusFramedSphere Φ ∘ conjDiscTube.toEquiv := by
  rw [Homeomorph.coe_toEquiv]
  funext p
  rw [solidTorusFramedSphere_comp_conjDisc_apply, Function.comp_apply,
    conjDiscTube_apply, solidTorusFramedSphere_apply]

-- The framing equality already uses the same tube equivalence as every transport consumer.
private theorem sphereExterior_comp_conjDiscTube {X : Type*} (Φ : SolidTorus → X) :
    sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube.toEquiv) =
      sphereExterior (solidTorusFramedSphere Φ) :=
  Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion conjDiscTube.toEquiv
    conjDiscSeam conjDiscSeam.surjective conjDiscTube_boundary (solidTorusFramedSphere Φ)

private theorem mem_conjDiscFraming_exterior_iff {X : Type*} (Φ : SolidTorus → X) (x : X) :
    x ∈ sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc)) ↔
      x ∈ sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube.toEquiv) := by
  exact Set.ext_iff.mp (congrArg sphereExterior (conjDiscFraming_eq Φ)) x

private theorem mem_originalFraming_exterior_of_conjDisc {X : Type*} (Φ : SolidTorus → X)
    {x : X} (hx : x ∈ sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc))) :
    x ∈ sphereExterior (solidTorusFramedSphere Φ) :=
  (Set.ext_iff.mp ((congrArg sphereExterior (conjDiscFraming_eq Φ)).trans
    (sphereExterior_comp_conjDiscTube Φ)) x).mp hx

namespace SphereSurgery

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {f : Circle → X} {Φ : SolidTorus → X} {Y : Type*} [TopologicalSpace Y]

-- The same compatible tube/replacement/seam data is fixed once for all three consumers.
omit [T2Space X] in
private noncomputable def conjDiscReparametrize (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    SphereSurgery
      ((solidTorusFramedSphere_injective h.isEmbedding.injective).comp
        conjDiscTube.toEquiv.injective) Y :=
  S.reparametrize conjDiscTube.toEquiv conjDiscReplacement conjDiscSeam
    conjDiscSeam.surjective conjDiscTube_boundary conjDiscReplacement_boundary

omit [T2Space X] in
private theorem conjDiscReparametrize_exteriorEmbedding_apply (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (x : sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube.toEquiv)) :
    (conjDiscReparametrize h S).exteriorEmbedding x =
      S.exteriorEmbedding ⟨x, (Set.ext_iff.mp
        (sphereExterior_comp_conjDiscTube Φ) (x : X)).mp x.property⟩ := by
  exact S.reparametrize_exteriorEmbedding_apply conjDiscTube.toEquiv conjDiscReplacement
    conjDiscSeam conjDiscSeam.surjective conjDiscTube_boundary conjDiscReplacement_boundary x

omit [T2Space X] in
private theorem conjDiscReparametrize_ballSphereEmbedding_apply (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (p : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    (conjDiscReparametrize h S).ballSphereEmbedding p =
      S.ballSphereEmbedding (conjDiscReplacement p) := by
  exact S.reparametrize_ballSphereEmbedding_apply conjDiscTube.toEquiv conjDiscReplacement
    conjDiscSeam conjDiscSeam.surjective conjDiscTube_boundary conjDiscReplacement_boundary p

private noncomputable def conjDiscSurgery (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    SphereSurgery
      (solidTorusFramedSphere_injective h.comp_conjDisc.isEmbedding.injective) Y := by
  let S' := conjDiscReparametrize h S
  exact S'.congrFraming
    (hψ := solidTorusFramedSphere_injective h.comp_conjDisc.isEmbedding.injective)
    (conjDiscFraming_eq Φ).symm

omit [T2Space X] in
private theorem conjDiscSurgery_exteriorEmbedding_apply (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (x : sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc))) :
    (conjDiscSurgery h S).exteriorEmbedding x =
      S.exteriorEmbedding ⟨x, mem_originalFraming_exterior_of_conjDisc Φ x.property⟩ := by
  let S' := conjDiscReparametrize h S
  let x' : sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube.toEquiv) :=
    ⟨x, (mem_conjDiscFraming_exterior_iff Φ (x : X)).mp x.property⟩
  calc
    (conjDiscSurgery h S).exteriorEmbedding x = S'.exteriorEmbedding x' :=
      S'.congrFraming_exteriorEmbedding_apply
        (hψ := solidTorusFramedSphere_injective h.comp_conjDisc.isEmbedding.injective)
        (conjDiscFraming_eq Φ).symm x
    _ = _ := conjDiscReparametrize_exteriorEmbedding_apply h S x'

omit [T2Space X] in
private theorem conjDiscSurgery_ballSphereEmbedding_apply (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (p : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    (conjDiscSurgery h S).ballSphereEmbedding p =
      S.ballSphereEmbedding (conjDiscReplacement p) := by
  let S' := conjDiscReparametrize h S
  calc
    (conjDiscSurgery h S).ballSphereEmbedding p = S'.ballSphereEmbedding p :=
      S'.congrFraming_ballSphereEmbedding_apply
        (hψ := solidTorusFramedSphere_injective h.comp_conjDisc.isEmbedding.injective)
        (conjDiscFraming_eq Φ).symm p
    _ = _ := conjDiscReparametrize_ballSphereEmbedding_apply h S p

/-- A surgery along the framed circle of `Φ`, read as a Dehn filling of the exterior of
`Φ ∘ SolidTorus.conjDisc` along the longitude of that reflected neighbourhood. The result space
`Y` is unchanged, and the filling solid torus is reparameterized by conjugating its circle
coordinate. -/
noncomputable def reparametrizeConjDiscToDehnFilling
    (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    DehnFilling h.comp_conjDisc h.comp_conjDisc.framedBoundaryTorus.longitude Y :=
  (conjDiscSurgery h S).toDehnFilling h.comp_conjDisc

/-- The reflected filling glues its boundary torus by the same exchange of circle factors. -/
@[simp]
theorem reparametrizeConjDiscToDehnFilling_gluing
    (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    (S.reparametrizeConjDiscToDehnFilling h).gluing = Homeomorph.prodComm Circle Circle := by
  exact toDehnFilling_gluing h.comp_conjDisc (conjDiscSurgery h S)

/-- Every point of the reflected knot exterior is the same ambient point of the original
framed-sphere exterior in the surgery result. -/
@[simp]
theorem reparametrizeConjDiscToDehnFilling_exteriorEmbedding_apply
    (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (x : knotExterior (Φ := Φ ∘ SolidTorus.conjDisc)) :
    (S.reparametrizeConjDiscToDehnFilling h).exteriorEmbedding x =
      S.exteriorEmbedding ⟨x, by
        exact mem_originalFraming_exterior_of_conjDisc Φ
          ((Set.ext_iff.mp (sphereExterior_solidTorusFramedSphere
            (Φ := Φ ∘ SolidTorus.conjDisc)) (x : X)).mpr x.property)⟩ := by
  let x' : sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc)) :=
    ⟨x, (Set.ext_iff.mp (sphereExterior_solidTorusFramedSphere
      (Φ := Φ ∘ SolidTorus.conjDisc)) (x : X)).mpr x.property⟩
  calc
    (S.reparametrizeConjDiscToDehnFilling h).exteriorEmbedding x =
        (conjDiscSurgery h S).exteriorEmbedding x' :=
      toDehnFilling_exteriorEmbedding_apply h.comp_conjDisc (conjDiscSurgery h S) x
    _ = _ := conjDiscSurgery_exteriorEmbedding_apply h S x'

/-- Every point of the filling solid torus retains its disc coordinate and follows conjugation
of its circle coordinate in the original surgery result. -/
@[simp]
theorem reparametrizeConjDiscToDehnFilling_solidTorusEmbedding_apply
    (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (p : SolidTorus) :
    (S.reparametrizeConjDiscToDehnFilling h).solidTorusEmbedding p =
      S.ballSphereEmbedding (p.1,
        ⟨conj (Circle.homeomorphSphere p.2 : ℂ), by
          simpa only [mem_sphere_zero_iff_norm, Complex.norm_conj] using
            (Circle.homeomorphSphere p.2).property⟩) := by
  calc
    (S.reparametrizeConjDiscToDehnFilling h).solidTorusEmbedding p =
        (conjDiscSurgery h S).ballSphereEmbedding (p.1, Circle.homeomorphSphere p.2) :=
      toDehnFilling_solidTorusEmbedding_apply h.comp_conjDisc (conjDiscSurgery h S) p
    _ = S.ballSphereEmbedding (conjDiscReplacement (p.1, Circle.homeomorphSphere p.2)) :=
      conjDiscSurgery_ballSphereEmbedding_apply h S (p.1, Circle.homeomorphSphere p.2)
    _ = _ := congrArg S.ballSphereEmbedding
      (conjDiscReplacement_apply (p.1, Circle.homeomorphSphere p.2))

end SphereSurgery

end TauCeti
