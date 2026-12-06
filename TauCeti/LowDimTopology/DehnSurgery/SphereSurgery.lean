/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.LowDimTopology.DehnSurgery.Filling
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

Reflecting the meridian-disc parameter using the existing `SolidTorus.conjDisc` gives a
compatible reparameterization consumed by `SphereSurgery.reparametrizeConjDiscToDehnFilling`.
It retains the actual surgery result and all points of both pieces, using the reflected
neighbourhood's own longitude. This is a topological specialization of compatible gluing
parameters, not a smooth gluing, collar, or trace theorem.

## Main definitions

* `TauCeti.solidTorusFramedSphere Φ`: the framed circle `S¹ × D² → X` of a solid torus
  neighbourhood.
* `TauCeti.SphereSurgery.toDehnFilling`: a surgery along it, as a Dehn filling along the longitude
  of `Φ`.

## Main results

* `TauCeti.sphereExterior_solidTorusFramedSphere`: the exterior of the framed circle is the knot
  exterior.

## References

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

end SphereSurgery

end TauCeti

namespace TauCeti

open scoped ComplexConjugate

/-! ### Reflecting the meridian disc before Dehn filling -/

private noncomputable def conjDiscBall : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.conjLIE.toHomeomorph.subtype fun z ↦ by
    simp only [mem_closedBall_zero_iff, LinearIsometryEquiv.coe_toHomeomorph,
      Complex.conjLIE_apply, Complex.norm_conj]

private noncomputable def conjDiscSphere : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
  Complex.conjLIE.toHomeomorph.subtype fun z ↦ by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      Complex.conjLIE_apply, Complex.norm_conj]

private theorem coe_conjDiscBall (z : closedBall (0 : ℂ) 1) :
    (conjDiscBall z : ℂ) = conj (z : ℂ) := (rfl)

private theorem coe_conjDiscSphere (z : sphere (0 : ℂ) 1) :
    (conjDiscSphere z : ℂ) = conj (z : ℂ) := (rfl)

private noncomputable def conjDiscTube :=
  (Homeomorph.refl (sphere (0 : ℂ) 1)).prodCongr conjDiscBall

private noncomputable def conjDiscReplacement :=
  (Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr conjDiscSphere

private noncomputable def conjDiscSeam :=
  (Homeomorph.refl (sphere (0 : ℂ) 1)).prodCongr conjDiscSphere

private theorem conjDiscTube_boundary (q : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    conjDiscTube (sphereBallBoundaryInclusion q) =
      sphereBallBoundaryInclusion (conjDiscSeam q) := by
  apply Prod.ext
  · simp only [conjDiscTube, conjDiscSeam, Homeomorph.coe_prodCongr, Prod.map_fst,
      Homeomorph.refl_apply, sphereBallBoundaryInclusion_fst]
  · apply Subtype.ext
    simp only [conjDiscTube, conjDiscSeam, Homeomorph.coe_prodCongr, Prod.map_snd,
      coe_conjDiscBall, coe_conjDiscSphere,
      coe_sphereBallBoundaryInclusion_snd]

private theorem conjDiscReplacement_boundary (q : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    conjDiscReplacement (ballSphereBoundaryInclusion q) =
      ballSphereBoundaryInclusion (conjDiscSeam q) := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [conjDiscReplacement, conjDiscSeam, Homeomorph.coe_prodCongr, Prod.map_fst,
      Homeomorph.refl_apply, id, coe_ballSphereBoundaryInclusion_fst]
  · simp only [conjDiscReplacement, conjDiscSeam, Homeomorph.coe_prodCongr, Prod.map_snd,
      ballSphereBoundaryInclusion_snd]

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
      solidTorusFramedSphere Φ ∘ conjDiscTube := by
  funext p
  rw [solidTorusFramedSphere_comp_conjDisc_apply, Function.comp_apply,
    solidTorusFramedSphere_apply]
  apply congrArg Φ
  apply Prod.ext
  · exact Subtype.ext (coe_conjDiscBall p.2).symm
  · rfl

-- The homeomorphism and its underlying equivalence are the same tube function; this
-- normalizes only that coercion before applying the existing pointwise framing equality.
private theorem mem_conjDiscFraming_exterior_iff {X : Type*} (Φ : SolidTorus → X) (x : X) :
    x ∈ sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc)) ↔
      x ∈ sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube.toEquiv) := by
  change x ∈ sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc)) ↔
    x ∈ sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube)
  exact Set.ext_iff.mp (congrArg sphereExterior (conjDiscFraming_eq Φ)) x

private theorem mem_originalFraming_exterior_of_conjDisc {X : Type*} (Φ : SolidTorus → X)
    {x : X} (hx : x ∈ sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc))) :
    x ∈ sphereExterior (solidTorusFramedSphere Φ) :=
  (Set.ext_iff.mp
    (Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion conjDiscTube.toEquiv
      conjDiscSeam conjDiscSeam.surjective conjDiscTube_boundary
      (solidTorusFramedSphere Φ)) x).mp ((mem_conjDiscFraming_exterior_iff Φ x).mp hx)

namespace SphereSurgery

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {f : Circle → X} {Φ : SolidTorus → X} {Y : Type*} [TopologicalSpace Y]

private noncomputable def conjDiscSurgery (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    SphereSurgery
      (solidTorusFramedSphere_injective h.comp_conjDisc.isEmbedding.injective) Y := by
  let S' := S.reparametrize conjDiscTube.toEquiv conjDiscReplacement conjDiscSeam
    conjDiscSeam.surjective conjDiscTube_boundary conjDiscReplacement_boundary
  have hExterior : sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc)) =
      sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube) :=
    congrArg sphereExterior (conjDiscFraming_eq Φ)
  -- Reindex only the exterior subtype. No dependent cast of the surgery record is used.
  exact {
    exteriorEmbedding := S'.exteriorEmbedding ∘ Homeomorph.setCongr hExterior
    isClosedEmbedding_exteriorEmbedding := S'.isClosedEmbedding_exteriorEmbedding.comp
      (Homeomorph.setCongr hExterior).isClosedEmbedding
    ballSphereEmbedding := S'.ballSphereEmbedding
    isClosedEmbedding_ballSphereEmbedding := S'.isClosedEmbedding_ballSphereEmbedding
    exteriorEmbedding_sphereExteriorBoundaryInclusion q := by
      have hq : Homeomorph.setCongr hExterior
          (sphereExteriorBoundaryInclusion
            (solidTorusFramedSphere_injective h.comp_conjDisc.isEmbedding.injective) q) =
            sphereExteriorBoundaryInclusion
              ((solidTorusFramedSphere_injective h.isEmbedding.injective).comp
                conjDiscTube.injective) q := by
        apply Subtype.ext
        -- Remove the proof-valued set cast; both boundary values use the public equations.
        change (sphereExteriorBoundaryInclusion
            (solidTorusFramedSphere_injective h.comp_conjDisc.isEmbedding.injective) q : X) =
          (sphereExteriorBoundaryInclusion
            ((solidTorusFramedSphere_injective h.isEmbedding.injective).comp
              conjDiscTube.injective) q : X)
        rw [coe_sphereExteriorBoundaryInclusion_apply,
          coe_sphereExteriorBoundaryInclusion_apply]
        exact congrFun (conjDiscFraming_eq Φ) (sphereBallBoundaryInclusion q)
      rw [Function.comp_apply, hq]
      exact S'.exteriorEmbedding_sphereExteriorBoundaryInclusion q
    range_union_range := by
      rw [range_comp, Homeomorph.range_coe, image_univ, S'.range_union_range]
    range_inter_range_subset := by
      rintro y ⟨⟨x, hx⟩, hp⟩
      exact S'.range_inter_range_subset ⟨⟨Homeomorph.setCongr hExterior x, hx⟩, hp⟩ }

omit [T2Space X] in
private theorem conjDiscSurgery_exteriorEmbedding (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (x : sphereExterior (solidTorusFramedSphere (Φ ∘ SolidTorus.conjDisc))) :
    (conjDiscSurgery h S).exteriorEmbedding x =
      S.exteriorEmbedding ⟨x, mem_originalFraming_exterior_of_conjDisc Φ x.property⟩ := by
  let x' : sphereExterior (solidTorusFramedSphere Φ ∘ conjDiscTube.toEquiv) :=
    ⟨x, (mem_conjDiscFraming_exterior_iff Φ (x : X)).mp x.property⟩
  -- Unfold only the exterior field of the local reindexed record and its composition.
  -- The set-congruence map keeps the value of x; x' differs only in its membership proof.
  change (S.reparametrize conjDiscTube.toEquiv conjDiscReplacement conjDiscSeam
    conjDiscSeam.surjective conjDiscTube_boundary conjDiscReplacement_boundary).exteriorEmbedding
      x' = _
  rw [reparametrize_exteriorEmbedding]

omit [T2Space X] in
private theorem conjDiscSurgery_ballSphereEmbedding (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y)
    (p : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    (conjDiscSurgery h S).ballSphereEmbedding p =
      S.ballSphereEmbedding (conjDiscReplacement p) := by
  unfold conjDiscSurgery
  exact S.reparametrize_ballSphereEmbedding conjDiscTube.toEquiv conjDiscReplacement conjDiscSeam
    conjDiscSeam.surjective conjDiscTube_boundary conjDiscReplacement_boundary p

/-- Reflect the meridian-disc parametrization of a framed knot before reading its surgery as
an actual Dehn filling. The existing neighbourhood reflection supplies the new neighbourhood;
the result space is unchanged and its longitude is the reflected neighbourhood's own label. -/
noncomputable def reparametrizeConjDiscToDehnFilling
    (h : IsSolidTorusNeighborhood f Φ)
    (S : SphereSurgery (solidTorusFramedSphere_injective h.isEmbedding.injective) Y) :
    DehnFilling h.comp_conjDisc h.comp_conjDisc.framedBoundaryTorus.longitude Y :=
  (conjDiscSurgery h S).toDehnFilling h.comp_conjDisc

/-- Every point of the reflected knot exterior is the same ambient point of the original
framed-sphere exterior; only proof-valued membership casts occur. -/
theorem reparametrizeConjDiscToDehnFilling_exteriorEmbedding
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
    _ = _ := conjDiscSurgery_exteriorEmbedding h S x'

/-- Every point of the filling solid torus retains its disc coordinate and follows conjugation
of its circle coordinate in the original surgery result. -/
theorem reparametrizeConjDiscToDehnFilling_solidTorusEmbedding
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
      conjDiscSurgery_ballSphereEmbedding h S (p.1, Circle.homeomorphSphere p.2)
    _ = _ := by
      apply congrArg S.ballSphereEmbedding
      apply Prod.ext
      · rfl
      · exact Subtype.ext (coe_conjDiscSphere (Circle.homeomorphSphere p.2))

end SphereSurgery

end TauCeti
