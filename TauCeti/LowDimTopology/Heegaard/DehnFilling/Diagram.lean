/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.DehnFilling.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.StraightDiagram

/-!
# Genus-one diagrams drawn on the Heegaard torus of a filling of the unknot

Let `Y` be a Dehn filling of the exterior of the unknot whose gluing carries the meridian of the
filling solid torus to the `(p, q)` curve of the boundary torus, in the framing of
`TauCeti.unknotSolidTorus`: a lens space for `p > 0` (`TauCeti.unknotLensSpaceDehnFilling`),
`S¹ × S²` for `p = 0` (`TauCeti.unknotZeroDehnFilling`). Its genus-one Heegaard diagram is drawn on
the torus `T² = ℝ² / ℤ²` (`UnitAddTorus (Fin 2)`) with the straight circles `α` of direction
`(1, 0)` and `β` of direction `(q, p)`, as in `TauCeti.LowDimTopology.Heegaard.StraightDiagram`.
This file puts the drawing on the Heegaard torus of `Y` and identifies `H₁(T²) / ⟨[α], [β]⟩` with
the first singular homology of `Y`.

**The drawing.** The map `TauCeti.DehnFilling.unknotDiagramTorusMap` sends the point `(x, y)` of
`T²` to the point `Φ (e^{2πiy}, e^{2πix})` of the boundary torus of the unknot exterior. It draws
the diagram on the Heegaard surface of the splitting of `Y` into the exterior and the filling
solid torus:

* the curve `α` is the boundary of the meridian disc of the exterior, which is a solid torus
  through `TauCeti.unknotExteriorHomeomorph`
  (`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`);
* the curve `β` is the meridian of the filling solid torus, the boundary of its meridian disc
  (`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`).

**The drawing on the Heegaard surface.** The drawing is a homeomorphism of `T²` onto the
Heegaard surface `Σ = H₁ ∩ H₂` (`TauCeti.DehnFilling.unknotDiagramSurfaceHomeomorph`,
`TauCeti.DehnFilling.coe_unknotDiagramSurfaceHomeomorph_apply`). Writing `[n] ∈ H₁(Σ; ℤ)` for the
class of the straight loop of direction `n ∈ ℤ²` drawn on `Σ`
(`TauCeti.DehnFilling.unknotDiagramSurfaceClass`), the map `n ↦ [n]` is injective, the drawn
`[(1, 0)]` and `[(q, p)]` are the meridian classes `[α]` and `[β]` of the exterior and of the
filling solid torus (`TauCeti.DehnFilling.unknotDiagramSurfaceClass_one_zero_eq_leftMeridian`,
`TauCeti.DehnFilling.unknotDiagramSurfaceClass_eq_rightMeridian`), and the classes of `Σ`
vanishing in both solid tori are the drawn classes `[n]` with `n ∈ ⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`
(`TauCeti.DehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass`). The second homology of `Y`
is read from these classes in `TauCeti.LowDimTopology.Heegaard.DehnFilling.SecondHomology`.

**First homology.** Write `[n] ∈ H₁(T²; ℤ)` for the class of `n ∈ ℤ²` under
`TauCeti.torusFirstHomologyEquiv`, the class of the straight loop of direction `n`. Its image in
`Y` is the class of the `(n₁, n₀)` curve of the boundary torus of the unknot
(`TauCeti.DehnFilling.singularHomologyMap_unknotDiagramTorusMap`), which the first homology
`H₁(Y; ℤ) ≅ ℤ / p` of `TauCeti.DehnFilling.unknotFirstHomologyEquivZMod` reads as `n₁` modulo
`p`. The classes `[α] = [(1, 0)]` and `[β] = [(q, p)]` therefore vanish in `Y`, and the drawing
induces an isomorphism

  `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)`

(`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`,
`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`).
This is the Mayer–Vietoris identification `H₁(Y) = H₁(Σ) / ⟨[α], [β]⟩` of a genus-one Heegaard
diagram, read on the torus where the diagram is drawn. Through it, the classes `ε(x, y)` of the
straight diagram, lattice displacements of loops along `α` and back along `β`, become classes in
`H₁(Y)` (`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_straightDiagramEpsilon`).

The `3`-sphere, the filling along the meridian, is the case `p = 1, q = 0`: its diagram has
`α = (1, 0)` and `β = (0, 1)`, and `H₁(S³) = ℤ² / ⟨(1, 0), (0, 1)⟩ = 0`
(`TauCeti.unknotMeridianDiagramQuotientEquiv`). `S¹ × S²`, the `0`-surgery, is the case
`p = 0, q = 1`: the meridian of the filling solid torus is glued to `α` itself, and
`H₁(S¹ × S²) = ℤ² / ⟨(1, 0)⟩ ≅ ℤ` (`TauCeti.circleTimesSphereDiagramQuotientEquiv`). The lens
spaces, with the comparison of their region systems, are in
`TauCeti.LowDimTopology.Heegaard.LensSpace.FirstHomology`.

## Main definitions

* `TauCeti.DehnFilling.unknotDiagramTorusMap`: the drawing torus `ℝ² / ℤ²` mapped onto the
  Heegaard torus of a filling of the unknot exterior.
* `TauCeti.DehnFilling.unknotDiagramSurfaceHomeomorph`: the drawing torus `ℝ² / ℤ²` identified with
  the Heegaard surface of a filling of the unknot.
* `TauCeti.DehnFilling.unknotDiagramSurfaceClass`: the class in `H₁(Σ; ℤ)` of the drawn straight
  loop of direction `n ∈ ℤ²`.
* `TauCeti.DehnFilling.unknotDiagramQuotientEquiv`: the isomorphism
  `ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)` induced by the drawing.

## Main results

* `TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`,
  `TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`: the drawn curves `α` and `β` are
  the boundaries of the meridian discs of the two solid tori.
* `TauCeti.DehnFilling.unknotDiagramSurfaceClass_one_zero_eq_leftMeridian`,
  `TauCeti.DehnFilling.unknotDiagramSurfaceClass_eq_rightMeridian`: the drawn `α` and `β` are the
  meridian classes of the Heegaard surface.
* `TauCeti.DehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass`: the classes of `Σ` vanishing
  in both solid tori are the drawn classes of `⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`.
* `TauCeti.DehnFilling.singularHomologyMap_unknotDiagramTorusMap`: the drawing on first homology.
* `TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`: the isomorphism is induced by the drawing.
* `TauCeti.DehnFilling.unknotDiagramQuotientEquiv_straightDiagramEpsilon`: the classes `ε(x, y)`
  of the straight diagram in `H₁(Y)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology
  `H₁(Σ) / ⟨[α₁], …, [α_g], [β₁], …, [β_g]⟩` of the manifold presented by a Heegaard diagram) and
  §2.4 (Definition 2.11 of `ε(x, y)`).
* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Chapter 9 (genus-one Heegaard diagrams
  of lens spaces and of `S¹ × S²` as surgeries on the unknot).
-/

public section

noncomputable section

open Module ContinuousMap TauCeti.HurewiczOne

namespace TauCeti

namespace DehnFilling

variable {s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace E Y] (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y)

/-! ### The drawing -/

/-- **The drawing torus on the Heegaard torus of a filling of the unknot.** The point `(x, y)` of
`ℝ² / ℤ²` goes to the point `Φ (e^{2πiy}, e^{2πix})` of the boundary torus of the unknot exterior,
in the coordinates of `TauCeti.unknotSolidTorus`. The straight circles of directions `(1, 0)` and
`(q, p)` go to the boundaries of the meridian discs of the exterior and of the filling solid torus
(`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`,
`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`). -/
def unknotDiagramTorusMap : C(UnitAddTorus (Fin 2), Y) :=
  F.unknotBoundaryTorusMap.comp
    (ContinuousMap.prodSwap.comp circleProdHomeomorphUnitAddTorus.symm.toContinuousMap)

@[simp]
theorem unknotDiagramTorusMap_apply (x : UnitAddTorus (Fin 2)) :
    F.unknotDiagramTorusMap x =
      F.unknotBoundaryTorusMap (AddCircle.toCircle (x 1), AddCircle.toCircle (x 0)) := by
  simp [unknotDiagramTorusMap, circleProdHomeomorphUnitAddTorus_symm_apply]

/-- **The drawn `α` bounds a disc in the exterior.** The straight circle of direction `(1, 0)`,
run at the time `t`, is drawn as the point `e⁻¹ (e^{2πit}, 1)` of the boundary of the meridian disc
`e⁻¹ (D² × {1})` of the exterior of the unknot, a solid torus through
`e = TauCeti.unknotExteriorHomeomorph`. -/
theorem unknotDiagramTorusMap_straightCircleHom_one_zero (t : unitInterval) :
    F.unknotDiagramTorusMap (straightCircleHom UnitAddCircle ![1, 0] ((t : ℝ) : UnitAddCircle)) =
      F.exteriorEmbedding (unknotExteriorHomeomorph.symm
        (SolidTorus.boundaryInclusion (torusCurve 1 0 t))) := by
  rw [unknotDiagramTorusMap_apply, unknotBoundaryTorusMap_apply]
  refine congrArg F.exteriorEmbedding ((Homeomorph.eq_symm_apply _).2 ?_)
  rw [unknotExteriorHomeomorph_exteriorBoundaryInclusion]
  simp [torusCurve_apply, AddCircle.toCircle_apply_mk]

/-! ### The drawing on the Heegaard surface -/

section Surface

open Set

variable (hE : finrank ℝ E = 3)

/-- **The drawing torus as the Heegaard surface of a filling of the unknot.** The point `x` of
`ℝ² / ℤ²` goes to the point of the Heegaard surface `H₁ ∩ H₂` of the splitting of the filling into
the exterior and the filling solid torus which the drawing
`TauCeti.DehnFilling.unknotDiagramTorusMap` assigns to it
(`TauCeti.DehnFilling.coe_unknotDiagramSurfaceHomeomorph_apply`). It is the parametrization of
the Heegaard surface by the boundary torus of the exterior, read through
`TauCeti.unknotExteriorHomeomorph`. -/
def unknotDiagramSurfaceHomeomorph :
    UnitAddTorus (Fin 2) ≃ₜ
      ↥((F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left ∩
        (F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).right) :=
  circleProdHomeomorphUnitAddTorus.symm.trans
    ((F.heegaardSplitting _ _).leftTorusHomeomorph hE (F.leftHandlebodyHomeomorph _ _))

/-- The drawing on the Heegaard surface is the drawing `TauCeti.DehnFilling.unknotDiagramTorusMap`
of the diagram in the filled space. -/
@[simp]
theorem coe_unknotDiagramSurfaceHomeomorph_apply (x : UnitAddTorus (Fin 2)) :
    (F.unknotDiagramSurfaceHomeomorph hE x : Y) = F.unknotDiagramTorusMap x := by
  simp only [unknotDiagramSurfaceHomeomorph, Homeomorph.trans_apply,
    HeegaardSplitting.coe_leftTorusHomeomorph_apply, coe_leftHandlebodyHomeomorph_symm_apply,
    circleProdHomeomorphUnitAddTorus_symm_apply, unknotDiagramTorusMap_apply,
    unknotBoundaryTorusMap_apply]
  -- On the boundary torus `TauCeti.unknotExteriorHomeomorph` exchanges the circle factors.
  refine congrArg F.exteriorEmbedding ?_
  rw [Homeomorph.symm_apply_eq, unknotExteriorHomeomorph_exteriorBoundaryInclusion,
    Prod.swap_prod_mk]

/-- **The drawn classes.** The class in `H₁(H₁ ∩ H₂; ℤ)` of the straight loop of direction
`n ∈ ℤ²`, drawn on the Heegaard surface of a filling of the unknot by
`TauCeti.DehnFilling.unknotDiagramSurfaceHomeomorph`
(`TauCeti.DehnFilling.unknotDiagramSurfaceClass_eq_singularHomologyMap`). It is the inverse of the
identification `TauCeti.circleProdFirstHomologyEquiv` of `H₁(H₁ ∩ H₂; ℤ)` with `ℤ²` by the
boundary torus of the exterior. -/
def unknotDiagramSurfaceClass :
    (Fin 2 → ℤ) →ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of ↥((F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left ∩
        (F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).right))).homology 1 :=
  (circleProdFirstHomologyEquiv
    ((F.heegaardSplitting _ _).leftTorusHomeomorph hE (F.leftHandlebodyHomeomorph _ _))).symm
    |>.toLinearMap

/-- The drawn class of `n ∈ ℤ²` is the class with coordinates `n` in the parametrization of the
Heegaard surface by the boundary torus of the exterior. -/
theorem unknotDiagramSurfaceClass_def (n : Fin 2 → ℤ) :
    F.unknotDiagramSurfaceClass hE n =
      (circleProdFirstHomologyEquiv
        ((F.heegaardSplitting _ _).leftTorusHomeomorph hE (F.leftHandlebodyHomeomorph _ _))).symm
        n :=
  (rfl)

/-- The drawn class of `n ∈ ℤ²` has coordinates `n` in the parametrization of the Heegaard surface
by the boundary torus of the exterior. -/
@[simp]
theorem circleProdFirstHomologyEquiv_unknotDiagramSurfaceClass (n : Fin 2 → ℤ) :
    circleProdFirstHomologyEquiv
        ((F.heegaardSplitting _ _).leftTorusHomeomorph hE (F.leftHandlebodyHomeomorph _ _))
        (F.unknotDiagramSurfaceClass hE n) = n :=
  LinearEquiv.apply_symm_apply _ n

/-- The drawn class of `n ∈ ℤ²` is the class of the `(n₀, n₁)` curve of the Heegaard surface,
parametrized by the boundary torus of the exterior. -/
theorem unknotDiagramSurfaceClass_apply (n : Fin 2 → ℤ) :
    F.unknotDiagramSurfaceClass hE n =
      FramedBoundaryTorus.torusCurveClass
        ((F.heegaardSplitting _ _).leftTorusHomeomorph hE (F.leftHandlebodyHomeomorph _ _))
        (n 0) (n 1) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [FramedBoundaryTorus.circleProdFirstHomologyEquiv_torusCurveClass]
  ext i
  fin_cases i <;> rfl

/-- **The drawn class is the image of a class of the drawing torus.** The drawn class of
`n ∈ ℤ²` is the image under `TauCeti.DehnFilling.unknotDiagramSurfaceHomeomorph` of the class in
`H₁(ℝ² / ℤ²; ℤ)` of the straight loop of direction `n`. -/
theorem unknotDiagramSurfaceClass_eq_singularHomologyMap (n : Fin 2 → ℤ) :
    F.unknotDiagramSurfaceClass hE n =
      singularHomologyMap ℤ 1 (F.unknotDiagramSurfaceHomeomorph hE).toContinuousMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) := by
  rw [unknotDiagramSurfaceClass_apply, FramedBoundaryTorus.torusCurveClass_def,
    torusFirstHomologyEquiv_symm_apply, singularHomologyMap_loopClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  rw [Path.map_coe, Path.map_coe, Function.comp_apply, Function.comp_apply]
  simp only [Homeomorph.coe_toContinuousMap, unknotDiagramSurfaceHomeomorph, Homeomorph.trans_apply,
    circleProdHomeomorphUnitAddTorus_symm_apply, torusLoop_apply, AddCircle.toCircle_apply_mk,
    torusCurve_apply, div_one, zsmul_eq_mul, mul_one]
  congr 3 <;> ring

/-- **Distinct directions are drawn as distinct classes.** The map `n ↦ [n]` from `ℤ²` to the
first homology of the Heegaard surface is injective. -/
theorem unknotDiagramSurfaceClass_injective : Function.Injective (F.unknotDiagramSurfaceClass hE) :=
  LinearEquiv.injective _

/-- **The drawn `α` is the meridian of the exterior.** The drawn class of `(1, 0)` is the meridian
class `[α]` of the exterior, the first solid torus of the splitting. -/
theorem unknotDiagramSurfaceClass_one_zero_eq_leftMeridian :
    F.unknotDiagramSurfaceClass hE ![1, 0] =
      (F.heegaardSplitting _ _).leftMeridian hE (F.leftHandlebodyHomeomorph _ _) := by
  rw [unknotDiagramSurfaceClass_apply, HeegaardSplitting.leftMeridian_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero]

variable {p q : ℤ} (hpq : ∀ t, F.gluing (torusCurve 1 0 t) = torusCurve p q t)

include hpq in
/-- **The drawn `β` is the meridian of the filling solid torus.** If the gluing carries the meridian
of the filling solid torus to the `(p, q)` curve, the drawn class of `(q, p)` is the meridian class
`[β]` of the filling solid torus, the second solid torus of the splitting. -/
theorem unknotDiagramSurfaceClass_eq_rightMeridian :
    F.unknotDiagramSurfaceClass hE ![q, p] =
      (F.heegaardSplitting _ _).rightMeridian hE (F.rightHandlebodyHomeomorph _ _) := by
  rw [unknotDiagramSurfaceClass_apply,
    F.rightMeridian_eq_torusCurveClass _ hE (F.unknotExteriorHomeomorph_gluing_torusCurve hpq),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

include hpq in
/-- **The classes vanishing in both solid tori are drawn.** If the gluing carries the meridian of
the filling solid torus to the `(p, q)` curve, the classes of the Heegaard surface vanishing in both
solid tori are the drawn classes `[n]` with `n ∈ ⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`. -/
theorem ker_inf_ker_eq_map_unknotDiagramSurfaceClass :
    LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_left
        (s := (F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left)))) ⊓
      LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_right
        (s := (F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left)))) =
      ((ℤ ∙ ![1, 0]) ⊓ (ℤ ∙ ![q, p])).map (F.unknotDiagramSurfaceClass hE) := by
  rw [Submodule.map_inf _ (F.unknotDiagramSurfaceClass_injective hE), Submodule.map_span,
    Submodule.map_span, image_singleton, image_singleton,
    F.unknotDiagramSurfaceClass_one_zero_eq_leftMeridian,
    F.unknotDiagramSurfaceClass_eq_rightMeridian hE hpq,
    HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_left _ hE
      (F.leftHandlebodyHomeomorph _ _),
    HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_right _ hE
      (F.rightHandlebodyHomeomorph _ _)]

end Surface

variable {p : ℕ} {q : ℤ} (hpq : ∀ t, F.gluing (torusCurve 1 0 t) = torusCurve p q t)

include hpq in
/-- **The drawn `β` is the meridian of the filling solid torus.** If the gluing carries the
meridian `(1, 0)` of the filling solid torus to the `(p, q)` curve, the straight circle of
direction `(q, p)`, run at the time `t`, is drawn as the point `(e^{2πit}, 1)` of the boundary of
the meridian disc `D² × {1}` of the filling solid torus. -/
theorem unknotDiagramTorusMap_straightCircleHom (t : unitInterval) :
    F.unknotDiagramTorusMap
        (straightCircleHom UnitAddCircle ![q, (p : ℤ)] ((t : ℝ) : UnitAddCircle)) =
      F.solidTorusEmbedding (SolidTorus.boundaryInclusion (torusCurve 1 0 t)) := by
  rw [← F.exteriorEmbedding_exteriorBoundaryInclusion, hpq, unknotDiagramTorusMap_apply,
    unknotBoundaryTorusMap_apply]
  simp [torusCurve_apply, AddCircle.toCircle_nsmul, AddCircle.toCircle_zsmul,
    AddCircle.toCircle_apply_mk, mul_left_comm]

/-! ### First homology -/

/-- **The drawing on first homology.** The class in `H₁(ℝ² / ℤ²; ℤ)` of `n ∈ ℤ²`, the class of
the straight loop of direction `n`, is drawn as the class of the `(n₁, n₀)` curve of the boundary
torus of the unknot. -/
theorem singularHomologyMap_unknotDiagramTorusMap (n : Fin 2 → ℤ) :
    singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) =
      singularHomologyMap ℤ 1 F.unknotBoundaryTorusMap (torusClass (n 1) (n 0)) := by
  rw [torusFirstHomologyEquiv_symm_apply, singularHomologyMap,
    homologyMap_H₁AddEquivHomology_loopClass, singularHomologyMap_torusClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  simp only [Path.map_coe, Function.comp_apply, TopCat.hom_ofHom, unknotDiagramTorusMap_apply,
    torusLoop_apply, torusCurve_apply, AddCircle.toCircle_apply_mk, div_one]
  congr 3 <;> ring

variable (hE : finrank ℝ E = 3)

include hpq hE in
/-- Read through the first homology `H₁(Y; ℤ) ≅ ℤ / p` of the filling, the class drawn from
`n ∈ ℤ²` is `n₁` modulo `p`. -/
private theorem unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap
    (n : Fin 2 → ℤ) :
    F.unknotFirstHomologyEquivZMod hE hpq
        (singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
          ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n)) =
      (n 1 : ZMod (p : ℤ).natAbs) := by
  rw [singularHomologyMap_unknotDiagramTorusMap,
    unknotFirstHomologyEquivZMod_singularHomologyMap_torusClass]

/-- **The first homology of a filling of the unknot from its drawn diagram.** If the gluing
carries the meridian of the filling solid torus to the `(p, q)` curve, the genus-one diagram drawn
on `ℝ² / ℤ²` with straight circles `α` of direction `(1, 0)` and `β` of direction `(q, p)`
presents `Y` on first homology: the drawing `TauCeti.DehnFilling.unknotDiagramTorusMap` induces
an isomorphism `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)`, sending the class of
`n ∈ ℤ²` to the image of the class of the straight loop of direction `n`
(`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`). -/
def unknotDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj (TopCat.of Y)).homology 1 :=
  (lensQuotientEquiv p q).trans
    ((ZMod.ringEquivCongr (Int.natAbs_natCast p)).symm.toAddEquiv.trans
      (F.unknotFirstHomologyEquivZMod hE hpq).symm.toAddEquiv)

/-- **The isomorphism `ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)` is induced by the drawing**: it sends
the class of `n ∈ ℤ²` to the image in `Y` of the class in `H₁(ℝ² / ℤ²; ℤ)` of the straight loop of
direction `n`. -/
@[simp]
theorem unknotDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    F.unknotDiagramQuotientEquiv hpq hE (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) := by
  refine (F.unknotFirstHomologyEquivZMod hE hpq).injective ?_
  rw [unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap]
  simp [unknotDiagramQuotientEquiv]

/-- Read through `H₁(Y; ℤ) ≅ ℤ / p`, the isomorphism `ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)` is the
second coordinate modulo `p`, as is `TauCeti.lensQuotientEquiv`. -/
theorem unknotFirstHomologyEquivZMod_unknotDiagramQuotientEquiv
    (ξ : (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]}).toAddSubgroup) :
    F.unknotFirstHomologyEquivZMod hE hpq (F.unknotDiagramQuotientEquiv hpq hE ξ) =
      ZMod.ringEquivCongr (Int.natAbs_natCast p).symm (lensQuotientEquiv p q ξ) := by
  obtain ⟨n, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [unknotDiagramQuotientEquiv_mk,
    unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap, lensQuotientEquiv_mk]
  exact (map_intCast (ZMod.ringEquivCongr (Int.natAbs_natCast p).symm) (n 1)).symm

/-- **The classes `ε` of the drawn diagram in `H₁(Y)`.** For generators `x` and `y` of the
straight diagram with `α` of direction `(1, 0)` and `β` of direction `(q, p)`, let the loop from
`x` along `α` by the time `a` to `y` and back along `β` by the time `b` close up with lattice
displacement `n = a (1, 0) + b (q, p)`. Then the class `ε(x, y)` is sent to the image in `Y` of the
class of the straight loop of direction `n`. -/
theorem unknotDiagramQuotientEquiv_straightDiagramEpsilon (hq : IsCoprime q p) (hp : p ≠ 0)
    {x y : straightDiagramGenerators ![1, 0] ![q, (p : ℤ)]} {a b : ℝ} {n : Fin 2 → ℤ}
    (hn : ∀ i, a * (![1, 0] : Fin 2 → ℤ) i + b * (![q, (p : ℤ)] : Fin 2 → ℤ) i = n i)
    (hxy : (x : UnitAddTorus (Fin 2)) +
      straightCircleHom UnitAddCircle ![1, 0] (a : UnitAddCircle) = y) :
    F.unknotDiagramQuotientEquiv hpq hE (straightDiagramEpsilon (by simp [isCoprime_one_left])
        (by simpa using hq) (by simpa using hp) x y) =
      singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) := by
  exact (congrArg _ (straightDiagramEpsilon_eq _ _ _ hn hxy)).trans
    (F.unknotDiagramQuotientEquiv_mk hpq hE n)

end DehnFilling

/-! ### The `3`-sphere and `S¹ × S²` -/

/-- **The diagram of the `3`-sphere.** The genus-one diagram drawn on `ℝ² / ℤ²` with straight
circles `α` of direction `(1, 0)` and `β` of direction `(0, 1)` presents the `3`-sphere, the
filling of the unknot exterior along the meridian: the drawing induces an isomorphism
`ℤ² / ⟨(1, 0), (0, 1)⟩ ≃ H₁(S³; ℤ)`, both groups being zero. -/
def unknotMeridianDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![0, 1]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).homology 1 :=
  isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.unknotDiagramQuotientEquiv
    (E := EuclideanSpace ℝ (Fin 3))
    (isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling_gluing_torusCurve 1 0) (by simp)

/-- The isomorphism `ℤ² / ⟨(1, 0), (0, 1)⟩ ≃ H₁(S³; ℤ)` is induced by the drawing of the diagram
on the Heegaard torus of `S³`. -/
@[simp]
theorem unknotMeridianDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    unknotMeridianDiagramQuotientEquiv (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1
        isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  DehnFilling.unknotDiagramQuotientEquiv_mk _ _ _ n

/-- **The diagram of `S¹ × S²`.** For the `0`-surgery on the unknot, `S¹ × S²`, the gluing carries
the meridian of the filling solid torus to the curve `α` of direction `(1, 0)` itself, and the
drawing induces an isomorphism `ℤ² / ⟨(1, 0)⟩ ≃ H₁(S¹ × S²; ℤ)`. Isotoping `β` off `α`, for instance
to the graph of `ε sin (2πx)` drawn in
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic`, gives a diagram with transverse
curves and does not change the class `[β] = (1, 0)`. -/
def circleTimesSphereDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![1, 0]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 :=
  unknotZeroDehnFilling.unknotDiagramQuotientEquiv
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    (unknotZeroDehnFilling_gluing_torusCurve 1 0) (by simp)

/-- The isomorphism `ℤ² / ⟨(1, 0)⟩ ≃ H₁(S¹ × S²; ℤ)` is induced by the drawing of the diagram on
the Heegaard torus of `S¹ × S²`. -/
@[simp]
theorem circleTimesSphereDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    circleTimesSphereDiagramQuotientEquiv (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  DehnFilling.unknotDiagramQuotientEquiv_mk _ _ _ n

end TauCeti
