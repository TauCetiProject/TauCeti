/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram
public import TauCeti.LowDimTopology.Heegaard.SecondHomology

/-!
# The second homology of a filling of the unknot from its drawn diagram

Let `Y` be a Dehn filling of the exterior of the unknot whose gluing carries the meridian of the
filling solid torus to the `(p, q)` curve of the boundary torus, in the framing of
`TauCeti.unknotSolidTorus`. Its genus-one Heegaard diagram is drawn on the torus
`T² = ℝ² / ℤ²` with the straight circles `α` of direction `(1, 0)` and `β` of direction `(q, p)`
(`TauCeti.DehnFilling.unknotDiagramTorusMap`). This file draws it on the Heegaard surface `Σ` of
the splitting of `Y` into the exterior and the filling solid torus itself, and reads the second
homology of `Y` on the drawing.

**The drawing on the Heegaard surface.** The drawing of `T²` in `Y` is a homeomorphism onto the
Heegaard surface `Σ = H₁ ∩ H₂` (`TauCeti.DehnFilling.unknotDiagramSurfaceHomeomorph`,
`TauCeti.DehnFilling.coe_unknotDiagramSurfaceHomeomorph_apply`). Writing `[n] ∈ H₁(Σ; ℤ)` for the
class of the straight loop of direction `n ∈ ℤ²` drawn on `Σ`
(`TauCeti.DehnFilling.unknotDiagramSurfaceClass`), the map `n ↦ [n]` is injective, and the drawn
`α` and `β` are the meridians of the two solid tori:

* `[(1, 0)]` is the meridian class `[α]` of the exterior
  (`TauCeti.DehnFilling.unknotDiagramSurfaceClass_one_zero`);
* `[(q, p)]` is the meridian class `[β]` of the filling solid torus
  (`TauCeti.DehnFilling.unknotDiagramSurfaceClass_gluing`).

**Second homology.** The classes of `Σ` vanishing in both solid tori are therefore the drawn
classes `[n]` with `n ∈ ⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`
(`TauCeti.DehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass`), and by the Mayer–Vietoris
sequence of the splitting (`TauCeti.HeegaardSplitting.exists_injective_range_eq_inf_span`) the
second homology `H₂(Y; ℤ)` embeds in `H₁(Σ; ℤ)` onto these classes
(`TauCeti.DehnFilling.exists_injective_range_eq_map_unknotDiagramSurfaceClass`). In particular
`H₂(Y; ℤ) = 0` when `p ≠ 0`, as for the `3`-sphere and the lens spaces
(`TauCeti.DehnFilling.subsingleton_homology_two_of_ne_zero`), while for `S¹ × S²`, where
`(p, q) = (0, 1)`, it is the drawn multiples of `α`. A class `n • (1, 0) = m • (q, p)` of the
intersection is the kind of class carried by the boundary `n α - m β` of a periodic domain; for the
diagram of `S¹ × S²` the periodic domains are compared with `H₂(Y; ℤ)` in
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.SecondHomology`.

## Main definitions

* `TauCeti.DehnFilling.unknotDiagramSurfaceHomeomorph`: the drawing torus `ℝ² / ℤ²` identified with
  the Heegaard surface of a filling of the unknot.
* `TauCeti.DehnFilling.unknotDiagramSurfaceClass`: the class in `H₁(Σ; ℤ)` of the drawn straight
  loop of direction `n ∈ ℤ²`.

## Main results

* `TauCeti.DehnFilling.unknotDiagramSurfaceClass_one_zero`,
  `TauCeti.DehnFilling.unknotDiagramSurfaceClass_gluing`: the drawn `α` and `β` are the meridians.
* `TauCeti.DehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass`: the classes of `Σ` vanishing
  in both solid tori are the drawn classes of `⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`.
* `TauCeti.DehnFilling.exists_injective_range_eq_map_unknotDiagramSurfaceClass`: `H₂(Y; ℤ)` embeds
  in `H₁(Σ; ℤ)` onto the drawn classes of `⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`.
* `TauCeti.DehnFilling.subsingleton_homology_two_of_ne_zero`: `H₂(Y; ℤ) = 0` when `p ≠ 0`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4, Proposition 2.15 (periodic
  domains and `H₂(Y; ℤ)`).
* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Chapter 9 (genus-one Heegaard diagrams
  of lens spaces and of `S¹ × S²` as surgeries on the unknot).
-/

public section

noncomputable section

open Module Set ContinuousMap TauCeti.HurewiczOne

namespace TauCeti

namespace DehnFilling

variable {s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace E Y] (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y)
  (hE : finrank ℝ E = 3)

/-! ### The drawing on the Heegaard surface -/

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
`TauCeti.DehnFilling.unknotDiagramSurfaceHomeomorph`. -/
def unknotDiagramSurfaceClass :
    (Fin 2 → ℤ) →ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of ↥((F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left ∩
        (F.heegaardSplitting unknotExteriorHomeomorph
          unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).right))).homology 1 :=
  singularHomologyMap ℤ 1 (F.unknotDiagramSurfaceHomeomorph hE).toContinuousMap ∘ₗ
    (torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm.toLinearMap

/-- The drawn class of `n ∈ ℤ²` is the image of the class in `H₁(ℝ² / ℤ²; ℤ)` of the straight loop
of direction `n`. -/
theorem unknotDiagramSurfaceClass_def (n : Fin 2 → ℤ) :
    F.unknotDiagramSurfaceClass hE n =
      singularHomologyMap ℤ 1 (F.unknotDiagramSurfaceHomeomorph hE).toContinuousMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  (rfl)

/-- The drawn class of `n ∈ ℤ²` is the class of the `(n₀, n₁)` curve of the Heegaard surface,
parametrized by the boundary torus of the exterior. -/
theorem unknotDiagramSurfaceClass_apply (n : Fin 2 → ℤ) :
    F.unknotDiagramSurfaceClass hE n =
      FramedBoundaryTorus.torusCurveClass
        ((F.heegaardSplitting _ _).leftTorusHomeomorph hE (F.leftHandlebodyHomeomorph _ _))
        (n 0) (n 1) := by
  rw [unknotDiagramSurfaceClass_def, torusFirstHomologyEquiv_symm_apply, singularHomologyMap,
    homologyMap_H₁AddEquivHomology_loopClass, FramedBoundaryTorus.torusCurveClass_def]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  rw [Path.map_coe, Path.map_coe, Function.comp_apply, Function.comp_apply, TopCat.hom_ofHom,
    Homeomorph.coe_toContinuousMap, unknotDiagramSurfaceHomeomorph, Homeomorph.trans_apply,
    circleProdHomeomorphUnitAddTorus_symm_apply]
  refine congrArg _ ?_
  simp only [torusLoop_apply, AddCircle.toCircle_apply_mk, torusCurve_apply]
  congr 2 <;> ring

/-- The drawn class of `n ∈ ℤ²` has coordinates `n` in the parametrization of the Heegaard surface
by the boundary torus of the exterior. -/
@[simp]
theorem circleProdFirstHomologyEquiv_unknotDiagramSurfaceClass (n : Fin 2 → ℤ) :
    circleProdFirstHomologyEquiv
        ((F.heegaardSplitting _ _).leftTorusHomeomorph hE (F.leftHandlebodyHomeomorph _ _))
        (F.unknotDiagramSurfaceClass hE n) = n := by
  rw [unknotDiagramSurfaceClass_apply,
    FramedBoundaryTorus.circleProdFirstHomologyEquiv_torusCurveClass]
  ext i
  fin_cases i <;> simp

/-- **Distinct directions are drawn as distinct classes.** The map `n ↦ [n]` from `ℤ²` to the
first homology of the Heegaard surface is injective; it is the inverse of the identification of
`H₁(H₁ ∩ H₂; ℤ)` with `ℤ²` by the boundary torus of the exterior. -/
theorem unknotDiagramSurfaceClass_injective : Function.Injective (F.unknotDiagramSurfaceClass hE) :=
  Function.LeftInverse.injective (F.circleProdFirstHomologyEquiv_unknotDiagramSurfaceClass hE)

/-! ### The drawn curves are the meridians -/

/-- **The drawn `α` is the meridian of the exterior.** The drawn class of `(1, 0)` is the meridian
class `[α]` of the exterior, the first solid torus of the splitting. -/
theorem unknotDiagramSurfaceClass_one_zero :
    F.unknotDiagramSurfaceClass hE ![1, 0] =
      (F.heegaardSplitting _ _).leftMeridian hE (F.leftHandlebodyHomeomorph _ _) := by
  rw [unknotDiagramSurfaceClass_apply, HeegaardSplitting.leftMeridian_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero]

variable {p q : ℤ} (hpq : ∀ t, F.gluing (torusCurve 1 0 t) = torusCurve p q t)

include hpq in
/-- **The drawn `β` is the meridian of the filling solid torus.** If the gluing carries the meridian
of the filling solid torus to the `(p, q)` curve, the drawn class of `(q, p)` is the meridian class
`[β]` of the filling solid torus, the second solid torus of the splitting. -/
theorem unknotDiagramSurfaceClass_gluing :
    F.unknotDiagramSurfaceClass hE ![q, p] =
      (F.heegaardSplitting _ _).rightMeridian hE (F.rightHandlebodyHomeomorph _ _) := by
  rw [unknotDiagramSurfaceClass_apply,
    F.rightMeridian_eq_torusCurveClass _ hE (F.unknotExteriorHomeomorph_gluing_torusCurve hpq),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-! ### Second homology -/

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
    Submodule.map_span, image_singleton, image_singleton, F.unknotDiagramSurfaceClass_one_zero,
    F.unknotDiagramSurfaceClass_gluing hE hpq,
    HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_left _ hE
      (F.leftHandlebodyHomeomorph _ _),
    HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_right _ hE
      (F.rightHandlebodyHomeomorph _ _)]

include hpq in
/-- **The second homology of a filling of the unknot from its drawn diagram.** If the gluing carries
the meridian of the filling solid torus to the `(p, q)` curve, there is an injective linear map
`H₂(Y; ℤ) → H₁(H₁ ∩ H₂; ℤ)`, obtained in the proof from the Mayer–Vietoris sequence of the
splitting into the exterior and the filling solid torus, whose range consists of the drawn classes
`[n]` with `n ∈ ⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`: those of the classes of the Heegaard surface which vanish in
both solid tori (`TauCeti.DehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass`). -/
theorem exists_injective_range_eq_map_unknotDiagramSurfaceClass :
    ∃ f : ((singularChains ℤ).obj (TopCat.of Y)).homology 2 →ₗ[ℤ]
        ((singularChains ℤ).obj (TopCat.of ↥((F.heegaardSplitting unknotExteriorHomeomorph
            unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left ∩
          (F.heegaardSplitting unknotExteriorHomeomorph
            unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).right))).homology 1,
      Function.Injective f ∧
        LinearMap.range f =
          ((ℤ ∙ ![1, 0]) ⊓ (ℤ ∙ ![q, p])).map (F.unknotDiagramSurfaceClass hE) := by
  rw [← F.ker_inf_ker_eq_map_unknotDiagramSurfaceClass hE hpq,
    HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_left _ hE
      (F.leftHandlebodyHomeomorph _ _),
    HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_right _ hE
      (F.rightHandlebodyHomeomorph _ _)]
  exact HeegaardSplitting.exists_injective_range_eq_inf_span _ hE _ _

include hE hpq in
/-- **A filling of the unknot with `p ≠ 0` has no second homology.** If the gluing carries the
meridian of the filling solid torus to the `(p, q)` curve with `p ≠ 0`, as for the `3`-sphere and
the lens spaces, then `H₂(Y; ℤ) = 0`: the drawn `α` and `β`, of directions `(1, 0)` and `(q, p)`,
have no common nonzero multiple. -/
theorem subsingleton_homology_two_of_ne_zero (hp : p ≠ 0) :
    Subsingleton (((singularChains ℤ).obj (TopCat.of Y)).homology 2) :=
  HeegaardSplitting.subsingleton_homology_two_of_ne_zero _ hE
    (F.leftHandlebodyHomeomorph unknotExteriorHomeomorph
      unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range)
    (F.rightHandlebodyHomeomorph unknotExteriorHomeomorph
      unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range)
    (F.rightMeridian_eq_torusCurveClass _ hE (F.unknotExteriorHomeomorph_gluing_torusCurve hpq)) hp

end DehnFilling

end TauCeti
