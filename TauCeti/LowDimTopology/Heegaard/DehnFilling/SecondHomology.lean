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
`T² = ℝ² / ℤ²` with the straight circles `α` of direction `(1, 0)` and `β` of direction `(q, p)`,
and through the drawing on the Heegaard surface `Σ = H₁ ∩ H₂` of the splitting of `Y` into the
exterior and the filling solid torus, the classes of `Σ` vanishing in both solid tori are the
drawn classes `[n]` with `n ∈ ⟨(1, 0)⟩ ⊓ ⟨(q, p)⟩`
(`TauCeti.DehnFilling.unknotDiagramSurfaceClass`,
`TauCeti.DehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass`, in
`TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram`). This file reads the second homology of `Y`
on the drawing.

By the Mayer–Vietoris sequence of the splitting
(`TauCeti.HeegaardSplitting.exists_injective_range_eq_inf_span`), the second homology `H₂(Y; ℤ)`
embeds in `H₁(Σ; ℤ)` onto these classes
(`TauCeti.DehnFilling.exists_injective_range_eq_map_unknotDiagramSurfaceClass`). In particular
`H₂(Y; ℤ) = 0` when `p ≠ 0`, as for the `3`-sphere and the lens spaces
(`TauCeti.DehnFilling.subsingleton_homology_two_of_ne_zero`), while for `S¹ × S²`, where
`(p, q) = (0, 1)`, it is the drawn multiples of `α`. A class `n • (1, 0) = m • (q, p)` of the
intersection is the kind of class carried by the boundary `n α - m β` of a periodic domain; for the
diagram of `S¹ × S²` the periodic domains are compared with `H₂(Y; ℤ)` in
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.SecondHomology`.

## Main results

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

variable {p q : ℤ} (hpq : ∀ t, F.gluing (torusCurve 1 0 t) = torusCurve p q t)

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
