/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Transversality of submodules and higher Hasse–Witt maps

For two submodules `F, G : Submodule R M`, consider the canonical composite
`F.mkQ.comp G.subtype : G →ₗ[R] M ⧸ F`. Its kernel identifies with `F ⊓ G`
(`Submodule.ker_mkQ_comp_subtype`) and its image with `(F ⊔ G) / F`
(`Submodule.range_mkQ_comp_subtype`), so it is bijective if and only if `IsCompl F G`
(`Submodule.bijective_mkQ_comp_subtype_iff`).

Moreover, given nested submodules `F' ≤ F` and `G ≤ G'` such that `IsCompl F G`, projecting
`G'` onto `F` along `G` induces a canonical map
`Submodule.higherTransversalityMap : G' ⧸ G.comap G'.subtype →ₗ[R] F ⧸ F'.comap F.subtype`,
which is bijective if and only if `IsCompl F' G'`
(`Submodule.bijective_higherTransversalityMap_iff`).

These are the linear-algebraic criteria underlying Katz's classical and higher Hasse–Witt
operations on de Rham cohomology (Katz, Proposition 2.3.4.1.5 and Proposition 2.3.4.2.2).

## Main definitions

* `Submodule.higherTransversalityMap`: for `F' ≤ F`, `G ≤ G'`, and `IsCompl F G`, the induced
  map `G' ⧸ G.comap G'.subtype →ₗ[R] F ⧸ F'.comap F.subtype`.

## Main results

* `Submodule.ker_mkQ_comp_subtype`, `Submodule.range_mkQ_comp_subtype`: kernel and range of
  `G ↪ M ↠ M ⧸ F`.
* `Submodule.injective_mkQ_comp_subtype_iff`, `Submodule.surjective_mkQ_comp_subtype_iff`,
  `Submodule.bijective_mkQ_comp_subtype_iff`: `G → M ⧸ F` is injective, surjective, or bijective
  iff `Disjoint F G`, `Codisjoint F G`, or `IsCompl F G`.
* `Submodule.bijective_higherTransversalityMap_iff`: `higherTransversalityMap` is bijective iff
  `IsCompl F' G'`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 2.3.4.1.5 and Proposition 2.3.4.2.2.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

section Basic

variable (F G : Submodule R M)

/-- The kernel of `G ↪ M ↠ M ⧸ F` is the preimage of `F` in `G`. -/
@[simp]
theorem ker_mkQ_comp_subtype : LinearMap.ker (F.mkQ.comp G.subtype) = F.comap G.subtype := by
  rw [LinearMap.ker_comp, ker_mkQ]

/-- The image of `ker (G ↪ M ↠ M ⧸ F)` in `M` is `F ⊓ G`. -/
theorem map_subtype_ker_mkQ_comp_subtype :
    (LinearMap.ker (F.mkQ.comp G.subtype)).map G.subtype = F ⊓ G := by
  rw [ker_mkQ_comp_subtype, map_comap_subtype, inf_comm]

/-- The range of `G ↪ M ↠ M ⧸ F` is `(F ⊔ G).map F.mkQ`. -/
theorem range_mkQ_comp_subtype : LinearMap.range (F.mkQ.comp G.subtype) = (F ⊔ G).map F.mkQ := by
  rw [LinearMap.range_comp, range_subtype, map_sup, mkQ_map_self, bot_sup_eq]

/-- `G ↪ M ↠ M ⧸ F` is injective if and only if `F` and `G` are disjoint. -/
theorem injective_mkQ_comp_subtype_iff :
    Function.Injective (F.mkQ.comp G.subtype) ↔ Disjoint F G :=
  (LinearMap.injective_domRestrict_iff (f := F.mkQ) (S := G)).trans
    (by rw [ker_mkQ, disjoint_comm])

/-- `G ↪ M ↠ M ⧸ F` is surjective if and only if `F ⊔ G = ⊤`. -/
theorem surjective_mkQ_comp_subtype_iff :
    Function.Surjective (F.mkQ.comp G.subtype) ↔ Codisjoint F G :=
  (LinearMap.surjective_domRestrict_iff (S := G) F.mkQ_surjective).trans
    (by rw [ker_mkQ, codisjoint_comm])

/-- **Transversality criterion.** `G ↪ M ↠ M ⧸ F` is bijective iff `IsCompl F G`. -/
theorem bijective_mkQ_comp_subtype_iff :
    Function.Bijective (F.mkQ.comp G.subtype) ↔ IsCompl F G := by
  rw [Function.Bijective, injective_mkQ_comp_subtype_iff, surjective_mkQ_comp_subtype_iff,
    isCompl_iff]

end Basic

section Higher

variable {F F' G G' : Submodule R M}

/-- Given `F' ≤ F`, `G ≤ G'`, and a direct-sum decomposition `IsCompl F G`, the induced map
`G' ⧸ G → F ⧸ F'` obtained by projecting `G'` onto `F` along `G` and passing to quotients. -/
noncomputable def higherTransversalityMap (h : IsCompl F G) :
    (G' ⧸ G.comap G'.subtype) →ₗ[R] (F ⧸ F'.comap F.subtype) :=
  (G.comap G'.subtype).mapQ (F'.comap F.subtype) ((F.projectionOnto G h).domRestrict G')
    fun x hx ↦ by
      have hxG : (x : M) ∈ G := hx
      rw [mem_comap, LinearMap.domRestrict_apply, projectionOnto_apply_of_mem_right h hxG]
      exact zero_mem _

@[simp]
theorem higherTransversalityMap_mk (h : IsCompl F G) (x : G') :
    higherTransversalityMap (F' := F') (G' := G') h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (F.projectionOnto G h x) :=
  (rfl)

/-- `higherTransversalityMap` is injective if and only if `Disjoint F' G'`. -/
theorem injective_higherTransversalityMap_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Injective (higherTransversalityMap (F' := F') (G' := G') h) ↔ Disjoint F' G' := by
  rw [higherTransversalityMap, mapQ_injective_iff, disjoint_def]
  refine ⟨fun H x hxF' hxG' ↦ ?_, fun H x hx ↦ ?_⟩
  · refine disjoint_def.mp h.disjoint x (hF hxF') (H (x := ⟨x, hxG'⟩) ?_)
    simpa [projectionOnto_apply_of_mem_left h (hF hxF')] using hxF'
  · -- `x - π x ∈ G ≤ G'` puts the projection `π x ∈ F'` of `x` in `G'` as well.
    have hsub := sub_projection_mem h (x : M)
    have hmem : F.projection G h x ∈ G' := (sub_mem_iff_right G' x.property).mp (hG hsub)
    have hzero : F.projection G h x = 0 := H _ hx hmem
    rw [hzero, sub_zero] at hsub
    exact hsub

/-- `higherTransversalityMap` is surjective if and only if `Codisjoint F' G'`. -/
theorem surjective_higherTransversalityMap_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Surjective (higherTransversalityMap (F' := F') (G' := G') h) ↔ Codisjoint F' G' := by
  have hF' : F'.comap F.subtype = F'.map (F.projectionOnto G h) := by
    conv_rhs => rw [← inf_eq_right.mpr hF, ← map_comap_subtype, ← map_comp,
      projectionOnto_comp_subtype, map_id]
  rw [higherTransversalityMap, ← LinearMap.range_eq_top, range_mapQ, LinearMap.range_domRestrict,
    map_mkQ_eq_top, hF', ← map_sup, LinearMap.map_eq_top_iff (range_projectionOnto h),
    ker_projectionOnto, sup_assoc, sup_eq_left.mpr hG, codisjoint_iff]

/-- **Higher transversality criterion** (Katz, Proposition 2.3.4.2.2). For `F' ≤ F`, `G ≤ G'`,
and `IsCompl F G`, the induced map `G' ⧸ G → F ⧸ F'` is bijective if and only if
`IsCompl F' G'`. -/
theorem bijective_higherTransversalityMap_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Bijective (higherTransversalityMap (F' := F') (G' := G') h) ↔ IsCompl F' G' := by
  rw [Function.Bijective, injective_higherTransversalityMap_iff hF hG h,
    surjective_higherTransversalityMap_iff hF hG h, isCompl_iff]

end Higher

end Submodule
