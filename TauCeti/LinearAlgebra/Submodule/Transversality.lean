/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Projection

/-!
# Transversality of submodules and higher Hasse–Witt maps

For two submodules `F, G : Submodule R M`, consider the canonical composite
`F.mkQ.comp G.subtype : G →ₗ[R] M ⧸ F`. It is injective, surjective, or bijective if and only if
`Disjoint F G`, `Codisjoint F G`, or `IsCompl F G`
(`Submodule.injective_mkQ_comp_subtype_iff`, `Submodule.surjective_mkQ_comp_subtype_iff`,
`Submodule.bijective_mkQ_comp_subtype_iff`).

Moreover, given nested submodules `F' ≤ F` and `G ≤ G'` such that `IsCompl F G`, projecting
`G'` onto `F` along `G` induces a canonical map of subquotients
`Submodule.subquotientProjection : G'.Subquotient G →ₗ[R] F.Subquotient F'`,
which is bijective if and only if `IsCompl F' G'`
(`Submodule.bijective_subquotientProjection_iff`).

These are the linear-algebraic criteria underlying Katz's classical and higher Hasse–Witt
operations on de Rham cohomology (Katz, Proposition 2.3.4.1.5 and Proposition 2.3.4.2.2).

## Main definitions

* `Submodule.subquotientProjection`: for `IsCompl F G` and any `F'`, `G'`, the map
  `G'.Subquotient G →ₗ[R] F.Subquotient F'` induced by the projection onto `F` along `G`. It is a
  map `G' ⧸ G → F ⧸ F'` when `G ≤ G'` and `F' ≤ F`.

## Main results

* `Submodule.injective_mkQ_comp_subtype_iff`, `Submodule.surjective_mkQ_comp_subtype_iff`,
  `Submodule.bijective_mkQ_comp_subtype_iff`: `G → M ⧸ F` is injective, surjective, or bijective
  iff `Disjoint F G`, `Codisjoint F G`, or `IsCompl F G`.
* `Submodule.eq_of_exists_mem_add`: for `Disjoint F G`, two elements of `G` which differ by an
  element of `F` are equal.
* `Submodule.exists_mem_apply_eq_add_of_isCompl`: for `IsCompl F G`, a linear map preserving `F`
  and fixing `G` pointwise moves every element by an element of `F`.
* `Submodule.injective_subquotientProjection_iff`,
  `Submodule.surjective_subquotientProjection_iff`,
  `Submodule.bijective_subquotientProjection_iff`: for `F' ≤ F` and `G ≤ G'`,
  `subquotientProjection` is injective, surjective, or bijective iff `Disjoint F' G'`,
  `Codisjoint F' G'`, or `IsCompl F' G'`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 2.3.4.1.5 and Proposition 2.3.4.2.2.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

section Basic

variable (F G : Submodule R M)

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

variable {F G} in
/-- Two elements of a submodule `G` which differ by an element of a submodule disjoint from `G` are
equal. This is `Submodule.injective_mkQ_comp_subtype_iff` on elements. -/
theorem eq_of_exists_mem_add (h : Disjoint F G) {u v : G} (huv : ∃ w ∈ F, (u : M) = v + w) :
    u = v := by
  obtain ⟨w, hw, huv⟩ := huv
  exact (injective_mkQ_comp_subtype_iff F G).2 h <|
    (Quotient.eq F).2 (by simpa [huv] using hw)

variable {F G} in
/-- A linear map which preserves a submodule `F` and fixes a complement `G` of `F` pointwise acts
trivially on `M ⧸ F`: it moves every element by an element of `F`. -/
theorem exists_mem_apply_eq_add_of_isCompl {L : Type*} [FunLike L M M] [LinearMapClass L R M M]
    (h : IsCompl F G) {f : L} (hF : ∀ w ∈ F, f w ∈ F) (hG : ∀ u ∈ G, f u = u) (v : M) :
    ∃ w ∈ F, f v = v + w := by
  obtain ⟨w, hw, u, hu, rfl⟩ := mem_sup.1 (h.sup_eq_top.symm ▸ mem_top : v ∈ F ⊔ G)
  refine ⟨f w - w, sub_mem (hF w hw) hw, ?_⟩
  rw [map_add, hG u hu]
  abel

end Basic

section Higher

variable {F F' G G' : Submodule R M}

/-- For a direct-sum decomposition `IsCompl F G` and any submodules `F'`, `G'`, the map from
`G'` modulo its elements in `G` to `F` modulo its elements in `F'` induced by the projection onto
`F` along `G`. For `G ≤ G'` and `F' ≤ F`, which the criteria below assume, it is a map
`G' ⧸ G → F ⧸ F'`; this is the map in Katz's criterion for higher Hasse–Witt operations. -/
noncomputable def subquotientProjection (h : IsCompl F G) :
    G'.Subquotient G →ₗ[R] F.Subquotient F' :=
  Subquotient.map (F.projection G h) (fun x _ ↦ projection_apply_mem h x) fun x hx ↦ by
    rw [mem_comap, projection_apply_of_mem_right h hx]
    exact zero_mem _

/-- `subquotientProjection` sends the class of `x` to the class of its projection onto `F` along
`G`. -/
@[simp]
theorem subquotientProjection_mk (h : IsCompl F G) (x : G') :
    subquotientProjection (F' := F') (G' := G') h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (F.projectionOnto G h x) := by
  rw [subquotientProjection, Subquotient.map_mk]
  exact congrArg _ (Subtype.ext (coe_projectionOnto_apply h _).symm)

/-- For `F' ≤ F` and `G ≤ G'`, `subquotientProjection` is injective if and only if
`Disjoint F' G'`. -/
theorem injective_subquotientProjection_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Injective (subquotientProjection (F' := F') (G' := G') h) ↔ Disjoint F' G' := by
  rw [subquotientProjection, Subquotient.map_injective_iff, disjoint_def]
  refine ⟨fun H x hxF' hxG' ↦ ?_, fun H x hx ↦ ?_⟩
  · refine disjoint_def.mp h.disjoint x (hF hxF') (H (mem_inf.mpr ⟨hxG', ?_⟩))
    rwa [mem_comap, projection_apply_of_mem_left h (hF hxF')]
  · -- The projection of `x` lies in `F'` and in `G'`, so it vanishes and `x ∈ G`.
    obtain ⟨hxG', hxF'⟩ := mem_inf.mp hx
    exact (projection_apply_eq_zero_iff h).mp
      (H _ (mem_comap.mp hxF') (projection_mem_of_le h hG hxG'))

/-- For `F' ≤ F` and `G ≤ G'`, `subquotientProjection` is surjective if and only if
`Codisjoint F' G'`. -/
theorem surjective_subquotientProjection_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Surjective (subquotientProjection (F' := F') (G' := G') h) ↔ Codisjoint F' G' := by
  rw [subquotientProjection, Subquotient.map_surjective_iff]
  refine ⟨fun H ↦ ?_, fun H y hy ↦ ?_⟩
  · -- `F' ⊔ G'` contains `G`, and it contains `F` since the projection of `G'` lies in `G'`.
    have hle : G'.map (F.projection G h) ≤ G' :=
      map_le_iff_le_comap.mpr fun _ hx ↦ projection_mem_of_le h hG hx
    have hF'G' : F ≤ F' ⊔ G' := H.trans (sup_le (hle.trans le_sup_right) le_sup_left)
    exact codisjoint_iff_le_sup.mpr (h.sup_eq_top.ge.trans (sup_le hF'G' (hG.trans le_sup_right)))
  · -- Write `y = a + b` with `a ∈ F'` and `b ∈ G'`, and project.
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (H.eq_top.ge (mem_top (x := y)))
    rw [← projection_apply_of_mem_left h hy, map_add, projection_apply_of_mem_left h (hF ha),
      add_comm]
    exact add_mem_sup (mem_map_of_mem hb) ha

/-- **Higher transversality criterion** (Katz, Proposition 2.3.4.2.2). For `F' ≤ F`, `G ≤ G'`,
and `IsCompl F G`, the induced map `G' ⧸ G → F ⧸ F'` is bijective if and only if
`IsCompl F' G'`. -/
theorem bijective_subquotientProjection_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Bijective (subquotientProjection (F' := F') (G' := G') h) ↔ IsCompl F' G' := by
  rw [Function.Bijective, injective_subquotientProjection_iff hF hG h,
    surjective_subquotientProjection_iff hF hG h, isCompl_iff]

end Higher

end Submodule
