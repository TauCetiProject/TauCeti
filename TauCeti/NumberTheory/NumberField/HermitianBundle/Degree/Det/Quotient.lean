/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Quotient

/-!
# The degree along a saturated sub-bundle

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K` and `F ⊂ E` a saturated submodule
(`E ⧸ F` torsion-free), with the restricted metric on `F` and the quotient metric on `E ⧸ F`.
The Arakelov degree of a bundle is the degree of its determinant line
(`TauCeti.HermitianBundle.degree`), so the isometry `det F ⊗ det (Ē ⧸ F) ≅ det Ē`
(`TauCeti.HermitianBundle.isometryEquivDetQuotient`) and additivity of the degree on tensor
products of lines give `deg^(Ē) = deg^(F) + deg^(Ē ⧸ F)`
(`TauCeti.HermitianBundle.degree_eq_add`), the additivity of the Arakelov degree on the exact
sequence `0 → F → Ē → Ē ⧸ F → 0`.

## Main results

* `TauCeti.HermitianBundle.degree_eq_add`: `deg^(Ē) = deg^(F) + deg^(Ē ⧸ F)`.
* `TauCeti.HermitianBundle.normalizedDegree_eq_add`: the same for the normalized degree.
* `TauCeti.HermitianBundle.degree_ofSubmodule_submoduleOf`,
  `TauCeti.HermitianBundle.normalizedDegree_ofSubmodule_submoduleOf`,
  `TauCeti.HermitianBundle.normalizedSlope_ofSubmodule_submoduleOf`: the degree of `G ⊓ F` as a
  sub-bundle of the sub-bundle on `F`, and the same for the normalized degree and the normalized
  slope.
* `TauCeti.HermitianBundle.degree_ofSubmodule_map_mkQ`,
  `TauCeti.HermitianBundle.normalizedDegree_ofSubmodule_map_mkQ`: for `F ≤ G` with `F` saturated,
  the degree of the image of `G` in `Ē ⧸ F` is `deg^(G) - deg^(F)`, and the same for the normalized
  degree.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)
  (F : Submodule (𝓞 K) Ē) [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)]

/-- **Additivity of the degree along a saturated sub-bundle**: for the exact sequence
`0 → F → Ē → Ē ⧸ F → 0` with the restricted and quotient metrics,
`deg^(Ē) = deg^(F) + deg^(Ē ⧸ F)`. -/
theorem degree_eq_add : Ē.degree = (Ē.ofSubmodule F).degree + (Ē.quotient F).degree := by
  rw [degree_def (Ē.ofSubmodule F), degree_def (Ē.quotient F), ← HermitianMetric.lineDegree_tmul]
  exact Ē.degree_eq_lineDegree_of_isometryEquiv (Ē.isometryEquivDetQuotient F).symm

/-- **Additivity of the normalized degree along a saturated sub-bundle**. -/
theorem normalizedDegree_eq_add :
    Ē.normalizedDegree = (Ē.ofSubmodule F).normalizedDegree + (Ē.quotient F).normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def, normalizedDegree_def, Ē.degree_eq_add F, add_div]

omit [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)] in
/-- For submodules `F` and `G` of `Ē`, the submodule `G ⊓ F` has the same degree as a sub-bundle of
the sub-bundle on `F` and as a sub-bundle of `Ē`. -/
@[simp]
theorem degree_ofSubmodule_submoduleOf (G : Submodule (𝓞 K) Ē) :
    ((Ē.ofSubmodule F).ofSubmodule (G.submoduleOf F)).degree =
      (Ē.ofSubmodule (G ⊓ F)).degree := by
  rw [(Ē.isometryEquivOfSubmoduleMap F (G.submoduleOf F)).degree_eq,
    Submodule.map_subtype_submoduleOf]

omit [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)] in
/-- For submodules `F` and `G` of `Ē`, the submodule `G ⊓ F` has the same normalized degree as a
sub-bundle of the sub-bundle on `F` and as a sub-bundle of `Ē`. -/
@[simp]
theorem normalizedDegree_ofSubmodule_submoduleOf (G : Submodule (𝓞 K) Ē) :
    ((Ē.ofSubmodule F).ofSubmodule (G.submoduleOf F)).normalizedDegree =
      (Ē.ofSubmodule (G ⊓ F)).normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def, degree_ofSubmodule_submoduleOf]

omit [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)] in
/-- For submodules `F` and `G` of `Ē`, the submodule `G ⊓ F` has the same normalized slope as a
sub-bundle of the sub-bundle on `F` and as a sub-bundle of `Ē`. -/
@[simp]
theorem normalizedSlope_ofSubmodule_submoduleOf (G : Submodule (𝓞 K) Ē) :
    ((Ē.ofSubmodule F).ofSubmodule (G.submoduleOf F)).normalizedSlope =
      (Ē.ofSubmodule (G ⊓ F)).normalizedSlope := by
  rw [normalizedSlope_def, normalizedSlope_def, normalizedDegree_ofSubmodule_submoduleOf,
    rank_ofSubmodule_submoduleOf]

/-- The sub-bundle on the zero submodule has degree zero. -/
@[simp]
theorem degree_ofSubmodule_bot : (Ē.ofSubmodule ⊥).degree = 0 :=
  degree_eq_zero_of_rank_eq_zero _ (Ē.rank_ofSubmodule_eq_zero.2 rfl)

/-- The sub-bundle on all of `Ē` has the degree of `Ē`. -/
@[simp]
theorem degree_ofSubmodule_top : (Ē.ofSubmodule ⊤).degree = Ē.degree :=
  Ē.isometryEquivOfSubmoduleTop.degree_eq

/-- The sub-bundle on the zero submodule has normalized degree zero. -/
@[simp]
theorem normalizedDegree_ofSubmodule_bot : (Ē.ofSubmodule ⊥).normalizedDegree = 0 := by
  rw [normalizedDegree_def, degree_ofSubmodule_bot, zero_div]

/-- The sub-bundle on all of `Ē` has the normalized degree of `Ē`. -/
@[simp]
theorem normalizedDegree_ofSubmodule_top :
    (Ē.ofSubmodule ⊤).normalizedDegree = Ē.normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def, degree_ofSubmodule_top]

variable {F} {G : Submodule (𝓞 K) Ē}

/-- **The degree of a sub-bundle of a quotient**: for submodules `F ≤ G` of `Ē` with `F` saturated,
the image of `G` in `Ē ⧸ F`, as a sub-bundle of the quotient bundle, has degree
`deg^(G) - deg^(F)`. -/
theorem degree_ofSubmodule_map_mkQ (hFG : F ≤ G) :
    ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).degree =
      (Ē.ofSubmodule G).degree - (Ē.ofSubmodule F).degree := by
  have hG := (Ē.ofSubmodule G).degree_eq_add (F.submoduleOf G)
  rw [degree_ofSubmodule_submoduleOf, inf_eq_left.2 hFG] at hG
  exact (Ē.isometryEquivQuotientSubmoduleOf hFG).degree_eq.symm.trans (eq_sub_of_add_eq' hG.symm)

/-- **The normalized degree of a sub-bundle of a quotient**: for submodules `F ≤ G` of `Ē` with `F`
saturated, it is the normalized degree of `G` minus that of `F`. -/
theorem normalizedDegree_ofSubmodule_map_mkQ (hFG : F ≤ G) :
    ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).normalizedDegree =
      (Ē.ofSubmodule G).normalizedDegree - (Ē.ofSubmodule F).normalizedDegree := by
  simp only [normalizedDegree_def, Ē.degree_ofSubmodule_map_mkQ hFG, sub_div]

end TauCeti.HermitianBundle
