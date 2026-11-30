/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic

import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic

/-!
# The small Nisnevich site of a henselian local spectrum

A Nisnevich covering of the identity neighbourhood has a point with the same residue field
above the closed point. Henselian lifting, in the form of
`AlgebraicGeometry.Scheme.Hom.exists_lift_of_isIso_residueFieldMap`, extends that point to a
section, making the site local; the stalk at the closed point is identified with the ring through
Mathlib's `AlgebraicGeometry.stalkClosedPointIso` and `AlgebraicGeometry.Spec_stalkClosedPointIso`.
In particular every abelian sheaf on it, for instance on the small Nisnevich site of a field, has
zero cohomology in positive degrees, by the local-site instance
`CategoryTheory.Sheaf.subsingleton_H_succ_of_isLocalSite`. That instance needs more than this
module: `TauCeti.CategoryTheory.Sites.SheafCohomology.LocalSite` for the instance itself,
`TauCeti.AlgebraicGeometry.Sites.Nisnevich.Affine` for sheafification on the small Nisnevich
site, and `Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt` for `Ext`. The module
`TauCeti.Examples.AlgebraicGeometry.Sites.Nisnevich.Cohomology` imports all of them and checks the
henselian local and field cases.

## References

* Morel and Voevodsky, *A¹-homotopy theory of schemes*, §3.1, for Nisnevich coverings. Their
  §3.1, Proposition 1.8, bounds Nisnevich cohomological dimension by Krull dimension on the smooth
  Nisnevich site `(Sm/S)_Nis`; its dimension-zero case is the corresponding vanishing for a field
  on that big site, not on the small site treated here.
* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI), for henselian lifting.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace CommRingCat

variable (R : CommRingCat.{u}) [HenselianLocalRing R]

/-- The only covering sieve on the identity neighbourhood of a henselian local spectrum
is the maximal sieve. -/
theorem eq_top_of_mem_smallNisnevichTopology
    {T : Sieve (Scheme.Etale.mk (𝟙 (Spec R)))}
    (hT : T ∈ (Spec R).smallNisnevichTopology (Scheme.Etale.mk (𝟙 (Spec R)))) :
    T = ⊤ := by
  obtain ⟨I, U, a, ha, hle⟩ := Scheme.mem_smallNisnevichTopology_iff.mp hT
  obtain ⟨i, x, hx, hi⟩ := ha.exists_isIso (closedPoint R)
  let f : (U i).left ⟶ Spec R := (a i).left
  have : IsIso (f.residueFieldMap x) := hi
  have : Etale f := ha.etale i
  -- Identify the stalk at `f x`, the closed point, with `R` and lift the identity of `Spec R`.
  let φ := ((Spec R).presheaf.stalkCongr (.of_eq hx)).hom ≫ (stalkClosedPointIso R).hom
  have hφ : Spec.map φ ≫ (Spec R).fromSpecStalk (f x) = 𝟙 _ := by
    have h : Spec.map ((Spec R).presheaf.stalkCongr (.of_eq hx)).hom ≫
        (Spec R).fromSpecStalk (f x) = (Spec R).fromSpecStalk (closedPoint R) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hx.symm)
    rw [Spec.map_comp_assoc, h, ← Spec_stalkClosedPointIso, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id]
  obtain ⟨g, hg⟩ := f.exists_lift_of_isIso_residueFieldMap x φ
  replace hg : g ≫ f = 𝟙 _ := hg.trans hφ
  have hw : f ≫ 𝟙 (Spec R) = (U i).hom := MorphismProperty.Over.w (a i)
  have hf : f = (U i).hom := (Category.comp_id f).symm.trans hw
  let b : Scheme.Etale.mk (𝟙 (Spec R)) ⟶ U i :=
    MorphismProperty.Over.homMk g ((congrArg (g ≫ ·) hf.symm).trans hg)
  have hb : b ≫ a i = 𝟙 _ := MorphismProperty.Over.Hom.ext hg
  apply Sieve.id_mem_iff_eq_top.mp
  exact hle _ (by rw [← hb]; exact Sieve.downward_closed _ (Sieve.ofArrows_mk U a i) b)

/-- The small Nisnevich site of a henselian local spectrum is local. -/
instance isLocalSite_smallNisnevichTopology :
    (Spec R).smallNisnevichTopology.IsLocalSite := by
  let h := Scheme.Etale.mkIdTerminal (Spec R)
  let : HasTerminal (Spec R).Etale := h.hasTerminal
  refine { eq_top_of_mem := fun T hT ↦ ?_ }
  let e := h.uniqueUpToIso terminalIsTerminal
  have he : (T.pullback e.hom) = ⊤ :=
    R.eq_top_of_mem_smallNisnevichTopology
      ((Spec R).smallNisnevichTopology.pullback_stable e.hom hT)
  have hm := (T.mem_iff_pullback_eq_top e.hom).mpr he
  exact Sieve.id_mem_iff_eq_top.mp (by simpa using T.downward_closed hm e.inv)

end CommRingCat
