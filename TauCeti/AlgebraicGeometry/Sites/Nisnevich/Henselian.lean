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
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# The small Nisnevich site of a henselian local spectrum

A Nisnevich covering of the identity neighbourhood has a point with the same residue field
above the closed point. Henselian lifting extends that point to a section, making the site local.

## References

* Morel and Voevodsky, *A¹-homotopy theory of schemes*, §3.1, for Nisnevich coverings.
* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI), for henselian lifting.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace CommRingCat

variable (R : CommRingCat.{u}) [HenselianLocalRing R]

private theorem eq_top_of_mem_id_cover
    {T : Sieve (Scheme.Etale.mk (𝟙 (Spec R)))}
    (hT : T ∈ (Spec R).smallNisnevichTopology (Scheme.Etale.mk (𝟙 (Spec R)))) :
    T = ⊤ := by
  obtain ⟨I, U, a, ha, hle⟩ := Scheme.mem_smallNisnevichTopology_iff.mp hT
  obtain ⟨i, x, hx, hi⟩ := ha.exists_isIso (closedPoint R)
  let f : (U i).left ⟶ Spec R := (a i).left
  have hx' : f x = closedPoint R := hx
  have : IsIso (f.residueFieldMap x) := hi
  let e : (Spec R).residueField (closedPoint R) ≅ (U i).left.residueField x :=
    ((Spec R).residueFieldCongr hx').symm ≪≫ asIso (f.residueFieldMap x)
  let s := (TauCeti.specLocalResidueFieldIso R).hom ≫ Spec.map e.inv ≫
    (U i).left.fromSpecResidueField x
  have hs : s ≫ f = localClosedPoint R := by
    dsimp only [s]
    rw [Category.assoc, Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField x,
      ← Spec.map_comp_assoc]
    have he : f.residueFieldMap x ≫ e.inv =
        ((Spec R).residueFieldCongr hx').hom := by
      simp [e]
    rw [he, localClosedPoint_eq_spec_map_algebraMap]
    exact (congrArg ((TauCeti.specLocalResidueFieldIso R).hom ≫ ·)
      (Scheme.residueFieldCongr_fromSpecResidueField hx')).trans
        (TauCeti.specLocalResidueFieldIso_hom_fromSpecResidueField R)
  have : Etale f := ha.etale i
  obtain ⟨g, hg, _⟩ := R.existsUnique_lift_localClosedPoint f s hs
  have hw : f ≫ 𝟙 (Spec R) = (U i).hom := MorphismProperty.Over.w (a i)
  have hf : f = (U i).hom := (Category.comp_id f).symm.trans hw
  let b : Scheme.Etale.mk (𝟙 (Spec R)) ⟶ U i :=
    MorphismProperty.Over.homMk g ((congrArg (g ≫ ·) hf.symm).trans hg.1)
  have hb : b ≫ a i = 𝟙 _ := MorphismProperty.Over.Hom.ext hg.1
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
    R.eq_top_of_mem_id_cover ((Spec R).smallNisnevichTopology.pullback_stable e.hom hT)
  have hm := (T.mem_iff_pullback_eq_top e.hom).mpr he
  exact Sieve.id_mem_iff_eq_top.mp (by simpa using T.downward_closed hm e.inv)

/-- The only covering sieve on the identity neighbourhood of a henselian local spectrum
is the maximal sieve. -/
theorem eq_top_of_mem_smallNisnevichTopology
    {T : Sieve (Scheme.Etale.mk (𝟙 (Spec R)))}
    (hT : T ∈ (Spec R).smallNisnevichTopology (Scheme.Etale.mk (𝟙 (Spec R)))) :
    T = ⊤ := by
  let e := terminalIsTerminal.uniqueUpToIso (Scheme.Etale.mkIdTerminal (Spec R))
  have hm := GrothendieckTopology.IsLocalSite.from_terminal_mem_of_mem _ e.hom hT
  exact Sieve.id_mem_iff_eq_top.mp (by simpa using T.downward_closed hm e.inv)

end CommRingCat
