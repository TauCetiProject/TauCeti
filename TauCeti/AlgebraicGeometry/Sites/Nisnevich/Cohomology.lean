/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Affine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution

/-!
# Small Nisnevich cohomology of henselian local spectra

A covering sieve at the terminal neighbourhood of a henselian local spectrum contains the identity:
the defining Nisnevich point above the closed point supplies a residue-field point, and henselian
lifting supplies a section through it. Local effacement then makes every positive cohomology class
zero, in particular over the spectrum of a field.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing

universe u

namespace CommRingCat

variable (R : CommRingCat.{u}) [HenselianLocalRing R]

/-- The only covering sieve on the terminal object of the small Nisnevich site of a henselian
local spectrum is the maximal sieve. -/
theorem eq_top_of_mem_smallNisnevichTopology
    {T : Sieve (Scheme.Etale.mk (𝟙 (Spec R)))}
    (hT : T ∈ (Spec R).smallNisnevichTopology (Scheme.Etale.mk (𝟙 (Spec R)))) :
    T = ⊤ := by
  obtain ⟨I, U, a, ha, hle⟩ := Scheme.mem_smallNisnevichTopology_iff.mp hT
  obtain ⟨i, x, hx, hi⟩ := ha.exists_isIso (closedPoint R)
  let f : (U i).left ⟶ Spec R := (a i).left
  have hx' : f x = closedPoint R := hx
  have : IsIso (f.residueFieldMap x) := hi
  let e : (Spec R).residueField (closedPoint R) ≅ (U i).left.residueField x :=
    (eqToIso (congrArg (Spec R).residueField hx')).symm ≪≫ asIso (f.residueFieldMap x)
  let s := (TauCeti.specLocalResidueFieldIso R).hom ≫ Spec.map e.inv ≫
    (U i).left.fromSpecResidueField x
  have htransport (z z' : Spec R) (h : z = z') :
      Spec.map (eqToHom (congrArg (Spec R).residueField h)) ≫ (Spec R).fromSpecResidueField z =
        (Spec R).fromSpecResidueField z' := by
    subst z'
    simp
  have hs : s ≫ f = localClosedPoint R := by
    dsimp only [s]
    rw [Category.assoc, Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField x,
      ← Spec.map_comp_assoc]
    have he : f.residueFieldMap x ≫ e.inv =
        eqToHom (congrArg (Spec R).residueField hx') := by
      simp [e]
    rw [he, localClosedPoint_def]
    exact (congrArg ((TauCeti.specLocalResidueFieldIso R).hom ≫ ·)
      (htransport _ _ hx')).trans (TauCeti.specLocalResidueFieldIso_hom_fromSpecResidueField R)
  have : Etale f := ha.etale i
  obtain ⟨g, hg, _⟩ := R.existsUnique_lift_localClosedPoint f s hs
  have hw : f ≫ 𝟙 (Spec R) = (U i).hom := MorphismProperty.Over.w (a i)
  have hf : f = (U i).hom := (Category.comp_id f).symm.trans hw
  let b : Scheme.Etale.mk (𝟙 (Spec R)) ⟶ U i :=
    MorphismProperty.Over.homMk g ((congrArg (g ≫ ·) hf.symm).trans hg.1)
  have hb : b ≫ a i = 𝟙 _ := MorphismProperty.Over.Hom.ext hg.1
  apply Sieve.id_mem_iff_eq_top.mp
  exact hle _ (by rw [← hb]; exact Sieve.downward_closed _ (Sieve.ofArrows_mk U a i) b)

/-- Every abelian sheaf on the small Nisnevich site of a henselian local spectrum has zero
cohomology in each positive degree. -/
theorem smallNisnevich_H_succ_subsingleton
    (F : Sheaf (Spec R).smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (Sheaf.H F (n + 1)) := by
  let U := Scheme.Etale.mk (𝟙 (Spec R))
  let q := F.cohomologyPresheaf (n + 1)
  have h : Subsingleton (q.obj (op U)) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hT := R.eq_top_of_mem_smallNisnevichTopology
      ((injectiveResolution F).cohomologyPresheaf_equalizerSieve_zero_mem n x)
    have hx : Presheaf.equalizerSieve x 0 (𝟙 U) := by rw [hT]; trivial
    simpa using hx
  let e := (F.cohomologyPresheafObjIsoH (n + 1)
    (Scheme.Etale.mkIdTerminal (Spec R))).addCommGroupIsoToAddEquiv
  exact ⟨fun x y ↦ e.symm.injective (h.elim _ _)⟩

end CommRingCat
