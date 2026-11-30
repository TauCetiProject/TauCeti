/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.RingTheory.LocalRing.ExactFiber

/-!
# Cokernels of differentials with vanishing closed-fibre homology

For a complex over a local ring, vanishing of the closed fibre homology makes the incoming
cokernel free when the middle term is finite and the next term is flat.
-/

public section

open CategoryTheory Module TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] [IsLocalRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)
  {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)

include hi hk

/-- If the closed fibre of a complex has zero homology in degree `j`, the cokernel of the
differential into that degree is free, provided the term in degree `j` is finite and the term
in the next degree is flat. -/
theorem free_quotient_range_d_of_subsingleton_residueField_homology
    [Module.Finite R (K.X j)] [Module.Flat R (K.X k)]
    (h : Subsingleton ((((ModuleCat.extendScalars
      (algebraMap R (IsLocalRing.ResidueField R))).mapHomologicalComplex c).obj K).homology j)) :
    Module.Free R (K.X j ⧸ LinearMap.range (K.d i j).hom) := by
  let κ := IsLocalRing.ResidueField R
  let f := (K.d i j).hom
  let g := (K.d j k).hom
  let fκ := f.baseChange κ
  let gκ := g.baseChange κ
  have hcomp : g.comp f = 0 := K.hom_d_comp_hom_d
  have hcompκ : gκ.comp fκ = 0 := by
    rw [← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_zero]
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology_extendScalars κ hi hk
  have hsub : Subsingleton ((LinearMap.ker gκ).map (LinearMap.range fκ).mkQ) :=
    e.symm.injective.subsingleton
  have hbot : (LinearMap.ker gκ).map (LinearMap.range fκ).mkQ = ⊥ :=
    Submodule.eq_bot_of_subsingleton
  have he : Function.Exact fκ gκ := by
    rw [LinearMap.exact_iff]
    refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr hcompκ)
    simpa only [Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
      using hbot.le
  exact LinearMap.free_quotient_range_of_exact_lTensor_residueField f g hcomp
    (by simpa only [fκ, gκ, LinearMap.baseChange_eq_lTensor] using he)

end HomologicalComplex
