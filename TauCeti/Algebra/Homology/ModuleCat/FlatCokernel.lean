/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
import TauCeti.LinearAlgebra.TensorProduct.Homology
import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology with a flat outgoing cokernel

If the target and cokernel of the differential out of a degree are flat, homology in that
degree commutes with extension of scalars. If the source is also flat and the preceding
differential vanishes, the homology is flat.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)
  {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
  [Module.Flat R (K.X k)] [Module.Flat R (K.X k ⧸ LinearMap.range (K.d j k).hom)]

include hi hk

/-- Homology commutes with every extension of scalars when the target and cokernel of its
outgoing differential are flat. -/
theorem nonempty_linearEquiv_tensor_homology_of_flat_quotient_range
    (S : Type u) [CommRing S] [Algebra R S] :
    Nonempty (S ⊗[R] K.homology j ≃ₗ[S]
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).homology j) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology hi hk
  obtain ⟨e'⟩ := K.nonempty_linearEquiv_homology_extendScalars S hi hk
  exact ⟨LinearEquiv.baseChange R S _ _ e ≪≫ₗ LinearEquiv.ofBijective _
    (LinearMap.homologyBaseChange_bijective S K.hom_d_comp_hom_d) ≪≫ₗ e'.symm⟩

/-- Homology is flat when its incoming differential vanishes and the source, target and
cokernel of its outgoing differential are flat. -/
theorem flat_homology_of_flat_quotient_range (hd : K.d i j = 0) [Module.Flat R (K.X j)] :
    Module.Flat R (K.homology j) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology hi hk
  have := (LinearMap.range (K.d j k).hom).flat_of_flat_quotient
  have : Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom) :=
    Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp [hd]))
  have := LinearMap.flat_homology (K.hom_d_comp_hom_d (i := i) (j := j) (k := k))
  exact Module.Flat.of_linearEquiv e

end HomologicalComplex
