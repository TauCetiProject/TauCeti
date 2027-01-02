/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.BaseChange
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Base change of central isogenies of group schemes

This file proves that central kernels of group-scheme morphisms remain central after arbitrary
base change. Consequently, central isogenies over a commutative ring remain so after base change
along a morphism between affine bases. For a commutative source, the base-changed isogeny is central
without any centrality hypothesis. The group-scheme base change is the pullback functor on the over
category, lifted to group objects.

## Main declarations

* `TauCeti.GroupScheme.HasCentralKernel.baseChange`: central kernels remain central after arbitrary
  base change.
* `TauCeti.GroupScheme.IsCentralIsogeny.baseChange`: central isogenies remain central after base
  change.
* `TauCeti.GroupScheme.IsIsogeny.baseChange_isCentral_of_isCommMonObj`: the base change of an
  isogeny from a commutative source is a central isogeny.

## References

* J. S. Milne, *Algebraic Groups* (2017), §18.a.

The base-change argument follows
`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.baseChange`.
-/

public section

open scoped CategoryTheory.Obj

open CategoryTheory
open scoped CategoryTheory.MonObj
namespace TauCeti.GroupScheme

open AlgebraicGeometry

universe u

section BaseChange

variable {X Y : Scheme.{u}} {G H : Grp (Over X)}

/-- Arbitrary base change preserves central kernels of group-scheme morphisms. -/
theorem HasCentralKernel.baseChange
    (s : Y ⟶ X) {f : G ⟶ H} (hf : HasCentralKernel f) :
    HasCentralKernel ((Over.pullback s).mapGrp.map f) := by
  rw [hasCentralKernel_iff_pointMap_ker_le_center]
  intro T p hp
  rw [Subgroup.mem_center_iff]
  intro q
  -- `p` and `q` are points of `((Over.pullback s).mapGrp.obj G).X`, which is
  -- `(Over.pullback s).obj G.X` with its induced group structure by definition
  -- (`Functor.mapGrp_obj_X`, `Functor.mapGrp_obj_grp_mul`).
  -- The type of `eG` names the first form, so that `map_mul` rewrites `q * p` and `p * q`.
  let eG : (T ⟶ ((Over.pullback s).mapGrp.obj G).X) ≃* ((Over.map s).obj T ⟶ G.X) :=
    ((Over.mapPullbackAdj s).homMulEquivOfMonObj T G.X).symm
  have hp₀ : pointMap ((Over.pullback s).mapGrp.map f) T p = 1 :=
    (MonoidHom.mem_ker).mp hp
  have hp' : pointMap f ((Over.map s).obj T) (eG p) = 1 := by
    rw [pointMap_apply, Functor.mapGrp_map_hom_hom] at hp₀
    rw [pointMap_apply]
    -- `homMulEquivOfMonObj_symm_apply` is about the second form, so `rw` does not evaluate `eG p`.
    -- The units for `H` in `hp₀` and in `comp_pullback_map_eq_one_iff` agree in the same way, by
    -- `Functor.mapGrp_obj_X` and `Functor.mapGrp_obj_grp_one`.
    exact (congrArg (· ≫ f.hom.hom)
      ((Over.mapPullbackAdj s).homMulEquivOfMonObj_symm_apply (P := G.X) p)).trans
        ((Over.comp_pullback_map_eq_one_iff s f.hom.hom p).mp hp₀)
  have hf' := (hasCentralKernel_iff_pointMap_ker_le_center f).mp hf
  have hc := Subgroup.mem_center_iff.mp
    (hf' ((Over.map s).obj T) ((MonoidHom.mem_ker).mpr hp')) (eG q)
  apply eG.injective
  simpa only [map_mul] using hc

end BaseChange

section Ring

variable {k L : Type u} [CommRing k] [CommRing L]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))}

/-- Base change along a morphism between spectra of commutative rings preserves central
isogenies. -/
theorem IsCentralIsogeny.baseChange
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) {f : G ⟶ H}
    (hf : IsCentralIsogeny f) :
    IsCentralIsogeny ((Over.pullback s).mapGrp.map f) := by
  rw [isCentralIsogeny_iff]
  have hi := hf.isIsogeny.baseChange s
  exact ⟨hi.isFinite, hi.flat, hi.surjective, hf.hasCentralKernel.baseChange s⟩

/-- The base change of an isogeny from a commutative group scheme is a central isogeny. -/
theorem IsIsogeny.baseChange_isCentral_of_isCommMonObj
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) {f : G ⟶ H}
    (hf : IsIsogeny f) [IsCommMonObj G.X] :
    IsCentralIsogeny ((Over.pullback s).mapGrp.map f) := by
  let _ : IsCommMonObj ((Over.pullback s).mapGrp.obj G).X := by
    exact ((Over.pullback s).mapCommMon.obj (.mk G.X)).comm
  exact (hf.baseChange s).isCentral_of_isCommMonObj

end Ring

end TauCeti.GroupScheme
