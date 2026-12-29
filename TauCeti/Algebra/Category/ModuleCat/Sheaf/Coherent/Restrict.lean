/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import Mathlib.Geometry.RingedSpace.Stalks
import TauCeti.LinearAlgebra.Finsupp.LinearCombination.Ker

/-!
# Restriction of coherent sheaves of rings

The restriction of a coherent sheaf of commutative rings to an open subspace is coherent
(`TauCeti.SheafOfModules.isCoherentRing_sheafPullback`). Coherence is a condition on the relations
between germs of sections, and the stalks of the restriction are those of the original sheaf.
-/

public section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

variable {X Y : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)

/-- The restriction of a coherent sheaf of rings to an open subspace is coherent. -/
instance isCoherentRing_sheafPullback [R.IsCoherentRing] :
    ((hj.sheafPullback CommRingCat).obj R).IsCoherentRing where
  isFinitelySpannedNear_fin V n s y hy := by
    let R' := (hj.sheafPullback CommRingCat).obj R
    -- generators `r` of the relations between the germs of `s`, over a neighbourhood `W` of `j y`
    obtain ⟨W, hWV, hyW, m, r, hr⟩ := isFinitelySpannedNear_iff.1
      (isFinitelySpannedNear_germRelations (M := unit (ringCatSheaf R)) s
        (x := j y) (U := hj.functor.obj V) ⟨y, hy, rfl⟩)
    let W' : Opens Y := (Opens.map j).obj W
    let i : hj.functor.obj W' ⟶ W := hj.isOpenMap.adjunction.counit.app W
    have hWV' : W' ≤ V := fun z hz ↦ by
      obtain ⟨z', hz', h⟩ := hWV hz
      exact hj.injective h ▸ hz'
    -- their restrictions to `j⁻¹ W` generate the relations over `Y`: the stalks of `R'` are those
    -- of `R`, and an isomorphism of rings is flat
    refine .of_span hWV' hyW (fun k l ↦ R.obj.map i.op (r k l)) fun z hz ↦ ?_
    let e : TopCat.Presheaf.stalk R'.obj z ≅ TopCat.Presheaf.stalk R.obj (j z) :=
      (AlgebraicGeometry.PresheafedSpace.mk X R.obj).restrictStalkIso hj z
    let : Algebra ↑(TopCat.Presheaf.stalk R.obj (j z)) ↑(TopCat.Presheaf.stalk R'.obj z) :=
      e.inv.hom.toAlgebra
    have : Module.Flat ↑(TopCat.Presheaf.stalk R.obj (j z)) ↑(TopCat.Presheaf.stalk R'.obj z) :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
    have he {U : Opens Y} (hzU : z ∈ U) (t : R'.obj.obj (op U)) :
        algebraMap ↑(TopCat.Presheaf.stalk R.obj (j z)) ↑(TopCat.Presheaf.stalk R'.obj z)
          (TopCat.Presheaf.germ R.obj (hj.functor.obj U) (j z) ⟨z, hzU, rfl⟩ t) =
            TopCat.Presheaf.germ R'.obj U z hzU t :=
      (AlgebraicGeometry.PresheafedSpace.mk X R.obj).restrictStalkIso_inv_eq_germ_apply hj U z hzU t
    have h := Fintype.span_algebraMap_eq_ker_linearCombination
      (B := ↑(TopCat.Presheaf.stalk R'.obj z))
      ((hr (j z) hz).trans (germRelations_unit (R := R) s ⟨z, hWV' hz, rfl⟩))
    refine Eq.trans ?_ (h.trans (.trans ?_ (germRelations_unit (R := R') s (hWV' hz)).symm))
    · refine congrArg (fun v ↦ Submodule.span _ (Set.range v)) (funext₂ fun k l ↦ ?_)
      exact (he hz _).symm.trans
        (congrArg _ (TopCat.Presheaf.germ_res_apply R.obj i (j z) _ (r k l)))
    · exact congrArg (fun v ↦ LinearMap.ker (Fintype.linearCombination _ v))
        (funext fun l ↦ he (hWV' hz) (s l))

end TauCeti.SheafOfModules
