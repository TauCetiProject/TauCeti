/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.WhiteheadGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MonoidAlgebra.K1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1

/-!
# The Whitehead group of a torsion-free abelian group

The Whitehead group `Wh(T)` of a torsion-free abelian group `T` is trivial: every class of
`K₁(ℤ[T])` is that of a trivial unit `±t`. This is the corollary of the theorem of
Bass–Heller–Swan.

## Main results

* `TauCeti.subsingleton_whiteheadGroup_of_isMulTorsionFree`: `Wh(T) = 0` for a torsion-free abelian
  group `T`.
* `TauCeti.trivialUnitsSubgroup_eq_top_of_isMulTorsionFree`: `K₁(ℤ[T])` consists of the
  classes of the units `±t`.

## References

* H. Bass, A. Heller, R. G. Swan, *The Whitehead group of a polynomial extension*, Publ. Math.
  IHÉS 22 (1964), Corollaries on p. 63.
-/

public section

namespace TauCeti

universe v

/-- **`K₁(ℤ[T]) = {±t}`** for a torsion-free abelian group `T`: every class of `K₁(ℤ[T])` is the
class of a trivial unit. -/
theorem trivialUnitsSubgroup_eq_top_of_isMulTorsionFree
    (T : Type v) [CommGroup T] [IsMulTorsionFree T] :
    trivialUnitsSubgroup T = ⊤ := by
  rw [eq_top_iff, ←
    AlgebraicK1.range_map_sup_range_ofUnits_unitsSingle_eq_top
    (Module.hasFiniteFreeResolutions_of_isPrincipalIdealRing ℤ) T, sup_le_iff]
  constructor
  · rintro _ ⟨x, rfl⟩
    let e := AlgebraicK1.detEquiv (specialAlgebraicK1_eq_bot_of_euclideanDomain ℤ)
    obtain ⟨u, hu⟩ := e.symm.surjective x
    rw [AlgebraicK1.detEquiv_symm_apply] at hu
    rw [← hu, AlgebraicK1.map_ofUnits]
    have hs : Units.map (algebraMap ℤ (MonoidAlgebra ℤ T) : ℤ →* MonoidAlgebra ℤ T) u =
        MonoidAlgebra.unitsSingle (u, 1) := by
      apply Units.ext
      rw [Units.coe_map, MonoidAlgebra.coe_unitsSingle]
      simp only [MonoidHom.coe_ofClass, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self_apply, Units.val_one]
    rw [hs]
    exact ofUnits_unitsSingle_mem_trivialUnitsSubgroup _
  · rintro _ ⟨t, rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inr_apply]
    exact ofUnits_unitsSingle_mem_trivialUnitsSubgroup (1, t)

/-- **The Whitehead group of a torsion-free abelian group is trivial** (Bass–Heller–Swan). In
particular `Wh(ℤⁿ) = 0`. -/
instance subsingleton_whiteheadGroup_of_isMulTorsionFree (T : Type v) [CommGroup T]
    [IsMulTorsionFree T] : Subsingleton (WhiteheadGroup T) := by
  refine subsingleton_of_forall_eq 1 fun x => ?_
  obtain ⟨y, rfl⟩ := WhiteheadGroup.mk_surjective x
  rw [← MonoidHom.mem_ker, WhiteheadGroup.ker_mk, trivialUnitsSubgroup_eq_top_of_isMulTorsionFree]
  exact Subgroup.mem_top _

end TauCeti
