/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.PGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Block
import TauCeti.RingTheory.Ideal.Quotient.Radical

/-!
# Reductions of the upper-unitriangular congruence subgroups are `p`-groups

Let `J` be an ideal of a commutative ring `R` whose radical contains the natural number `p`, and let
`I` be an ideal contained in this radical. Then the image in `GL_m(R ⧸ J)` of the matrices which are
upper unitriangular modulo `I` is a `p`-group. For example, `R` may be a local ring with residue
field of characteristic `p`, `I` its maximal ideal and `J` a power of `I`.

## Main result

* `TauCeti.isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup`
-/

public section

namespace TauCeti

open Matrix

/-- If the ideal `I` and the natural number `p` lie in the radical of the ideal `J`, then the image
in `GL_m(R ⧸ J)` of the upper-unitriangular congruence subgroup modulo `I` is a `p`-group. -/
theorem isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup {m R : Type*} [Fintype m]
    [LinearOrder m] [CommRing R] {I J : Ideal R} {p : ℕ} (hIJ : I ≤ J.radical)
    (hp : (p : R) ∈ J.radical) :
    IsPGroup p ((upperUnitriangularCongruenceSubgroup m I).map
      (GeneralLinearGroup.map (Ideal.Quotient.mk J))) := by
  have hker : IsPGroup p
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.factor J.le_radical)).ker := by
    have h := (Ideal.Quotient.factor_ker_radical J).le
    refine GeneralLinearGroup.isPGroup_ker_map _ h (mem_nilradical.1 (h ?_))
    rw [RingHom.mem_ker, map_natCast, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hU : IsPGroup p (upperUnitriangularGroup m (R ⧸ J.radical)) := by
    rw [upperUnitriangularGroup_eq_unitriangularSubgroup_id]
    refine isPGroup_unitriangularSubgroup _ ?_
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem.2 hp]
    exact .zero
  refine (hU.comap_of_ker_isPGroup _ hker).to_le (Subgroup.map_le_iff_le_comap.2 fun g hg ↦ ?_)
  rw [Subgroup.mem_comap, Subgroup.mem_comap, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    Ideal.Quotient.factor_comp_mk, map_mem_upperUnitriangularGroup_iff]
  exact upperUnitriangularCongruenceSubgroup_mono hIJ hg

end TauCeti
