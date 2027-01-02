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
field of characteristic `p`, `I` its maximal ideal and `J` a power of `I`. If `GL_m(R)` acts
transitively on a set and a point is fixed by the principal congruence subgroup of level `J`, then
the permutations which come from these matrices form a `p`-group, too.

## Main results

* `TauCeti.isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup`: the image in
  `GL_m(R ⧸ J)`.
* `TauCeti.isPGroup_map_toPermHom_upperUnitriangularCongruenceSubgroup`: the image in the
  permutations of a transitive `GL_m(R)`-set.
-/

public section

namespace TauCeti

open Matrix MulAction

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

/-- Let `GL_m(R)` act transitively on `X`, and let a point `x₀` be fixed by the principal congruence
subgroup of level `J`. This subgroup is normal, so it acts trivially on `X`. If the ideal `I` and
the natural number `p` lie in the radical of `J`, then the permutations of `X` which come from the
upper-unitriangular congruence subgroup modulo `I` form a `p`-group. -/
theorem isPGroup_map_toPermHom_upperUnitriangularCongruenceSubgroup {m R X : Type*} [Fintype m]
    [LinearOrder m] [CommRing R] [MulAction (GL m R) X] [IsPretransitive (GL m R) X] {I J : Ideal R}
    {p : ℕ} (hIJ : I ≤ J.radical) (hp : (p : R) ∈ J.radical) {x₀ : X}
    (hx₀ : ∀ g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker, g • x₀ = x₀) :
    IsPGroup p ((upperUnitriangularCongruenceSubgroup m I).map (toPermHom (GL m R) X)) := by
  rintro ⟨_, g, hg, rfl⟩
  obtain ⟨e, he⟩ := isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup hIJ hp
    ⟨_, Subgroup.mem_map_of_mem _ hg⟩
  refine ⟨e, Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
  have hker : g ^ p ^ e ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker := by
    simpa [MonoidHom.mem_ker, Subtype.ext_iff] using he
  obtain ⟨h, rfl⟩ := exists_smul_eq (GL m R) x₀ x
  have key := hx₀ _ ((MonoidHom.normal_ker _).conj_mem _ hker h⁻¹)
  rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at key
  rw [Subgroup.coe_pow, ← map_pow]
  simpa using key

end TauCeti
