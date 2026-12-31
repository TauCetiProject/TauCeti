/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.DiagonalTorus
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character

/-!
# The Weyl group of a weight Levi of `GL_N`

Let `w : Fin N → ℤ` be a weight and let `M ⊆ GL_N` be its weight Levi, the subgroup scheme of the
invertible matrices whose entry `(i, j)` vanishes when `w i ≠ w j`. It contains the diagonal torus
`T`. Over a base ring with connected spectrum, for example a domain, the Weyl group of `T` in `M`
consists of the relabellings of the coordinates along the permutations preserving `w`, those in
`TauCeti.fiberSubgroup w`
(`TauCeti.GeneralLinear.mem_weylGroup_weightLeviDiagonalCoordinateMap_iff`). So it is the product of
the symmetric groups of the blocks `w ⁻¹ {k}`, and the Weyl-invariant functions on `T` are the
Laurent polynomials symmetric in the variables of each block
(`TauCeti.GeneralLinear.mem_weylInvariants_weightLeviDiagonalCoordinateMap_iff`).

A rational point of `M` normalizing `T` acts on `T` along a permutation `σ` for which its matrix has
nonzero entries in the positions `(i, σ i)`; these positions lie in the blocks, so `σ` preserves
`w`. Conversely the permutation matrix of a permutation preserving `w` lies in `M`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 19.7 and §21.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§1.4, 1.8.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {N : ℕ} (w : Fin N → ℤ)

/-- Restriction from `GL_N` to the diagonal torus factors through the weight Levi. -/
theorem weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient :
    (weightLeviDiagonalCoordinateMap R w).hom.comp
        (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
          (weightLeviDefiningHopfIdeal R w)).hom =
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom := by
  rw [← CommHopfAlgCat.hom_comp, weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap]

/-- **The diagonal torus is a closed subgroup of every weight Levi.** -/
theorem weightLeviDiagonalCoordinateMap_surjective :
    Function.Surjective (weightLeviDiagonalCoordinateMap R w).hom := by
  refine Function.Surjective.of_comp (g := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
    (weightLeviDefiningHopfIdeal R w)).hom) ?_
  rw [← BialgHom.coe_comp, weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient]
  exact diagonalTorusCoordinateMap_surjective R N

variable [ConnectedSpace (PrimeSpectrum R)]

/-- Over a connected base, **the Weyl group of the diagonal torus in the weight Levi of `w` consists
of the coordinate relabellings along the permutations preserving `w`.** -/
theorem mem_weylGroup_weightLeviDiagonalCoordinateMap_iff
    {v : MulAut (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))} :
    v ∈ BialgHom.weylGroup (weightLeviDiagonalCoordinateMap R w).hom
        (weightLeviDiagonalCoordinateMap_surjective w) ↔
      ∃ σ ∈ fiberSubgroup w,
        SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ) = v := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  rw [BialgHom.mem_weylGroup_iff_exists_mapDomain_conjugatesBy _ _
    (CommHopfAlgCat.mkQuotient_surjective (coordinateHopfAlgebra R N)
      (weightLeviDefiningHopfIdeal R w)), weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨σ, hσ, hent⟩ := exists_characterRelabel_eq_and_apply_ne_zero_of_conjugatesBy hg
    refine ⟨σ, mem_fiberSubgroup.mpr fun i ↦ ?_, hσ⟩
    by_contra hi
    refine hent i ((mem_weightLeviDefiningPointsSubgroup_iff_apply_eq_zero R w _).mp ?_ i (σ i)
      (Ne.symm hi))
    rw [← SetLike.mem_coe, ← CommHopfAlgCat.range_mapDomain_mkQuotient]
    exact Set.mem_range_self g
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨g, hg⟩ : ((pointsMulEquiv (R := R) (A := R) N).symm (permutationGL σ))⁻¹ ∈
        Set.range (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
          (weightLeviDefiningHopfIdeal R w)).hom.mapDomain := by
      rw [CommHopfAlgCat.range_mapDomain_mkQuotient, SetLike.mem_coe, inv_mem_iff,
        mem_weightLeviDefiningPointsSubgroup_iff_apply_eq_zero]
      rw [MulEquiv.apply_symm_apply, ← mem_leviSubgroup]
      exact permutationGL_mem_leviSubgroup (mem_fiberSubgroup.mp hσ)
    refine ⟨g, ?_⟩
    rw [hg]
    exact BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mpr
      (diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_permutationGL σ)

/-- Over a connected base, **the Weyl-invariant functions on the diagonal torus of a weight Levi are
the Laurent polynomials symmetric in each block of variables**: those fixed by the relabelling of
the characters along every permutation of the coordinates preserving the weight `w`. -/
theorem mem_weylInvariants_weightLeviDiagonalCoordinateMap_iff
    {p : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))} :
    p ∈ BialgHom.weylInvariants (weightLeviDiagonalCoordinateMap R w).hom
        (weightLeviDiagonalCoordinateMap_surjective w) ↔
      ∀ σ ∈ fiberSubgroup w, MonoidAlgebra.domCongr R R
        (SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ)) p = p := by
  rw [BialgHom.mem_weylInvariants_iff]
  refine ⟨fun h σ hσ ↦ h _ ((mem_weylGroup_weightLeviDiagonalCoordinateMap_iff w).mpr
    ⟨σ, hσ, rfl⟩), fun h v hv ↦ ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := (mem_weylGroup_weightLeviDiagonalCoordinateMap_iff w).mp hv
  exact h σ hσ

end TauCeti.GeneralLinear
