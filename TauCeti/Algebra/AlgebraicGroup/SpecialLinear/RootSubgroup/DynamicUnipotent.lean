/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Basic

/-!
# Root subgroups of `SLₙ` in dynamic unipotent subgroups

Let `l` be a cocharacter of `SLₙ` over a commutative ring which is `t ↦ diag(t ^ w₀, …, t ^ wₙ₋₁)`
as a cocharacter of `GLₙ`. Conjugation by `l(t)` multiplies the entry `(i, j)` of a matrix by
`t ^ (wᵢ - wⱼ)`. So the root subgroup `c ↦ 1 + c Eᵢⱼ` is contained in the dynamic unipotent subgroup
`U(l)` when `wⱼ < wᵢ`.

## Main results

* `TauCeti.SpecialLinear.rootSubgroupCoordinateMap_eq_zero_of_mem_unipotentDefiningHopfIdeal`: the
  functions in the defining ideal of `U(l)` vanish on the root subgroup of `(i, j)` if `wⱼ < wᵢ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

namespace TauCeti.SpecialLinear

universe u

variable {R : Type u} [CommRing R] {N : ℕ}

/-- **Root subgroups in dynamic unipotent subgroups of `SLₙ`.** Let `l` be a cocharacter of `SLₙ`
whose composite with the inclusion into `GLₙ` is `t ↦ diag(t ^ w₀, …, t ^ wₙ₋₁)`, and let `i ≠ j`
with `wⱼ < wᵢ`. The functions in the defining ideal of the dynamic unipotent subgroup of `l` vanish
on the root subgroup `c ↦ 1 + c Eᵢⱼ`. -/
theorem rootSubgroupCoordinateMap_eq_zero_of_mem_unipotentDefiningHopfIdeal
    {l : coordinateHopfAlgebra R N →ₐc[R] LaurentPolynomial R} {w : Fin N → ℤ}
    (hl : l.comp (coordinateMap R N).hom = GeneralLinear.weightCocharacter w) {i j : Fin N}
    (hij : i ≠ j) (hw : w j < w i) {h : coordinateHopfAlgebra R N}
    (hh : h ∈ l.unipotentDefiningHopfIdeal) :
    (rootSubgroupCoordinateMap (R := R) hij).hom h = 0 := by
  have hs : Function.Surjective (coordinateMap R N).hom := CommHopfAlgCat.mkQuotient_surjective _ _
  rw [BialgHom.unipotentDefiningHopfIdeal_eq_map_of_surjective _ hs, hl,
    GeneralLinear.Dynamic.unipotentDefiningHopfIdeal_weightCocharacter] at hh
  have hle : (GeneralLinear.weightUnipotentDefiningHopfIdeal R w).toIdeal ≤
      RingHom.ker ((GeneralLinear.rootSubgroupCoordinateMap (R := R) hij).hom :
        GeneralLinear.coordinateHopfAlgebra R N →+* AdditiveGroup.coordinateHopfAlgebra R) := by
    rw [GeneralLinear.weightUnipotentDefiningHopfIdeal_toIdeal]
    refine Ideal.span_le.mpr fun x hx ↦ ?_
    obtain ⟨a, b, hab, rfl⟩ := (GeneralLinear.mem_weightUnipotentRelationSet_iff R w x).mp hx
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, GeneralLinear.genericMatrix_apply,
      RingHom.coe_coe, GeneralLinear.rootSubgroupCoordinateMap_apply_X]
    have hne : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact hab.not_gt hw
    rw [Matrix.single_apply_of_ne _ _ _ _ _ hne, add_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨g, hg, rfl⟩ := (HopfIdeal.mem_map_iff_of_surjective hs).mp hh
  rw [← BialgHom.comp_apply, ← _root_.CommHopfAlgCat.hom_comp,
    coordinateMap_comp_rootSubgroupCoordinateMap]
  exact hle hg

end TauCeti.SpecialLinear
