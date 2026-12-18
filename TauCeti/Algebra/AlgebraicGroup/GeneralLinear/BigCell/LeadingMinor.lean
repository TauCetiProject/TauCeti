/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.InducedSocle
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.LeadingMinor
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints

/-!
# Leading minors as highest weight vectors of the modules induced to `GLₙ`

Let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a
strictly increasing ranking `w` of the indices, let `B⁺` be the subgroup of upper triangular
matrices and `U⁺` its subgroup of upper unitriangular matrices. An integer vector `d` gives the
character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` and of `B⁺`. The module induced from `χ_d` is

```text
∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻},
```

on which `GLₙ` acts by right translation (`GroupLike.leftWeightSubcomodule`); the antipode
identifies it with the functions `f(g b) = χ_d(b)⁻¹ f(g)` under left translation. This condition
and the point formulas below are identities of functions on products of the groups involved,
that is, identities of coactions: they hold for points with coefficients in every commutative
algebra over the base ring, not only for points with coefficients in the base ring.

For a weakly decreasing `d`, write `d = c + e` with `e` a constant and `c` a partition, and let
`Δ_c = ∏ₐ Δₐ ^ (cₐ - cₐ₊₁)` be the product of the leading principal minors `Δₐ` of the generic
matrix with weight `c` (`TauCeti.leadingMinorProd`), the highest weight vector of Eischen, Harris,
Li and Skinner, Lemma 4.4.8. Its twist by a power of the determinant,

```text
F_d = Δ_c · det ^ e
```

(`TauCeti.GeneralLinear.leadingMinorFunction`), extends that construction from partitions to
integer weights. Over every commutative ring it satisfies
`F_d(b g u) = χ_d(b) F_d(g) χ_d(u)` for `b` in `B⁻` and `u` in `B⁺`, and `F_d(1) = 1`: it lies
in `∇(d)`, it has weight `d` for `B⁺`, and it is fixed by `U⁺`
(`TauCeti.GeneralLinear.leadingMinorFunction_mem_leftWeightSubcomodule` and its companions). Over
a nonzero ring it is nonzero, so it is a highest weight vector of `∇(d)`, of weight `d`.

This file deduces the highest weight theory of `∇(d)` for a dominant weight `d`. Over every
commutative ring, a `U⁺`-fixed vector `v` of `∇(d)` is the multiple `v(1) • F_d`. Over a field,
`∇(d)` is nonzero, its `U⁺`-fixed vectors form a line, and it has a unique simple
subrepresentation, which contains `F_d` and lies in every nonzero subrepresentation. In
particular every dominant weight is the highest weight of a simple `GLₙ`-module.

## Main declarations

* `TauCeti.GeneralLinear.eq_counit_smul_leadingMinorFunction`: every `U⁺`-fixed vector `v` of
  `∇(d)` is the multiple `v(1) • F_d`.
* `TauCeti.GeneralLinear.finrank_fixedSubcomodule_leftWeightSubcomodule_eq_one_of_antitone`:
  over a field, the `U⁺`-fixed vectors of `∇(d)` form a line.
* `TauCeti.GeneralLinear.existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone` and
  `TauCeti.GeneralLinear.leadingMinorFunction_mem_of_le_leftWeightSubcomodule_of_ne_bot`: over a
  field, `∇(d)` has a unique simple subrepresentation, and `F_d` lies in every nonzero
  subrepresentation.
* `TauCeti.GeneralLinear.exists_isAtom_with_highestWeight_of_antitone`: over a field, every
  dominant weight is the highest weight of a simple `GLₙ`-module.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), Lemma 4.4.8, for the highest weight vectors `Δ_c`.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.2 to II.2.6.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2, Definition 22.21 and Proposition 22.27.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- **Fixed vectors of the induced module are multiples of the leading minors.** Let `B⁻` be
the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a strictly
increasing ranking `w`, and let `d = c + e`. Every vector `v` of the module induced from the
character `χ_d` of `B⁻` that is fixed by the upper unitriangular subgroup `U⁺` is the multiple
`v(1) • F` of the function `F = Δ_c · det ^ e`. -/
theorem eq_counit_smul_leadingMinorFunction (hw : StrictMono w) (m : Fin n → ℕ) (e : ℤ)
    {v : coordinateHopfAlgebra R n}
    (hv : v ∈ (weightParabolicWeightGroupLike R hw.injective
      fun i ↦ (leadingMinorWeight m i : ℤ) + e).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom)
    (hvu : v ∈ (1 : GroupLike R (UpperUnitriangular.coordinateHopfAlgebra R
      (Fin n))).rightWeightSubcomodule (UpperUnitriangular.coordinateMap R n).hom) :
    v = Coalgebra.counit (R := R) v • leadingMinorFunction R m e := by
  have h := GroupLike.counit_smul_eq_counit_smul_of_mem_leftWeightSubcomodule
    (injective_map_weightParabolic_upperUnitriangular_comp_comul R hw.monotone)
    hv (GroupLike.mem_rightWeightSubcomodule.mp hvu)
    (leadingMinorFunction_mem_leftWeightSubcomodule R hw m e)
    (GroupLike.mem_rightWeightSubcomodule.mp
      (leadingMinorFunction_mem_rightWeightSubcomodule_one R m e))
  rwa [counit_leadingMinorFunction, one_smul] at h

section Field

variable (k : Type u) [Field k] (hw : StrictMono w)
include hw

/-- **Every nonzero subrepresentation of the induced module contains the leading minors.** Over a
field, let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic
of a strictly increasing ranking `w`, and let `d = c + e`. The function `F = Δ_c · det ^ e` lies
in every nonzero subrepresentation `W` of the module induced from the character `χ_d` of `B⁻`. -/
theorem leadingMinorFunction_mem_of_le_leftWeightSubcomodule_of_ne_bot (m : Fin n → ℕ) (e : ℤ)
    {W : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n)}
    (hW : W ≤ (weightParabolicWeightGroupLike k hw.injective
      fun i ↦ (leadingMinorWeight m i : ℤ) + e).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom)
    (hW₀ : W ≠ ⊥) : leadingMinorFunction k m e ∈ W :=
  GroupLike.mem_of_le_leftWeightSubcomodule_of_ne_bot
    (UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw.monotone)
    (leadingMinorFunction_mem_leftWeightSubcomodule k hw m e)
    ((GroupLike.mem_rightWeightSubcomodule.mp
      (leadingMinorFunction_mem_rightWeightSubcomodule_one k m e)).trans
        (by rw [GroupLike.val_one])) hW hW₀

variable {d : Fin n → ℤ} (hd : Antitone d)
include hd

/-- **The fixed vectors of a dominant induced module form a line.** Over a field, let `B⁻` be the
Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a strictly
increasing ranking `w`. For a weakly decreasing integer vector `d`, the vectors of the module
induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` that are fixed by the upper unitriangular
subgroup `U⁺` have dimension one. -/
theorem finrank_fixedSubcomodule_leftWeightSubcomodule_eq_one_of_antitone :
    letI : Comodule k (UpperUnitriangular.coordinateHopfAlgebra k (Fin n))
        ((weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom) :=
      Comodule.Corestrict (UpperUnitriangular.coordinateMap k n).hom.toCoalgHom
    Module.finrank k
      (Comodule.fixedSubcomodule k (UpperUnitriangular.coordinateHopfAlgebra k (Fin n))
        ((weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom)) = 1 :=
  GroupLike.finrank_fixedSubcomodule_leftWeightSubcomodule_eq_one_of_ne_bot
    (UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw.monotone)
    (leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot k hw hd)

/-- **A dominant induced module has a unique simple subrepresentation.** Over a field, let `B⁻`
be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a strictly
increasing ranking `w`. For a weakly decreasing integer vector `d`, the module induced from the
character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` has exactly one simple subrepresentation. It contains the
function `Δ_c · det ^ e` of every decomposition `d = c + e`, by
`TauCeti.GeneralLinear.leadingMinorFunction_mem_of_le_leftWeightSubcomodule_of_ne_bot`. -/
theorem existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone :
    ∃! S : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n),
      IsAtom S ∧ S ≤ (weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom :=
  existsUnique_isAtom_le_leftWeightSubcomodule_weightParabolic k hw.monotone
    (leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot k hw hd)

end Field

/-- **A simple `GLₙ`-module of each dominant highest weight.** Over a field, for every weakly
decreasing integer vector `d` there is a simple subrepresentation `S` of the regular
representation of `GLₙ` containing a nonzero vector `v` that is fixed by the upper unitriangular
subgroup and has weight `d` for the upper triangular Borel subgroup: `v(g b) = v(g) ∏ᵢ bᵢᵢ ^ dᵢ`.
The statement records only the existence of `S` and `v`. Witnesses are the simple
subrepresentation of the module induced from the lower triangular Borel subgroup
(`TauCeti.GeneralLinear.existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone`) and the
function `Δ_c · det ^ e` of a decomposition `d = c + e`
(`TauCeti.GeneralLinear.leadingMinorFunction_mem_of_le_leftWeightSubcomodule_of_ne_bot`). -/
theorem exists_isAtom_with_highestWeight_of_antitone (k : Type u) [Field k] {d : Fin n → ℤ}
    (hd : Antitone d) :
    ∃ S : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n), IsAtom S ∧
      ∃ v ∈ S, v ≠ 0 ∧
        v ∈ (UpperTriangular.weightGroupLike k n d).rightWeightSubcomodule
          (UpperTriangular.coordinateMap k n).hom ∧
        v ∈ (1 : GroupLike k (UpperUnitriangular.coordinateHopfAlgebra k
          (Fin n))).rightWeightSubcomodule (UpperUnitriangular.coordinateMap k n).hom := by
  -- The exponents and the determinant twist of the leading minor function of weight `d`.
  obtain ⟨m, e, hme⟩ : ∃ (m : Fin n → ℕ) (e : ℤ), (fun i ↦ (leadingMinorWeight m i : ℤ) + e) = d :=
    ⟨_, _, funext (DominantWeight.natCast_leadingMinorWeight_detShiftShape_add_detShift ⟨d, hd⟩)⟩
  subst hme
  have hw : StrictMono (id : Fin n → Fin n) := strictMono_id
  obtain ⟨S, ⟨hS, hSχ⟩, -⟩ := existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone k hw hd
  exact ⟨S, hS, leadingMinorFunction k m e,
    leadingMinorFunction_mem_of_le_leftWeightSubcomodule_of_ne_bot k hw m e hSχ hS.1,
    leadingMinorFunction_ne_zero k m e,
    leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike k m e,
    leadingMinorFunction_mem_rightWeightSubcomodule_one k m e⟩

end TauCeti.GeneralLinear
