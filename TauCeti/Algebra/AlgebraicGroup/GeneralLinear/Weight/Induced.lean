/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Induced
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.LeadingMinor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Transpose

/-!
# The modules induced to `GLₙ` from the lower triangular Borel subgroup

Let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ` over a commutative ring `R`,
the weight parabolic of a strictly increasing ranking `w` of the indices. An integer vector `d`
gives the character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻`, and the module induced from it is

```text
∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻},
```

on which `GLₙ` acts by right translation (`GroupLike.leftWeightSubcomodule`; it is the comodule
induced from `χ_d` by `TauCeti.Comodule.inducedGroupLikeHom`). Over a nonzero ring and for a weakly
decreasing `d`, it is the module whose highest weight is `d`, with highest weight vector a product
of leading principal minors (`TauCeti.GeneralLinear.leadingMinorFunction`).

Composition with the transposition `τ(g) = gᵀ` is a linear equivalence from `∇(d)` onto the
functions `f` with `f(g b) = χ_d(b) f(g)` for `b` in the subgroup `B⁺` of upper triangular
matrices (`TauCeti.GeneralLinear.leftWeightTransposeEquiv`). For an integer `m` with `dᵢ + m ≥ 0`
for all `i`, those are the functions `p · det⁻ᵐ` for `p` a dual Weyl polynomial of column degrees
`d + m` (`TauCeti.GeneralLinear.UpperTriangular.dualWeylModuleEquiv`). The equivalence is not in
general a morphism of comodules for the translation actions on the two sides: it carries right
translation by `a` to left translation by the inverse transpose of `a`. This file transports the
module structure of those functions to `∇(d)`, over every commutative ring `R`:

* `∇(d)` is zero unless `d` is weakly decreasing, and when `R` is nonzero it is nonzero exactly
  when `d` is weakly decreasing;
* `∇(d)` is a finitely generated free module, and when `R` is nonzero the rank of `∇(λ)` for a
  dominant weight `λ` is the Weyl dimension of `λ`.

In particular over a field `∇(d)` is finite-dimensional, and it is nonzero exactly for the
dominant weights.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `transposeCoordinateAlgEquiv_leadingMinorFunction`: the products of leading principal minors
  twisted by a power of the determinant are invariant under transposition.
* `transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff`: `F` lies in
  `∇(d)` exactly when `F ∘ τ` has right weight `χ_d` for the upper triangular subgroup.
* `leftWeightTransposeEquiv`: the linear equivalence `F ↦ F ∘ τ` from `∇(d)` onto the functions
  of right weight `χ_d` for the upper triangular subgroup.
* `leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone`: `∇(d)` is zero
  unless `d` is weakly decreasing.
* `leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot_iff`: the dominance criterion.
* `free_leftWeightSubcomodule_weightParabolicWeightGroupLike` and
  `finite_leftWeightSubcomodule_weightParabolicWeightGroupLike`: `∇(d)` is free and finitely
  generated.
* `finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike`: over a nonzero ring, the rank
  of `∇(λ)` is the Weyl dimension of the dominant weight `λ`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.1 and Proposition II.2.6.
* J. S. Milne, *Algebraic Groups* (2017), Definition 22.21 and Proposition 22.27.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- **Leading minors are invariant under transposition.** The function `F = Δ_c · det ^ e` on
`GLₙ`, a product of leading principal minors twisted by a power of the determinant, satisfies
`F(gᵀ) = F(g)`. -/
@[simp]
theorem transposeCoordinateAlgEquiv_leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) :
    transposeCoordinateAlgEquiv R n (leadingMinorFunction R m e) = leadingMinorFunction R m e := by
  -- The determinant is fixed, hence so is each of its integer powers, as powers of a unit.
  have hdet : Units.map (transposeCoordinateAlgEquiv R n : _ →* _)
      (GroupLike.toUnits R (determinantGroupLike R n)) =
        GroupLike.toUnits R (determinantGroupLike R n) :=
    Units.ext <| by
      rw [Units.coe_map, GroupLike.val_toUnits_apply, ← det_genericMatrix, MonoidHom.coe_ofClass,
        AlgEquiv.map_det, AlgEquiv.mapMatrix_apply, map_transposeCoordinateAlgEquiv_genericMatrix,
        Matrix.det_transpose]
  have hpow : transposeCoordinateAlgEquiv R n
      ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
        coordinateHopfAlgebra R n) = (determinantGroupLike R n ^ e : GroupLike R _) := by
    rw [← GroupLike.val_toUnits_apply, map_zpow, ← MonoidHom.coe_ofClass, ← Units.coe_map, map_zpow,
      hdet]
  -- The product of leading minors is a polynomial in the entries of the generic matrix, which
  -- transposition transposes, and a leading minor of the transpose is the determinant of the
  -- transpose of a leading submatrix.
  rw [leadingMinorFunction_def, map_mul, hpow, ← aeval_genericMatrix, ← AlgEquiv.toAlgHom_apply,
    MvPolynomial.comp_aeval_apply, ← aeval_leadingMinorProd_transpose]
  refine congrArg (fun f ↦ MvPolynomial.aeval f (leadingMinorProd R m) * _) (funext fun ij ↦ ?_)
  exact congrFun (congrFun (map_transposeCoordinateAlgEquiv_genericMatrix R n) ij.1) ij.2

variable {R} in
/-- **Transposition exchanges the modules induced from the two triangular Borel subgroups.** Let
`B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a
strictly increasing ranking `w`, and let `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` for an integer vector `d`. A
function `F` on `GLₙ` satisfies `F(b g) = χ_d(b) F(g)` for `b` in `B⁻` exactly when `f = F ∘ τ`,
for `τ` the transposition, satisfies `f(g b) = χ_d(b) f(g)` for upper triangular `b`. -/
theorem transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff
    (hw : StrictMono w) {d : Fin n → ℤ} {F : coordinateHopfAlgebra R n} :
    transposeCoordinateAlgEquiv R n F ∈
        (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
          (UpperTriangular.coordinateMap R n).hom ↔
      F ∈ (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom := by
  -- The upper triangular subgroup is the weight parabolic of a strictly decreasing ranking, which
  -- is opposite to `w`.
  rw [UpperTriangular.weightGroupLike_eq_weightParabolicWeightGroupLike]
  exact transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_iff
    (fun i j ↦ by rw [hw.lt_iff_lt, UpperTriangular.weights_lt_weights_iff])
    (UpperTriangular.weights_injective n) hw.injective

/-- **The transposition equivalence for the module induced from the lower triangular Borel
subgroup.** Let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight
parabolic of a strictly increasing ranking `w`, and let `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` for an integer
vector `d`. Composition with the transposition `τ` is a linear equivalence from the module induced
from the character `χ_d` of `B⁻`, the functions `F` on `GLₙ` with `F(b g) = χ_d(b) F(g)` for `b`
in `B⁻`, onto the functions `f` with `f(g b) = χ_d(b) f(g)` for upper triangular `b`. It is not in
general a morphism of comodules for the translation actions on the two sides: it carries right
translation by `a` to left translation by the inverse transpose of `a`. -/
noncomputable def leftWeightTransposeEquiv (hw : StrictMono w) (d : Fin n → ℤ) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom ≃ₗ[R]
      (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
        (UpperTriangular.coordinateMap R n).hom :=
  { (transposeCoordinateAlgEquiv R n).toEquiv.subtypeEquiv fun _ ↦
      (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff hw).symm with
    map_add' := fun _ _ ↦ Subtype.ext (map_add (transposeCoordinateAlgEquiv R n) _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul (transposeCoordinateAlgEquiv R n) _ _) }

/-- The transposition equivalence sends a function `F` to `F ∘ τ`. -/
@[simp]
theorem coe_leftWeightTransposeEquiv_apply (hw : StrictMono w) (d : Fin n → ℤ)
    (F : (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :
    (leftWeightTransposeEquiv R hw d F : coordinateHopfAlgebra R n) =
      transposeCoordinateAlgEquiv R n (F : coordinateHopfAlgebra R n) :=
  (rfl)

/-- The inverse of the transposition equivalence sends a function `f` to `f ∘ τ`. -/
@[simp]
theorem coe_leftWeightTransposeEquiv_symm_apply (hw : StrictMono w) (d : Fin n → ℤ)
    (f : (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
      (UpperTriangular.coordinateMap R n).hom) :
    ((leftWeightTransposeEquiv R hw d).symm f : coordinateHopfAlgebra R n) =
      transposeCoordinateAlgEquiv R n (f : coordinateHopfAlgebra R n) :=
  congr($(transposeCoordinateAlgEquiv_symm R n) f)

/-- **Induction from a non-dominant character vanishes.** Let `B⁻` be the Borel subgroup of lower
triangular matrices of `GLₙ`, the weight parabolic of a strictly increasing ranking `w`. If the
integer vector `d` is not weakly decreasing, the module induced from the character
`b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` is zero. -/
theorem leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone
    (hw : StrictMono w) {d : Fin n → ℤ} (hd : ¬Antitone d) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom = ⊥ := by
  refine eq_bot_iff.mpr fun F hF ↦ Subcomodule.mem_bot.mpr ?_
  -- The function `F ∘ τ` has right weight `χ_d` for the upper triangular subgroup, so it is zero.
  have hF' := (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff hw).mpr hF
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R n)
  rw [UpperTriangular.rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone hd,
    Subcomodule.mem_bot] at hF'
  exact (map_eq_zero_iff _ (transposeCoordinateAlgEquiv R n).injective).mp hF'

/-- **The dominance criterion for induction from the lower triangular Borel subgroup.** Over a
nonzero ring, let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight
parabolic of a strictly increasing ranking `w`. The module induced from the character
`b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` is nonzero exactly when the integer vector `d` is weakly decreasing. -/
theorem leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot_iff [Nontrivial R]
    (hw : StrictMono w) {d : Fin n → ℤ} :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom ≠ ⊥ ↔ Antitone d :=
  ⟨fun h ↦ by_contra fun hd ↦
      h (leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone R hw hd),
    leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot R hw⟩

/-- **Induced modules are free.** Let `B⁻` be the Borel subgroup of lower triangular matrices of
`GLₙ`, the weight parabolic of a strictly increasing ranking `w`. The module induced from the
character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` is a free module, over every commutative ring. -/
theorem free_leftWeightSubcomodule_weightParabolicWeightGroupLike (hw : StrictMono w)
    (d : Fin n → ℤ) :
    Module.Free R ((weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :=
  Module.Free.of_equiv (leftWeightTransposeEquiv R hw d).symm

/-- **Induced modules are finitely generated.** Let `B⁻` be the Borel subgroup of lower triangular
matrices of `GLₙ`, the weight parabolic of a strictly increasing ranking `w`. The module induced
from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` is a finitely generated module, over every
commutative ring; over a field it is finite-dimensional. -/
theorem finite_leftWeightSubcomodule_weightParabolicWeightGroupLike (hw : StrictMono w)
    (d : Fin n → ℤ) :
    Module.Finite R ((weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :=
  Module.Finite.equiv (leftWeightTransposeEquiv R hw d).symm

/-- **The Weyl dimension formula for the induced modules.** Let `R` be a nonzero commutative ring,
so that it satisfies the strong rank condition, and let `B⁻` be the Borel subgroup of lower
triangular matrices of `GLₙ`, the weight parabolic of a strictly increasing ranking `w`. For a
dominant weight `λ` of `GLₙ`, the rank of the module induced from the character
`b ↦ ∏ᵢ bᵢᵢ ^ λᵢ` of `B⁻` is the Weyl dimension of `λ`. -/
theorem finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike [StrongRankCondition R]
    (hw : StrictMono w) (l : DominantWeight n) :
    Module.finrank R ((weightParabolicWeightGroupLike R hw.injective l.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) = weylDimension l := by
  rw [(leftWeightTransposeEquiv R hw l.val).finrank_eq,
    UpperTriangular.finrank_rightWeightSubcomodule_weightGroupLike]

end TauCeti.GeneralLinear
