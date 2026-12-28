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

* `lowerInduced`: the induced module `∇(d)` for the identity ranking.
* `mem_lowerInduced_iff`: `F` lies in `∇(d)` exactly when `F ∘ τ` has right weight `χ_d` for the
  upper triangular subgroup.
* `finrank_lowerInduced`: over a nonzero ring, the rank of `∇(λ)` is the Weyl dimension of the
  dominant weight `λ`.
* `lowerInduced.highestWeightVector`: its normalized highest weight vector.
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

section LowerInduced

variable (d : Fin n → ℤ)

/-- The **induced module** `∇(d)` of `GLₙ`, for an integer vector `d`: the functions `F` on `GLₙ`
with `F(b g) = ∏ᵢ bᵢᵢ ^ dᵢ F(g)` for lower triangular `b`, on which `GLₙ` acts by right
translation. The lower triangular Borel subgroup is the weight parabolic of the identity ranking
of the indices; any strictly increasing ranking gives the same functions
(`TauCeti.GeneralLinear.leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_lowerInduced`). -/
noncomputable def lowerInduced :
    Subcomodule R (coordinateHopfAlgebra R n) (coordinateHopfAlgebra R n) :=
  (weightParabolicWeightGroupLike R (strictMono_id (α := Fin n)).injective d).leftWeightSubcomodule
    (weightParabolicCoordinateMap R (id : Fin n → Fin n)).hom.toCoalgHom

/-- Every strictly increasing ranking of the indices has the lower triangular Borel subgroup as
its weight parabolic, so it gives the same induced module `∇(d)`. -/
theorem leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_lowerInduced
    {α : Type*} [LinearOrder α] {w : Fin n → α} (hw : StrictMono w) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom = lowerInduced R d :=
  SetLike.ext fun _ ↦
    (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff hw).symm.trans
      (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff strictMono_id)

variable {R d} in
/-- A function `F` on `GLₙ` lies in the induced module `∇(d)` exactly when `F ∘ τ`, for `τ` the
transposition, has right weight `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` for the upper triangular subgroup. -/
theorem mem_lowerInduced_iff {F : coordinateHopfAlgebra R n} :
    F ∈ lowerInduced R d ↔
      transposeCoordinateAlgEquiv R n F ∈
        (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
          (UpperTriangular.coordinateMap R n).hom :=
  (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff strictMono_id).symm

variable {d} in
/-- The induced module `∇(d)` is zero unless `d` is weakly decreasing. -/
theorem lowerInduced_eq_bot_of_not_antitone (hd : ¬Antitone d) : lowerInduced R d = ⊥ :=
  leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone R strictMono_id hd

instance free_lowerInduced : Module.Free R (lowerInduced R d) :=
  free_leftWeightSubcomodule_weightParabolicWeightGroupLike R strictMono_id d

instance finite_lowerInduced : Module.Finite R (lowerInduced R d) :=
  finite_leftWeightSubcomodule_weightParabolicWeightGroupLike R strictMono_id d

/-- **The Weyl dimension formula for `∇(λ)`.** Over a nonzero ring, the rank of the induced module
of a dominant weight `λ` is the Weyl dimension of `λ`. -/
theorem finrank_lowerInduced [StrongRankCondition R] (l : DominantWeight n) :
    Module.finrank R (lowerInduced R l.val) = weylDimension l :=
  finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike R strictMono_id l

end LowerInduced

namespace lowerInduced

/-- The **highest weight vector `F_d` of the induced module** `∇(d)` of a dominant weight `d`:
the product of leading principal minors, times a power of the determinant, of weight `d`. -/
noncomputable def highestWeightVector (d : DominantWeight n) : lowerInduced R d.val :=
  ⟨leadingMinorFunction R (leadingMinorExponent fun j : Fin n ↦ d.detShiftShape.rowLen j)
      d.detShift, by
    have hF := leadingMinorFunction_mem_leftWeightSubcomodule R (strictMono_id (α := Fin n))
      (leadingMinorExponent fun j : Fin n ↦ d.detShiftShape.rowLen j) d.detShift
    rwa [funext d.natCast_leadingMinorWeight_detShiftShape_add_detShift,
      leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_lowerInduced R _ strictMono_id] at hF⟩

/-- The highest weight vector of `∇(d)` is a product of leading minors and a power of the
determinant. -/
theorem coe_highestWeightVector (d : DominantWeight n) :
    (highestWeightVector R d : coordinateHopfAlgebra R n) =
      leadingMinorFunction R (leadingMinorExponent fun j : Fin n ↦ d.detShiftShape.rowLen j)
        d.detShift :=
  (rfl)

/-- The highest weight vector of `∇(d)` takes the value `1` at the identity matrix. -/
@[simp]
theorem counit_highestWeightVector (d : DominantWeight n) :
    Coalgebra.counit (R := R) (highestWeightVector R d : coordinateHopfAlgebra R n) = 1 := by
  rw [coe_highestWeightVector, counit_leadingMinorFunction]

end lowerInduced

end TauCeti.GeneralLinear
