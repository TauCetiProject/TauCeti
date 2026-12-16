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
induced from `χ_d` by `TauCeti.Comodule.inducedGroupLikeHom`). For a weakly decreasing `d` it is
the module whose highest weight is `d`, with highest weight vector a product of leading principal
minors (`TauCeti.GeneralLinear.leadingMinorFunction`).

Composition with the transposition `τ(g) = gᵀ` is a linear equivalence from `∇(d)` onto the
functions `f` with `f(g b) = χ_d(b) f(g)` for `b` in the subgroup `B⁺` of upper triangular
matrices (`TauCeti.GeneralLinear.leftWeightTransposeEquiv`), which are the dual Weyl polynomials
of column degrees `d`, up to a power of the determinant
(`TauCeti.GeneralLinear.UpperTriangular.dualWeylModuleEquiv`). It is not a morphism of comodules:
it carries right translation by `a` to left translation by the inverse transpose of `a`. This
file transports the module structure of those functions to `∇(d)`, over every commutative ring:

* `∇(d)` is zero unless `d` is weakly decreasing, and over a nonzero ring it is nonzero exactly
  when `d` is weakly decreasing;
* `∇(d)` is a free module of finite rank, and for a dominant weight `λ` the rank of `∇(λ)` is the
  Weyl dimension of `λ`.

In particular over a field `∇(d)` is finite-dimensional, and it is nonzero exactly for the
dominant weights.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff`: `F` lies in
  `∇(d)` exactly when `F ∘ τ` has right weight `χ_d` for the upper triangular subgroup.
* `leftWeightTransposeEquiv`: the linear equivalence `F ↦ F ∘ τ` from `∇(d)` onto the functions
  of right weight `χ_d` for the upper triangular subgroup.
* `leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone`: `∇(d)` is zero
  unless `d` is weakly decreasing.
* `leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot_iff`: the dominance criterion.
* `free_leftWeightSubcomodule_weightParabolicWeightGroupLike` and
  `finite_leftWeightSubcomodule_weightParabolicWeightGroupLike`: `∇(d)` is free of finite rank.
* `finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike`: the rank of `∇(λ)` is the Weyl
  dimension of the dominant weight `λ`.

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
in `B⁻`, onto the functions `f` with `f(g b) = χ_d(b) f(g)` for upper triangular `b`. It is not a
morphism of comodules: it carries right translation by `a` to left translation by the inverse
transpose of `a`. -/
noncomputable def leftWeightTransposeEquiv (hw : StrictMono w) (d : Fin n → ℤ) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom ≃ₗ[R]
      (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
        (UpperTriangular.coordinateMap R n).hom where
  toFun F := ⟨transposeCoordinateAlgEquiv R n F,
    (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff hw).mpr F.property⟩
  invFun f := ⟨transposeCoordinateAlgEquiv R n f,
    (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff hw).mp <| by
      rw [transposeCoordinateAlgEquiv_apply_apply]
      exact f.property⟩
  map_add' F G := Subtype.ext (map_add _ _ _)
  map_smul' r F := Subtype.ext (map_smul _ _ _)
  left_inv F := Subtype.ext (transposeCoordinateAlgEquiv_apply_apply _)
  right_inv f := Subtype.ext (transposeCoordinateAlgEquiv_apply_apply _)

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
  (rfl)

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

/-- **The Weyl dimension formula for the induced modules.** Let `B⁻` be the Borel subgroup of
lower triangular matrices of `GLₙ`, the weight parabolic of a strictly increasing ranking `w`. For
a dominant weight `λ` of `GLₙ`, the rank of the module induced from the character
`b ↦ ∏ᵢ bᵢᵢ ^ λᵢ` of `B⁻` is the Weyl dimension of `λ`. -/
theorem finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike [StrongRankCondition R]
    (hw : StrictMono w) (l : DominantWeight n) :
    Module.finrank R ((weightParabolicWeightGroupLike R hw.injective l.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) = weylDimension l := by
  rw [(leftWeightTransposeEquiv R hw l.val).finrank_eq,
    UpperTriangular.finrank_rightWeightSubcomodule_weightGroupLike]

end TauCeti.GeneralLinear
