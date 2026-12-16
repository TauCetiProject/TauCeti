/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.LeadingMinor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Dominant
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Simple
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
import TauCeti.Algebra.Coalgebra.Comodule.Inverse
import TauCeti.Algebra.Coalgebra.Comodule.Schur

/-!
# The simple representations of `GLₙ` are classified by the dominant weights

Let `k` be a field, `T` the diagonal torus of `GLₙ`, `U⁺` the group of upper unitriangular
matrices and `B⁻` the Borel subgroup of lower triangular matrices. A simple representation `L`
of `GLₙ` has a highest weight `TauCeti.GeneralLinear.highestWeight k n L`, the weight for `T` of
its `U⁺`-fixed line, and two simple representations with the same highest weight are isomorphic.
This file completes the classification of the simple representations by their highest weights
(Jantzen II.2.4 and II.2.7, Milne Theorem 22.2, for `GLₙ`).

* The highest weight `x = (x₁, …, xₙ)` of a simple representation is *dominant*:
  `x₁ ≥ x₂ ≥ ⋯ ≥ xₙ` (`TauCeti.GeneralLinear.toAdd_highestWeight_antitone`). So it is a
  dominant weight `TauCeti.GeneralLinear.highestDominantWeight k n L` of `GLₙ`, an element of
  `TauCeti.DominantWeight n`.
* Every dominant weight `d` is the highest weight of a simple representation. For `d = c + e`,
  with `c` a partition and `e` a constant, the function `F_d = Δ_c · det ^ e` on `GLₙ`, a product
  of leading principal minors twisted by a power of the determinant, generates a simple
  subrepresentation `L(d)` of the regular representation
  (`TauCeti.GeneralLinear.simpleSubcomodule`), in which it is a highest weight vector of weight
  `d` (`TauCeti.GeneralLinear.highestDominantWeight_simpleSubcomodule`). This `L(d)` is the
  simple socle of the induced module `∇(d) = {F | F(b g) = χ_d(b) F(g) for b in B⁻}`, where
  `χ_d(b) = ∏ᵢ bᵢᵢ ^ dᵢ`: it lies in `∇(d)` and in each of its nonzero subrepresentations.
* Hence `d ↦ L(d)` and `L ↦ highestDominantWeight k n L` are mutually inverse bijections between
  the dominant weights and the isomorphism classes of simple representations of `GLₙ`: a simple
  representation `L` is isomorphic to `L(d)` exactly when `d` is its highest weight, and so for
  exactly one `d` (`TauCeti.GeneralLinear.existsUnique_hom_simpleSubcomodule_bijective`).

The link between the two halves is that a simple representation with a nonzero morphism to
`∇(d)` has highest weight `d`
(`TauCeti.GeneralLinear.highestWeight_eq_weightCharacter_of_forall_mem_leftWeightSubcomodule`):
the image of a highest weight vector is a `U⁺`-fixed vector of `∇(d)`, hence a multiple of `F_d`,
which has weight `d` for `T`. Conversely `L(d)` embeds in `∇(d)`, so for a dominant weight `d`
the simple representations with a nonzero morphism to `∇(d)` are those of highest weight `d`
(`TauCeti.GeneralLinear.exists_hom_ne_zero_forall_mem_leftWeightSubcomodule_iff`).

No finite-dimensionality hypothesis is made on the simple representations, because a simple
representation is finite-dimensional, and `k` need not be algebraically closed.

## Main declarations

* `TauCeti.GeneralLinear.toAdd_highestWeight_antitone`: the highest weight of a simple
  representation is dominant.
* `TauCeti.GeneralLinear.highestDominantWeight`: the highest weight as a dominant weight.
* `TauCeti.GeneralLinear.highestWeight_eq_weightCharacter_of_forall_mem_leftWeightSubcomodule`: a
  simple representation with a nonzero morphism to `∇(d)` has highest weight `d`.
* `TauCeti.GeneralLinear.simpleSubcomodule`: the simple representation `L(d)` of highest weight
  `d`, with `TauCeti.GeneralLinear.isAtom_simpleSubcomodule`,
  `TauCeti.GeneralLinear.simpleSubcomodule_le_leftWeightSubcomodule`,
  `TauCeti.GeneralLinear.simpleSubcomodule_le_of_le_leftWeightSubcomodule_of_ne_bot` and
  `TauCeti.GeneralLinear.eq_simpleSubcomodule_of_isAtom_of_le_leftWeightSubcomodule`: it is the
  unique simple subrepresentation of `∇(d)`.
* `TauCeti.GeneralLinear.leadingMinorFunction_mem_simpleSubcomodule`: `L(d)` contains
  `Δ_c · det ^ e` for every decomposition `d = c + e`.
* `TauCeti.GeneralLinear.highestDominantWeight_simpleSubcomodule`: the highest weight of `L(d)`
  is `d`.
* `TauCeti.GeneralLinear.highestDominantWeight_eq_iff_exists_hom_simpleSubcomodule_bijective`: a
  simple representation has highest weight `d` exactly when it is isomorphic to `L(d)`.
* `TauCeti.GeneralLinear.highestDominantWeight_eq_iff_exists_bijective`: two simple
  representations are isomorphic exactly when they have the same highest weight.
* `TauCeti.GeneralLinear.existsUnique_hom_simpleSubcomodule_bijective`: the classification.
* `TauCeti.GeneralLinear.exists_hom_simpleSubcomodule_simpleSubcomodule_bijective_iff`: `L(d)`
  and `L(d')` are isomorphic exactly when `d = d'`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§2.1–2.7.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2 and Proposition 22.27.
-/

public section

open TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : ℕ)

/-! ### The highest weight is dominant -/

section Dominant

variable (L : Type*) [AddCommGroup L] [Module k L] [Comodule k (coordinateHopfAlgebra k n) L]
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

/-- **The highest weight of a simple representation of `GLₙ` is dominant.** The highest weight
`x = (x₁, …, xₙ)` of a simple representation of `GLₙ` over a field satisfies
`x₁ ≥ x₂ ≥ ⋯ ≥ xₙ`. -/
theorem toAdd_highestWeight_antitone :
    Antitone fun i : Fin n ↦ Multiplicative.toAdd (highestWeight k n L) (ULift.up i) := by
  obtain ⟨v, hv, hv₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  exact toAdd_antitone_of_mem_weightSpace hv₀ hv hu

/-- The **highest weight** of a simple representation `L` of `GLₙ` over a field, as a dominant
weight of `GLₙ`: the weakly decreasing integer vector `(x₁, …, xₙ)` of the exponents of the
character `TauCeti.GeneralLinear.highestWeight k n L` of the diagonal torus. -/
noncomputable def highestDominantWeight : DominantWeight n :=
  ⟨fun i ↦ Multiplicative.toAdd (highestWeight k n L) (ULift.up i),
    toAdd_highestWeight_antitone k n L⟩

/-- The entries of the highest weight, as a dominant weight, are the exponents of the highest
weight, as a character of the diagonal torus. -/
theorem highestDominantWeight_val_apply (i : Fin n) :
    (highestDominantWeight k n L).val i =
      Multiplicative.toAdd (highestWeight k n L) (ULift.up i) :=
  (rfl)

variable {k n L} in
/-- A simple representation of `GLₙ` has the dominant weight `d` as its highest weight exactly
when its highest weight is the character `t ↦ ∏ᵢ tᵢ ^ dᵢ` of the diagonal torus. -/
theorem highestDominantWeight_eq_iff {d : DominantWeight n} :
    highestDominantWeight k n L = d ↔
      highestWeight k n L =
        SplitTorus.weightCharacter fun i : ULift.{u} (Fin n) ↦ d.val i.down := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  · refine Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)
    rw [SplitTorus.toAdd_weightCharacter, ← h, highestDominantWeight_val_apply, ULift.up_down]
  · rw [highestDominantWeight_val_apply, h, SplitTorus.toAdd_weightCharacter]

/-- The highest weight of a simple representation of `GLₙ` is the character `t ↦ ∏ᵢ tᵢ ^ xᵢ` of
the diagonal torus attached to its highest weight `x`, as a dominant weight. -/
theorem highestWeight_eq_weightCharacter_highestDominantWeight :
    highestWeight k n L = SplitTorus.weightCharacter
      fun i : ULift.{u} (Fin n) ↦ (highestDominantWeight k n L).val i.down :=
  highestDominantWeight_eq_iff.mp rfl

end Dominant

/-! ### Simple representations in the induced modules -/

section Induced

variable {n} {α : Type*} [LinearOrder α] {w : Fin n → α}

variable {L : Type*} [AddCommGroup L] [Module k L] [Comodule k (coordinateHopfAlgebra k n) L]
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

/-- **A simple representation mapping to the induced module `∇(d)` has highest weight `d`.** Over
a field, let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight
parabolic of a strictly increasing ranking `w`, let `d` be a weakly decreasing integer vector and
`∇(d)` the module induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻`. If a simple
representation `L` of `GLₙ` has a nonzero morphism to the regular representation with values in
`∇(d)`, then the highest weight of `L` is `d`. -/
theorem highestWeight_eq_weightCharacter_of_forall_mem_leftWeightSubcomodule (hw : StrictMono w)
    {d : Fin n → ℤ} (hd : Antitone d)
    {φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (coordinateHopfAlgebra k n)} (hφ : φ ≠ 0)
    (hφd : ∀ v, φ v ∈ (weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap k w).hom.toCoalgHom) :
    highestWeight k n L = SplitTorus.weightCharacter fun i : ULift.{u} (Fin n) ↦ d i.down := by
  -- The exponents and the determinant twist of the leading minor function of weight `d`.
  obtain ⟨m, e, rfl⟩ : ∃ (m : Fin n → ℕ) (e : ℤ), (fun i ↦ (leadingMinorWeight m i : ℤ) + e) = d :=
    ⟨_, _, funext (DominantWeight.natCast_leadingMinorWeight_detShiftShape_add_detShift ⟨d, hd⟩)⟩
  obtain ⟨v, -, hv₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  -- The image of a highest weight vector is fixed by `U⁺`, so it is a multiple of `Δ_c · det ^ e`.
  have hφv := eq_counit_smul_leadingMinorFunction k hw m e (hφd v)
    (GroupLike.mem_rightWeightSubcomodule.mpr (by
      rw [GroupLike.val_one, ← Comodule.instSelf_coact]
      exact φ.lTensor_coact_apply_eq_tmul hu))
  -- So that image has weight `d`, and the morphism is injective.
  refine highestWeight_eq_of_mem_weightSpace_diagonalTorus ?_ hu hv₀
  rw [weightSpace_eq_comap_of_injective _ φ (φ.injective_or_eq_zero.resolve_right hφ),
    Submodule.mem_comap, Comodule.Hom.coe_toLinearMap, hφv]
  exact Submodule.smul_mem _ _ (leadingMinorFunction_mem_weightSpace_diagonalTorus k m e)

end Induced

/-! ### The simple representation of a dominant highest weight -/

section Simple

variable {n} {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- The **simple representation `L(d)` of `GLₙ` with highest weight `d`**, for a dominant weight
`d` over a field: the subrepresentation of the regular representation generated by the function
`F_d = Δ_c · det ^ e`, where `e` is the last entry of `d` (zero when `n = 0`) and `Δ_c` is the
product of leading principal minors with weight the partition `c = d - e`. It is the simple socle
of the module `∇(d)` induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the lower triangular Borel
subgroup. -/
noncomputable def simpleSubcomodule (d : DominantWeight n) :
    Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n) :=
  Subcomodule.cyclic k (coordinateHopfAlgebra k n)
    (leadingMinorFunction k (leadingMinorExponent fun j : Fin n ↦ d.detShiftShape.rowLen j)
      d.detShift)

/-- The representation `L(d)` is nonzero. -/
theorem simpleSubcomodule_ne_bot (d : DominantWeight n) : simpleSubcomodule k d ≠ ⊥ :=
  Subcomodule.ne_bot_iff.mpr
    ⟨_, Subcomodule.self_mem_cyclic _, leadingMinorFunction_ne_zero k _ _⟩

/-- **`L(d)` lies in the induced module `∇(d)`.** Over a field, let `B⁻` be the Borel subgroup of
lower triangular matrices of `GLₙ`, the weight parabolic of a strictly increasing ranking `w`.
For a dominant weight `d`, the representation `L(d)` consists of functions `F` with
`F(b g) = ∏ᵢ bᵢᵢ ^ dᵢ F(g)` for `b` in `B⁻`. -/
theorem simpleSubcomodule_le_leftWeightSubcomodule (hw : StrictMono w) (d : DominantWeight n) :
    simpleSubcomodule k d ≤
      (weightParabolicWeightGroupLike k hw.injective d.val).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom := by
  have hF := leadingMinorFunction_mem_leftWeightSubcomodule k hw
    (leadingMinorExponent fun j : Fin n ↦ d.detShiftShape.rowLen j) d.detShift
  rw [funext d.natCast_leadingMinorWeight_detShiftShape_add_detShift] at hF
  exact Subcomodule.cyclic_le_iff.mpr hF

/-- **`L(d)` lies in every nonzero subrepresentation of the induced module `∇(d)`.** Over a
field, let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic
of a strictly increasing ranking `w`, and let `d` be a dominant weight. Every nonzero
subrepresentation `W` of the module induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻`
contains `L(d)`. -/
theorem simpleSubcomodule_le_of_le_leftWeightSubcomodule_of_ne_bot (hw : StrictMono w)
    (d : DominantWeight n)
    {W : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n)}
    (hW : W ≤ (weightParabolicWeightGroupLike k hw.injective d.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap k w).hom.toCoalgHom)
    (hW₀ : W ≠ ⊥) : simpleSubcomodule k d ≤ W := by
  rw [← funext d.natCast_leadingMinorWeight_detShiftShape_add_detShift] at hW
  exact Subcomodule.cyclic_le_iff.mpr
    (leadingMinorFunction_mem_of_le_leftWeightSubcomodule_of_ne_bot k hw _ _ hW hW₀)

/-- **`L(d)` contains the products of leading minors of weight `d`.** For a dominant weight `d`
of `GLₙ` over a field and every decomposition `d = c + e` into a partition `c` and a constant
`e`, the function `Δ_c · det ^ e` lies in `L(d)`. -/
theorem leadingMinorFunction_mem_simpleSubcomodule (d : DominantWeight n) {m : Fin n → ℕ} {e : ℤ}
    (hd : ∀ i, (leadingMinorWeight m i : ℤ) + e = d.val i) :
    leadingMinorFunction k m e ∈ simpleSubcomodule k d := by
  have hw : StrictMono (id : Fin n → Fin n) := strictMono_id
  have hle := simpleSubcomodule_le_leftWeightSubcomodule k hw d
  rw [← funext hd] at hle
  exact leadingMinorFunction_mem_of_le_leftWeightSubcomodule_of_ne_bot k hw m e hle
    (simpleSubcomodule_ne_bot k d)

/-- **`L(d)` is the only simple subrepresentation of the induced module `∇(d)`.** Over a field,
let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a
strictly increasing ranking `w`, and let `d` be a dominant weight. A simple subrepresentation of
the module induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` is equal to `L(d)`. -/
theorem eq_simpleSubcomodule_of_isAtom_of_le_leftWeightSubcomodule (hw : StrictMono w)
    (d : DominantWeight n)
    {S : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n)} (hS : IsAtom S)
    (hSχ : S ≤ (weightParabolicWeightGroupLike k hw.injective d.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap k w).hom.toCoalgHom) : S = simpleSubcomodule k d :=
  ((hS.le_iff.mp (simpleSubcomodule_le_of_le_leftWeightSubcomodule_of_ne_bot k hw d hSχ
    hS.1)).resolve_left (simpleSubcomodule_ne_bot k d)).symm

/-- **The representation `L(d)` is simple.** For a dominant weight `d` of `GLₙ` over a field, the
subrepresentation `L(d)` of the regular representation is an atom among the
subrepresentations. -/
theorem isAtom_simpleSubcomodule (d : DominantWeight n) : IsAtom (simpleSubcomodule k d) := by
  have hw : StrictMono (id : Fin n → Fin n) := strictMono_id
  obtain ⟨S, ⟨hS, hSχ⟩, -⟩ :=
    existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone k hw d.property
  rwa [← eq_simpleSubcomodule_of_isAtom_of_le_leftWeightSubcomodule k hw d hS hSχ]

/-- The representation `L(d)` of `GLₙ` is simple. -/
instance isSimpleOrder_simpleSubcomodule (d : DominantWeight n) :
    IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) (simpleSubcomodule k d)) :=
  Subcomodule.isSimpleOrder_of_isAtom (isAtom_simpleSubcomodule k d)

/-- **The highest weight of `L(d)` is `d`.** For a dominant weight `d` of `GLₙ` over a field, the
simple representation `L(d)` has highest weight `d`. So every dominant weight is the highest
weight of a simple representation. -/
@[simp]
theorem highestDominantWeight_simpleSubcomodule (d : DominantWeight n) :
    highestDominantWeight k n (simpleSubcomodule k d) = d := by
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k n)
    (simpleSubcomodule k d)
  have hw : StrictMono (id : Fin n → Fin n) := strictMono_id
  refine highestDominantWeight_eq_iff.mpr
    (highestWeight_eq_weightCharacter_of_forall_mem_leftWeightSubcomodule k hw d.property
      (Comodule.Hom.ne_zero_of_injective (Subcomodule.subtype_injective _)) fun v ↦ ?_)
  rw [Subcomodule.subtype_apply]
  exact simpleSubcomodule_le_leftWeightSubcomodule k hw d v.property

end Simple

/-! ### The classification -/

section Classification

variable {k n} {L : Type*} [AddCommGroup L] [Module k L]
  [Comodule k (coordinateHopfAlgebra k n) L]
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

/-- **A simple representation of `GLₙ` has highest weight `d` exactly when it is isomorphic to
`L(d)`.** For a simple representation `L` of `GLₙ` over a field and a dominant weight `d`, the
highest weight of `L` is `d` if and only if there is a bijective morphism of representations
`L → L(d)`. -/
theorem highestDominantWeight_eq_iff_exists_hom_simpleSubcomodule_bijective
    {d : DominantWeight n} :
    highestDominantWeight k n L = d ↔
      ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (simpleSubcomodule k d),
        Function.Bijective φ := by
  rw [← highestWeight_eq_iff_exists_bijective, highestDominantWeight_eq_iff,
    highestDominantWeight_eq_iff.mp (highestDominantWeight_simpleSubcomodule k d)]

variable (k n L) in
/-- **Two simple representations of `GLₙ` are isomorphic if and only if they have the same
highest weight**, as a dominant weight: for simple representations `L` and `L'` of `GLₙ` over a
field, the highest weights of `L` and `L'` are equal exactly when there is a bijective morphism
of representations `L → L'`. -/
theorem highestDominantWeight_eq_iff_exists_bijective (L' : Type*) [AddCommGroup L']
    [Module k L'] [Comodule k (coordinateHopfAlgebra k n) L']
    [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L')] :
    highestDominantWeight k n L = highestDominantWeight k n L' ↔
      ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L L', Function.Bijective φ := by
  rw [← highestWeight_eq_iff_exists_bijective, highestDominantWeight_eq_iff,
    ← highestWeight_eq_weightCharacter_highestDominantWeight]

variable (k n L) in
/-- **Classification of the simple representations of `GLₙ`.** Over every field, a simple
representation of `GLₙ` is isomorphic to `L(d)` for exactly one dominant weight `d`, its highest
weight. So `d ↦ L(d)` is a bijection from the dominant weights of `GLₙ` to the isomorphism classes
of simple representations, with inverse the highest weight. -/
theorem existsUnique_hom_simpleSubcomodule_bijective :
    ∃! d : DominantWeight n,
      ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (simpleSubcomodule k d),
        Function.Bijective φ :=
  ⟨highestDominantWeight k n L,
    highestDominantWeight_eq_iff_exists_hom_simpleSubcomodule_bijective.mp rfl, fun _ h ↦
      (highestDominantWeight_eq_iff_exists_hom_simpleSubcomodule_bijective.mpr h).symm⟩

/-- **The simple representations `L(d)` are pairwise non-isomorphic.** For dominant weights `d`
and `d'` of `GLₙ` over a field, there is a bijective morphism of representations `L(d) → L(d')`
exactly when `d = d'`. -/
theorem exists_hom_simpleSubcomodule_simpleSubcomodule_bijective_iff {d d' : DominantWeight n} :
    (∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) (simpleSubcomodule k d)
      (simpleSubcomodule k d'), Function.Bijective φ) ↔ d = d' := by
  rw [← highestDominantWeight_eq_iff_exists_hom_simpleSubcomodule_bijective,
    highestDominantWeight_simpleSubcomodule]

/-- **The simple representations mapping to a dominant induced module.** Over a field, let `B⁻`
be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a strictly
increasing ranking `w`, let `d` be a dominant weight and `∇(d)` the module induced from the
character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻`. A simple representation `L` of `GLₙ` has a nonzero morphism
to the regular representation with values in `∇(d)` exactly when its highest weight is `d`. -/
theorem exists_hom_ne_zero_forall_mem_leftWeightSubcomodule_iff {α : Type*} [LinearOrder α]
    {w : Fin n → α} (hw : StrictMono w) {d : DominantWeight n} :
    (∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (coordinateHopfAlgebra k n), φ ≠ 0 ∧
      ∀ v, φ v ∈ (weightParabolicWeightGroupLike k hw.injective d.val).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom) ↔
      highestDominantWeight k n L = d := by
  refine ⟨fun ⟨φ, hφ, hφd⟩ ↦ highestDominantWeight_eq_iff.mpr
    (highestWeight_eq_weightCharacter_of_forall_mem_leftWeightSubcomodule k hw d.property hφ hφd),
    fun h ↦ ?_⟩
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k n) L
  obtain ⟨ψ, hψ⟩ := highestDominantWeight_eq_iff_exists_hom_simpleSubcomodule_bijective.mp h
  refine ⟨(simpleSubcomodule k d).subtype.comp ψ, Comodule.Hom.ne_zero_of_injective ?_,
    fun v ↦ ?_⟩
  · rw [Comodule.Hom.coe_comp]
    exact (Subcomodule.subtype_injective _).comp hψ.injective
  · rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
    exact simpleSubcomodule_le_leftWeightSubcomodule k hw d (ψ v).property

end Classification

end TauCeti.GeneralLinear
