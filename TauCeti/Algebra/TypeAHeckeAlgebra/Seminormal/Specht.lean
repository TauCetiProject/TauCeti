/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Symmetric.Specht.SubmoduleTheorem
import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Irreducible
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Symmetric.TableauSubgroupConjugacy
import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Parabolic

/-!
# Young's seminormal form is the Specht module

At `q = 1` the type-A Hecke algebra is the group algebra of the symmetric group
(`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`), and Hoefsmit's seminormal representation
`TauCeti.TypeAHeckeAlgebra.seminormalRep` becomes **Young's seminormal form**
`TauCeti.TypeAHeckeAlgebra.youngSeminormalRep K μ` of `Sₙ`, `n = μ.card`, on the functions on the
standard Young tableaux of shape `μ`, over a field `K` of characteristic zero. This file proves
that over `ℚ` it is the Specht module:
`TauCeti.TypeAHeckeAlgebra.spechtEquivYoungSeminormal μ` is an explicit equivalence of
representations from the polytabloid Specht module `TauCeti.spechtSubrepresentation μ` to Young's
seminormal form, with the symmetric group on the labels `Fin μ.card` acting on both sides.

The equivalence is the restriction of a map out of the Young permutation module `M^μ`. Write
`v_U` for the basis vector of a standard tableau `U`.

* The adjacent transpositions inside the rows of the row-reading tableau `t^μ` fix `v_(t^μ)`, since
  their labels have axial distance `1`. These transpositions generate the Young subgroup of `μ`,
  which therefore fixes `v_(t^μ)`
  (`TauCeti.TypeAHeckeAlgebra.youngSubgroup_le_stabilizer_youngSeminormalRep`). So the tabloid
  `g {t^μ}` may be sent to `g v_(t^μ)`, which defines an equivariant map `M^μ → V`, onto by
  irreducibility.
* Dually, the adjacent transpositions inside the columns of the column-reading tableau `t_μ` negate
  `v_(t_μ)`, so its column group acts on `v_(t_μ)` by the sign
  (`TauCeti.TypeAHeckeAlgebra.youngSeminormalRep_apply_single_colSuperstandard`), and the column
  antisymmetrizer `b` of `t_μ` multiplies `v_(t_μ)` by the order of the column group.
* By James's lemma, `b` maps `M^μ` into the line of the polytabloid `e_(t_μ)`, inside `S^μ`. Applied
  to a preimage of `v_(t_μ)`, this shows that the map `M^μ → V` does not vanish on `S^μ`.

Both representations are irreducible, so Schur's lemma makes the restriction bijective. No
character theory, branching or classification of the simple modules is used.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.youngSeminormalRep`: Young's seminormal form of `Sₙ` over a field
  of characteristic zero.
* `TauCeti.TypeAHeckeAlgebra.permutationModuleToYoungSeminormal`: the equivariant map
  `M^μ → V`, `g {t^μ} ↦ g v_(t^μ)`.
* `TauCeti.TypeAHeckeAlgebra.spechtEquivYoungSeminormal`: its restriction to `S^μ`, an
  equivalence of representations.

## Main results

* `TauCeti.TypeAHeckeAlgebra.isIrreducible_youngSeminormalRep`: Young's seminormal form is
  irreducible.
* `TauCeti.TypeAHeckeAlgebra.youngSubgroup_le_stabilizer_youngSeminormalRep` and
  `TauCeti.TypeAHeckeAlgebra.youngSeminormalRep_apply_single_colSuperstandard`: the Young subgroup
  fixes the row-reading vector, and the column group acts on the column-reading vector by the sign.
* `TauCeti.TypeAHeckeAlgebra.spechtToYoungSeminormal_bijective`: the restriction to `S^μ` of the
  map out of `M^μ` is bijective.
* `TauCeti.TypeAHeckeAlgebra.spechtEquivYoungSeminormal_apply`: the equivalence is the map out of
  `M^μ`, evaluated on the vectors of `S^μ`.

## References

* A. Young, *On quantitative substitutional analysis* (sixth paper), Proc. London Math. Soc. (2)
  34 (1932), 196–230, for the seminormal form.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  682, Springer (1978), Lemma 4.6 and Corollary 4.9.
* A. Ram, *Seminormal representations of Weyl groups and Iwahori-Hecke algebras*, Proc. London
  Math. Soc. 75 (1997), 99–133.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau _root_.Representation

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

variable (K : Type*) [Field K] [CharZero K] (μ : YoungDiagram)

/-- At `q = 1` the additive content of a positive integer `d` is `d`, which does not vanish in
characteristic zero: this makes the seminormal representation at `q = 1` defined. -/
theorem additiveContent_one_sq_ne_zero {d : ℕ} (hd : 0 < d) :
    additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0 := by
  simpa [additiveContent_one] using hd.ne'

/-- The adjacent labels `i` and `i + 1` lie at the same level of `f` exactly when `f` takes the
same value at `⟨i + 1, _⟩` and at `⟨i, _⟩`. -/
private theorem mem_levelParabolicSet_iff_mk {n : ℕ} {α : Type*} {f : Fin n → α}
    {i : Fin (n - 1)} :
    i ∈ levelParabolicSet f ↔ f ⟨i + 1, by omega⟩ = f ⟨i, by omega⟩ := by
  rw [mem_levelParabolicSet, show BraidGroup.strand i = ⟨i, by omega⟩ from
    Fin.ext (BraidGroup.val_strand i), show BraidGroup.strandSucc i = ⟨i + 1, by omega⟩ from
    Fin.ext (BraidGroup.val_strandSucc i), eq_comm]

/-- **Young's seminormal form** of the symmetric group `Sₙ`, `n = μ.card`, over a field `K` of
characteristic zero, on the functions on the standard Young tableaux of shape `μ`: Hoefsmit's
seminormal representation of `H_n(1)` transported along
`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`, which sends `T_w` to `w`. If `d` is the axial
distance of the labels `i` and `i + 1` in a standard tableau `U`, the adjacent transposition `s_i`
sends the vector `v_U` to `(1 / d) v_U` when `|d| = 1`, to `(1 / d) v_U + v_(s_i U)` when
`d > 1`, and to `(1 / d) v_U + (1 - 1 / d²) v_(s_i U)` when `d < -1`. -/
noncomputable def youngSeminormalRep :
    Representation K (Equiv.Perm (Fin μ.card)) (StandardYoungTableau μ → K) :=
  groupRepresentationEquiv (permCoxeterSystem μ.card) inv_one.symm
    (seminormalRep 1 μ (fun _ hd _ => additiveContent_one_sq_ne_zero K hd))

/-- Young's seminormal form acts through the Hecke seminormal representation at `q = 1`. -/
theorem youngSeminormalRep_apply (σ : Equiv.Perm (Fin μ.card)) :
    youngSeminormalRep K μ σ =
      seminormalRep 1 μ (fun _ hd _ => additiveContent_one_sq_ne_zero K hd)
        (Tw 1 (permCoxeterSystem μ.card) σ) :=
  groupRepresentationEquiv_apply _ _ _ σ

/-- **Young's seminormal form at a row or column neighbour.** If the labels `i` and `i + 1` lie
next to each other in a row (axial distance `1`) or a column (axial distance `-1`) of `U`, the
adjacent transposition `s_i` multiplies the vector of `U` by this axial distance. -/
theorem youngSeminormalRep_simple_single_of_abs_eq_one (i : Fin (μ.card - 1))
    (U : StandardYoungTableau μ) (h : |axialDistance U.toTableau i (by omega)| = 1) :
    youngSeminormalRep K μ ((permCoxeterSystem μ.card).simple i) (Pi.single U 1) =
      (axialDistance U.toTableau i (by omega) : K) • Pi.single U 1 := by
  rw [youngSeminormalRep_apply, Tw_simple, seminormalRep_T_single_of_abs_eq_one _ _ h,
    Units.val_one, one_pow, inv_one, Units.val_one, one_mul, seminormalDiag_one_left]
  rcases abs_eq_abs.mp (h.trans abs_one.symm) with h' | h' <;> simp [h']

/-- **Young's seminormal form above the row neighbours.** If the axial distance `d` of the labels
`i` and `i + 1` in `U` is greater than `1`, the adjacent transposition `s_i` sends the vector of
`U` to `(1 / d) v_U + v_(s_i U)`. -/
theorem youngSeminormalRep_simple_single_of_one_lt (i : Fin (μ.card - 1))
    (U : StandardYoungTableau μ) (h : 1 < axialDistance U.toTableau i (by omega)) :
    youngSeminormalRep K μ ((permCoxeterSystem μ.card).simple i) (Pi.single U 1) =
      (axialDistance U.toTableau i (by omega) : K)⁻¹ • Pi.single U 1 +
        Pi.single (U.swap i (by omega) (h.trans_le (le_abs_self _)).ne') 1 := by
  rw [youngSeminormalRep_apply, Tw_simple,
    seminormalRep_T_single_of_abs_ne_one _ _ (h.trans_le (le_abs_self _)).ne',
    seminormalOffDiag_of_lt_neg_one (neg_lt_neg h)]
  simp

/-- **Young's seminormal form below the column neighbours.** If the axial distance `d` of the
labels `i` and `i + 1` in `U` is less than `-1`, the adjacent transposition `s_i` sends the vector
of `U` to `(1 / d) v_U + (1 - 1 / d²) v_(s_i U)`. -/
theorem youngSeminormalRep_simple_single_of_lt_neg_one (i : Fin (μ.card - 1))
    (U : StandardYoungTableau μ) (h : axialDistance U.toTableau i (by omega) < -1) :
    youngSeminormalRep K μ ((permCoxeterSystem μ.card).simple i) (Pi.single U 1) =
      (axialDistance U.toTableau i (by omega) : K)⁻¹ • Pi.single U 1 +
        (1 - ((axialDistance U.toTableau i (by omega) : K) ^ 2)⁻¹) •
          Pi.single (U.swap i (by omega) ((lt_neg.mp h).trans_le (neg_le_abs _)).ne') 1 := by
  rw [youngSeminormalRep_apply, Tw_simple,
    seminormalRep_T_single_of_abs_ne_one _ _ ((lt_neg.mp h).trans_le (neg_le_abs _)).ne',
    seminormalOffDiag_of_one_lt (lt_neg.mp h)]
  simp only [Units.val_one, one_pow, inv_one, one_mul, seminormalDiag_one_left, Int.cast_neg]
  congr 2
  ring

/-- **The Young subgroup fixes the row-reading vector.** The adjacent transpositions inside a row
of the row-reading tableau `t^μ` fix its vector `v_(t^μ)`, and they generate the Young subgroup
of the shape of `μ`. -/
theorem youngSubgroup_le_stabilizer_youngSeminormalRep :
    youngSubgroup (shapePartition μ) ≤
      (youngSeminormalRep K μ).stabilizer
        (Pi.single (StandardYoungTableau.rowSuperstandard μ) 1) := by
  rw [← parabolic_youngParabolicSet_eq_youngSubgroup,
    ← YoungDiagram.levelParabolicSet_rowIndex_rowSuperstandard, CoxeterSystem.parabolic_le_iff]
  intro i hi
  have h : axialDistance (StandardYoungTableau.rowSuperstandard μ).toTableau i (by omega) = 1 :=
    (StandardYoungTableau.axialDistance_eq_one_iff _ _ _).mpr (mem_levelParabolicSet_iff_mk.mp hi)
  rw [mem_stabilizer,
    youngSeminormalRep_simple_single_of_abs_eq_one K μ i _ (by rw [h, abs_one]), h, Int.cast_one,
    one_smul]

/-- The column group of the column-reading tableau fixes its vector in the sign twist of Young's
seminormal form: its generators negate the vector. -/
private theorem colSubgroup_le_stabilizer_charTwist_youngSeminormalRep :
    colSubgroup (StandardYoungTableau.colSuperstandard μ).toTableau ≤
      (charTwist (signLinearCharacter K (Fin μ.card)) (youngSeminormalRep K μ)).stabilizer
        (Pi.single (StandardYoungTableau.colSuperstandard μ) 1) := by
  rw [← parabolic_levelParabolicSet_colIndex_colSuperstandard, CoxeterSystem.parabolic_le_iff]
  intro i hi
  have h : axialDistance (StandardYoungTableau.colSuperstandard μ).toTableau i (by omega) = -1 :=
    (StandardYoungTableau.axialDistance_eq_neg_one_iff _ _ _).mpr
      (mem_levelParabolicSet_iff_mk.mp hi)
  rw [mem_stabilizer, charTwist_apply_apply,
    youngSeminormalRep_simple_single_of_abs_eq_one K μ i _ (by rw [h, abs_neg, abs_one]), h,
    coe_signLinearCharacter_apply, permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
    Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc i)]
  simp

/-- **The column group acts on the column-reading vector by the sign.** The adjacent
transpositions inside a column of the column-reading tableau `t_μ` negate its vector `v_(t_μ)`,
and they generate the column group of `t_μ`. -/
theorem youngSeminormalRep_apply_single_colSuperstandard {σ : Equiv.Perm (Fin μ.card)}
    (hσ : σ ∈ colSubgroup (StandardYoungTableau.colSuperstandard μ).toTableau) :
    youngSeminormalRep K μ σ (Pi.single (StandardYoungTableau.colSuperstandard μ) 1) =
      ((Equiv.Perm.sign σ : ℤ) : K) •
        Pi.single (StandardYoungTableau.colSuperstandard μ) 1 := by
  have h := mem_stabilizer.mp (colSubgroup_le_stabilizer_charTwist_youngSeminormalRep K μ hσ)
  rw [charTwist_apply_apply, coe_signLinearCharacter_apply] at h
  conv_rhs => rw [← h, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The column antisymmetrizer of the column-reading tableau does not kill its vector in Young's
seminormal form: it multiplies it by the order of the column group. -/
private theorem asAlgebraHom_columnAntisymmetrizer_youngSeminormalRep_ne_zero :
    (youngSeminormalRep K μ).asAlgebraHom
        (columnAntisymmetrizer (R := K) (StandardYoungTableau.colSuperstandard μ).toTableau)
        (Pi.single (StandardYoungTableau.colSuperstandard μ) 1) ≠ 0 := by
  rw [asAlgebraHom_columnAntisymmetrizer_apply]
  have hterm : ∀ τ : colSubgroup (StandardYoungTableau.colSuperstandard μ).toTableau,
      ((Equiv.Perm.sign (τ : Equiv.Perm (Fin μ.card)) : ℤ) : K) •
          youngSeminormalRep K μ τ (Pi.single (StandardYoungTableau.colSuperstandard μ) 1) =
        Pi.single (StandardYoungTableau.colSuperstandard μ) 1 := fun τ => by
    rw [youngSeminormalRep_apply_single_colSuperstandard K μ τ.property, smul_smul, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, Finset.sum_const, Finset.card_univ]
  exact smul_ne_zero Fintype.card_ne_zero (Pi.single_ne_zero_iff.mpr one_ne_zero)

/-- **Young's seminormal form is irreducible.** It is the seminormal representation of `H_n(1)`,
whose image is the whole endomorphism algebra, transported along the identification of `H_n(1)`
with the group algebra. -/
instance isIrreducible_youngSeminormalRep : (youngSeminormalRep K μ).IsIrreducible := by
  have : Nonempty (StandardYoungTableau μ) := ⟨StandardYoungTableau.rowSuperstandard μ⟩
  refine isIrreducible_of_asAlgebraHom_surjective _ fun f => ?_
  obtain ⟨x, rfl⟩ :=
    seminormalRep_surjective (q := (1 : Kˣ)) (fun _ hd _ => additiveContent_one_sq_ne_zero K hd) f
  exact ⟨groupAlgebraEquiv (permCoxeterSystem μ.card) inv_one.symm x, by
    rw [youngSeminormalRep, asAlgebraHom_groupRepresentationEquiv, AlgEquiv.symm_apply_apply]⟩

/-- The equivariant map from the Young permutation module `M^μ` to Young's seminormal form that
sends the tabloid `g {t^μ}` to `g v_(t^μ)`, the image of the vector of the row-reading tableau.
It is well defined because the Young subgroup fixes `v_(t^μ)`
(`TauCeti.TypeAHeckeAlgebra.youngSubgroup_le_stabilizer_youngSeminormalRep`). -/
noncomputable def permutationModuleToYoungSeminormal :
    IntertwiningMap (permutationModule (R := K) (shapePartition μ)).ρ (youngSeminormalRep K μ) :=
  (youngSeminormalRep K μ).cosetLift _ _ (youngSubgroup_le_stabilizer_youngSeminormalRep K μ)

/-- `TauCeti.TypeAHeckeAlgebra.permutationModuleToYoungSeminormal` sends the tabloid `g {t^μ}`
to `g v_(t^μ)`. -/
@[simp]
theorem permutationModuleToYoungSeminormal_single (g : Equiv.Perm (Fin μ.card)) (c : K) :
    permutationModuleToYoungSeminormal K μ
        (MonoidAlgebra.single (g : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) c) =
      c • youngSeminormalRep K μ g (Pi.single (StandardYoungTableau.rowSuperstandard μ) 1) :=
  cosetLift_single _ _ _ g c

/-- The map from `M^μ` to Young's seminormal form is onto: its image contains the nonzero vector of
the row-reading tableau, and Young's seminormal form is irreducible. -/
theorem permutationModuleToYoungSeminormal_surjective :
    Function.Surjective (permutationModuleToYoungSeminormal K μ) := by
  refine (IsIrreducible.surjective_or_eq_zero _).resolve_right fun h => ?_
  have h1 := permutationModuleToYoungSeminormal_single K μ 1 1
  rw [h, IntertwiningMap.coe_zero, Pi.zero_apply, map_one, one_apply_eq_self, one_smul] at h1
  exact Pi.single_ne_zero_iff.mpr one_ne_zero h1.symm

/-! ### Comparison with the Specht module over `ℚ` -/

/-- The restriction to the Specht module `S^μ ⊆ M^μ` of the map from `M^μ` to Young's seminormal
form. -/
noncomputable def spechtToYoungSeminormal :
    IntertwiningMap (spechtSubrepresentation (R := ℚ) μ).toRepresentation
      (youngSeminormalRep ℚ μ) :=
  (permutationModuleToYoungSeminormal ℚ μ).comp (spechtSubrepresentation (R := ℚ) μ).subtype

/-- `TauCeti.TypeAHeckeAlgebra.spechtToYoungSeminormal` is the map from `M^μ` to Young's
seminormal form, evaluated on the vectors of `S^μ`. -/
@[simp]
theorem spechtToYoungSeminormal_apply (v : (spechtSubrepresentation (R := ℚ) μ).toSubmodule) :
    spechtToYoungSeminormal μ v = permutationModuleToYoungSeminormal ℚ μ v := by
  rw [spechtToYoungSeminormal, IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]

/-- The restriction to `S^μ` of the map from `M^μ` to Young's seminormal form is not zero: the
column antisymmetrizer of the column-reading tableau maps a preimage of its vector into `S^μ`,
to a vector with nonzero image. -/
private theorem spechtToYoungSeminormal_ne_zero : spechtToYoungSeminormal μ ≠ 0 := by
  set t := (StandardYoungTableau.colSuperstandard μ).toTableau
  obtain ⟨x, hx⟩ := permutationModuleToYoungSeminormal_surjective ℚ μ
    (Pi.single (StandardYoungTableau.colSuperstandard μ) 1)
  obtain ⟨κ, hκ⟩ := exists_eq_smul_polytabloid t x
  have hmem : κ • polytabloid (R := ℚ) t ∈ (spechtSubrepresentation (R := ℚ) μ).toSubmodule :=
    Submodule.smul_mem _ κ (polytabloid_mem_spechtSubrepresentation t)
  intro h
  apply asAlgebraHom_columnAntisymmetrizer_youngSeminormalRep_ne_zero ℚ μ
  have h0 := DFunLike.congr_fun h ⟨_, hmem⟩
  rw [IntertwiningMap.coe_zero, Pi.zero_apply, spechtToYoungSeminormal_apply] at h0
  rw [← hx, ← IntertwiningMap.apply_asAlgebraHom, hκ]
  exact h0

/-- **Young's seminormal form is the Specht module.** The restriction to `S^μ` of the map from
`M^μ` to Young's seminormal form is bijective, by Schur's lemma for these two irreducible
representations. -/
theorem spechtToYoungSeminormal_bijective : Function.Bijective (spechtToYoungSeminormal μ) :=
  have := isIrreducible_spechtSubrepresentation μ
  (IsIrreducible.bijective_or_eq_zero _).resolve_right (spechtToYoungSeminormal_ne_zero μ)

/-- **Young's seminormal form is the Specht module**: the equivalence of representations of
`S_(μ.card)` over `ℚ` from the polytabloid Specht module `S^μ` to Young's seminormal form, given by
the restriction of the map from `M^μ` that sends the tabloid `g {t^μ}` to `g v_(t^μ)`. -/
noncomputable def spechtEquivYoungSeminormal :
    (spechtSubrepresentation (R := ℚ) μ).toRepresentation.Equiv (youngSeminormalRep ℚ μ) :=
  (spechtToYoungSeminormal μ).ofBijective (spechtToYoungSeminormal_bijective μ)

/-- `TauCeti.TypeAHeckeAlgebra.spechtEquivYoungSeminormal` is the map from `M^μ` to Young's
seminormal form, evaluated on the vectors of `S^μ`. -/
@[simp]
theorem spechtEquivYoungSeminormal_apply
    (v : (spechtSubrepresentation (R := ℚ) μ).toSubmodule) :
    spechtEquivYoungSeminormal μ v = permutationModuleToYoungSeminormal ℚ μ v := by
  rw [spechtEquivYoungSeminormal, IntertwiningMap.coe_ofBijective, spechtToYoungSeminormal_apply]

end TauCeti.TypeAHeckeAlgebra
