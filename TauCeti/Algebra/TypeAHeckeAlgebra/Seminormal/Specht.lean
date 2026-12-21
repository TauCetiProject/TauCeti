/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Seminormal
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
import TauCeti.RepresentationTheory.Irreducible

/-!
# Young's seminormal form is the Specht module

At `q = 1` the type-A Hecke algebra is the group algebra of the symmetric group
(`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`), and Hoefsmit's seminormal representation
`TauCeti.TypeAHeckeAlgebra.seminormalRep` becomes **Young's seminormal form**
`TauCeti.TypeAHeckeAlgebra.youngSeminormalRep K μ` of `Sₙ`, `n = μ.card`, on the functions on the
standard Young tableaux of shape `μ`, over a field `K` of characteristic zero. This file proves
that it is the Specht module:
`TauCeti.TypeAHeckeAlgebra.spechtEquivYoungSeminormal K μ` is an explicit equivalence of
representations from the polytabloid Specht module `TauCeti.spechtSubrepresentation μ` to Young's
seminormal form, with the symmetric group on the labels `Fin μ.card` acting on both sides.

The equivalence composes the inverse of the specialization
`TauCeti.TypeAHeckeAlgebra.youngPolytabloidSubmoduleEquiv` with the Hecke-module equivalence
`TauCeti.TypeAHeckeAlgebra.youngPolytabloidSeminormalEquiv` at `q = 1`. Thus the comparison
uses the existing Hecke-module construction over every field of characteristic zero.

## Main results

* `TauCeti.TypeAHeckeAlgebra.youngSeminormalRep`: Young's seminormal form of `Sₙ`.
* `TauCeti.TypeAHeckeAlgebra.isIrreducible_youngSeminormalRep`: irreducibility.
* `TauCeti.TypeAHeckeAlgebra.spechtEquivYoungSeminormal`: the equivalence with the Specht module.
* `TauCeti.TypeAHeckeAlgebra.spechtEquivSeminormalBlock`: the partition-labelled comparison
  with the blocks of the split Hecke algebra at parameter one.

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

variable (K : Type*) [Field K] [CharZero K] (μ : YoungDiagram)

/-- At `q = 1` the additive content of a positive integer `d` is `d`, which does not vanish in
characteristic zero: this makes the seminormal representation at `q = 1` defined. -/
private theorem additiveContent_one_sq_ne_zero {d : ℕ} (hd : 0 < d) :
    additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0 :=
  additiveContent_sq_natCast_ne_zero_of_eq_inv inv_one.symm hd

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
      seminormalRep 1 μ (by exact fun _ hd _ => additiveContent_one_sq_ne_zero K hd)
        (Tw 1 (permCoxeterSystem μ.card) σ) :=
  groupRepresentationEquiv_apply _ _ _ σ

/-- The group-algebra action of Young's seminormal form is the seminormal Hecke action
transported along `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`. -/
@[simp]
theorem asAlgebraHom_youngSeminormalRep (a : MonoidAlgebra K (Equiv.Perm (Fin μ.card))) :
    (youngSeminormalRep K μ).asAlgebraHom a =
      seminormalRep 1 μ (by exact fun _ hd _ => additiveContent_one_sq_ne_zero K hd)
        ((groupAlgebraEquiv (permCoxeterSystem μ.card) inv_one.symm).symm a) :=
  asAlgebraHom_groupRepresentationEquiv _ _ _ _

/-- **Young's seminormal form at a row or column neighbour.** If the labels `i` and `i + 1` lie
next to each other in a row (axial distance `1`) or a column (axial distance `-1`) of `U`, the
adjacent transposition `s_i` multiplies the vector of `U` by this axial distance. -/
theorem youngSeminormalRep_simple_single_of_abs_eq_one (i : Fin (μ.card - 1))
    (U : StandardYoungTableau μ) (h : |axialDistance U.toTableau i (by omega)| = 1) :
    youngSeminormalRep K μ ((permCoxeterSystem μ.card).simple i) (Pi.single U 1) =
      (axialDistance U.toTableau i (by omega) : K) • Pi.single U 1 := by
  rw [youngSeminormalRep_apply, Tw_simple, seminormalRep_T_single_of_abs_eq_one _ _ h]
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
  simp
  ring

/-- **Young's seminormal form is irreducible.** It is the seminormal representation of `H_n(1)`,
whose image is the whole endomorphism algebra, transported along the identification of `H_n(1)`
with the group algebra. -/
instance isIrreducible_youngSeminormalRep : (youngSeminormalRep K μ).IsIrreducible := by
  have : Nonempty (StandardYoungTableau μ) := ⟨StandardYoungTableau.rowSuperstandard μ⟩
  refine isIrreducible_of_asAlgebraHom_surjective _ fun f => ?_
  obtain ⟨x, rfl⟩ :=
    seminormalRep_surjective (q := (1 : Kˣ)) (fun _ hd _ => additiveContent_one_sq_ne_zero K hd) f
  exact ⟨groupAlgebraEquiv (permCoxeterSystem μ.card) inv_one.symm x, by
    rw [asAlgebraHom_youngSeminormalRep, AlgEquiv.symm_apply_apply]⟩

omit [CharZero K] in
/-- At parameter one, the polytabloid Specht module is the seminormal representation
whenever the additive contents up to the diagram size do not vanish. -/
noncomputable def spechtEquivSeminormalRep
    (hn : ∀ d : ℕ, 0 < d → d ≤ μ.card → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0) :
    (spechtSubrepresentation (R := K) μ).toRepresentation.Equiv
      (groupRepresentationEquiv (permCoxeterSystem μ.card) inv_one.symm
        (seminormalRep 1 μ (fun d hd hdn => hn d hd hdn.le))) where
  toLinearEquiv := (youngPolytabloidSubmoduleEquiv μ).symm.trans
    (youngPolytabloidSeminormalEquiv hn)
  isIntertwining' := by
    intro σ
    apply LinearMap.ext
    intro v
    dsimp
    rw [groupRepresentationEquiv_apply, ← youngPolytabloidSeminormalEquiv_smul,
      YoungDiagram.youngPolytabloidSubmoduleEquiv_symm_apply]

omit [CharZero K] in
/-- The comparison applies the seminormal equivalence to the inverse polytabloid specialization. -/
@[simp]
theorem spechtEquivSeminormalRep_apply
    (hn : ∀ d : ℕ, 0 < d → d ≤ μ.card → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0)
    (v : (spechtSubrepresentation (R := K) μ).toSubmodule) :
    spechtEquivSeminormalRep K μ hn v =
      youngPolytabloidSeminormalEquiv hn ((youngPolytabloidSubmoduleEquiv μ).symm v) := (rfl)

/-- **Young's seminormal form is the Specht module.** Specialize the comparison with the
Hecke seminormal representation using nonvanishing of positive integers in characteristic zero. -/
noncomputable def spechtEquivYoungSeminormal :
    (spechtSubrepresentation (R := K) μ).toRepresentation.Equiv (youngSeminormalRep K μ) :=
  spechtEquivSeminormalRep K μ (fun _ hd _ => additiveContent_one_sq_ne_zero K hd)

/-- The Specht comparison evaluates the Hecke seminormal equivalence on the inverse
specialization of a Specht vector. -/
@[simp]
theorem spechtEquivYoungSeminormal_apply
    (v : (spechtSubrepresentation (R := K) μ).toSubmodule) :
    spechtEquivYoungSeminormal K μ v =
      youngPolytabloidSeminormalEquiv (q := (1 : Kˣ))
        (by exact fun _ hd _ => additiveContent_one_sq_ne_zero K hd)
        ((youngPolytabloidSubmoduleEquiv μ).symm v) := (rfl)

omit [CharZero K] in
/-- At parameter one the partition-labelled seminormal block is the Specht module of the
same partition. The equivalence uses Young's polytabloid comparison, with the cardinality
transport matching the partition-labelled Specht representation. -/
noncomputable def spechtEquivSeminormalBlock {n : ℕ} (ν : n.Partition)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0) :
    _root_.Representation.Equiv (spechtModule (R := K) ν).ρ
      (groupRepresentationEquiv (permCoxeterSystem n) inv_one.symm (seminormalBlockRep hn ν)) where
  toLinearEquiv := (spechtEquivSeminormalRep K (YoungDiagram.ofPartition ν)
    (fun d hd hdn => hn d hd (hdn.trans_eq (YoungDiagram.card_ofPartition ν)))).toLinearEquiv
  isIntertwining' σ := by
    -- The two actions use the same permutation after transporting the strand count.
    have hcast : ∀ {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)),
        (AlgEquiv.cast h : TypeAHeckeAlgebra K 1 a ≃ₐ[K] TypeAHeckeAlgebra K 1 b)
          (Tw 1 (permCoxeterSystem a) g) =
            Tw 1 (permCoxeterSystem b) ((finCongr h).permCongr g) := by
      rintro a b rfl g
      rfl
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply]
    rw [spechtModule_ρ_apply, groupRepresentationEquiv_apply,
      seminormalBlockRep_apply_eq_seminormalRep, hcast]
    simpa only [LinearMap.comp_apply, groupRepresentationEquiv_apply] using DFunLike.congr_fun
      ((spechtEquivSeminormalRep K (YoungDiagram.ofPartition ν)
        (fun d hd hdn => hn d hd (hdn.trans_eq (YoungDiagram.card_ofPartition ν)))).isIntertwining'
        ((finCongr (YoungDiagram.card_ofPartition ν).symm).permCongr σ)) v

omit [CharZero K] in
/-- The partition-labelled comparison evaluates the Hecke seminormal equivalence on the
inverse specialization of a Specht vector. -/
@[simp]
theorem spechtEquivSeminormalBlock_apply {n : ℕ} (ν : n.Partition)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0)
    (v : spechtModule (R := K) ν) :
    spechtEquivSeminormalBlock K ν hn v =
      youngPolytabloidSeminormalEquiv (q := (1 : Kˣ))
        (fun d hd hdn => hn d hd (hdn.trans_eq (YoungDiagram.card_ofPartition ν)))
        ((youngPolytabloidSubmoduleEquiv (YoungDiagram.ofPartition ν)).symm v) := (rfl)

end TauCeti.TypeAHeckeAlgebra
