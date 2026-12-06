/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
public import TauCeti.Combinatorics.Young.RowStandardTableau.Corner
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Corner embeddings of integral Young permutation modules

For a removable corner `c` of `μ`, extend a row-standard tableau of `μ.erase c` by
putting the largest label in `c`. The associated map of Dipper–James bases embeds the
smaller Young permutation module in the larger one. Its image is precisely the span of
the basis vectors whose largest label occupies `c`, and it intertwines the action of the
smaller Hecke algebra along the last-strand inclusion.

These ambient maps give the corner coordinates used in tableau branching filtrations.
The results hold over every commutative ring and unit parameter, including singular
parameters. They concern Young permutation modules; they do not assert a splitting of
Specht modules at singular parameters. Row-standard tableaux whose largest label lies
at a nonremovable row end are not covered by a corner summand.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau BraidGroup

variable {R : Type*} [CommRing R] (q : Rˣ) {μ : YoungDiagram} {c : ℕ × ℕ}

/-- Extend the row-standard basis by restoring the corner with the largest label. -/
noncomputable def youngPermutationModuleCornerMap (hc : μ.IsCorner c) :
    youngPermutationModule (R := R) q (shapePartition (μ.erase c)) →ₗ[R]
      youngPermutationModule q (shapePartition μ) :=
  (youngPermutationModuleBasis q (μ.erase c)).constr R
    (fun t => youngPermutationModuleBasis q μ (RowStandardTableau.extend hc t))

/-- The corner map extends the indexing tableau of a Dipper–James basis vector. -/
@[simp]
theorem youngPermutationModuleCornerMap_basis (hc : μ.IsCorner c)
    (t : RowStandardTableau (μ.erase c)) :
    youngPermutationModuleCornerMap q hc (youngPermutationModuleBasis q (μ.erase c) t) =
      youngPermutationModuleBasis q μ (RowStandardTableau.extend hc t) := by
  simp [youngPermutationModuleCornerMap]

/-- The corner map is injective over arbitrary coefficient rings. -/
theorem youngPermutationModuleCornerMap_injective (hc : μ.IsCorner c) :
    Function.Injective (youngPermutationModuleCornerMap (R := R) q hc) := by
  apply LinearMap.injective_of_linearIndependent (youngPermutationModuleBasis q (μ.erase c)).span_eq
  simpa only [Function.comp_def, youngPermutationModuleCornerMap_basis] using
    (youngPermutationModuleBasis (R := R) q μ).linearIndependent.comp _
      (RowStandardTableau.extend_injective hc)

/-- The image is exactly the span of the largest-label corner fibre. -/
theorem range_youngPermutationModuleCornerMap (hc : μ.IsCorner c) :
    LinearMap.range (youngPermutationModuleCornerMap (R := R) q hc) =
      Submodule.span R
        (youngPermutationModuleBasis q μ ''
          {t : RowStandardTableau μ | (t ⟨c, hc.mem⟩).val = (μ.erase c).card}) := by
  rw [youngPermutationModuleCornerMap, Module.Basis.constr_range]
  have hf : Set.range (RowStandardTableau.extend hc) =
      {t : RowStandardTableau μ | (t ⟨c, hc.mem⟩).val = (μ.erase c).card} :=
    Set.ext (RowStandardTableau.mem_range_extend_iff hc)
  rw [← hf, ← Set.range_comp]
  rfl

/-- The coordinate at an extended tableau is the corresponding old coordinate. -/
@[simp]
theorem youngPermutationModuleBasis_repr_cornerMap (hc : μ.IsCorner c)
    (v : youngPermutationModule (R := R) q (shapePartition (μ.erase c)))
    (t : RowStandardTableau (μ.erase c)) :
    (youngPermutationModuleBasis q μ).repr (youngPermutationModuleCornerMap q hc v)
        (RowStandardTableau.extend hc t) =
      (youngPermutationModuleBasis q (μ.erase c)).repr v t := by
  have h : ((youngPermutationModuleBasis q μ).coord (RowStandardTableau.extend hc t)).comp
      (youngPermutationModuleCornerMap q hc) =
      (youngPermutationModuleBasis q (μ.erase c)).coord t :=
    (youngPermutationModuleBasis q (μ.erase c)).ext fun s => by
      simp [Finsupp.single_apply, RowStandardTableau.extend_injective hc |>.eq_iff]
  exact LinearMap.congr_fun h v

/-- The corner map has zero coordinate at every tableau outside the corner fibre. -/
@[simp]
theorem youngPermutationModuleBasis_repr_cornerMap_of_ne (hc : μ.IsCorner c)
    (v : youngPermutationModule (R := R) q (shapePartition (μ.erase c)))
    (t : RowStandardTableau μ) (ht : (t ⟨c, hc.mem⟩).val ≠ (μ.erase c).card) :
    (youngPermutationModuleBasis q μ).repr (youngPermutationModuleCornerMap q hc v) t = 0 := by
  have h : ((youngPermutationModuleBasis q μ).coord t).comp
      (youngPermutationModuleCornerMap q hc) = 0 :=
    (youngPermutationModuleBasis q (μ.erase c)).ext fun s => by
      have hne : RowStandardTableau.extend hc s ≠ t := fun h =>
        ht ((RowStandardTableau.mem_range_extend_iff hc t).mp ⟨s, h⟩)
      simp [Ne.symm hne]
  exact LinearMap.congr_fun h v

/-- Distinct corners give disjoint embedded Young permutation modules. -/
theorem disjoint_range_youngPermutationModuleCornerMap (hc : μ.IsCorner c)
    {d : ℕ × ℕ} (hd : μ.IsCorner d) (hne : c ≠ d) :
    Disjoint (LinearMap.range (youngPermutationModuleCornerMap (R := R) q hc))
      (LinearMap.range (youngPermutationModuleCornerMap q hd)) := by
  rw [range_youngPermutationModuleCornerMap, range_youngPermutationModuleCornerMap]
  apply (youngPermutationModuleBasis q μ).linearIndependent.disjoint_span_image
  refine Set.disjoint_left.mpr fun t ht hu => hne ?_
  have hcard : (μ.erase c).card = (μ.erase d).card := by
    have := hc.card_erase
    have := hd.card_erase
    omega
  exact congrArg Subtype.val (t.injective (Fin.ext (ht.trans (hcard.trans hu.symm))))

/-- Corner extension intertwines every old Hecke generator. -/
theorem youngPermutationModuleCornerMap_T_smul (hc : μ.IsCorner c)
    (i : Fin ((μ.erase c).card - 1))
    (v : youngPermutationModule (R := R) q (shapePartition (μ.erase c))) :
    youngPermutationModuleCornerMap q hc (T q i • v) =
      T (n := μ.card) q (Fin.castLE (Nat.pred_le_pred (Nat.le_of_succ_le hc.card_erase.le)) i) •
        youngPermutationModuleCornerMap q hc v := by
  let j : Fin (μ.card - 1) := Fin.castLE (Nat.pred_le_pred (Nat.le_of_succ_le hc.card_erase.le)) i
  have hrow (t : RowStandardTableau (μ.erase c)) :
      rowIndex (RowStandardTableau.extend hc t).toTableau (strand j) =
        rowIndex t.toTableau (strand i) ∧
      rowIndex (RowStandardTableau.extend hc t).toTableau (strandSucc j) =
        rowIndex t.toTableau (strandSucc i) := by
    have h1 : strand j = Fin.cast hc.card_erase (strand i).castSucc := by
      apply Fin.ext
      simp only [val_strand, Fin.val_cast, Fin.val_castSucc, j, Fin.val_castLE]
    have h2 : strandSucc j = Fin.cast hc.card_erase (strandSucc i).castSucc := by
      apply Fin.ext
      simp only [val_strandSucc, Fin.val_cast, Fin.val_castSucc, j, Fin.val_castLE]
    simp only [h1, h2, RowStandardTableau.rowIndex_extend, and_self]
  -- Basis extensionality reduces the linear intertwining identity to the three row cases.
  let left := (youngPermutationModuleCornerMap (R := R) q hc).comp
    (DistribSMul.toLinearMap R _ (T q i))
  let right := (DistribSMul.toLinearMap R _ (T q j)).comp
    (youngPermutationModuleCornerMap (R := R) q hc)
  have heq : left = right := (youngPermutationModuleBasis q (μ.erase c)).ext fun t => by
    simp only [left, right, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
      T_smul_youngPermutationModuleBasis, youngPermutationModuleCornerMap_basis,
      (hrow t).1, (hrow t).2]
    split_ifs <;> simp [RowStandardTableau.extend_transposition_smul, j]
  exact LinearMap.congr_fun heq v

/-- The corner map intertwines the full smaller algebra along the last-strand inclusion.
The cast identifies the strand count after restoring the corner with `μ.card`. -/
theorem youngPermutationModuleCornerMap_smul (hc : μ.IsCorner c)
    (h : TypeAHeckeAlgebra R q (μ.erase c).card)
    (v : youngPermutationModule (R := R) q (shapePartition (μ.erase c))) :
    youngPermutationModuleCornerMap q hc (h • v) =
      (AlgEquiv.cast hc.card_erase : TypeAHeckeAlgebra R q ((μ.erase c).card + 1) ≃ₐ[R]
        TypeAHeckeAlgebra R q μ.card) (strandIncl R q (μ.erase c).card h) •
          youngPermutationModuleCornerMap q hc v := by
  let f : TypeAHeckeAlgebra R q (μ.erase c).card →ₐ[R] TypeAHeckeAlgebra R q μ.card :=
    (AlgEquiv.cast hc.card_erase).toAlgHom.comp (strandIncl R q (μ.erase c).card)
  have hf (i : Fin ((μ.erase c).card - 1)) :
      f (T q i) = T q (Fin.castLE (Nat.pred_le_pred (Nat.le_of_succ_le hc.card_erase.le)) i) := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandIncl_T, cast_T]
    congr 1
  have hh : h ∈ Algebra.adjoin R (Set.range (T (n := (μ.erase c).card) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hh using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact (youngPermutationModuleCornerMap_T_smul q hc i v).trans
      (congrArg (fun x => x • youngPermutationModuleCornerMap q hc v) (hf i).symm)
  | algebraMap r =>
    simp only [AlgHom.commutes, AlgEquiv.commutes, IsScalarTower.algebraMap_smul, map_smul]
  | add x y _ _ hx hy => simp only [add_smul, map_add, hx, hy]
  | mul x y _ _ hx hy => simp only [mul_smul, map_mul, hx, hy]

/-- **Restoring the last box on Young permutation modules.** For a corner `c` at the end of the
last row of `μ` and a row-standard tableau `s` of `μ.erase c`, the Dipper–James basis vector
`T_(d(s⁺)) x_μ` of the tableau `s⁺` with the largest label restored at `c` is
`T_(d(s)) x_μ`, with `T_(d(s))` read on one more strand. -/
theorem Tw_rowYoungConjugator_extend_mul (hc : μ.IsCorner c)
    (hlast : μ.colLen 0 = c.1 + 1) (s : RowStandardTableau (μ.erase c)) :
    Tw q (permCoxeterSystem μ.card)
          (rowYoungConjugator (RowStandardTableau.extend hc s).toTableau) *
        youngRowSymmetrizer q (shapePartition μ) =
      AlgEquiv.cast (R := R) (A := TypeAHeckeAlgebra R q) hc.card_erase
          (strandIncl R q _ (Tw q (permCoxeterSystem _) (rowYoungConjugator s.toTableau))) *
        youngRowSymmetrizer q (shapePartition μ) := by
  -- Both sides are images of Dipper–James basis vectors under the corner embedding.
  have h := youngPermutationModuleCornerMap_smul q hc
    (Tw q (permCoxeterSystem _) (rowYoungConjugator s.toTableau))
    (youngPermutationModuleBasis q (μ.erase c) (RowStandardTableau.rowSuperstandard _))
  have hb : Tw q (permCoxeterSystem _) (rowYoungConjugator s.toTableau) •
      youngPermutationModuleBasis q (μ.erase c) (RowStandardTableau.rowSuperstandard _) =
      youngPermutationModuleBasis (R := R) q (μ.erase c) s := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul, coe_youngPermutationModuleBasis_rowSuperstandard,
      coe_youngPermutationModuleBasis]
  rw [hb, youngPermutationModuleCornerMap_basis, youngPermutationModuleCornerMap_basis,
    RowStandardTableau.extend_rowSuperstandard hc hlast] at h
  have h' := congrArg Subtype.val h
  rwa [Submodule.coe_smul, smul_eq_mul, coe_youngPermutationModuleBasis,
    coe_youngPermutationModuleBasis_rowSuperstandard] at h'

end TauCeti.TypeAHeckeAlgebra
