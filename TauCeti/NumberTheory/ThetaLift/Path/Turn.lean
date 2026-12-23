/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.Path.Datum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.LinearAlgebra.Matrix.Trace.ColumnFourier
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Fourier.FiniteAbelian.TorsionCoefficients
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.MulChar.Lemmas
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal

/-!
# Turning a path datum at a square

A turn of a path replaces two sides of a square by its two other sides. The old path has the
edges `V' → W₁` and `U' → W₂`, the new one the edges `W₁ → V` and `W₂ → U`. Here `U'` is `V'`
with the basis enlarged by a type `T`, and `U` is `V` enlarged by `T` in the same way: off the
diagonal of the two grids `T` is empty, on the diagonal it indexes one line
(`TauCeti.ThetaLift.Corner`).

On the old edges a tuple carries a matrix `y = (y₁; y₂) : V' → W₁ ⊕ W₂` and a column
`v : T → W₂`; on the new edges it carries `x = (x₁ x₂) : W₁ ⊕ W₂ → V` and a row `v' : W₂ → T`.
For a path datum `Ψ'` on the old path, the Fourier transform in the column of the line,
`Ψ̂'(y, v') = ∑ v, Ψ'(y, v) ψ(tr (v' v))` (`TauCeti.ThetaLift.Corner.columnFourier`), is a
function of `y` that transforms by a character under the group of `V'`. Its matrix partner
(`Subring.matrixRowPartner`) is a function of `x`; read on the new edges, this is the turned
datum (`TauCeti.ThetaLift.Corner.turned`). It is a path datum on the new path.

## Main definitions

* `TauCeti.ThetaLift.Corner`: the six nodes of a turn, with the bases of the enlarged nodes.
* `TauCeti.ThetaLift.Corner.IsTurn`: the conditions under which a corner is a turn of a path whose
  other edges are `w`.
* `TauCeti.ThetaLift.Corner.columnFourier`: the Fourier transform in the column of the line.
* `TauCeti.ThetaLift.Corner.turned`: the turned datum.

## Main results

* `TauCeti.ThetaLift.Corner.IsTurn.isPathDatum_turned`: the turned datum of a path datum on the old
  path is a path datum on the new path; the bound is multiplied by the number of columns `v`.
* `TauCeti.ThetaLift.Corner.IsTurn.areMatrixPartners_turned`: read on the new edges, the turned
  datum is the matrix partner of the Fourier transform of the old datum.

## Attribution

Adapted from `New.Data.Corner`, `New.Data.Corner.IsTurn`, `New.Data.Corner.columnFourier`,
`New.Data.Corner.turned` and `New.Data.Corner.IsTurn.exists_isPathDatum` in
`src/New/Determinant/AuxiliaryForms/Turns.lean` of
[leanprover-community/riemann-hypothesis][source] at `bc0e48a9c6` (Apache 2.0), which descends
from [lsernau/grh-lean](https://github.com/lsernau/grh-lean). There the nodes are those of two
grids of theta lifts; here they are parameters.

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Determinant/AuxiliaryForms/Turns.lean
-/

public section

open Matrix Finset Function

namespace TauCeti.ThetaLift

variable {R C V : Type*} [CommRing R] [CommRing C] {r : V → ℕ}

variable (r) in
/-- The nodes at a turn of a path. The old path has the edges `low → fst` and `lowExt → snd`, the
new one has `fst → high` and `snd → highExt`. The type `T` indexes what `lowExt` has beyond `low`
and `highExt` beyond `high`, and `B` numbers the basis of `snd`. -/
structure Corner (B T : Type*) where
  /-- The node `V'` that the turn removes. -/
  low : V
  /-- The node `U' = V' ⊕ T` that the turn removes. -/
  lowExt : V
  /-- The node `W₁`, joined to `V'` and to `V`. -/
  fst : V
  /-- The node `W₂`, joined to `U'` and to `U`. -/
  snd : V
  /-- The node `V` that the turn adds. -/
  high : V
  /-- The node `U = V ⊕ T` that the turn adds. -/
  highExt : V
  /-- The basis of `W₂` as it is numbered in the square. -/
  sndEquiv : B ≃ Fin (r snd)
  /-- The basis of `U'` is that of `V'` and `T`. -/
  lowEquiv : Fin (r low) ⊕ T ≃ Fin (r lowExt)
  /-- The basis of `U` is that of `V` and `T`. -/
  highEquiv : Fin (r high) ⊕ T ≃ Fin (r highExt)

namespace Corner

variable {B T : Type*} (c : Corner r B T)

/-- The edges of the old path, `w` being those that the turn keeps. -/
abbrev oldEdges [DecidableEq V] (w : Finset (V × V)) : Finset (V × V) :=
  insert (c.lowExt, c.snd) (insert (c.low, c.fst) w)

/-- The edges of the new path, `w` being those that the turn keeps. -/
abbrev newEdges [DecidableEq V] (w : Finset (V × V)) : Finset (V × V) :=
  insert (c.snd, c.highExt) (insert (c.fst, c.high) w)

/-- The character for which the data on the two sides of the square are matched: the inverse of
the product of the characters of the two old edges. -/
noncomputable def char (χ : V × V → MulChar R C) : MulChar R C :=
  (χ (c.low, c.fst) * χ (c.lowExt, c.snd))⁻¹

/-- The character of the corner is the inverse of the product of the characters of the two old
edges. -/
theorem char_def (χ : V × V → MulChar R C) :
    c.char χ = (χ (c.low, c.fst) * χ (c.lowExt, c.snd))⁻¹ := (rfl)

section Tuples

variable [DecidableEq V] (S : PairTuple R r)

/-- The matrix `y : V' → W₁ ⊕ W₂` read on the old edges. -/
def oldMatrix : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R :=
  fromRows (S (c.low, c.fst)) ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₁

/-- The column `v : T → W₂` read on the old edge at `U'`. -/
def oldColumn : Matrix B T R :=
  ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₂

/-- The matrix `x : W₁ ⊕ W₂ → V` read on the new edges. -/
def newMatrix : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R :=
  fromCols (S (c.fst, c.high)) ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₁

/-- The row `v' : W₂ → T` read on the new edge at `U`. -/
def newRow : Matrix T B R :=
  ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₂

omit [CommRing R] [DecidableEq V] in
/-- The matrix `y` read on the old edges: the matrix on `V' → W₁` above the first columns of the
matrix on `U' → W₂`. -/
theorem oldMatrix_def : c.oldMatrix S =
    fromRows (S (c.low, c.fst)) ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₁ :=
  (rfl)

omit [CommRing R] [DecidableEq V] in
/-- The column `v` read on the old edges: the last columns of the matrix on `U' → W₂`. -/
theorem oldColumn_def :
    c.oldColumn S = ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₂ := (rfl)

omit [CommRing R] [DecidableEq V] in
/-- The matrix `x` read on the new edges: the matrix on `W₁ → V` beside the first rows of the
matrix on `W₂ → U`. -/
theorem newMatrix_def : c.newMatrix S =
    fromCols (S (c.fst, c.high))
      ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₁ :=
  (rfl)

omit [CommRing R] [DecidableEq V] in
/-- The row `v'` read on the new edges: the last rows of the matrix on `W₂ → U`. -/
theorem newRow_def :
    c.newRow S = ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₂ := (rfl)

/-- The tuple with `y` and `v` on the old edges and the matrices of `S` elsewhere. -/
def oldTuple (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) (v : Matrix B T R) :
    PairTuple R r :=
  update (update S (c.low, c.fst) y.toRows₁) (c.lowExt, c.snd)
    ((fromCols y.toRows₂ v).submatrix c.sndEquiv.symm c.lowEquiv.symm)

/-- The tuple with `x` and `v'` on the new edges and the matrices of `S` elsewhere. -/
def newTuple (x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R) (v' : Matrix T B R) :
    PairTuple R r :=
  update (update S (c.fst, c.high) x.toCols₁) (c.snd, c.highExt)
    ((fromRows x.toCols₂ v').submatrix c.highEquiv.symm c.sndEquiv.symm)

omit [CommRing R] in
/-- The tuple on the old edges updates `S` at the two old edges. -/
theorem oldTuple_def (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) (v : Matrix B T R) :
    c.oldTuple S y v = update (update S (c.low, c.fst) y.toRows₁) (c.lowExt, c.snd)
      ((fromCols y.toRows₂ v).submatrix c.sndEquiv.symm c.lowEquiv.symm) := (rfl)

omit [CommRing R] in
/-- The tuple on the new edges updates `S` at the two new edges. -/
theorem newTuple_def (x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R) (v' : Matrix T B R) :
    c.newTuple S x v' = update (update S (c.fst, c.high) x.toCols₁) (c.snd, c.highExt)
      ((fromRows x.toCols₂ v').submatrix c.highEquiv.symm c.sndEquiv.symm) := (rfl)

omit [CommRing R] in
/-- Putting back on the old edges the matrix and the column read there gives the tuple back. -/
@[simp]
theorem oldTuple_oldMatrix_oldColumn : c.oldTuple S (c.oldMatrix S) (c.oldColumn S) = S := by
  simp [oldTuple, oldMatrix, oldColumn]

omit [CommRing R] in
/-- Putting back on the new edges the matrix and the row read there gives the tuple back. -/
@[simp]
theorem newTuple_newMatrix_newRow : c.newTuple S (c.newMatrix S) (c.newRow S) = S := by
  simp [newTuple, newMatrix, newRow]

variable {S}

omit [CommRing R] in
/-- The column read on the tuple with `y` and `v` on the old edges is `v`. -/
@[simp]
theorem oldColumn_oldTuple (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) (v : Matrix B T R) :
    c.oldColumn (c.oldTuple S y v) = v := by
  simp [oldColumn, oldTuple]

omit [CommRing R] in
/-- The row read on the tuple with `x` and `v'` on the new edges is `v'`. -/
@[simp]
theorem newRow_newTuple (x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R) (v' : Matrix T B R) :
    c.newRow (c.newTuple S x v') = v' := by
  simp [newRow, newTuple]

omit [CommRing R] in
/-- On the old edge at `U'`, the tuple with `y` and `v` carries the rows `y₂` of `y` and `v`. -/
@[simp]
theorem oldTuple_lowExt_snd (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R)
    (v : Matrix B T R) :
    c.oldTuple S y v (c.lowExt, c.snd) =
      (fromCols y.toRows₂ v).submatrix c.sndEquiv.symm c.lowEquiv.symm := by
  rw [oldTuple, update_self]

omit [CommRing R] in
/-- On the new edge at `U`, the tuple with `x` and `v'` carries the columns `x₂` of `x` and `v'`. -/
@[simp]
theorem newTuple_snd_highExt (x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R)
    (v' : Matrix T B R) :
    c.newTuple S x v' (c.snd, c.highExt) =
      (fromRows x.toCols₂ v').submatrix c.highEquiv.symm c.sndEquiv.symm := by
  rw [newTuple, update_self]

end Tuples

/-- The invertible matrix at `U'` that is `k ⊕ 1` in the basis of `V'` and `T`: the extension
of `k` by the identity. -/
noncomputable abbrev lowGL (k : GL (Fin (r c.low)) R) : GL (Fin (r c.lowExt)) R :=
  (Embedding.inl.trans c.lowEquiv.toEmbedding).extendGL R k

/-- The invertible matrix at `U` that is `k ⊕ 1` in the basis of `V` and `T`: the extension of `k`
by the identity. -/
noncomputable abbrev highGL (k : GL (Fin (r c.high)) R) : GL (Fin (r c.highExt)) R :=
  (Embedding.inl.trans c.highEquiv.toEmbedding).extendGL R k

-- The type `T` is finite: it numbers part of the basis of `U'`.
private theorem finite_T (c : Corner r B T) : Finite T :=
  Finite.of_injective (c.lowEquiv ∘ Sum.inr) (c.lowEquiv.injective.comp Sum.inr_injective)

/-- The matrix of `k ⊕ 1` at `U'`. -/
theorem coe_lowGL [DecidableEq T] (k : GL (Fin (r c.low)) R) :
    (c.lowGL k).val = (fromBlocks k.val 0 0 1).submatrix c.lowEquiv.symm c.lowEquiv.symm := by
  have := c.finite_T
  have := Fintype.ofFinite T
  rw [lowGL, Embedding.extendGL_trans, MonoidHom.comp_apply, Embedding.extendGL_inl_apply,
    Embedding.extendGL_toEmbedding]
  simp

/-- The matrix of `k ⊕ 1` at `U`. -/
theorem coe_highGL [DecidableEq T] (k : GL (Fin (r c.high)) R) :
    (c.highGL k).val = (fromBlocks k.val 0 0 1).submatrix c.highEquiv.symm c.highEquiv.symm := by
  have := c.finite_T
  have := Fintype.ofFinite T
  rw [highGL, Embedding.extendGL_trans, MonoidHom.comp_apply, Embedding.extendGL_inl_apply,
    Embedding.extendGL_toEmbedding]
  simp

/-- The conditions under which the corner is a turn of a path whose other edges are `w`, for the
admissible families `G`, the edge characters `χ` and the vertical edges `vertical`. -/
structure IsTurn (G : Subgroup (∀ v, GL (Fin (r v)) R))
    (χ : V × V → MulChar R C) (vertical : Set (V × V)) (w : Finset (V × V)) : Prop where
  /-- The two kept nodes differ. -/
  fst_ne_snd : c.fst ≠ c.snd
  /-- The removed nodes are not on the new edges. -/
  ne_low_and_ne_lowExt : ∀ q ∈ [c.fst, c.snd, c.high, c.highExt], q ≠ c.low ∧ q ≠ c.lowExt
  /-- The kept edges avoid the removed nodes and do not end at the added ones. -/
  endpoints_notMem : ∀ e ∈ w, e.1 ∉ [c.low, c.lowExt] ∧ e.2 ∉ [c.low, c.lowExt, c.high, c.highExt]
  /-- One old edge is vertical, and the new edge at the same kept node is not. -/
  vertical : (c.low, c.fst) ∈ vertical ∧ (c.fst, c.high) ∉ vertical ∨
    (c.lowExt, c.snd) ∈ vertical ∧ (c.snd, c.highExt) ∉ vertical
  /-- Opposite edges have the same character. -/
  char_fst_high : χ (c.fst, c.high) = χ (c.lowExt, c.snd)
  /-- Opposite edges have the same character. -/
  char_snd_highExt : χ (c.snd, c.highExt) = χ (c.low, c.fst)
  /-- An admissible family acts at `U` only through its element at `V`. -/
  apply_highExt (g : ∀ v, GL (Fin (r v)) R) (hg : g ∈ G) : g c.highExt = c.highGL (g c.high)
  /-- The node `V'` is inner: any element `k` may act there, through `k ⊕ 1` at `U'`. -/
  exists_apply_low_eq (g : ∀ v, GL (Fin (r v)) R) (hg : g ∈ G) (k : GL (Fin (r c.low)) R) :
    ∃ g' ∈ G, g' c.low = k ∧ g' c.lowExt = c.lowGL k ∧
      ∀ q, q ≠ c.low → q ≠ c.lowExt → g' q = g q

section TurnBasic

variable {G : Subgroup (∀ v, GL (Fin (r v)) R)} {χ : V × V → MulChar R C}
  {vertical : Set (V × V)} {w : Finset (V × V)} {c}

namespace IsTurn

variable (hc : c.IsTurn G χ vertical w)
include hc

/-- The old edge at `V'` is not a kept edge. -/
theorem low_fst_notMem : (c.low, c.fst) ∉ w := fun h ↦ by
  simpa using (hc.endpoints_notMem _ h).1

/-- The old edge at `U'` is not a kept edge. -/
theorem lowExt_snd_notMem : (c.lowExt, c.snd) ∉ w := fun h ↦ by
  simpa using (hc.endpoints_notMem _ h).1

/-- The new edge at `V` is not a kept edge. -/
theorem fst_high_notMem : (c.fst, c.high) ∉ w := fun h ↦ by
  simpa using (hc.endpoints_notMem _ h).2

/-- The new edge at `U` is not a kept edge. -/
theorem snd_highExt_notMem : (c.snd, c.highExt) ∉ w := fun h ↦ by
  simpa using (hc.endpoints_notMem _ h).2

/-- The two old edges differ. -/
theorem low_fst_ne_lowExt_snd : (c.low, c.fst) ≠ (c.lowExt, c.snd) := fun h ↦
  hc.fst_ne_snd (Prod.ext_iff.1 h).2

/-- The two new edges differ. -/
theorem fst_high_ne_snd_highExt : (c.fst, c.high) ≠ (c.snd, c.highExt) := fun h ↦
  hc.fst_ne_snd (Prod.ext_iff.1 h).1

section Tuples

variable [DecidableEq V] {S : PairTuple R r} (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R)
  (v : Matrix B T R) (x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R) (v' : Matrix T B R)

/-- On a kept edge, the tuple with `y` and `v` on the old edges carries the matrix of `S`. -/
theorem oldTuple_apply_of_mem {e : V × V} (he : e ∈ w) : c.oldTuple S y v e = S e := by
  rw [oldTuple, update_of_ne (by rintro rfl; exact hc.lowExt_snd_notMem he),
    update_of_ne (by rintro rfl; exact hc.low_fst_notMem he)]

/-- On a kept edge, the tuple with `x` and `v'` on the new edges carries the matrix of `S`. -/
theorem newTuple_apply_of_mem {e : V × V} (he : e ∈ w) : c.newTuple S x v' e = S e := by
  rw [newTuple, update_of_ne (by rintro rfl; exact hc.snd_highExt_notMem he),
    update_of_ne (by rintro rfl; exact hc.fst_high_notMem he)]

/-- On the old edge at `V'`, the tuple with `y` and `v` carries the rows `y₁` of `y`. -/
theorem oldTuple_low_fst : c.oldTuple S y v (c.low, c.fst) = y.toRows₁ := by
  rw [oldTuple, update_of_ne hc.low_fst_ne_lowExt_snd, update_self]

/-- On the new edge at `V`, the tuple with `x` and `v'` carries the columns `x₁` of `x`. -/
theorem newTuple_fst_high : c.newTuple S x v' (c.fst, c.high) = x.toCols₁ := by
  rw [newTuple, update_of_ne hc.fst_high_ne_snd_highExt, update_self]

/-- The matrix read on the old edges of the tuple with `y` and `v` is `y`. -/
theorem oldMatrix_oldTuple : c.oldMatrix (c.oldTuple S y v) = y := by
  rw [oldMatrix, hc.oldTuple_low_fst]
  simp [oldTuple]

/-- The matrix read on the new edges of the tuple with `x` and `v'` is `x`. -/
theorem newMatrix_newTuple : c.newMatrix (c.newTuple S x v') = x := by
  rw [newMatrix, hc.newTuple_fst_high]
  simp [newTuple]

end Tuples

/-- A family that agrees with `g` away from the removed nodes agrees with `g` at `W₁` and `W₂`. -/
theorem apply_fst_eq_and_apply_snd_eq {g g' : ∀ v, GL (Fin (r v)) R}
    (h_other : ∀ q, q ≠ c.low → q ≠ c.lowExt → g' q = g q) :
    g' c.fst = g c.fst ∧ g' c.snd = g c.snd :=
  ⟨h_other _ (hc.ne_low_and_ne_lowExt _ (by simp)).1 (hc.ne_low_and_ne_lowExt _ (by simp)).2,
    h_other _ (hc.ne_low_and_ne_lowExt _ (by simp)).1 (hc.ne_low_and_ne_lowExt _ (by simp)).2⟩

/-- A family that agrees with `g` away from the removed nodes agrees with `g` at both ends of a
kept edge. -/
theorem apply_eq_and_apply_eq_of_mem {g g' : ∀ v, GL (Fin (r v)) R}
    (h_other : ∀ q, q ≠ c.low → q ≠ c.lowExt → g' q = g q) {e : V × V} (he : e ∈ w) :
    g' e.1 = g e.1 ∧ g' e.2 = g e.2 := by
  have := hc.endpoints_notMem e he
  exact ⟨h_other e.1 (by grind) (by grind), h_other e.2 (by grind) (by grind)⟩

/-- A family that agrees with `g` away from the removed nodes has the same characters as `g` on
the kept edges. -/
theorem edgeCharProd_eq_of_apply_eq {g g' : ∀ v, GL (Fin (r v)) R}
    (h_other : ∀ q, q ≠ c.low → q ≠ c.lowExt → g' q = g q) :
    edgeCharProd χ g' w = edgeCharProd χ g w := by
  rw [edgeCharProd_def, edgeCharProd_def]
  refine prod_congr rfl fun e he ↦ ?_
  obtain ⟨h₁, h₂⟩ := hc.apply_eq_and_apply_eq_of_mem h_other he
  rw [h₁, h₂]

end IsTurn

end TurnBasic

variable [Fintype B] [DecidableEq B]

/-- The element of a family at `W₂`, in the basis of the square. -/
noncomputable abbrev sndGL (g : ∀ v, GL (Fin (r v)) R) : GL B R :=
  c.sndEquiv.symm.reindexGL R (g c.snd)

/-- The element of a family on `W₁ ⊕ W₂`. -/
noncomputable abbrev sumGL (g : ∀ v, GL (Fin (r v)) R) : GL (Fin (r c.fst) ⊕ B) R :=
  fromBlocksGL (g c.fst, c.sndGL g)

/-- The inverse of the element of a family at `W₂` is the inverse of the element in the basis of the
square, reindexed. -/
theorem val_inv_apply_snd (g : ∀ v, GL (Fin (r v)) R) :
    ((g c.snd)⁻¹ : GL (Fin (r c.snd)) R).val =
      ((c.sndGL g)⁻¹).val.submatrix c.sndEquiv.symm c.sndEquiv.symm := by
  simp [sndGL, ← map_inv]

/-- The element of a family at `W₂` is the element in the basis of the square, reindexed. -/
theorem val_apply_snd (g : ∀ v, GL (Fin (r v)) R) :
    (g c.snd).val = (c.sndGL g).val.submatrix c.sndEquiv.symm c.sndEquiv.symm := by
  simp [sndGL]

/-- The determinant of the element of a family on `W₁ ⊕ W₂`. -/
theorem det_sumGL (g : ∀ v, GL (Fin (r v)) R) :
    (c.sumGL g).det = (g c.fst).det * (g c.snd).det :=
  Units.ext (by simp only [Units.val_mul, GeneralLinearGroup.val_det_apply, sumGL, det_fromBlocksGL,
    sndGL, Equiv.coe_reindexGL, det_submatrix_equiv_self])

/-- The inverse of the element of a family on `W₁ ⊕ W₂` is the element of the inverse family. -/
theorem sumGL_inv (g : ∀ v, GL (Fin (r v)) R) :
    (c.sumGL g)⁻¹ = fromBlocksGL ((g c.fst)⁻¹, (c.sndGL g)⁻¹) := by
  rw [sumGL, ← map_inv, Prod.inv_mk]

-- The rows of `W₁` of `(g ⊕ h)⁻¹ * y * k`.
private theorem toRows₁_sumGL_inv_mul (g : ∀ v, GL (Fin (r v)) R)
    (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) (k : GL (Fin (r c.low)) R) :
    ((c.sumGL g)⁻¹.val * y * k.val).toRows₁ = (g c.fst)⁻¹.val * y.toRows₁ * k.val := by
  rw [sumGL_inv, coe_fromBlocksGL, toRows₁_mul, toRows₁_fromBlocks_mul, Matrix.zero_mul, add_zero]

-- The rows of `W₂` of `(g ⊕ h)⁻¹ * y * k`.
private theorem toRows₂_sumGL_inv_mul (g : ∀ v, GL (Fin (r v)) R)
    (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) (k : GL (Fin (r c.low)) R) :
    ((c.sumGL g)⁻¹.val * y * k.val).toRows₂ = (c.sndGL g)⁻¹.val * y.toRows₂ * k.val := by
  rw [sumGL_inv, coe_fromBlocksGL, toRows₂_mul, toRows₂_fromBlocks_mul, Matrix.zero_mul, zero_add]

section Fourier

variable [DecidableEq V] [Fintype R] [Fintype T] [DecidableEq T]

/-- The Fourier transform `Ψ̂'(y, v') = ∑ v, Ψ'(y, v) ψ(tr (v' v))` of `Ψ'` in the column `v` of
the line, the matrices on the other edges being those of `S`. -/
noncomputable def columnFourier (ψ : AddChar R C) (Ψ' : PairTuple R r → C) (S : PairTuple R r)
    (v' : Matrix T B R) (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) : C :=
  ψ.columnFourier (fun M ↦ Ψ' (c.oldTuple S (fromRows y.toRows₁ M.toCols₁) M.toCols₂))
    y.toRows₂ v'

/-- The Fourier transform in the column of the line is the sum over the columns `v`. -/
theorem columnFourier_apply (ψ : AddChar R C) (Ψ' : PairTuple R r → C) (S : PairTuple R r)
    (v' : Matrix T B R) (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) :
    c.columnFourier ψ Ψ' S v' y = ∑ v : Matrix B T R, Ψ' (c.oldTuple S y v) * ψ (v' * v).trace := by
  simp [columnFourier, AddChar.columnFourier_apply]

end Fourier

section Turn

variable [DecidableEq V] [Fintype T] [DecidableEq T] {G : Subgroup (∀ v, GL (Fin (r v)) R)}
  {χ : V × V → MulChar R C}
  {vertical : Set (V × V)} {w : Finset (V × V)} {N : ℕ} {Ψ' : PairTuple R r → C} {c}

namespace IsTurn

variable (hc : c.IsTurn G χ vertical w)
include hc

/-- The Fourier transform of a path datum on the old path depends on `S` only through the
matrices on the kept edges `w`. -/
theorem columnFourier_congr [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ') {S S' : PairTuple R r}
    (h : ∀ e ∈ w, S e = S' e) : c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' := by
  funext v' y
  simp only [columnFourier_apply]
  refine sum_congr rfl fun v _ ↦ congrArg (· * _) (hΨ'.dependsOn fun e he ↦ ?_)
  obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by
    simpa using he
  · simp [oldTuple]
  · rw [hc.oldTuple_low_fst, hc.oldTuple_low_fst]
  · rw [hc.oldTuple_apply_of_mem _ _ he, hc.oldTuple_apply_of_mem _ _ he, h e he]

variable {S : PairTuple R r} (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R)

omit [Fintype T] [DecidableEq T] in
/-- Let `g'` be a family that is `k` at `V'`, `k ⊕ 1` at `U'` and `g` elsewhere. On the edges of the
old path, moving by `g'` the tuple with `y` and `v` on the old edges agrees with moving `S` by `g`,
`y` to `(g ⊕ h)⁻¹ * y * k` and `v` to `h⁻¹ * v`, where `g ⊕ h` is the element of `g` on
`W₁ ⊕ W₂`. -/
theorem changeEdgeBases_oldTuple_apply {g g' : ∀ v, GL (Fin (r v)) R}
    {k : GL (Fin (r c.low)) R} (h_low : g' c.low = k) (h_ext : g' c.lowExt = c.lowGL k)
    (h_other : ∀ q, q ≠ c.low → q ≠ c.lowExt → g' q = g q) (v : Matrix B T R) {e : V × V}
    (he : e ∈ c.oldEdges w) :
    changeEdgeBases Prod.fst Prod.snd g' (c.oldTuple S y v) e =
      c.oldTuple (changeEdgeBases Prod.fst Prod.snd g S) ((c.sumGL g)⁻¹.val * y * k.val)
        ((c.sndGL g)⁻¹.val * v) e := by
  classical
  have := c.finite_T
  have := Fintype.ofFinite T
  obtain ⟨h_fst, h_snd⟩ := hc.apply_fst_eq_and_apply_snd_eq h_other
  obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by
    simpa using he
  · rw [changeEdgeBases_apply]
    simp only [oldTuple, update_self, h_snd, h_ext, val_inv_apply_snd, coe_lowGL,
      submatrix_mul_equiv, toRows₂_sumGL_inv_mul]
    congr 1
    simp [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_assoc]
  · rw [changeEdgeBases_apply, hc.oldTuple_low_fst, hc.oldTuple_low_fst, h_fst, h_low,
      toRows₁_sumGL_inv_mul]
  · rw [changeEdgeBases_apply, hc.oldTuple_apply_of_mem _ _ he, hc.oldTuple_apply_of_mem _ _ he,
      changeEdgeBases_apply, (hc.apply_eq_and_apply_eq_of_mem h_other he).1,
      (hc.apply_eq_and_apply_eq_of_mem h_other he).2]

/-- Let `Ψ'` be a path datum on the old path, `g` an admissible family and `k` an invertible
matrix at the removed node `V'`. Moving `S` by `g`, `v'` to `v' * h` and `y` to
`(g ⊕ h)⁻¹ * y * k`, where `g ⊕ h` is the element of `g` on `W₁ ⊕ W₂`, changes the Fourier
transform in the column of the line only by characters of the determinants. -/
theorem mul_columnFourier_changeEdgeBases [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ') {g : ∀ v, GL (Fin (r v)) R}
    (hg : g ∈ G) (k : GL (Fin (r c.low)) R) (S : PairTuple R r) (v' : Matrix T B R) :
    c.char χ ↑k.det * χ (c.low, c.fst) ↑(g c.fst).det * χ (c.lowExt, c.snd) ↑(g c.snd).det *
        edgeCharProd χ g w *
        c.columnFourier ψ Ψ' (changeEdgeBases Prod.fst Prod.snd g S) (v' * (c.sndGL g).val)
          ((c.sumGL g)⁻¹.val * y * k.val) =
      c.columnFourier ψ Ψ' S v' y := by
  obtain ⟨g', hg', h_low, h_ext, h_other⟩ := hc.exists_apply_low_eq g hg k
  obtain ⟨h_fst, h_snd⟩ := hc.apply_fst_eq_and_apply_snd_eq h_other
  have h_notMem : (c.lowExt, c.snd) ∉ insert (c.low, c.fst) w := by
    simp [hc.lowExt_snd_notMem, hc.low_fst_ne_lowExt_snd.symm]
  have h_char : edgeCharProd χ g' (c.oldEdges w) =
      c.char χ ↑k.det * χ (c.low, c.fst) ↑(g c.fst).det * χ (c.lowExt, c.snd) ↑(g c.snd).det *
        edgeCharProd χ g w := by
    rw [edgeCharProd_insert _ _ h_notMem, edgeCharProd_insert _ _ hc.low_fst_notMem,
      hc.edgeCharProd_eq_of_apply_eq h_other, h_low, h_ext, h_fst, h_snd, Embedding.det_extendGL]
    simp only [char_def, MulChar.inv_apply, MulChar.coeToFun_mul, Pi.mul_apply, Ring.inverse_unit,
      Units.val_mul, map_mul]
    ring
  rw [columnFourier, columnFourier, toRows₂_sumGL_inv_mul, ← h_char]
  refine ψ.mul_columnFourier_eq_of_mul_fromBlocks (c.sndGL g) k.val _ _ fun v ↦ ?_
  simp only [toCols₁_fromCols, toCols₂_fromCols, fromRows_toRows, mul_fromCols,
    fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  rw [← toRows₂_sumGL_inv_mul, fromRows_toRows,
    ← hΨ'.edgeCharProd_mul_apply_changeEdgeBases g' hg' (c.oldTuple S y v)]
  exact congrArg _ (hΨ'.dependsOn fun e he ↦
    (hc.changeEdgeBases_oldTuple_apply y h_low h_ext h_other v he).symm)

end IsTurn

end Turn

section Turned

variable [DecidableEq V] [Fintype R] [Fintype T] [DecidableEq T]

/-- The Fourier transform in the column of the line, as a function of the first columns
`b → b ⊕ a` of an invertible matrix, where `b` is the basis of `V'`, `a` that of `V`, and `ε`
identifies the basis `b ⊕ a` of `V' ⊕ V` with that of `W₁ ⊕ W₂`. -/
noncomputable def colDatum (ψ : AddChar R C) (Ψ' : PairTuple R r → C)
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) (S : PairTuple R r)
    (v' : Matrix T B R) (y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R) : C :=
  c.columnFourier ψ Ψ' S v' (y.submatrix ε.symm id)

/-- The datum of the first columns is the Fourier transform in the column of the line, with the
rows reindexed along `ε`. -/
theorem colDatum_def (ψ : AddChar R C) (Ψ' : PairTuple R r → C)
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) (S : PairTuple R r)
    (v' : Matrix T B R) (y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R) :
    c.colDatum ψ Ψ' ε S v' y = c.columnFourier ψ Ψ' S v' (y.submatrix ε.symm id) := (rfl)

/-- The turned datum: the candidate matrix partner (`Subring.matrixRowPartner`) of the Fourier
transform in the column of the line, for the character of the corner, at the matrix
`x : W₁ ⊕ W₂ → V` and the row `v' : W₂ → T` read on the new edges. Here `ε` identifies the basis
of `V' ⊕ V` with that of `W₁ ⊕ W₂`; another choice can change the datum by the character of the
corner at a sign. For a path datum at a turn it is a genuine matrix partner
(`TauCeti.ThetaLift.Corner.IsTurn.areMatrixPartners_turned`). -/
noncomputable def turned (χ : V × V → MulChar R C) (ψ : AddChar R C) (Ψ' : PairTuple R r → C)
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) (S : PairTuple R r) : C :=
  (⊤ : Subring R).matrixRowPartner ((c.char χ).domRestrict ⊤)
    (c.colDatum ψ Ψ' ε S (c.newRow S)) ((c.newMatrix S).submatrix id ε)

end Turned

section TurnedLemmas

variable [DecidableEq V] [Fintype T] [DecidableEq T]
  {G : Subgroup (∀ v, GL (Fin (r v)) R)} {χ : V × V → MulChar R C}
  {vertical : Set (V × V)} {w : Finset (V × V)} {N : ℕ} {Ψ' : PairTuple R r → C} {c}

/-- Where the Fourier transform in the column of the line is not zero, the datum is not zero
at the tuple with `y` and some column `v`. -/
theorem exists_apply_oldTuple_ne_zero [Fintype R] {ψ : AddChar R C} {S : PairTuple R r}
    {v' : Matrix T B R} {y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R}
    (h : c.columnFourier ψ Ψ' S v' y ≠ 0) : ∃ v, Ψ' (c.oldTuple S y v) ≠ 0 := by
  rw [columnFourier] at h
  simpa using ψ.exists_ne_zero_of_columnFourier_ne_zero h

omit [DecidableEq B] [Fintype T] [DecidableEq T] in
/-- If the old datum is not zero at the tuple with `y` and `v`, then the rows of `W₂` of `y` have
a left inverse when the old edge at `U'` is vertical. -/
theorem exists_mul_toRows₂_eq_one (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    {S : PairTuple R r} {y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R} {v : Matrix B T R}
    (h : Ψ' (c.oldTuple S y v) ≠ 0) (hv : (c.lowExt, c.snd) ∈ vertical) :
    ∃ L : Matrix (Fin (r c.low)) B R, L * y.toRows₂ = 1 := by
  obtain ⟨L, hL⟩ := hΨ'.exists_mul_eq_one _ h (c.lowExt, c.snd) (by simp) hv
  refine ⟨L.submatrix (c.lowEquiv ∘ Sum.inl) c.sndEquiv, ?_⟩
  have h := submatrix_mul_submatrix_eq_one (e := c.lowEquiv ∘ Sum.inl)
    (c.lowEquiv.injective.comp Sum.inl_injective) hL
  rw [c.oldTuple_lowExt_snd, submatrix_submatrix, ← Function.comp_assoc, Equiv.symm_comp_self,
    Function.id_comp, Function.comp_id] at h
  rw [← submatrix_id_id (_ * _), ← submatrix_mul_equiv _ _ _ c.sndEquiv.symm, submatrix_submatrix,
    Equiv.self_comp_symm]
  -- The columns `Sum.inl` of `fromCols y.toRows₂ v` are `y.toRows₂` by definition.
  exact h

namespace IsTurn

variable (hc : c.IsTurn G χ vertical w)
include hc

omit [DecidableEq V] in
-- The matrix of the new edge at `U` moved by an admissible family `g`, in the bases of the square.
private theorem submatrix_changeEdgeBases_snd_highExt {g : ∀ v, GL (Fin (r v)) R} (hg : g ∈ G)
    (S : PairTuple R r) :
    (changeEdgeBases Prod.fst Prod.snd g S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv =
      fromBlocks (g c.high)⁻¹.val 0 0 1 *
        (S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv * (c.sndGL g).val := by
  have h_inv : (c.highGL (g c.high))⁻¹ = c.highGL (g c.high)⁻¹ := (map_inv _ _).symm
  rw [changeEdgeBases_apply, hc.apply_highExt g hg, h_inv, coe_highGL, c.val_apply_snd g,
    ← submatrix_mul_reindex_mul_submatrix _ ((S (c.snd, c.highExt)).submatrix c.highEquiv
      c.sndEquiv) _ c.highEquiv c.sndEquiv, ← Matrix.submatrix_mul_mul_submatrix]
  simp [reindex_apply]

omit [DecidableEq V] [Fintype T] [DecidableEq T] in
/-- An admissible family `g` moves the row `v'` read on the new edges to `v' * h`, where `h` is
the element of `g` at `W₂`. -/
theorem newRow_changeEdgeBases {g : ∀ v, GL (Fin (r v)) R} (hg : g ∈ G) (S : PairTuple R r) :
    c.newRow (changeEdgeBases Prod.fst Prod.snd g S) = c.newRow S * (c.sndGL g).val := by
  classical
  have := c.finite_T
  have := Fintype.ofFinite T
  rw [newRow, newRow, hc.submatrix_changeEdgeBases_snd_highExt hg, toRows₂_mul,
    toRows₂_fromBlocks_mul, Matrix.zero_mul, zero_add, Matrix.one_mul]

omit [DecidableEq V] [Fintype T] [DecidableEq T] in
/-- An admissible family `g` moves the matrix `x` read on the new edges to `k⁻¹ * x * (g ⊕ h)`,
where `k` is the element of `g` at `V` and `g ⊕ h` its element on `W₁ ⊕ W₂`. -/
theorem newMatrix_changeEdgeBases {g : ∀ v, GL (Fin (r v)) R} (hg : g ∈ G) (S : PairTuple R r) :
    c.newMatrix (changeEdgeBases Prod.fst Prod.snd g S) =
      (g c.high)⁻¹.val * c.newMatrix S * (c.sumGL g).val := by
  classical
  have := c.finite_T
  have := Fintype.ofFinite T
  rw [newMatrix, newMatrix, hc.submatrix_changeEdgeBases_snd_highExt hg, changeEdgeBases_apply,
    toRows₁_mul, toRows₁_fromBlocks_mul, Matrix.zero_mul, add_zero]
  simp [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_assoc]

omit [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] in
/-- If the old datum is not zero at the tuple with `y` and `v`, then the rows of `W₁` of `y` have
a left inverse when the old edge at `V'` is vertical. -/
theorem exists_mul_toRows₁_eq_one (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    {S : PairTuple R r} {y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R} {v : Matrix B T R}
    (h : Ψ' (c.oldTuple S y v) ≠ 0) (hv : (c.low, c.fst) ∈ vertical) :
    ∃ L : Matrix (Fin (r c.low)) (Fin (r c.fst)) R, L * y.toRows₁ = 1 := by
  obtain ⟨L, hL⟩ := hΨ'.exists_mul_eq_one _ h (c.low, c.fst) (by simp) hv
  exact ⟨L, by rwa [hc.oldTuple_low_fst] at hL⟩

omit [DecidableEq B] [Fintype T] [DecidableEq T] in
/-- If the old datum is not zero at the tuple with `y` and `v`, then `y` has a left inverse. -/
theorem exists_mul_eq_one (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    {S : PairTuple R r} {y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R} {v : Matrix B T R}
    (h : Ψ' (c.oldTuple S y v) ≠ 0) :
    ∃ L : Matrix (Fin (r c.low)) (Fin (r c.fst) ⊕ B) R, L * y = 1 := by
  rcases hc.vertical with ⟨hv, -⟩ | ⟨hv, -⟩
  · obtain ⟨L, hL⟩ := hc.exists_mul_toRows₁_eq_one hΨ' h hv
    refine ⟨fromCols L 0, ?_⟩
    rw [← fromRows_toRows y, fromCols_mul_fromRows, hL, Matrix.zero_mul, add_zero]
  · obtain ⟨L, hL⟩ := exists_mul_toRows₂_eq_one hΨ' h hv
    refine ⟨fromCols 0 L, ?_⟩
    rw [← fromRows_toRows y, fromCols_mul_fromRows, hL, Matrix.zero_mul, zero_add]

/-- The Fourier transform transforms by the character of the corner under a change of basis of
the columns. -/
theorem char_mul_colDatum_mul [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) (S : PairTuple R r)
    (v' : Matrix T B R) (y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R)
    (k : GL (Fin (r c.low)) R) :
    c.char χ ↑k.det * c.colDatum ψ Ψ' ε S v' (y * k.val) = c.colDatum ψ Ψ' ε S v' y := by
  have := hc.mul_columnFourier_changeEdgeBases (y.submatrix ε.symm id) ψ hΨ' G.one_mem k S v'
  have h_sub : (y * k.val).submatrix ε.symm id = y.submatrix ε.symm id * k.val := by
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  simpa [colDatum, sumGL, sndGL, h_sub] using this

/-- The Fourier transform of a path datum on the old path depends on `S` only through the
matrices on the kept edges `w`. -/
theorem colDatum_congr [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) {S S' : PairTuple R r}
    (h : ∀ e ∈ w, S e = S' e) : c.colDatum ψ Ψ' ε S = c.colDatum ψ Ψ' ε S' := by
  funext v' y
  rw [colDatum, colDatum, hc.columnFourier_congr ψ hΨ' h]

/-- Where the Fourier transform of a path datum on the old path is not zero, its argument is the
first columns of an invertible matrix. -/
theorem exists_toCols₁_eq_of_colDatum_ne_zero [Fintype R] {ψ : AddChar R C}
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    {ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B} {S : PairTuple R r}
    {v' : Matrix T B R} {y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R}
    (h : c.colDatum ψ Ψ' ε S v' y ≠ 0) :
    ∃ k : GL (Fin (r c.low) ⊕ Fin (r c.high)) R, k.val.toCols₁ = y := by
  rw [colDatum_def] at h
  obtain ⟨v, hv⟩ := exists_apply_oldTuple_ne_zero h
  obtain ⟨L, hL⟩ := hc.exists_mul_eq_one hΨ' hv
  refine (Matrix.exists_toCols₁_eq_iff y).2 ⟨L.submatrix id ε, ?_⟩
  have := submatrix_mul_equiv L (y.submatrix ε.symm id) id ε id
  simpa [hL] using this

/-- The Fourier transform of a path datum on the old path has a matrix partner for the character
of the corner. -/
theorem areMatrixPartners_colDatum [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) (S : PairTuple R r)
    (v' : Matrix T B R) :
    (⊤ : Subring R).AreMatrixPartners ((c.char χ).domRestrict ⊤)
      ((⊤ : Subring R).matrixRowPartner ((c.char χ).domRestrict ⊤) (c.colDatum ψ Ψ' ε S v'))
      (c.colDatum ψ Ψ' ε S v') := by
  refine Subring.areMatrixPartners_matrixRowPartner (fun y hy ↦ ?_) fun g u ↦ ?_
  · obtain ⟨k, rfl⟩ := hc.exists_toCols₁_eq_of_colDatum_ne_zero hΨ' hy
    obtain ⟨k', hk'⟩ := GeneralLinearGroup.exists_map_subtype_top_eq k
    exact ⟨k', by rw [← hk', GeneralLinearGroup.val_map_apply,
      Subring.coe_subtype, toCols₁_map]⟩
  · have h_mul : (g.val.toCols₁ * u.val).map Subtype.val =
        g.val.toCols₁.map Subtype.val * (GeneralLinearGroup.map (⊤ : Subring R).subtype u).val :=
      by rw [GeneralLinearGroup.val_map_apply, ← Subring.coe_subtype, Matrix.map_mul]
    rw [MulChar.domRestrict_apply_det, h_mul]
    exact hc.char_mul_colDatum_mul ψ hΨ' ε S v' _ _

/-- Where the turned datum is not zero, the matrix `x` read on the new edges is the last rows of
the inverse of an invertible matrix `k`, and the turned datum is given by the first columns
of `k`. -/
theorem exists_toRows₂_inv_eq_and_turned_eq_of_turned_ne_zero [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) {S : PairTuple R r}
    (h : c.turned χ ψ Ψ' ε S ≠ 0) :
    ∃ k : GL (Fin (r c.low) ⊕ Fin (r c.high)) R,
      k⁻¹.val.toRows₂ = (c.newMatrix S).submatrix id ε ∧
        c.turned χ ψ Ψ' ε S = c.char χ ↑k.det * c.colDatum ψ Ψ' ε S (c.newRow S) k.val.toCols₁ := by
  have hP := hc.areMatrixPartners_colDatum ψ hΨ' ε S (c.newRow S)
  have h' := h
  rw [turned] at h'
  obtain ⟨k, hk⟩ := hP.row_support _ h'
  refine ⟨GeneralLinearGroup.map (⊤ : Subring R).subtype k, ?_, ?_⟩
  · rw [← hk, ← map_inv, GeneralLinearGroup.val_map_apply,
      Subring.coe_subtype, toRows₂_map]
  · rw [turned, ← hk, hP.apply_toRows₂_inv_eq, MulChar.domRestrict_apply_det,
      GeneralLinearGroup.val_map_apply, Subring.coe_subtype, toCols₁_map]

omit [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] in
-- The product of the characters of the new edges at an admissible family, in the form in which it
-- cancels against the characters of the old edges.
private theorem edgeCharProd_newEdges {g : ∀ v, GL (Fin (r v)) R} (hg : g ∈ G) :
    edgeCharProd χ g (c.newEdges w) =
      χ (c.low, c.fst) ↑(g c.fst).det * χ (c.lowExt, c.snd) ↑(g c.snd).det *
        edgeCharProd χ g w * c.char χ ↑((g c.fst).det * (g c.snd).det) *
          c.char χ ↑(g c.high).det⁻¹ := by
  have h_notMem : (c.snd, c.highExt) ∉ insert (c.fst, c.high) w := by
    simp [hc.snd_highExt_notMem, hc.fst_high_ne_snd_highExt.symm]
  -- The two cancellations: `χ u * χ u⁻¹ = 1` at the elements of `g` at `W₁` and at `W₂`.
  have h_fst : χ (c.low, c.fst) ↑(g c.fst).det * χ (c.low, c.fst) ↑(g c.fst).det⁻¹ = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h_snd : χ (c.lowExt, c.snd) ↑(g c.snd).det * χ (c.lowExt, c.snd) ↑(g c.snd).det⁻¹ = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  -- The right side is the left side times the two cancelling products.
  linear_combination (norm := skip)
    -(χ (c.lowExt, c.snd) ↑(g c.snd).det * χ (c.lowExt, c.snd) ↑(g c.snd).det⁻¹ * h_fst + h_snd) *
      edgeCharProd χ g (c.newEdges w)
  rw [edgeCharProd_insert _ _ h_notMem, edgeCharProd_insert _ _ hc.fst_high_notMem,
    hc.apply_highExt g hg, Embedding.det_extendGL, hc.char_fst_high, hc.char_snd_highExt]
  simp only [char_def, MulChar.inv_apply, MulChar.coeToFun_mul, Pi.mul_apply, Ring.inverse_unit,
    Units.val_mul, map_mul, inv_inv]
  ring1

/-- The turned datum transforms by the characters of the new edges under an admissible family. -/
theorem edgeCharProd_mul_turned_changeEdgeBases [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) {g : ∀ v, GL (Fin (r v)) R}
    (hg : g ∈ G) (S : PairTuple R r) :
    edgeCharProd χ g (c.newEdges w) *
        c.turned χ ψ Ψ' ε (changeEdgeBases Prod.fst Prod.snd g S) =
      c.turned χ ψ Ψ' ε S := by
  -- `K` is the element of `g` on `W₁ ⊕ W₂`, read in the basis `b ⊕ a`.
  let K : GL (Fin (r c.low) ⊕ Fin (r c.high)) R := ε.symm.reindexGL R (c.sumGL g)
  have hK : K.val = (c.sumGL g).val.submatrix ε ε := by simp [K]
  have h_sub (y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R) :
      (K.val * y).submatrix ε.symm id = (c.sumGL g).val * y.submatrix ε.symm id := by
    rw [hK, ← submatrix_mul_equiv _ _ ε.symm ε.symm id]
    simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have h_col (y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R) :
      c.colDatum ψ Ψ' ε S (c.newRow S) y =
        χ (c.low, c.fst) ↑(g c.fst).det * χ (c.lowExt, c.snd) ↑(g c.snd).det *
          edgeCharProd χ g w * c.colDatum ψ Ψ' ε (changeEdgeBases Prod.fst Prod.snd g S)
            (c.newRow (changeEdgeBases Prod.fst Prod.snd g S)) (K⁻¹.val * y) := by
    have := hc.mul_columnFourier_changeEdgeBases
      ((c.sumGL g).val * (K⁻¹.val * y).submatrix ε.symm id) ψ hΨ' hg 1 S (c.newRow S)
    rw [Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      map_one, Units.val_one, map_one, one_mul, ← h_sub, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul] at this
    rw [colDatum, colDatum, hc.newRow_changeEdgeBases hg, ← this]
  have hP' := hc.areMatrixPartners_colDatum ψ hΨ' ε (changeEdgeBases Prod.fst Prod.snd g S)
    (c.newRow (changeEdgeBases Prod.fst Prod.snd g S))
  -- `K` and `(g c.high)⁻¹` as invertible matrices over the subring `⊤`.
  obtain ⟨K', hK'⟩ := GeneralLinearGroup.exists_map_subtype_top_eq K
  obtain ⟨u', hu'⟩ := GeneralLinearGroup.exists_map_subtype_top_eq (g c.high)⁻¹
  have hK'_val : K'.val.map Subtype.val = K.val := by
    rw [← Subring.coe_subtype, ← GeneralLinearGroup.val_map_apply, hK']
  have hK'_inv : K'⁻¹.val.map Subtype.val = K⁻¹.val := by
    rw [← Subring.coe_subtype, ← GeneralLinearGroup.val_map_apply,
      map_inv, hK']
  have hu'_val : u'.val.map Subtype.val = (g c.high)⁻¹.val := by
    rw [← Subring.coe_subtype, ← GeneralLinearGroup.val_map_apply, hu']
  have hT := (hP'.translate K').const_mul
    (χ (c.low, c.fst) ↑(g c.fst).det * χ (c.lowExt, c.snd) ↑(g c.snd).det * edgeCharProd χ g w)
  rw [hK'_inv, hK'_val, ← funext h_col] at hT
  have h_x : (c.newMatrix (changeEdgeBases Prod.fst Prod.snd g S)).submatrix id ε =
      u'.val.map Subtype.val * ((c.newMatrix S).submatrix id ε * K.val) := by
    rw [hc.newMatrix_changeEdgeBases hg, hK, hu'_val, ← Matrix.mul_assoc,
      Matrix.mul_submatrix_id_left, submatrix_mul_equiv]
  have h_turned : c.turned χ ψ Ψ' ε S =
      χ (c.low, c.fst) ↑(g c.fst).det * χ (c.lowExt, c.snd) ↑(g c.snd).det * edgeCharProd χ g w *
        (c.char χ ↑K.det * (c.char χ ↑(g c.high).det⁻¹ *
          c.turned χ ψ Ψ' ε (changeEdgeBases Prod.fst Prod.snd g S))) := by
    rw [turned, congrFun ((hc.areMatrixPartners_colDatum ψ hΨ' ε S (c.newRow S)).row_eq hT),
      ← hP'.row_mul_left u', turned, h_x, MulChar.domRestrict_apply_det,
      MulChar.domRestrict_apply_det, hK', hu', map_inv]
  rw [h_turned, hc.edgeCharProd_newEdges hg, Equiv.det_reindexGL, det_sumGL]
  ring

/-- Where the turned datum is not zero, the matrices on its vertical edges have left inverses. -/
theorem exists_mul_eq_one_of_turned_ne_zero [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) {S : PairTuple R r}
    (h : c.turned χ ψ Ψ' ε S ≠ 0) {e : V × V} (he : e ∈ c.newEdges w) (hv : e ∈ vertical) :
    ∃ L : Matrix (Fin (r e.1)) (Fin (r e.2)) R, L * S e = 1 := by
  obtain ⟨k, hk, h_eq⟩ := hc.exists_toRows₂_inv_eq_and_turned_eq_of_turned_ne_zero ψ hΨ' ε h
  rw [h_eq, colDatum_def] at h
  obtain ⟨v, hv'⟩ :=
    exists_apply_oldTuple_ne_zero (y := k.val.toCols₁.submatrix ε.symm id) (right_ne_zero_of_mul h)
  have h_new : k⁻¹.val.toRows₂.submatrix id ε.symm = c.newMatrix S := by
    rw [hk]
    simp
  obtain rfl | rfl | he : e = (c.snd, c.highExt) ∨ e = (c.fst, c.high) ∨ e ∈ w := by
    simpa using he
  · rcases hc.vertical with ⟨hv₁, -⟩ | ⟨-, hv₂⟩
    · obtain ⟨L, hL⟩ := GeneralLinearGroup.exists_mul_toCols₂_eq_one_of_exists_mul_toRows₁_eq_one
        k ε (hc.exists_mul_toRows₁_eq_one hΨ' hv' hv₁)
      rw [h_new, newMatrix, toCols₂_fromCols] at hL
      refine ⟨(fromCols L 0).submatrix c.sndEquiv.symm c.highEquiv.symm, ?_⟩
      have h_S : S (c.snd, c.highExt) =
          ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).submatrix c.highEquiv.symm
            c.sndEquiv.symm := by
        simp
      rw [h_S, submatrix_mul_equiv,
        ← fromRows_toRows ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv),
        fromCols_mul_fromRows, hL, Matrix.zero_mul, add_zero, submatrix_one_equiv]
    · exact absurd hv hv₂
  · rcases hc.vertical with ⟨-, hv₁⟩ | ⟨hv₂, -⟩
    · exact absurd hv hv₁
    · obtain ⟨L, hL⟩ := GeneralLinearGroup.exists_mul_toCols₁_eq_one_of_exists_mul_toRows₂_eq_one
        k ε (exists_mul_toRows₂_eq_one hΨ' hv' hv₂)
      rw [h_new, newMatrix, toCols₁_fromCols] at hL
      exact ⟨L, hL⟩
  · obtain ⟨L, hL⟩ := hΨ'.exists_mul_eq_one _ hv' e (by simp [he]) hv
    exact ⟨L, by rwa [hc.oldTuple_apply_of_mem _ _ he] at hL⟩

/-- The turned datum takes values that are sums of roots of unity; the bound is multiplied by the
number of columns `v`. -/
theorem isSumOfRootsOfUnity_turned [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) (S : PairTuple R r) :
    IsSumOfRootsOfUnity (N * Fintype.card (Matrix B T R)) (c.turned χ ψ Ψ' ε S) := by
  by_cases h : c.turned χ ψ Ψ' ε S = 0
  · rw [h]
    exact .zero
  obtain ⟨k, -, h_eq⟩ := hc.exists_toRows₂_inv_eq_and_turned_eq_of_turned_ne_zero ψ hΨ' ε h
  rw [h_eq, colDatum, columnFourier, AddChar.columnFourier_def]
  refine IsSumOfRootsOfUnity.mul_left ?_ ?_
  · exact ψ.isSumOfRootsOfUnity_fourierTransform _ fun _ ↦ hΨ'.isSumOfRootsOfUnity _
  · rw [← MulChar.coe_toUnitHom]
    exact (Units.coeHom C).isOfFinOrder
      ((c.char χ).toUnitHom.isOfFinOrder (isOfFinOrder_of_finite k.det))

/-- **Turning a path datum.** The turned datum of a path
datum on the old path is a path datum on the new path; the bound is multiplied by the number of
columns `v`. -/
theorem isPathDatum_turned [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) :
    IsPathDatum G χ vertical (N * Fintype.card (Matrix B T R)) (c.newEdges w)
      (c.turned χ ψ Ψ' ε) where
  dependsOn S S' h := by
    have h_w : ∀ e ∈ w, S e = S' e := fun e he ↦ h e (by simp [he])
    rw [turned, turned, hc.colDatum_congr ψ hΨ' ε h_w, newRow, newRow, newMatrix, newMatrix,
      h (c.fst, c.high) (by simp), h (c.snd, c.highExt) (by simp)]
  edgeCharProd_mul_apply_changeEdgeBases _ hg S :=
    hc.edgeCharProd_mul_turned_changeEdgeBases ψ hΨ' ε hg S
  exists_mul_eq_one _ hS _ he hv := hc.exists_mul_eq_one_of_turned_ne_zero ψ hΨ' ε hS he hv
  isSumOfRootsOfUnity S := hc.isSumOfRootsOfUnity_turned ψ hΨ' ε S

/-- Read on the new edges, the turned datum is the matrix partner of the Fourier transform of the
old datum in the column of the line. -/
theorem areMatrixPartners_turned [Fintype R] (ψ : AddChar R C)
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B) (S : PairTuple R r)
    (v' : Matrix T B R) :
    (⊤ : Subring R).AreMatrixPartners ((c.char χ).domRestrict ⊤)
      (fun x ↦ c.turned χ ψ Ψ' ε (c.newTuple S (x.submatrix id ε.symm) v'))
      (c.colDatum ψ Ψ' ε S v') := by
  convert hc.areMatrixPartners_colDatum ψ hΨ' ε S v' using 1
  funext x
  rw [turned, c.newRow_newTuple, hc.newMatrix_newTuple,
    hc.colDatum_congr ψ hΨ' ε fun e he ↦ hc.newTuple_apply_of_mem _ _ he]
  simp

end IsTurn

end TurnedLemmas

end Corner

end TauCeti.ThetaLift
