/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.SquareLaw
public import TauCeti.NumberTheory.ThetaLift.Path.Tuples
public import TauCeti.NumberTheory.ThetaLift.Path.Turn

/-!
# The square-law exchange on a turn of a path

When a path of theta lifts turns at a corner (`TauCeti.ThetaLift.Corner`), the two old edges
`low → fst` and `lowExt → snd` are replaced by the two new edges `fst → high` and `snd → highExt`,
while the remaining edges `w` stay fixed. Summing over tuples of matrices supported on the old
edges (`TauCeti.ThetaLift.tuplesOn`) splits into a sum over the tuple `S` on `w`, the combined
matrix `y` on the old edges, and the line column `v` (`Corner.sum_tuplesOn_oldEdges`); summing
over the new edges splits into `S`, the line row `v'`, and the combined matrix `x` on the new
edges (`Corner.sum_tuplesOn_newEdges`).

Summing a function `Ψ'` of tuples on the old edges against the trace Fourier kernel in the line
column and a family `L'` indexed only by `w` and `v'` rearranges into a sum against the column
Fourier datum `Corner.colDatum` (`Corner.sum_oldEdges_eq_sum_colDatum`). Combining this with a
finite square law (`MulChar.SquareLaw`) across the corner and matched data `(Ψ, colDatum)` yields
the exchange identity on the turn (`Corner.IsTurn.sum_eq_of_squareLaw`), and specializing to the
turned path datum `Corner.turned` gives the exchange directly for any `IsPathDatum` on the old
edges (`Corner.IsTurn.sum_turned_eq_of_squareLaw`).

## Main results

* `TauCeti.ThetaLift.Corner.sum_tuplesOn_oldEdges`,
  `TauCeti.ThetaLift.Corner.sum_tuplesOn_newEdges`: splitting sums over `tuplesOn` at a corner.
* `TauCeti.ThetaLift.Corner.sum_oldEdges_eq_sum_colDatum`,
  `TauCeti.ThetaLift.Corner.sum_newEdges_eq_sum_newTuple`: rewriting the old-edge and new-edge
  sums in terms of `colDatum` and `newTuple`.
* `TauCeti.ThetaLift.Corner.sum_eq_of_colDatum_pair`: the turn exchange from a pointwise pairing
  identity on `colDatum` and `newTuple`.
* `TauCeti.ThetaLift.Corner.IsTurn.sum_eq_of_squareLaw`,
  `TauCeti.ThetaLift.Corner.IsTurn.sum_turned_eq_of_squareLaw`: the turn exchange from
  `MulChar.SquareLaw`, for any matched datum and for `Corner.turned`.

## Attribution

Adapted from `New.Data.Corner.IsTurn.sum_tuplesOn_oldEdges`,
`New.Data.Corner.IsTurn.sum_tuplesOn_newEdges`, and `New.Data.Corner.IsTurn.sum_eq_of_squareLaw`
in `src/New/Determinant/AuxiliaryForms/Turns.lean` of
[leanprover-community/riemann-hypothesis][source] at `bc0e48a9c6` (Apache 2.0), which descends
from [lsernau/grh-lean](https://github.com/lsernau/grh-lean). There the nodes, ranks, and ring
are those of two grids of theta lifts; here they are arbitrary parameters and the turn exchange
is proved over any finite commutative ring and commutative coefficient ring.

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Determinant/AuxiliaryForms/Turns.lean
-/

public section

open Matrix Finset Function

namespace TauCeti.ThetaLift.Corner

section TuplesSum

variable {R V B T : Type*} {r : V → ℕ} (c : Corner r B T)

/-- A sum over tuples supported on the old edges of a corner splits into a sum over the tuple on
the kept edges `w`, the combined matrix `y` on the old edges, and the column `v` on the line. -/
theorem sum_tuplesOn_oldEdges [Zero R] [Fintype R] [DecidableEq V] [Fintype B] [DecidableEq B]
    [Fintype T] [DecidableEq T] {w : Finset (V × V)} (h_low : (c.low, c.fst) ∉ w)
    (h_ext : (c.lowExt, c.snd) ∉ w) (h_ne : (c.low, c.fst) ≠ (c.lowExt, c.snd)) {M : Type*}
    [AddCommMonoid M] (F : PairTuple R r → M) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.oldEdges w), F S =
      ∑ S ∈ tuplesOn R r Prod.fst Prod.snd w,
        ∑ y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R,
          ∑ v : Matrix B T R, F (c.oldTuple S y v) := by
  have h_notMem : (c.lowExt, c.snd) ∉ insert (c.low, c.fst) w := by
    simp [h_ext, h_ne.symm]
  rw [oldEdges, sum_tuplesOn_insert h_notMem, sum_tuplesOn_insert h_low]
  dsimp only
  refine sum_congr rfl fun S _ ↦ ?_
  let eRows : Matrix (Fin (r c.fst)) (Fin (r c.low)) R × Matrix B (Fin (r c.low)) R ≃
      Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R :=
    ⟨fun t ↦ fromRows t.1 t.2, fun y ↦ (y.toRows₁, y.toRows₂), fun _ ↦ rfl, fromRows_toRows⟩
  let eCols : Matrix B (Fin (r c.low)) R × Matrix B T R ≃
      Matrix B (Fin (r c.low) ⊕ T) R :=
    ⟨fun t ↦ fromCols t.1 t.2, fun z ↦ (z.toCols₁, z.toCols₂), fun _ ↦ rfl, fromCols_toCols⟩
  rw [← eRows.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ ↦ ?_
  rw [← (Matrix.reindex c.sndEquiv c.lowEquiv).sum_comp, ← eCols.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y₂ _ ↦ sum_congr rfl fun v _ ↦ ?_
  have heRows : eRows (y₁, y₂) = fromRows y₁ y₂ := rfl
  have heCols : eCols (y₂, v) = fromCols y₂ v := rfl
  simp only [oldTuple_def, Matrix.reindex_apply, heRows, heCols, toRows₁_fromRows,
    toRows₂_fromRows]

/-- A sum over tuples supported on the new edges of a corner splits into a sum over the tuple on
the kept edges `w`, the row `v'` on the line, and the combined matrix `x` on the new edges. -/
theorem sum_tuplesOn_newEdges [Zero R] [Fintype R] [DecidableEq V] [Fintype B] [DecidableEq B]
    [Fintype T] [DecidableEq T] {w : Finset (V × V)} (h_fst : (c.fst, c.high) ∉ w)
    (h_snd : (c.snd, c.highExt) ∉ w) (h_ne : (c.fst, c.high) ≠ (c.snd, c.highExt)) {M : Type*}
    [AddCommMonoid M] (F : PairTuple R r → M) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.newEdges w), F S =
      ∑ S ∈ tuplesOn R r Prod.fst Prod.snd w,
        ∑ v' : Matrix T B R,
          ∑ x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R, F (c.newTuple S x v') := by
  have h_notMem : (c.snd, c.highExt) ∉ insert (c.fst, c.high) w := by
    simp [h_snd, h_ne.symm]
  rw [newEdges, sum_tuplesOn_insert h_notMem, sum_tuplesOn_insert h_fst]
  dsimp only
  refine sum_congr rfl fun S _ ↦ ?_
  let eCols : Matrix (Fin (r c.high)) (Fin (r c.fst)) R × Matrix (Fin (r c.high)) B R ≃
      Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R :=
    ⟨fun t ↦ fromCols t.1 t.2, fun x ↦ (x.toCols₁, x.toCols₂), fun _ ↦ rfl, fromCols_toCols⟩
  let eRows : Matrix (Fin (r c.high)) B R × Matrix T B R ≃
      Matrix (Fin (r c.high) ⊕ T) B R :=
    ⟨fun t ↦ fromRows t.1 t.2, fun z ↦ (z.toRows₁, z.toRows₂), fun _ ↦ rfl, fromRows_toRows⟩
  rw [sum_comm (γ := Matrix T B R), ← eCols.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [← (Matrix.reindex c.highEquiv c.sndEquiv).sum_comp, ← eRows.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x₂ _ ↦ sum_congr rfl fun v' _ ↦ ?_
  have heCols : eCols (x₁, x₂) = fromCols x₁ x₂ := rfl
  have heRows : eRows (x₂, v') = fromRows x₂ v' := rfl
  simp only [newTuple_def, Matrix.reindex_apply, heCols, heRows, toCols₁_fromCols,
    toCols₂_fromCols]

/-- Summing a datum `Ψ'` on the old edges against the trace Fourier kernel in the line column and
a family `L'` indexed by `f S v'` (depending only on the kept edges `w`) equals the sum over `S`
on `w`, the line row `v'`, and the reindexed column matrix `y` of `c.colDatum ψ Ψ' ε S v' y` times
`L' (f S v') y`. -/
theorem sum_oldEdges_eq_sum_colDatum [CommRing R] [CommRing C] [Fintype R] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {w : Finset (V × V)} (h_low : (c.low, c.fst) ∉ w) (h_ext : (c.lowExt, c.snd) ∉ w)
    (h_ne : (c.low, c.fst) ≠ (c.lowExt, c.snd))
    (ψ : AddChar R C) (Ψ' : PairTuple R r → C)
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B)
    {J : Type*} (L' : J → Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R → C)
    {f : PairTuple R r → Matrix T B R → J} (hf : DependsOn f (w : Set (V × V))) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.oldEdges w),
        Ψ' S * ∑ v' : Matrix T B R,
          ψ (v' * c.oldColumn S).trace * L' (f S v') ((c.oldMatrix S).submatrix ε id) =
      ∑ S ∈ tuplesOn R r Prod.fst Prod.snd w,
        ∑ v' : Matrix T B R,
          ∑ y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R,
            c.colDatum ψ Ψ' ε S v' y * L' (f S v') y := by
  rw [c.sum_tuplesOn_oldEdges h_low h_ext h_ne]
  refine sum_congr rfl fun S _ ↦ ?_
  have h_f (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) (v : Matrix B T R) :
      f (c.oldTuple S y v) = f S :=
    hf fun e he ↦ by
      rw [oldTuple_def, update_of_ne (by rintro rfl; exact h_ext he),
        update_of_ne (by rintro rfl; exact h_low he)]
  have h_mat (y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R) (v : Matrix B T R) :
      c.oldMatrix (c.oldTuple S y v) = y := by
    simp [oldMatrix_def, oldTuple_def, update_of_ne h_ne]
  simp_rw [h_f, h_mat, oldColumn_oldTuple, mul_sum]
  -- Pull the sum over `v'` to the outside, then reindex `y` along `ε`.
  calc ∑ y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R, ∑ v : Matrix B T R,
        ∑ v' : Matrix T B R,
          Ψ' (c.oldTuple S y v) * (ψ (v' * v).trace * L' (f S v') (y.submatrix ε id))
      = ∑ y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R, ∑ v' : Matrix T B R,
          ∑ v : Matrix B T R,
            Ψ' (c.oldTuple S y v) * (ψ (v' * v).trace * L' (f S v') (y.submatrix ε id)) :=
        sum_congr rfl fun y _ ↦ sum_comm
    _ = ∑ v' : Matrix T B R, ∑ y : Matrix (Fin (r c.fst) ⊕ B) (Fin (r c.low)) R,
          c.columnFourier ψ Ψ' S v' y * L' (f S v') (y.submatrix ε id) := by
        simp_rw [columnFourier_apply, sum_mul, mul_assoc]
        exact sum_comm
    _ = ∑ v' : Matrix T B R,
          ∑ y : Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R,
            c.colDatum ψ Ψ' ε S v' y * L' (f S v') y := by
        refine sum_congr rfl fun v' _ ↦ ?_
        rw [← (Matrix.reindex ε (Equiv.refl _)).sum_comp]
        refine sum_congr rfl fun y _ ↦ ?_
        simp [colDatum_def]

/-- Rewriting a sum over the new edges of a corner in terms of `c.newTuple` and the reindexed
matrix `x : Matrix (Fin (r c.high)) (Fin (r c.low) ⊕ Fin (r c.high)) R`, when the index `f S v'`
depends only on the kept edges `w`. -/
theorem sum_newEdges_eq_sum_newTuple [Zero R] [Fintype R] [DecidableEq V] [Fintype B]
    [DecidableEq B] [Fintype T] [DecidableEq T] {w : Finset (V × V)}
    (h_fst : (c.fst, c.high) ∉ w) (h_snd : (c.snd, c.highExt) ∉ w)
    (h_ne : (c.fst, c.high) ≠ (c.snd, c.highExt))
    (ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B)
    {M : Type*} [AddCommMonoid M] {J : Type*}
    (g : PairTuple R r → J → Matrix (Fin (r c.high)) (Fin (r c.low) ⊕ Fin (r c.high)) R → M)
    {f : PairTuple R r → Matrix T B R → J} (hf : DependsOn f (w : Set (V × V))) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.newEdges w),
        g S (f S (c.newRow S)) ((c.newMatrix S).submatrix id ε) =
      ∑ S ∈ tuplesOn R r Prod.fst Prod.snd w,
        ∑ v' : Matrix T B R,
          ∑ x : Matrix (Fin (r c.high)) (Fin (r c.low) ⊕ Fin (r c.high)) R,
            g (c.newTuple S (x.submatrix id ε.symm) v') (f S v') x := by
  rw [c.sum_tuplesOn_newEdges h_fst h_snd h_ne]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun v' _ ↦ ?_
  have h_f (x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R) : f (c.newTuple S x v') = f S :=
    hf fun e he ↦ by
      rw [newTuple_def, update_of_ne (by rintro rfl; exact h_snd he),
        update_of_ne (by rintro rfl; exact h_fst he)]
  have h_mat (x : Matrix (Fin (r c.high)) (Fin (r c.fst) ⊕ B) R) :
      c.newMatrix (c.newTuple S x v') = x := by
    simp [newMatrix_def, newTuple_def, update_of_ne h_ne]
  rw [← (Matrix.reindex (Equiv.refl _) ε.symm).sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  simp [h_f, h_mat, newRow_newTuple]

/-- **Exchange across a corner from a pointwise pairing identity.** If for every kept-edge tuple
`S` and every line row `v'` the pairing of `c.colDatum ψ Ψ' ε S v'` with `L' (f S v')` is `K`
times the pairing of `Ψ ∘ c.newTuple` with `L (f S v')`, then the old-edge sum against `Ψ'` and
the trace Fourier kernel equals `K` times the new-edge sum against `Ψ`. -/
theorem sum_eq_of_colDatum_pair [CommRing R] [CommRing C] [Fintype R] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {w : Finset (V × V)} (h_low : (c.low, c.fst) ∉ w) (h_ext : (c.lowExt, c.snd) ∉ w)
    (h_ne_old : (c.low, c.fst) ≠ (c.lowExt, c.snd))
    (h_fst : (c.fst, c.high) ∉ w) (h_snd : (c.snd, c.highExt) ∉ w)
    (h_ne_new : (c.fst, c.high) ≠ (c.snd, c.highExt))
    {ψ : AddChar R C} {Ψ Ψ' : PairTuple R r → C}
    {ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B}
    {J : Type*} {K : C}
    {L : J → Matrix (Fin (r c.high)) (Fin (r c.low) ⊕ Fin (r c.high)) R → C}
    {L' : J → Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R → C}
    {f : PairTuple R r → Matrix T B R → J} (hf : DependsOn f (w : Set (V × V)))
    (h_pair : ∀ S ∈ tuplesOn R r Prod.fst Prod.snd w, ∀ v' : Matrix T B R,
      ∑ y, c.colDatum ψ Ψ' ε S v' y * L' (f S v') y =
        K * ∑ x, Ψ (c.newTuple S (x.submatrix id ε.symm) v') * L (f S v') x) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.oldEdges w),
        Ψ' S * ∑ v' : Matrix T B R,
          ψ (v' * c.oldColumn S).trace * L' (f S v') ((c.oldMatrix S).submatrix ε id) =
      K * ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.newEdges w),
        Ψ S * L (f S (c.newRow S)) ((c.newMatrix S).submatrix id ε) := by
  rw [c.sum_oldEdges_eq_sum_colDatum h_low h_ext h_ne_old ψ Ψ' ε L' hf,
    c.sum_newEdges_eq_sum_newTuple h_fst h_snd h_ne_new ε (fun S i x ↦ Ψ S * L i x) hf, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun v' _ ↦ h_pair S hS v'

end TuplesSum

namespace IsTurn

variable {R C V B T : Type*} [CommRing R] [CommRing C] [Fintype R] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] {r : V → ℕ}
  {G : Subgroup (∀ v, GL (Fin (r v)) R)} {χ : V × V → MulChar R C}
  {vertical : Set (V × V)} {w : Finset (V × V)} {c : Corner r B T}

/-- **The exchange on a square at which a path turns.** Given a turn `hc` of a path whose kept
edges are `w`, a datum `Ψ` matched to `c.colDatum ψ Ψ' ε` for the character `c.char χ`, and a
family of square laws `MulChar.SquareLaw (c.char χ) K (L i) (L' i)` indexed by `f S v'` (which
depends only on the kept edges `w`), the sum over the old edges against `Ψ'` and the trace
Fourier kernel equals `K` times the sum over the new edges against `Ψ`. -/
theorem sum_eq_of_squareLaw (hc : c.IsTurn G χ vertical w)
    {ψ : AddChar R C} {Ψ Ψ' : PairTuple R r → C}
    {ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B}
    (h_match : ∀ S ∈ tuplesOn R r Prod.fst Prod.snd w, ∀ v' : Matrix T B R,
      (⊤ : Subring R).AreMatrixPartners ((c.char χ).domRestrict ⊤)
        (fun x ↦ Ψ (c.newTuple S (x.submatrix id ε.symm) v'))
        (c.colDatum ψ Ψ' ε S v'))
    {J : Type*} {K : C}
    {L : J → Matrix (Fin (r c.high)) (Fin (r c.low) ⊕ Fin (r c.high)) R → C}
    {L' : J → Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R → C}
    (h_law : ∀ i : J, (c.char χ).SquareLaw K (L i) (L' i))
    {f : PairTuple R r → Matrix T B R → J} (hf : DependsOn f (w : Set (V × V))) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.oldEdges w),
        Ψ' S * ∑ v' : Matrix T B R,
          ψ (v' * c.oldColumn S).trace * L' (f S v') ((c.oldMatrix S).submatrix ε id) =
      K * ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.newEdges w),
        Ψ S * L (f S (c.newRow S)) ((c.newMatrix S).submatrix id ε) :=
  c.sum_eq_of_colDatum_pair hc.low_fst_notMem hc.lowExt_snd_notMem hc.low_fst_ne_lowExt_snd
    hc.fst_high_notMem hc.snd_highExt_notMem hc.fst_high_ne_snd_highExt hf
    fun S hS v' ↦ (h_law (f S v')).sum_mul_eq _ _ (h_match S hS v')

/-- **The exchange on a square for the turned path datum.** For a path datum `Ψ'` on the old edges
of a turn `hc` and a family of square laws `MulChar.SquareLaw (c.char χ) K (L i) (L' i)` indexed
by `f S v'` depending only on the kept edges `w`, the old-edge sum against `Ψ'` and the trace
Fourier kernel equals `K` times the new-edge sum against the turned path datum
`c.turned χ ψ Ψ' ε`. -/
theorem sum_turned_eq_of_squareLaw (hc : c.IsTurn G χ vertical w)
    {N : ℕ} {ψ : AddChar R C} {Ψ' : PairTuple R r → C}
    (hΨ' : IsPathDatum G χ vertical N (c.oldEdges w) Ψ')
    {ε : Fin (r c.low) ⊕ Fin (r c.high) ≃ Fin (r c.fst) ⊕ B}
    {J : Type*} {K : C}
    {L : J → Matrix (Fin (r c.high)) (Fin (r c.low) ⊕ Fin (r c.high)) R → C}
    {L' : J → Matrix (Fin (r c.low) ⊕ Fin (r c.high)) (Fin (r c.low)) R → C}
    (h_law : ∀ i : J, (c.char χ).SquareLaw K (L i) (L' i))
    {f : PairTuple R r → Matrix T B R → J} (hf : DependsOn f (w : Set (V × V))) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.oldEdges w),
        Ψ' S * ∑ v' : Matrix T B R,
          ψ (v' * c.oldColumn S).trace * L' (f S v') ((c.oldMatrix S).submatrix ε id) =
      K * ∑ S ∈ tuplesOn R r Prod.fst Prod.snd (c.newEdges w),
        c.turned χ ψ Ψ' ε S * L (f S (c.newRow S)) ((c.newMatrix S).submatrix id ε) :=
  hc.sum_eq_of_squareLaw (fun S _ v' ↦ hc.areMatrixPartners_turned ψ hΨ' ε S v') h_law hf

end IsTurn

end TauCeti.ThetaLift.Corner
