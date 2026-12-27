/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.Combinatorics.Young.SkewTableau.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.LatticePath.EastHeight
import TauCeti.Combinatorics.NonintersectingPaths.LatticeQuiver
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Combinatorics.Young.Diagram

/-!
# Flagged skew tableaux and nonintersecting lattice paths

Let `inner ≤ outer` be Young diagrams, `outer` with at most `n` rows, and let `a b : Fin n → ℕ`
be weakly increasing flags with `b i ≤ a i`. We count the semistandard tableaux of skew shape
`outer / inner` whose entries in row `i` lie between `b i` and `a i`
(`TauCeti.card_flaggedSkewTableaux`): their number is the determinant of the matrix of lattice
path counts `latticePathCount (λ i - μ j - i + j) (a i - b j)`, where `λ i = outer.rowLen i` and
`μ i = inner.rowLen i`.

The proof is Gessel and Viennot's. Read as the heights of the east steps, row `i` of such a
tableau is a north-east lattice path from `(μ i - i, b i)` to `(λ i - i, a i)`
(`Quiver.Path.eastHeight`, `Quiver.Path.exists_eastHeight_eq`), and the columns of the tableau
increase strictly exactly when these paths are vertex-disjoint
(`Quiver.Path.disjoint_vertices_iff_eastHeight_lt`). Flagged tableaux are therefore in bijection
with vertex-disjoint families of lattice paths, and the Lindström–Gessel–Viennot lemma for lattice
paths `TauCeti.det_latticePathCount_eq_disjointWeight` counts those by the determinant.

For the straight shape `inner = ⊥` with flags `0` and `N - 1` the count is the number of
semistandard tableaux of shape `outer` with entries below `N`, and the determinant is the
Jacobi–Trudi determinant of complete homogeneous symmetric polynomials evaluated at `x = 1`.

## References

* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), Section 10.13: Theorem 10.13.3 and the bijection preceding it.
-/

public section

namespace TauCeti

open _root_.Quiver TauCeti.Quiver YoungDiagram

variable {n : ℕ} {inner outer : YoungDiagram} {a b : Fin n → ℕ}

/-- The start `(inner.rowLen i - i, b i)` of the lattice path of row `i`. -/
private def rowSource (inner : YoungDiagram) (b : Fin n → ℕ) (i : Fin n) : LatticeQuiver :=
  ⟨inner.rowLen i - i, b i⟩

/-- The end `(outer.rowLen i - i, a i)` of the lattice path of row `i`. -/
private def rowSink (outer : YoungDiagram) (a : Fin n → ℕ) (i : Fin n) : LatticeQuiver :=
  ⟨outer.rowLen i - i, a i⟩

/-- For rows `i < k`, the path of row `k` starts strictly west and weakly north of the path of
row `i` and ends strictly west of it, so the two are disjoint exactly when the east steps of row `i`
lie strictly below those of row `k` one column to the west. -/
private theorem disjoint_rowPath_iff (hb : Monotone b) {i k : Fin n} (hik : i < k)
    (p : Path (rowSource inner b i) (rowSink outer a i))
    (q : Path (rowSource inner b k) (rowSink outer a k)) :
    p.vertices.Disjoint q.vertices ↔ ∀ x : ℤ, (inner.rowLen i : ℤ) - i ≤ x →
      x ≤ (outer.rowLen k : ℤ) - k → p.eastHeight x < q.eastHeight (x - 1) := by
  have hik' : (i : ℕ) < k := hik
  have := inner.rowLen_anti i k hik'.le
  have := outer.rowLen_anti i k hik'.le
  exact Path.disjoint_vertices_iff_eastHeight_lt p q (by simp only [rowSource]; omega)
    (by simpa only [rowSource, Nat.cast_le] using hb hik.le) (by simp only [rowSink]; omega)

/-- The filling read off from a family of lattice paths: the entry in row `r` and column `j` of the
skew shape is the height of the east step of the `r`-th path out of the column `j - r`, and the
entries off the skew shape are `0`. -/
private def pathEntry (P : ∀ i, Path (rowSource inner b i) (rowSink outer a i)) (r j : ℕ) : ℕ :=
  if h : r < n ∧ (r, j) ∈ outer ∧ (r, j) ∉ inner then
    ((P ⟨r, h.1⟩).eastHeight ((j : ℤ) - r)).toNat
  else 0

/-- On the skew cells of a row, the entry read off from a family of paths is the height of an east
step of the path of that row. -/
private theorem pathEntry_eq (P : ∀ i, Path (rowSource inner b i) (rowSink outer a i))
    (i : Fin n) {j : ℕ} (h₁ : inner.rowLen i ≤ j) (h₂ : j < outer.rowLen i) :
    (pathEntry P i j : ℤ) = (P i).eastHeight ((j : ℤ) - (i : ℕ)) := by
  have hmem : (b i : ℤ) ≤ (P i).eastHeight ((j : ℤ) - (i : ℕ)) :=
    ((P i).eastHeight_mem_Icc _).1
  rw [pathEntry, dite_eq_left ⟨i.isLt, mem_iff_lt_rowLen.2 h₂, by rw [mem_iff_lt_rowLen]; omega⟩,
    Fin.eta, Int.toNat_of_nonneg (by omega)]

/-- Off the skew cells of the first `n` rows, the entries read off from a family of paths are
`0`. -/
private theorem pathEntry_eq_zero (P : ∀ i, Path (rowSource inner b i) (rowSink outer a i))
    {r j : ℕ} (h : ¬(r < n ∧ (r, j) ∈ outer ∧ (r, j) ∉ inner)) : pathEntry P r j = 0 :=
  dite_eq_right h

/-- The entries read off from a family of paths lie between the flags of their row. -/
private theorem pathEntry_mem_Icc (P : ∀ i, Path (rowSource inner b i) (rowSink outer a i))
    (i : Fin n) {j : ℕ} (h₁ : inner.rowLen i ≤ j) (h₂ : j < outer.rowLen i) :
    b i ≤ pathEntry P i j ∧ pathEntry P i j ≤ a i := by
  have hmem := (P i).eastHeight_mem_Icc ((j : ℤ) - (i : ℕ))
  have hlo : (b i : ℤ) ≤ (P i).eastHeight ((j : ℤ) - (i : ℕ)) := hmem.1
  have hhi : (P i).eastHeight ((j : ℤ) - (i : ℕ)) ≤ a i := hmem.2
  have := pathEntry_eq P i h₁ h₂
  omega

/-- In a vertex-disjoint family, the entries read off from consecutive rows increase strictly down
each column. -/
private theorem pathEntry_lt_succ (hb : Monotone b)
    {P : ∀ i, Path (rowSource inner b i) (rowSink outer a i)} (hP : IsVertexDisjoint P) {r j : ℕ}
    (hr : r + 1 < n) (h₁ : inner.rowLen r ≤ j) (h₂ : j < outer.rowLen (r + 1)) :
    pathEntry P r j < pathEntry P (r + 1) j := by
  have := inner.rowLen_anti r (r + 1) (by omega)
  have := outer.rowLen_anti r (r + 1) (by omega)
  have hlt := (disjoint_rowPath_iff hb (i := ⟨r, by omega⟩) (k := ⟨r + 1, hr⟩)
    (Fin.mk_lt_mk.2 (by omega)) _ _).1 ((isVertexDisjoint_iff P).1 hP (by simp))
    (j - r) (by simp only; omega) (by push_cast; omega)
  have e₁ := pathEntry_eq P ⟨r, by omega⟩ (j := j) h₁ (by simp only; omega)
  have e₂ := pathEntry_eq P ⟨r + 1, hr⟩ (j := j) (by simp only; omega) h₂
  simp only at hlt e₁ e₂
  rw [show (j : ℤ) - r - 1 = (j : ℤ) - ((r + 1 : ℕ) : ℤ) by push_cast; ring] at hlt
  omega

/-- The skew tableau read off from a vertex-disjoint family of lattice paths. -/
private def toTableau (hle : inner ≤ outer) (hn : outer.colLen 0 ≤ n) (hb : Monotone b)
    (P : ∀ i, Path (rowSource inner b i) (rowSink outer a i)) (hP : IsVertexDisjoint P) :
    SkewSemistandardYoungTableau inner outer where
  entry := pathEntry P
  le := hle
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    have hi : i < n := (lt_colLen_zero_of_mem h₂).trans_le hn
    rw [mem_iff_lt_rowLen, not_lt] at h₁
    rw [mem_iff_lt_rowLen] at h₂
    have e₁ := pathEntry_eq P ⟨i, hi⟩ (j := j₁) h₁ (by dsimp only; omega)
    have e₂ := pathEntry_eq P ⟨i, hi⟩ (j := j₂) (by dsimp only; omega) h₂
    have := (P ⟨i, hi⟩).eastHeight_mono (x := (j₁ : ℤ) - i) (x' := (j₂ : ℤ) - i) (by omega)
      (by simp only [rowSink]; omega)
    simp only at e₁ e₂ this
    omega
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    rw [mem_iff_lt_rowLen, not_lt] at h₁
    rw [mem_iff_lt_rowLen] at h₂
    -- Chain the strict increase between consecutive rows down the column.
    induction i₂, hi using Nat.le_induction with
    | base =>
      exact pathEntry_lt_succ hb hP ((lt_colLen_zero_of_mem (mem_iff_lt_rowLen.2 h₂)).trans_le hn)
        h₁ h₂
    | succ m hm ih =>
      have := outer.rowLen_anti m (m + 1) (by omega)
      have := inner.rowLen_anti i₁ m (by omega)
      exact (ih (by omega)).trans (pathEntry_lt_succ hb hP
        ((lt_colLen_zero_of_mem (mem_iff_lt_rowLen.2 h₂)).trans_le hn) (by omega) h₂)
  zeros_inner' h := pathEntry_eq_zero P fun h' ↦ h'.2.2 h
  zeros' h := pathEntry_eq_zero P fun h' ↦ h h'.2.1

/-- The flagged skew tableaux of shape `outer / inner`: entries in row `i` lie in `[b i, a i]`. -/
private abbrev FlaggedTableau (inner outer : YoungDiagram) (a b : Fin n → ℕ) :=
  {T : SkewSemistandardYoungTableau inner outer //
    ∀ i : Fin n, ∀ j : ℕ, ((i : ℕ), j) ∈ outer → ((i : ℕ), j) ∉ inner → b i ≤ T i j ∧ T i j ≤ a i}

/-- The flagged tableau read off from a vertex-disjoint family of lattice paths. -/
private def toFlaggedTableau (hle : inner ≤ outer) (hn : outer.colLen 0 ≤ n) (hb : Monotone b)
    (P : {P : ∀ i, Path (rowSource inner b i) (rowSink outer a i) // IsVertexDisjoint P}) :
    FlaggedTableau inner outer a b :=
  ⟨toTableau hle hn hb P.val P.property, fun i j h₂ h₁ ↦ by
    rw [mem_iff_lt_rowLen, not_lt] at h₁
    rw [mem_iff_lt_rowLen] at h₂
    exact pathEntry_mem_Icc P.val i h₁ h₂⟩

/-- The entries of the flagged tableau read off from a family of paths. -/
private theorem toFlaggedTableau_apply (hle : inner ≤ outer) (hn : outer.colLen 0 ≤ n)
    (hb : Monotone b)
    (P : {P : ∀ i, Path (rowSource inner b i) (rowSink outer a i) // IsVertexDisjoint P})
    (r j : ℕ) : (toFlaggedTableau hle hn hb P).val r j = pathEntry P.val r j :=
  (rfl)

/-- Reading off the tableau is injective: a lattice path is determined by the heights of its east
steps. -/
private theorem toFlaggedTableau_injective (hle : inner ≤ outer) (hn : outer.colLen 0 ≤ n)
    (hb : Monotone b) : Function.Injective (toFlaggedTableau (a := a) hle hn hb) := by
  rintro ⟨P, hP⟩ ⟨P', hP'⟩ h
  refine Subtype.ext (funext fun i ↦ Path.eq_of_eastHeight_eq fun x hx₁ hx₂ ↦ ?_)
  simp only [rowSource, rowSink] at hx₁ hx₂
  have hT := congrArg (fun T : FlaggedTableau inner outer a b ↦ (T.val i (x + i).toNat : ℤ)) h
  simp only [toFlaggedTableau_apply] at hT
  rw [pathEntry_eq P i (by omega) (by omega), pathEntry_eq P' i (by omega) (by omega),
    show ((x + i).toNat : ℤ) - i = x by omega] at hT
  exact hT

/-- Row `i` of a flagged tableau, read as the heights of east steps, is a lattice path from
`(inner.rowLen i - i, b i)` to `(outer.rowLen i - i, a i)`. -/
private theorem exists_rowPath (hle : inner ≤ outer) (hba : b ≤ a)
    {T : SkewSemistandardYoungTableau inner outer}
    (hT : ∀ i : Fin n, ∀ j : ℕ, ((i : ℕ), j) ∈ outer → ((i : ℕ), j) ∉ inner →
      b i ≤ T i j ∧ T i j ≤ a i)
    (i : Fin n) : ∃ p : Path (rowSource inner b i) (rowSink outer a i),
      ∀ x ∈ Set.Ico ((inner.rowLen i : ℤ) - i) ((outer.rowLen i : ℤ) - i),
        p.eastHeight x = T i (x + i).toNat := by
  have := rowLen_le_of_le hle i
  have hfl (x : ℤ) (hx : x ∈ Set.Ico ((inner.rowLen i : ℤ) - i) ((outer.rowLen i : ℤ) - i)) :=
    hT i (x + i).toNat (mem_iff_lt_rowLen.2 (by have := hx.1; have := hx.2; omega))
      (by rw [mem_iff_lt_rowLen]; have := hx.1; omega)
  refine Path.exists_eastHeight_eq (by simp only [rowSource, rowSink]; omega)
    (by simpa only [rowSource, rowSink, Nat.cast_le] using hba i) (fun x hx x' hx' hxx' ↦ ?_)
    (fun x hx ↦ by simpa only [rowSource, Nat.cast_le] using (hfl x hx).1)
    (fun x hx ↦ by simpa only [rowSink, Nat.cast_le] using (hfl x hx).2)
  simp only [rowSource, rowSink, Set.mem_Ico] at hx hx'
  exact Nat.cast_le.2 (T.row_weak_of_le (by omega) (mem_iff_lt_rowLen.2 (by omega)))

/-- Every flagged tableau is read off from a vertex-disjoint family of lattice paths: the rows,
read as heights of east steps, are lattice paths, and strictness of the columns makes them
disjoint. -/
private theorem toFlaggedTableau_surjective (hle : inner ≤ outer) (hn : outer.colLen 0 ≤ n)
    (hb : Monotone b) (hba : b ≤ a) :
    Function.Surjective (toFlaggedTableau (a := a) hle hn hb) := by
  rintro ⟨T, hT⟩
  -- Each row of `T` is a lattice path.
  choose P hP using fun i ↦ exists_rowPath hle hba hT i
  -- For rows `i < k`, the east steps of row `i` lie strictly below those of row `k` one column to
  -- the west, so the paths are disjoint.
  have hdisj (i k : Fin n) (hik : i < k) : (P i).vertices.Disjoint (P k).vertices := by
    have hik' : (i : ℕ) < k := hik
    have := inner.rowLen_anti i k hik'.le
    have := outer.rowLen_anti i k hik'.le
    refine (disjoint_rowPath_iff hb hik _ _).2 fun x hx₁ hx₂ ↦ ?_
    rw [hP i x ⟨hx₁, by omega⟩, hP k (x - 1) ⟨by omega, by omega⟩, Nat.cast_lt]
    exact (T.col_strict hik' (by rw [mem_iff_lt_rowLen, not_lt]; omega)
      (mem_iff_lt_rowLen.2 (by omega))).trans_le
      (T.row_weak_of_le (by omega) (mem_iff_lt_rowLen.2 (by omega)))
  have hPd : IsVertexDisjoint P := (isVertexDisjoint_iff P).2 fun i k hik ↦ by
    rcases hik.lt_or_gt with hik | hik
    · exact hdisj i k hik
    · exact (hdisj k i hik).symm
  refine ⟨⟨P, hPd⟩, Subtype.ext (SkewSemistandardYoungTableau.ext fun r j ↦ ?_)⟩
  rw [toFlaggedTableau_apply]
  by_cases h : r < n ∧ (r, j) ∈ outer ∧ (r, j) ∉ inner
  · obtain ⟨hr, h₂, h₁⟩ := h
    rw [mem_iff_lt_rowLen] at h₂
    rw [mem_iff_lt_rowLen, not_lt] at h₁
    have e := pathEntry_eq P ⟨r, hr⟩ (j := j) h₁ h₂
    rw [hP ⟨r, hr⟩ _ ⟨by simp only; omega, by simp only; omega⟩] at e
    simp only at e
    rw [show ((j : ℤ) - r + r).toNat = j by omega] at e
    exact_mod_cast e
  · rw [pathEntry_eq_zero P h]
    by_cases hr : r < n
    · exact (T.zeros_of_notMem_sdiff fun hm ↦ h ⟨hr, by simpa using hm⟩).symm
    · exact (T.zeros fun hm ↦ hr ((lt_colLen_zero_of_mem hm).trans_le hn)).symm

/-- **Flagged skew tableaux** (Gessel–Viennot). Let `inner ≤ outer` be Young diagrams, `outer`
with at most `n` rows, and let `a b : Fin n → ℕ` be weakly increasing with `b i ≤ a i` for every
`i`. The number of semistandard tableaux of skew shape `outer / inner` whose entries in row `i` lie
between `b i` and `a i` is the determinant of the matrix of lattice path counts
`latticePathCount (outer.rowLen i - inner.rowLen j - i + j) (a i - b j)`. -/
theorem card_flaggedSkewTableaux (hle : inner ≤ outer) (hn : outer.colLen 0 ≤ n)
    (ha : Monotone a) (hb : Monotone b) (hba : b ≤ a) :
    (Nat.card {T : SkewSemistandardYoungTableau inner outer //
        ∀ i : Fin n, ∀ j : ℕ, ((i : ℕ), j) ∈ outer → ((i : ℕ), j) ∉ inner →
          b i ≤ T i j ∧ T i j ≤ a i} : ℤ) =
      (Matrix.of fun i j : Fin n ↦ (latticePathCount
        ((outer.rowLen i : ℤ) - inner.rowLen j - i + j) ((a i : ℤ) - b j) : ℤ)).det := by
  have hcard := Nat.card_congr (Equiv.ofBijective _
    ⟨toFlaggedTableau_injective (a := a) hle hn hb, toFlaggedTableau_surjective hle hn hb hba⟩)
  -- The sources and sinks of the lattice-path determinant are, by definition, `rowSource inner b`
  -- and `rowSink outer a`; stating them so makes the family types match those of `hcard`.
  have hdet : _ = disjointWeight (fun _ ↦ (1 : ℤ)) (rowSource inner b) (rowSink outer a) :=
    det_latticePathCount_eq_disjointWeight (R := ℤ)
      (lam := fun i : Fin n ↦ (outer.rowLen i : ℤ)) (mu := fun i : Fin n ↦ (inner.rowLen i : ℤ))
      (a := fun i ↦ (a i : ℤ)) (b := fun i ↦ (b i : ℤ))
      (fun i k hik ↦ Nat.cast_le.2 (outer.rowLen_anti _ _ hik))
      (fun i k hik ↦ Nat.cast_le.2 (inner.rowLen_anti _ _ hik))
      (Nat.mono_cast.comp ha) (Nat.mono_cast.comp hb)
  rw [hdet, disjointWeight_def]
  simp only [Path.weight_const, one_pow, Finset.prod_const_one, finsum_const, nsmul_one]
  exact_mod_cast hcard.symm

end TauCeti
