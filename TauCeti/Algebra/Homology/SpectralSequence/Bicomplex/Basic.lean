/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
public import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# The spectral sequence of a first-quadrant bicomplex filtered by rows

Let `K` be a first-quadrant bicomplex, with homological differentials, in an abelian category.
Its row `q` is the complex `⋯ ⟶ (K.X 1).X q ⟶ (K.X 0).X q` formed by the horizontal
differentials. The vertical differentials lower the row index, so the rows `< q` span a subcomplex
of the total complex, and these subcomplexes form an increasing filtration
(`HomologicalComplex₂.rowFiltration`) whose graded pieces are the rows. This file constructs the
spectral sequence of that filtration (`HomologicalComplex₂.rowFiltrationSpectralSequence`): its
first page is the homology of the rows, and it converges to the homology of the total complex.
Applied to the flipped bicomplex `K.flip`, whose rows are the columns `K.X p` of `K`, it gives a
spectral sequence whose first page is the vertical homology of `K` and which converges to the
homology of the total complex of `K.flip`.

The quotient of the total complex by the rows `< s` is built by induction on `s`: it is the total
complex of the rows `≥ s` (`HomologicalComplex₂.totalRowsGE`), obtained by dropping the row `0` of
the bicomplex `HomologicalComplex₂.rowsSucc K` of the rows `≥ 1` of `K` and placing the result one
degree higher. The degreewise split short exact sequences `row s ⟶ Tot (rows ≥ s) ⟶
Tot (rows ≥ s + 1)` (`HomologicalComplex₂.totalRowShortComplex_shortExact`) come from
`HomologicalComplex₂.rowZeroShortComplex_shortExact`, and identify the graded pieces of the
filtration with the rows (`HomologicalComplex₂.rowFiltrationGradedIso`).

## Indexing

The spectral sequences of filtered complexes in `TauCeti.Algebra.Homology.SpectralSequence.Filtered`
are those of cochain complexes indexed by `ℤ`, with Mathlib's numbering `coreE₂Cohomological`, in
which the first page is numbered `2`. The total complex is therefore regarded as a cochain complex,
the chain degree `n` being placed in degree `-n`. The object at `(p, q)` on the first page is then
the homology of the row `q` in degree `k`, where `p + 2q + k = 0`
(`HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIso`), and it vanishes outside this
range. The abutment in degree `-n` is the homology of the total complex in degree `n`
(`HomologicalComplex₂.rowFiltrationAbutmentIso`). The filtration is finite in each degree, so each
object stabilizes after finitely many pages to the corresponding graded piece of the abutment
(`HomologicalComplex₂.rowFiltrationSpectralSequencePageXIsoEInfty`).

## Main definitions and results

* `HomologicalComplex₂.mapTotalRowsGE`: the morphism of the total complexes of the rows `≥ s`
  induced by a morphism of bicomplexes, compatible with the projections from the total complexes
  and between the rows (`HomologicalComplex₂.toTotalRowsGE_naturality`,
  `HomologicalComplex₂.totalRowsGEMap_naturality`).
* `HomologicalComplex₂.mapTotalRow`: the morphism of the rows `s`, placed in the degrees of the
  total complexes, induced by a morphism of bicomplexes, compatible with the inclusions of the rows
  (`HomologicalComplex₂.totalRowι_naturality`) and with the identifications of their homology
  (`HomologicalComplex₂.totalRowHomologyIso_hom_naturality`).
* `HomologicalComplex₂.rowFiltration`: the filtration of the total complex by rows.
* `HomologicalComplex₂.ιTotalRowsGE`: the summand inclusions of the total complex of the rows
  `≥ s`, which describe the projection `HomologicalComplex₂.toTotalRowsGE` onto it.
* `HomologicalComplex₂.totalRowCyclesIso`, `HomologicalComplex₂.totalRowHomologyIso`: the cycles
  and the homology of a row placed in the degrees of the total complex are those of the row.
* `HomologicalComplex₂.rowFiltrationGradedIso`: the graded pieces of the row filtration are the
  rows.
* `HomologicalComplex₂.rowFiltrationSpectralObject`,
  `HomologicalComplex₂.rowFiltrationSpectralSequence`: its spectral object and its spectral
  sequence.
* `HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIso`: the first page is the homology
  of the rows.
* `HomologicalComplex₂.columnFiltrationSpectralSequenceFirstPageXIso`: the first page of the row
  filtration of the flipped bicomplex is the homology of the original columns.
* `HomologicalComplex₂.isZero_rowFiltrationSpectralSequence_page_two_X_of_pos`,
  `HomologicalComplex₂.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg`: the first page
  vanishes outside the range of the rows, and hence so does every later page
  (`HomologicalComplex₂.isZero_rowFiltrationSpectralSequence_page_X`).
* `HomologicalComplex₂.rowFiltrationAbutmentIso`,
  `HomologicalComplex₂.rowFiltrationSpectralSequencePageXIsoEInfty`,
  `HomologicalComplex₂.isZero_rowFiltration_abutmentFiltration`,
  `HomologicalComplex₂.isZero_rowFiltrationSpectralObject_H_bot`,
  `HomologicalComplex₂.isIso_rowFiltration_abutmentFiltrationι`: convergence to the homology of the
  total complex.
* `HomologicalComplex₂.isIso_rowFiltrationSpectralSequencePageXToEInfty_of_isZero`,
  `HomologicalComplex₂.isIso_rowFiltration_abutmentFiltrationι_of_isZero`: degeneration when a
  page vanishes in the rows `≥ s` along one total degree.
* `HomologicalComplex₂.isZero_total_homology_of_isZero_rowFiltration_page`,
  `HomologicalComplex₂.isZero_total_homology_of_isZero_columnFiltration_page`: the homology of the
  total complex vanishes in a degree along which a page vanishes.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 5.6.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 2.15.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

namespace HomologicalComplex₂

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C] [HasZeroObject C]

/-- The total complex of the rows `≥ s` of `K`, placed in the degrees they occupy in the total
complex of `K`. It is the quotient of the total complex of `K` by its rows `< s`. It is an
abbreviation so that, for `s + 1`, it is reducibly the extension of the total complex of the rows
`≥ s` of `K.rowsSucc`, which lets `simp` compose the maps into it. -/
abbrev totalRowsGE (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) : ℕ → ChainComplex C ℕ
  | 0 => K.total (down ℕ)
  | s + 1 => (totalRowsGE K.rowsSucc s).extend (embeddingDownAdd 1)

/-- The projection of the total complex of `K` onto the total complex of its rows `≥ s`. -/
def toTotalRowsGE (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s : ℕ) → K.total (down ℕ) ⟶ K.totalRowsGE s
  | 0 => 𝟙 _
  | s + 1 => K.dropRowZero ≫
      HomologicalComplex.extendMap (toTotalRowsGE K.rowsSucc s) (embeddingDownAdd 1)

/-- The projection of the total complex of the rows `≥ s` onto that of the rows `≥ s + 1`. -/
def totalRowsGEMap (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s : ℕ) → K.totalRowsGE s ⟶ K.totalRowsGE (s + 1)
  | 0 => K.dropRowZero
  | s + 1 => HomologicalComplex.extendMap (totalRowsGEMap K.rowsSucc s) (embeddingDownAdd 1)

/-- The row `s` of `K`, placed in the degrees it occupies in the total complex of `K`: its term
in degree `p + s` is `(K.X p).X s`. It is an abbreviation for the same reason as
`HomologicalComplex₂.totalRowsGE`. -/
abbrev totalRow (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) : ℕ → ChainComplex C ℕ
  | 0 => ((HomologicalComplex.eval C (down ℕ) 0).mapHomologicalComplex (down ℕ)).obj K
  | s + 1 => (totalRow K.rowsSucc s).extend (embeddingDownAdd 1)

/-- The inclusion of the row `s` into the total complex of the rows `≥ s`, as its bottom row. -/
def totalRowι (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s : ℕ) → K.totalRow s ⟶ K.totalRowsGE s
  | 0 => K.rowZeroι
  | s + 1 => HomologicalComplex.extendMap (totalRowι K.rowsSucc s) (embeddingDownAdd 1)

/-- The term of the row `s` placed in the degrees of the total complex, in degree `p + s`, is
`(K.X p).X s`. -/
def totalRowXIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s p : ℕ) → (K.totalRow s).X (p + s) ≅ (K.X p).X s
  | 0, _ => Iso.refl _
  | s + 1, p =>
    -- The term `(K.rowsSucc.X p).X s` is `(K.X p).X (s + 1)` by definition.
    (K.rowsSucc.totalRow s).extendXIso (embeddingDownAdd 1)
      (embeddingDownAdd_f 1 (p + s)) ≪≫
      totalRowXIso K.rowsSucc s p

omit [HasFiniteCoproducts C] in
/-- The identification of the terms of the row `0` placed in the degrees of the total complex is
the identity. -/
@[simp]
lemma totalRowXIso_zero (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (p : ℕ) :
    K.totalRowXIso 0 p = Iso.refl _ :=
  (rfl)

omit [HasFiniteCoproducts C] in
/-- The identification of the terms of the row `s + 1` placed in the degrees of the total complex
goes through the row `s` of `K.rowsSucc`. -/
lemma totalRowXIso_succ (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s p : ℕ) :
    K.totalRowXIso (s + 1) p =
      (K.rowsSucc.totalRow s).extendXIso (embeddingDownAdd 1)
        (embeddingDownAdd_f 1 (p + s)) ≪≫ K.rowsSucc.totalRowXIso s p :=
  (rfl)

/-- The inclusion of the summand `(K.X p).X q`, for `s ≤ q`, into the total complex of the rows
`≥ s` in degree `n = p + q`. -/
def ιTotalRowsGE (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s p q n : ℕ) → s ≤ q → p + q = n → ((K.X p).X q ⟶ (K.totalRowsGE s).X n)
  | 0, p, q, n, _, h => K.ιTotal (down ℕ) p q n h
  | s + 1, p, q + 1, n + 1, _, h =>
    -- The summand `(K.rowsSucc.X p).X q` is `(K.X p).X (q + 1)` by definition.
    K.rowsSucc.ιTotalRowsGE s p q n (by omega) (by omega) ≫
      ((K.rowsSucc.totalRowsGE s).extendXIso (embeddingDownAdd 1)
        (embeddingDownAdd_f 1 n)).inv
  | _ + 1, _, 0, _, hs, _ => absurd hs (by omega)
  | _ + 1, _, _ + 1, 0, _, h => absurd h (by omega)

variable (K : HomologicalComplex₂ C (down ℕ) (down ℕ))

/-- The inclusion of a summand into the total complex of the rows `≥ s + 1` is that of the bicomplex
of rows `≥ 1` into its rows `≥ s`, placed one degree higher. Unfolding `ιTotalRowsGE` by `simp`
would loop, as its only equation lemma is the unfolding of its recursive definition. -/
lemma ιTotalRowsGE_succ (s p q n : ℕ) (hs : s + 1 ≤ q + 1) (h : p + (q + 1) = n + 1) :
    K.ιTotalRowsGE (s + 1) p (q + 1) (n + 1) hs h =
      K.rowsSucc.ιTotalRowsGE s p q n (by omega) (by omega) ≫
        ((K.rowsSucc.totalRowsGE s).extendXIso (embeddingDownAdd 1)
          (embeddingDownAdd_f 1 n)).inv := by
  rw [ιTotalRowsGE]

/-- The projection onto the total complex of the rows `≥ 0` is the identity. -/
@[simp]
lemma toTotalRowsGE_zero : K.toTotalRowsGE 0 = 𝟙 _ := (rfl)

/-- The inclusion of the row `0` into the total complex of the rows `≥ 0` is the inclusion
`HomologicalComplex₂.rowZeroι` of the row `0` into the total complex. -/
@[simp]
lemma totalRowι_zero : K.totalRowι 0 = K.rowZeroι := (rfl)

/-- The projection of the total complex onto the rows `≥ 1` drops row `0`. -/
@[simp]
lemma totalRowsGEMap_zero : K.totalRowsGEMap 0 = K.dropRowZero := (rfl)

/-- The projection of the rows `≥ s + 1` onto the rows `≥ s + 2` is that of the rows `≥ s` of the
bicomplex of rows `≥ 1` onto its rows `≥ s + 1`, placed one degree higher. -/
lemma totalRowsGEMap_succ (s : ℕ) :
    K.totalRowsGEMap (s + 1) =
      HomologicalComplex.extendMap (K.rowsSucc.totalRowsGEMap s) (embeddingDownAdd 1) :=
  (rfl)

/-- The projection onto the total complex of the rows `≥ s + 1` drops row `0` and then projects
the rows `≥ 1` onto their rows `≥ s`. -/
lemma toTotalRowsGE_succ (s : ℕ) :
    K.toTotalRowsGE (s + 1) = K.dropRowZero ≫
      HomologicalComplex.extendMap (K.rowsSucc.toTotalRowsGE s) (embeddingDownAdd 1) :=
  (rfl)

/-- The projection onto the total complex of the rows `≥ s` is the identity on the summands of the
rows `≥ s`. -/
@[reassoc (attr := simp)]
lemma ιTotal_toTotalRowsGE_f (s p q n : ℕ) (hs : s ≤ q) (h : p + q = n) :
    K.ιTotal (down ℕ) p q n h ≫ (K.toTotalRowsGE s).f n = K.ιTotalRowsGE s p q n hs h := by
  induction s generalizing K q n with
  | zero => simp [ιTotalRowsGE]
  | succ s ih =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [toTotalRowsGE, ιTotalRowsGE_succ,
      HomologicalComplex.extendMap_f _ (embeddingDownAdd 1) (embeddingDownAdd_f 1 n),
      reassoc_of% (ih K.rowsSucc q n (by omega) (by omega))]

/-- The projection onto the total complex of the rows `≥ s` vanishes on the rows `< s`. -/
@[reassoc (attr := simp)]
lemma ιTotal_toTotalRowsGE_f_of_lt (s p q n : ℕ) (hq : q < s) (h : p + q = n) :
    K.ιTotal (down ℕ) p q n h ≫ (K.toTotalRowsGE s).f n = 0 := by
  induction s generalizing K q n with
  | zero => omega
  | succ s ih =>
    rcases q with _ | q
    · simp [toTotalRowsGE]
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [toTotalRowsGE,
        HomologicalComplex.extendMap_f _ (embeddingDownAdd 1) (embeddingDownAdd_f 1 n),
        reassoc_of% (ih K.rowsSucc q n (by omega) (by omega))]

/-- The inclusion of the row `s` into the total complex of the rows `≥ s` is the inclusion of the
summands `(K.X p).X s`. -/
@[reassoc (attr := simp)]
lemma totalRowXIso_inv_totalRowι_f (s p : ℕ) :
    (K.totalRowXIso s p).inv ≫ (K.totalRowι s).f (p + s) =
      K.ιTotalRowsGE s p s (p + s) le_rfl rfl := by
  induction s generalizing K with
  | zero => simp [totalRowXIso, totalRowι, ιTotalRowsGE]
  | succ s ih =>
    have e : K.ιTotalRowsGE (s + 1) p (s + 1) (p + (s + 1)) le_rfl rfl = _ :=
      K.ιTotalRowsGE_succ s p s (p + s) le_rfl rfl
    simp [totalRowXIso, totalRowι, e,
      HomologicalComplex.extendMap_f _ (embeddingDownAdd 1) (i' := p + (s + 1))
        (embeddingDownAdd_f 1 (p + s)),
      reassoc_of% (ih K.rowsSucc)]

/-- The projections onto the total complexes of the rows `≥ s` and `≥ s + 1` are compatible. -/
@[reassoc (attr := simp)]
lemma toTotalRowsGE_comp_totalRowsGEMap (s : ℕ) :
    K.toTotalRowsGE s ≫ K.totalRowsGEMap s = K.toTotalRowsGE (s + 1) := by
  induction s generalizing K with
  | zero => simp [toTotalRowsGE, totalRowsGEMap]
  | succ s ih =>
    simp [toTotalRowsGE, totalRowsGEMap, ← HomologicalComplex.extendMap_comp, ih]

/-- The projection of the total complex of the rows `≥ s` onto that of the rows `≥ s + 1` is the
identity on the summands of the rows `≥ s + 1`. -/
@[reassoc (attr := simp)]
lemma ιTotalRowsGE_totalRowsGEMap_f (s p q n : ℕ) (hs : s + 1 ≤ q) (h : p + q = n) :
    K.ιTotalRowsGE s p q n (by omega) h ≫ (K.totalRowsGEMap s).f n =
      K.ιTotalRowsGE (s + 1) p q n hs h := by
  simp only [← K.ιTotal_toTotalRowsGE_f, Category.assoc, ← HomologicalComplex.comp_f,
    toTotalRowsGE_comp_totalRowsGEMap]

/-- The projection of the total complex of the rows `≥ s` onto that of the rows `≥ s + 1` vanishes
on the summands of the row `s`. -/
@[reassoc (attr := simp)]
lemma ιTotalRowsGE_self_totalRowsGEMap_f (s p n : ℕ) (h : p + s = n) :
    K.ιTotalRowsGE s p s n le_rfl h ≫ (K.totalRowsGEMap s).f n = 0 := by
  simp only [← K.ιTotal_toTotalRowsGE_f, Category.assoc, ← HomologicalComplex.comp_f,
    toTotalRowsGE_comp_totalRowsGEMap, K.ιTotal_toTotalRowsGE_f_of_lt (s + 1) p s n (by omega)]

/-- The row `s` is killed by the projection onto the total complex of the rows `≥ s + 1`. -/
@[reassoc (attr := simp)]
lemma totalRowι_comp_totalRowsGEMap (s : ℕ) :
    K.totalRowι s ≫ K.totalRowsGEMap s = 0 := by
  induction s generalizing K with
  | zero => exact K.rowZeroι_dropRowZero
  | succ s ih => simp [totalRowι, totalRowsGEMap, ← HomologicalComplex.extendMap_comp, ih]

/-- The total complex of the rows `≥ s` vanishes below degree `s`. -/
lemma isZero_totalRowsGE_X (s n : ℕ) (hn : n < s) : IsZero ((K.totalRowsGE s).X n) := by
  induction s generalizing K n with
  | zero => omega
  | succ s ih =>
    rcases n with _ | n
    · exact (K.rowsSucc.totalRowsGE s).isZero_extend_embeddingDownAdd_X (by simp)
    · exact (ih K.rowsSucc n (by omega)).of_iso
        ((K.rowsSucc.totalRowsGE s).extendXIso (embeddingDownAdd 1)
          (embeddingDownAdd_f 1 n))

/-- The short complex `row s ⟶ Tot (rows ≥ s) ⟶ Tot (rows ≥ s + 1)`. -/
abbrev totalRowShortComplex (s : ℕ) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (K.totalRowι s) (K.totalRowsGEMap s) (K.totalRowι_comp_totalRowsGEMap s)

end Preadditive

section MapTotalRowsGE

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C] [HasZeroObject C]

/-! ### Morphisms of bicomplexes -/

/-- The morphism of the total complexes of the rows `≥ s` induced by a morphism of bicomplexes. -/
def mapTotalRowsGE : (s : ℕ) → {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} → (K ⟶ L) →
    (K.totalRowsGE s ⟶ L.totalRowsGE s)
  | 0, _, _, φ => total.map φ (down ℕ)
  | s + 1, _, _, φ =>
    HomologicalComplex.extendMap (mapTotalRowsGE s (rowsSuccMap φ)) (embeddingDownAdd 1)

variable {K L M : HomologicalComplex₂ C (down ℕ) (down ℕ)} (φ : K ⟶ L) (ψ : L ⟶ M)

/-- On the rows `≥ 0`, the morphism of total complexes is that of the whole total complexes. -/
@[simp]
lemma mapTotalRowsGE_zero : mapTotalRowsGE 0 φ = total.map φ (down ℕ) := (rfl)

/-- On the rows `≥ s + 1`, the morphism of total complexes is that of the rows `≥ s` of the
bicomplexes of rows `≥ 1`, placed one degree higher. -/
lemma mapTotalRowsGE_succ (s : ℕ) :
    mapTotalRowsGE (s + 1) φ =
      HomologicalComplex.extendMap (mapTotalRowsGE s (rowsSuccMap φ)) (embeddingDownAdd 1) :=
  (rfl)

@[simp]
lemma mapTotalRowsGE_id (s : ℕ) : mapTotalRowsGE s (𝟙 K) = 𝟙 _ := by
  induction s generalizing K with
  | zero => simp
  | succ s ih => rw [mapTotalRowsGE_succ, rowsSuccMap_id, ih, HomologicalComplex.extendMap_id]

@[simp]
lemma mapTotalRowsGE_comp (s : ℕ) :
    mapTotalRowsGE s (φ ≫ ψ) = mapTotalRowsGE s φ ≫ mapTotalRowsGE s ψ := by
  induction s generalizing K L M with
  | zero => simp [total.map_comp]
  | succ s ih =>
    simp only [mapTotalRowsGE_succ, rowsSuccMap_comp, ih, HomologicalComplex.extendMap_comp]

/-- The projections onto the total complexes of the rows `≥ s` are natural. -/
@[reassoc]
lemma toTotalRowsGE_naturality (s : ℕ) :
    K.toTotalRowsGE s ≫ mapTotalRowsGE s φ = total.map φ (down ℕ) ≫ L.toTotalRowsGE s := by
  induction s generalizing K L with
  | zero => simp
  | succ s ih =>
    simp only [toTotalRowsGE_succ, mapTotalRowsGE_succ, Category.assoc,
      ← HomologicalComplex.extendMap_comp, ih]
    rw [HomologicalComplex.extendMap_comp, dropRowZero_naturality_assoc]

/-- The projections of the total complexes of the rows `≥ s` onto the rows `≥ s + 1` are
natural. -/
@[reassoc]
lemma totalRowsGEMap_naturality (s : ℕ) :
    mapTotalRowsGE s φ ≫ L.totalRowsGEMap s = K.totalRowsGEMap s ≫ mapTotalRowsGE (s + 1) φ := by
  induction s generalizing K L with
  | zero =>
    rw [mapTotalRowsGE_zero, totalRowsGEMap_zero, totalRowsGEMap_zero, mapTotalRowsGE_succ,
      mapTotalRowsGE_zero, dropRowZero_naturality]
  | succ s ih =>
    simp only [mapTotalRowsGE_succ, totalRowsGEMap_succ, ← HomologicalComplex.extendMap_comp, ih]

/-- On the summand `(K.X p).X q`, `s ≤ q`, the morphism of the total complexes of the rows `≥ s`
is the component `(φ.f p).f q`. -/
@[reassoc (attr := simp)]
lemma ιTotalRowsGE_mapTotalRowsGE_f (s p q n : ℕ) (hs : s ≤ q) (h : p + q = n) :
    K.ιTotalRowsGE s p q n hs h ≫ (mapTotalRowsGE s φ).f n =
      (φ.f p).f q ≫ L.ιTotalRowsGE s p q n hs h := by
  rw [← ιTotal_toTotalRowsGE_f, ← ιTotal_toTotalRowsGE_f, Category.assoc,
    ← HomologicalComplex.comp_f, toTotalRowsGE_naturality, HomologicalComplex.comp_f,
    ιTotal_map_assoc]

/-- The morphism of the rows `s`, placed in the degrees they occupy in the total complexes,
induced by a morphism of bicomplexes. -/
def mapTotalRow : (s : ℕ) → {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} → (K ⟶ L) →
    (K.totalRow s ⟶ L.totalRow s)
  | 0, _, _, φ => ((HomologicalComplex.eval C (down ℕ) 0).mapHomologicalComplex (down ℕ)).map φ
  | s + 1, _, _, φ =>
    HomologicalComplex.extendMap (mapTotalRow s (rowsSuccMap φ)) (embeddingDownAdd 1)

omit [HasFiniteCoproducts C] in
/-- On the row `0`, the morphism of rows is the morphism induced by `φ` on the rows `0`. -/
@[simp]
lemma mapTotalRow_zero :
    mapTotalRow 0 φ =
      ((HomologicalComplex.eval C (down ℕ) 0).mapHomologicalComplex (down ℕ)).map φ :=
  (rfl)

omit [HasFiniteCoproducts C] in
/-- On the row `s + 1`, the morphism of rows is that of the rows `s` of the bicomplexes of rows
`≥ 1`, placed one degree higher. -/
lemma mapTotalRow_succ (s : ℕ) :
    mapTotalRow (s + 1) φ =
      HomologicalComplex.extendMap (mapTotalRow s (rowsSuccMap φ)) (embeddingDownAdd 1) :=
  (rfl)

omit [HasFiniteCoproducts C] in
/-- The identity of a bicomplex induces the identity of its rows. -/
@[simp]
lemma mapTotalRow_id (s : ℕ) : mapTotalRow s (𝟙 K) = 𝟙 _ := by
  induction s generalizing K with
  | zero => simp
  | succ s ih => rw [mapTotalRow_succ, rowsSuccMap_id, ih, HomologicalComplex.extendMap_id]

omit [HasFiniteCoproducts C] in
/-- The morphisms of rows induced by morphisms of bicomplexes are compatible with composition. -/
@[simp]
lemma mapTotalRow_comp (s : ℕ) :
    mapTotalRow s (φ ≫ ψ) = mapTotalRow s φ ≫ mapTotalRow s ψ := by
  induction s generalizing K L M with
  | zero => simp
  | succ s ih =>
    simp only [mapTotalRow_succ, rowsSuccMap_comp, ih, HomologicalComplex.extendMap_comp]

/-- The inclusions of the rows `s` into the total complexes of the rows `≥ s` are natural. -/
@[reassoc]
lemma totalRowι_naturality (s : ℕ) :
    K.totalRowι s ≫ mapTotalRowsGE s φ = mapTotalRow s φ ≫ L.totalRowι s := by
  induction s generalizing K L with
  | zero =>
    ext n
    simp [totalRowι]
  | succ s ih =>
    simp only [totalRowι, mapTotalRowsGE_succ, mapTotalRow_succ,
      ← HomologicalComplex.extendMap_comp, ih]

end MapTotalRowsGE

section Abelian

variable {C : Type*} [Category* C] [Abelian C] (K : HomologicalComplex₂ C (down ℕ) (down ℕ))

/-- The short complex `row s ⟶ Tot (rows ≥ s) ⟶ Tot (rows ≥ s + 1)` is short exact; it is split
in each degree. -/
lemma totalRowShortComplex_shortExact (s : ℕ) : (K.totalRowShortComplex s).ShortExact := by
  induction s generalizing K with
  | zero => exact K.rowZeroShortComplex_shortExact
  | succ s ih => exact (ih K.rowsSucc).extend (embeddingDownAdd 1)

/-- The total complex of the rows `≥ s` is a quotient of the total complex. -/
instance epi_toTotalRowsGE (s : ℕ) : Epi (K.toTotalRowsGE s) := by
  induction s with
  | zero => rw [toTotalRowsGE_zero]; infer_instance
  | succ s ih =>
    have := (K.totalRowShortComplex_shortExact s).epi_g
    rw [← toTotalRowsGE_comp_totalRowsGEMap]
    infer_instance

/-- The homology of the row `s` placed in the degrees of the total complex: in degree `k + s` it
is the homology of the row `s` in degree `k`. -/
def totalRowHomologyIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) : (s k : ℕ) →
    (K.totalRow s).homology (k + s) ≅
      (((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).homology k
  | 0, _ => Iso.refl _
  | s + 1, k =>
    -- The row `s` of `K.rowsSucc` is the row `s + 1` of `K` by definition.
    (K.rowsSucc.totalRow s).extendHomologyIso (embeddingDownAdd 1)
      (embeddingDownAdd_f 1 (k + s)) ≪≫
      totalRowHomologyIso K.rowsSucc s k

/-- The identification of the homology of the row `0` placed in the degrees of the total complex
is the identity. -/
@[simp]
lemma totalRowHomologyIso_zero (k : ℕ) : K.totalRowHomologyIso 0 k = Iso.refl _ :=
  (rfl)

/-- The identification of the homology of the row `s + 1` placed in the degrees of the total
complex goes through the row `s` of `K.rowsSucc`. -/
lemma totalRowHomologyIso_succ (s k : ℕ) :
    K.totalRowHomologyIso (s + 1) k =
      (K.rowsSucc.totalRow s).extendHomologyIso (embeddingDownAdd 1)
        (embeddingDownAdd_f 1 (k + s)) ≪≫ K.rowsSucc.totalRowHomologyIso s k :=
  (rfl)

/-- The cycles of the row `s` placed in the degrees of the total complex: in degree `k + s` they
are the cycles of the row `s` in degree `k`. -/
def totalRowCyclesIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) : (s k : ℕ) →
    (K.totalRow s).cycles (k + s) ≅
      (((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).cycles k
  | 0, _ => Iso.refl _
  | s + 1, k =>
    -- The row `s` of `K.rowsSucc` is the row `s + 1` of `K` by definition.
    (K.rowsSucc.totalRow s).extendCyclesIso (embeddingDownAdd 1)
      (embeddingDownAdd_f 1 (k + s)) ≪≫
      totalRowCyclesIso K.rowsSucc s k

/-- The identification `HomologicalComplex₂.totalRowCyclesIso` is compatible with the inclusions
of the cycles and with `HomologicalComplex₂.totalRowXIso`. -/
@[reassoc (attr := simp)]
lemma totalRowCyclesIso_hom_iCycles (s k : ℕ) :
    (K.totalRowCyclesIso s k).hom ≫
      (((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).iCycles k =
    (K.totalRow s).iCycles (k + s) ≫ (K.totalRowXIso s k).hom := by
  induction s generalizing K with
  | zero => simp [totalRowCyclesIso]
  | succ s ih =>
    simp only [totalRowCyclesIso, totalRowXIso_succ, Iso.trans_hom, Category.assoc]
    -- The row `s` of `K.rowsSucc` is the row `s + 1` of `K` by definition.
    exact (congrArg _ (ih K.rowsSucc)).trans
      (HomologicalComplex.extendCyclesIso_hom_iCycles_assoc _ _ _ _)

/-- The identifications `HomologicalComplex₂.totalRowCyclesIso` and
`HomologicalComplex₂.totalRowHomologyIso` are compatible with the projections of the cycles onto
the homology. -/
@[reassoc]
lemma homologyπ_totalRowHomologyIso_hom (s k : ℕ) :
    (K.totalRow s).homologyπ (k + s) ≫ (K.totalRowHomologyIso s k).hom =
      (K.totalRowCyclesIso s k).hom ≫
      (((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).homologyπ
        k := by
  induction s generalizing K with
  | zero => simp [totalRowCyclesIso]
  | succ s ih =>
    simp only [totalRowCyclesIso, totalRowHomologyIso_succ, Iso.trans_hom, Category.assoc]
    -- The row `s` of `K.rowsSucc` is the row `s + 1` of `K` by definition.
    exact (HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc _ _ _ _).trans
      (congrArg _ (ih K.rowsSucc))

/-- The row `s` placed in the degrees of the total complex has no homology below degree `s`. -/
lemma isZero_totalRow_homology (s n : ℕ) (hn : n < s) : IsZero ((K.totalRow s).homology n) := by
  induction s generalizing K n with
  | zero => omega
  | succ s ih =>
    rcases n with _ | n
    · exact ((K.rowsSucc.totalRow s).extend_exactAt (embeddingDownAdd 1) 0
        (fun _ ↦ by simp)).isZero_homology
    · exact (ih K.rowsSucc n (by omega)).of_iso
        ((K.rowsSucc.totalRow s).extendHomologyIso (embeddingDownAdd 1)
          (embeddingDownAdd_f 1 n))

/-! ### The row filtration of the total complex -/

/-- The filtration of the total complex of `K` by its rows `< q`, a subcomplex since the vertical
differentials lower the row index. The total complex is regarded as a cochain complex indexed by
`ℤ`, the chain degree `n` being placed in degree `-n`, as the spectral sequences of filtered
complexes are cohomological. -/
def rowFiltration (q : ℤ) : Subobject ((K.total (down ℕ)).extend embeddingDownNat) :=
  kernelSubobject (HomologicalComplex.extendMap (K.toTotalRowsGE q.toNat) embeddingDownNat)

/-- The rows `< s` form the kernel of the projection onto the total complex of the rows `≥ s`. -/
lemma rowFiltration_natCast (s : ℕ) :
    K.rowFiltration s =
      kernelSubobject (HomologicalComplex.extendMap (K.toTotalRowsGE s) embeddingDownNat) := by
  simp [rowFiltration]

/-- The rows `< s + 1` form the kernel of the projection onto the total complex of the rows
`≥ s + 1`, which factors through that onto the rows `≥ s`. -/
lemma rowFiltration_natCast_add_one (s : ℕ) :
    K.rowFiltration (s + 1) =
      kernelSubobject (HomologicalComplex.extendMap (K.toTotalRowsGE s) embeddingDownNat ≫
        HomologicalComplex.extendMap (K.totalRowsGEMap s) embeddingDownNat) := by
  rw [← HomologicalComplex.extendMap_comp, toTotalRowsGE_comp_totalRowsGEMap,
    ← rowFiltration_natCast]
  simp

/-- The row filtration is increasing. -/
lemma monotone_rowFiltration : Monotone K.rowFiltration := by
  have : Monotone fun s : ℕ ↦
      kernelSubobject (HomologicalComplex.extendMap (K.toTotalRowsGE s) embeddingDownNat) :=
    monotone_nat_of_le_succ fun s ↦ (kernelSubobject_comp_le _
      (HomologicalComplex.extendMap (K.totalRowsGEMap s) embeddingDownNat)).trans_eq (by
        rw [← HomologicalComplex.extendMap_comp, toTotalRowsGE_comp_totalRowsGEMap])
  exact this.comp fun _ _ h ↦ Int.toNat_le_toNat h

/-- The row filtration at `q` only depends on `q.toNat`. -/
lemma rowFiltration_toNat (q : ℤ) : K.rowFiltration q = K.rowFiltration q.toNat := by
  simp [rowFiltration]

/-- The kernel of the projection of the total complex of the rows `≥ s` onto that of the rows
`≥ s + 1` is the row `s`, placed in the degrees it occupies in the total complex. -/
def kernelTotalRowsGEMapIso (s : ℕ) :
    kernel (HomologicalComplex.extendMap (K.totalRowsGEMap s) embeddingDownNat) ≅
      (K.totalRow s).extend embeddingDownNat :=
  (kernelIsKernel _).conePointUniqueUpToIso
    ((K.totalRowShortComplex_shortExact s).extend embeddingDownNat).fIsKernel

/-- The isomorphism `HomologicalComplex₂.kernelTotalRowsGEMapIso` is compatible with the inclusion
of the row `s`. -/
@[reassoc (attr := simp)]
lemma kernelTotalRowsGEMapIso_hom_totalRowι (s : ℕ) :
    (K.kernelTotalRowsGEMapIso s).hom ≫
      HomologicalComplex.extendMap (K.totalRowι s) embeddingDownNat = kernel.ι _ :=
  (kernelIsKernel _).conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero

/-- The quotient of the rows `< s + 1` by the rows `< s` of the total complex of `K` is the row
`s`, placed in the degrees it occupies in the total complex
(`HomologicalComplex₂.π_rowFiltrationGradedIso_hom_totalRowι`). -/
def rowFiltrationGradedIso (s : ℕ) :
    cokernel ((CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration).map
      (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : (s : ℤ) = s) rfl))) ≅
      (K.totalRow s).extend embeddingDownNat :=
  CochainComplex.cokernelFiltrationFunctorMapIso _ _ _ ≪≫
    TauCeti.cokernelOfLEKernelSubobjectIso
      (HomologicalComplex.extendMap (K.toTotalRowsGE s) embeddingDownNat)
      (HomologicalComplex.extendMap (K.totalRowsGEMap s) embeddingDownNat)
      (by rw [CochainComplex.filtrationEInt_coe, rowFiltration_natCast])
      (by rw [CochainComplex.filtrationEInt_coe, rowFiltration_natCast_add_one]) _ ≪≫
    K.kernelTotalRowsGEMapIso s

/-- The identification `HomologicalComplex₂.rowFiltrationGradedIso` of the graded piece with the
row `s` is induced by the projection of the rows `< s + 1` onto the total complex of the rows
`≥ s`. -/
@[reassoc (attr := simp)]
lemma π_rowFiltrationGradedIso_hom_totalRowι (s : ℕ) :
    cokernel.π _ ≫ (K.rowFiltrationGradedIso s).hom ≫
      HomologicalComplex.extendMap (K.totalRowι s) embeddingDownNat =
    (CochainComplex.filtrationFunctorObjIso K.rowFiltration K.monotone_rowFiltration
        ((s + 1 : ℤ) : EInt)).hom ≫
      (CochainComplex.filtrationEInt K.rowFiltration ((s + 1 : ℤ) : EInt)).arrow ≫
      HomologicalComplex.extendMap (K.toTotalRowsGE s) embeddingDownNat := by
  simp [rowFiltrationGradedIso]

/-- The row filtration is trivial in the rows `≤ 0`. -/
lemma rowFiltration_eq_bot (q : ℤ) (hq : q ≤ 0) : K.rowFiltration q = ⊥ := by
  rw [rowFiltration_toNat, show q.toNat = 0 by omega, rowFiltration_natCast, toTotalRowsGE_zero,
    HomologicalComplex.extendMap_id]
  exact Subobject.mk_eq_bot_iff_zero.2 (kernel.ι_of_mono _)

/-- The summand `(K.X p).X q` of the total complex in degree `n`, placed in degree `-n`, lies in
the rows `< b` when `q < b`. -/
lemma exists_lift_ιTotal_rowFiltration (b : ℤ) (p q n : ℕ) (hq : (q : ℤ) < b) (h : p + q = n) :
    ∃ g : (K.X p).X q ⟶ (K.rowFiltration b : CochainComplex C ℤ).X (-n),
      g ≫ (K.rowFiltration b).arrow.f (-n) = K.ιTotal (down ℕ) p q n h ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv := by
  let a := HomologicalComplex.extendMap (K.toTotalRowsGE b.toNat) embeddingDownNat
  rw [show K.rowFiltration b = kernelSubobject a by rw [rowFiltration_toNat, rowFiltration_natCast]]
  -- Kernels of complexes are computed degreewise.
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift'
    (KernelFork.mapIsLimit _ (kernelIsKernel a) (HomologicalComplex.eval C (up ℤ) (-n)))
    (K.ιTotal (down ℕ) p q n h ≫ ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv)
    (by simp [a, HomologicalComplex.extendMap_f _ embeddingDownNat (i := n) (i' := -n) (by simp),
      K.ιTotal_toTotalRowsGE_f_of_lt_assoc b.toNat p q n (by omega) h])
  refine ⟨l ≫ (kernelSubobjectIso a).inv.f (-n), ?_⟩
  simpa [← HomologicalComplex.comp_f] using hl

/-- The quotient of the total complex of `K` by its rows `< b` has no cohomology in degrees
`> -b`: it is the total complex of the rows `≥ b`, which lives in the chain degrees `≥ b`. -/
lemma isZero_homology_cokernel_rowFiltration_arrow (b m : ℤ) (hm : -b < m) :
    IsZero ((cokernel (K.rowFiltration b).arrow).homology m) := by
  have hX : IsZero (((K.totalRowsGE b.toNat).extend embeddingDownNat).X m) := by
    by_cases hm' : 0 < m
    · exact (K.totalRowsGE b.toNat).isZero_extend_X embeddingDownNat m
        (fun n hn ↦ by simp at hn; omega)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -n := ⟨(-m).toNat, by omega⟩
      exact (K.isZero_totalRowsGE_X b.toNat n (by omega)).of_iso
        ((K.totalRowsGE b.toNat).extendXIso embeddingDownNat (by simp))
  exact ((HomologicalComplex.homologyFunctor C (up ℤ) m).mapIso
    (TauCeti.cokernelKernelSubobjectArrowIso _
      (by rw [rowFiltration_toNat, rowFiltration_natCast]))).symm.isZero_iff.1
    (ShortComplex.isZero_homology_of_isZero_X₂ _ hX)

/-! ### The spectral sequence -/

/-- The spectral object of the filtration of the total complex of `K` (extended to `ℤ`) by its
rows. Its spectral sequence is `HomologicalComplex₂.rowFiltrationSpectralSequence`, its abutment
is the homology of the total complex (`HomologicalComplex₂.rowFiltrationAbutmentIso`), and its
limit objects and abutment filtration give the convergence of that spectral sequence. -/
abbrev rowFiltrationSpectralObject :=
  CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration)

/-- The spectral sequence of the filtration of the total complex of `K` by its rows. It uses
Mathlib's cohomological indexing, in which the first page is numbered `2`: its object at `(p, q)`
is `H_k` of the row `q` with `p = -(k + 2q)`
(`HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIso`). -/
abbrev rowFiltrationSpectralSequence :=
  CochainComplex.spectralSequence
    (CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration)

/-- The object at `(p, s)` on the first page (numbered `2`) of the spectral sequence of the row
filtration is the cohomology in degree `p + s` of the row `s`, placed in the degrees it occupies
in the total complex. -/
def rowFiltrationSpectralSequenceFirstPageXIsoTotalRow (p : ℤ) (s : ℕ) :
    (K.rowFiltrationSpectralSequence.page 2).X (p, s) ≅
      ((K.totalRow s).extend embeddingDownNat).homology (p + s) :=
  CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, s) s (s + 1) rfl rfl (p + s) rfl ≪≫
    (HomologicalComplex.homologyFunctor C (up ℤ) (p + s)).mapIso (K.rowFiltrationGradedIso s)

/-- The identification `HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIsoTotalRow` is
that of the first page with the cohomology of the graded pieces, followed by
`HomologicalComplex₂.rowFiltrationGradedIso`. -/
lemma rowFiltrationSpectralSequenceFirstPageXIsoTotalRow_eq (p : ℤ) (s : ℕ) :
    K.rowFiltrationSpectralSequenceFirstPageXIsoTotalRow p s =
      CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, s) s (s + 1) rfl rfl (p + s)
        rfl ≪≫
      HomologicalComplex.homologyMapIso (K.rowFiltrationGradedIso s) (p + s) :=
  (rfl)

/-- **The first page of the spectral sequence of the row filtration** is the homology of the rows:
its object at `(p, s)`, with `p + 2s + k = 0`, is the homology in degree `k` of the row `s`
`⋯ ⟶ (K.X 1).X s ⟶ (K.X 0).X s` of `K`, formed by the horizontal differentials. -/
def rowFiltrationSpectralSequenceFirstPageXIso (p : ℤ) (s k : ℕ) (hp : p + 2 * s + k = 0) :
    (K.rowFiltrationSpectralSequence.page 2).X (p, s) ≅
      (((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).homology k :=
  K.rowFiltrationSpectralSequenceFirstPageXIsoTotalRow p s ≪≫
    (K.totalRow s).extendHomologyIso embeddingDownNat (j := k + s) (by simp; omega) ≪≫
    K.totalRowHomologyIso s k

/-- The identification `HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIso` is
`HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIsoTotalRow` followed by the
identifications of the homology of the row placed in the degrees of the total complex. -/
lemma rowFiltrationSpectralSequenceFirstPageXIso_eq (p : ℤ) (s k : ℕ) (hp : p + 2 * s + k = 0) :
    K.rowFiltrationSpectralSequenceFirstPageXIso p s k hp =
      K.rowFiltrationSpectralSequenceFirstPageXIsoTotalRow p s ≪≫
        (K.totalRow s).extendHomologyIso embeddingDownNat (j := k + s) (by simp; omega) ≪≫
        K.totalRowHomologyIso s k :=
  (rfl)

/-! ### The column filtration -/

/-- A row of the flipped bicomplex is the corresponding column of the original bicomplex. -/
def flipRowIso (p : ℕ) :
    (((HomologicalComplex.eval C (down ℕ) p).mapHomologicalComplex (down ℕ)).obj K.flip) ≅ K.X p :=
  Iso.refl _

/-- The spectral sequence obtained by applying the row filtration to the flipped bicomplex. Its
first page is the vertical homology of the original bicomplex. -/
abbrev columnFiltrationSpectralSequence := K.flip.rowFiltrationSpectralSequence

/-- **The first page of the column-filtration spectral sequence** is the vertical homology of the
columns: its object at `(-k - 2p, p)` is the degree-`k` homology of the column `K.X p`. -/
def columnFiltrationSpectralSequenceFirstPageXIso (p k : ℕ) :
    (K.columnFiltrationSpectralSequence.page 2).X (-(k : ℤ) - 2 * p, p) ≅
      (K.X p).homology k :=
  K.flip.rowFiltrationSpectralSequenceFirstPageXIso (-(k : ℤ) - 2 * p) p k (by omega) ≪≫
    HomologicalComplex.homologyMapIso (K.flipRowIso p) k

/-- The identification `HomologicalComplex₂.columnFiltrationSpectralSequenceFirstPageXIso` is that
of the first page of the row filtration of `K.flip`, the rows of `K.flip` being the columns of
`K`. -/
lemma columnFiltrationSpectralSequenceFirstPageXIso_eq (p k : ℕ) :
    K.columnFiltrationSpectralSequenceFirstPageXIso p k =
      K.flip.rowFiltrationSpectralSequenceFirstPageXIso (-(k : ℤ) - 2 * p) p k (by omega) ≪≫
        HomologicalComplex.homologyMapIso (K.flipRowIso p) k :=
  (rfl)

/-- The identification of a row of the flipped bicomplex with a column of `K` is the identity in
each degree. -/
@[simp]
lemma flipRowIso_hom_f (p q : ℕ) : (K.flipRowIso p).hom.f q = 𝟙 _ :=
  (rfl)

/-- The inverse of the identification of a row of the flipped bicomplex with a column of `K` is the
identity in each degree. -/
@[simp]
lemma flipRowIso_inv_f (p q : ℕ) : (K.flipRowIso p).inv.f q = 𝟙 _ :=
  (rfl)

/-- The first page of the spectral sequence of the row filtration vanishes at `(p, s)` when
`p + 2s > 0`: the row `s` contributes nothing in total degree `-(p + s) < s`. -/
lemma isZero_rowFiltrationSpectralSequence_page_two_X_of_pos (p : ℤ) (s : ℕ)
    (h : 0 < p + 2 * s) : IsZero ((K.rowFiltrationSpectralSequence.page 2).X (p, s)) := by
  refine IsZero.of_iso ?_ (K.rowFiltrationSpectralSequenceFirstPageXIsoTotalRow p s)
  by_cases hps : 0 < p + s
  · exact ((K.totalRow s).extend_exactAt embeddingDownNat _
      (fun n hn ↦ by simp at hn; omega)).isZero_homology
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, p + s = -n := ⟨(-(p + s)).toNat, by omega⟩
    exact (K.isZero_totalRow_homology s n (by omega)).of_iso
      ((K.totalRow s).extendHomologyIso embeddingDownNat (by simp [hn]))

/-- The first page of the spectral sequence of the row filtration vanishes in negative rows. -/
lemma isZero_rowFiltrationSpectralSequence_page_two_X_of_neg (p q : ℤ) (hq : q < 0) :
    IsZero ((K.rowFiltrationSpectralSequence.page 2).X (p, q)) := by
  refine ((HomologicalComplex.homologyFunctor C (up ℤ) (p + q)).map_isZero
    ((IsZero.of_epi (cokernel.π _) ?_).of_iso
      (CochainComplex.cokernelFiltrationFunctorMapIso _ _ _))).of_iso
    (CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, q) q (q + 1) rfl rfl (p + q) rfl)
  rw [CochainComplex.filtrationEInt_coe, K.rowFiltration_eq_bot _ (by omega)]
  exact IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero

/-- **The spectral sequence of the row filtration lives in the first quadrant.** The object at
`(p, q)` comes from the row `q` in the row-internal homological degree `k = -(p + 2q)`, that is,
in the total homological degree `q + k = -(p + q)`. On every page `r ≥ 2` it vanishes outside the
first quadrant of the coordinates `(q, k)`: when `q < 0` or `k < 0`, that is, `0 < p + 2q`. -/
lemma isZero_rowFiltrationSpectralSequence_page_X (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (h : q < 0 ∨ 0 < p + 2 * q) : IsZero ((K.rowFiltrationSpectralSequence.page r).X (p, q)) := by
  refine K.rowFiltrationSpectralSequence.isZero_page_X_of_le le_rfl ?_ r hr
  by_cases hq : q < 0
  · exact K.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg p q hq
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, q = s := ⟨q.toNat, by omega⟩
    exact K.isZero_rowFiltrationSpectralSequence_page_two_X_of_pos p s (by omega)

/-- The abutment of the spectral sequence of the row filtration in degree `-n` is the homology of
the total complex of `K` in degree `n`. -/
def rowFiltrationAbutmentIso (n : ℕ) :
    K.rowFiltrationSpectralObject.abutment (-n) ≅ (K.total (down ℕ)).homology n :=
  CochainComplex.filtrationAbutmentIso _ _ _ ≪≫
    (K.total (down ℕ)).extendHomologyIso embeddingDownNat (by simp)

/-- The identification `HomologicalComplex₂.rowFiltrationAbutmentIso` is the identification
`CochainComplex.filtrationAbutmentIso` of the abutment with the cohomology in degree `-n` of the
total complex extended to `ℤ`, followed by the reindexing `extendHomologyIso` of that cohomology
with the homology of the total complex in degree `n`. -/
lemma rowFiltrationAbutmentIso_hom (n : ℕ) :
    (K.rowFiltrationAbutmentIso n).hom =
      (CochainComplex.filtrationAbutmentIso _ K.monotone_rowFiltration (-n)).hom ≫
        ((K.total (down ℕ)).extendHomologyIso embeddingDownNat (by simp)).hom := by
  simp only [rowFiltrationAbutmentIso, Iso.trans_hom]

/-- The abutment of the column-filtration spectral sequence is the homology of the original total
complex. The comparison incorporates the Koszul sign of the total-complex flip. -/
def columnFiltrationAbutmentIso (n : ℕ) :
    K.flip.rowFiltrationSpectralObject.abutment (-n) ≅ (K.total (down ℕ)).homology n :=
  K.flip.rowFiltrationAbutmentIso n ≪≫
    HomologicalComplex.homologyMapIso (K.totalFlipIso (down ℕ)) n

/-- The identification `HomologicalComplex₂.columnFiltrationAbutmentIso` is the identification
`HomologicalComplex₂.rowFiltrationAbutmentIso` for the flipped bicomplex, followed by the map
induced on homology by the signed isomorphism `HomologicalComplex₂.totalFlipIso` between the total
complexes of `K.flip` and `K`. -/
lemma columnFiltrationAbutmentIso_hom (n : ℕ) :
    (K.columnFiltrationAbutmentIso n).hom =
      (K.flip.rowFiltrationAbutmentIso n).hom ≫
        HomologicalComplex.homologyMap (K.totalFlipIso (down ℕ)).hom n := by
  simp only [columnFiltrationAbutmentIso, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom]

/-! ### Convergence -/

/-- **Convergence of the spectral sequence of the row filtration.** On every page `r ≥ 2` with
`q + 2 ≤ r` and `p + 2q + r > 2`, the object at `(p, q)` is the limit object
`E^n(⊥ ≤ q ≤ q + 1 ≤ ⊤)`, `n = p + q`, which is the `q`th graded piece of the filtration of the
abutment (`CategoryTheory.Abelian.SpectralObject.EInftyIsoCokernel`). In particular the object at
a fixed position stabilizes after finitely many pages. The degree `n` is a parameter, so that it
can be given in any form equal to `p + q`. -/
def rowFiltrationSpectralSequencePageXIsoEInfty (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = pq.1 + pq.2) (h₀ : pq.2 + 2 ≤ r) (h₃ : 2 < pq.1 + 2 * pq.2 + r) :
    (K.rowFiltrationSpectralSequence.page r).X pq ≅
      K.rowFiltrationSpectralObject.EInfty pq.2 n :=
  CochainComplex.filtrationSpectralSequencePageXIsoEInfty _ _ r hr pq n hn
    (Subobject.isZero_homology_of_eq_bot _ (K.rowFiltration_eq_bot _ (by omega)) _)
    (K.isZero_homology_cokernel_rowFiltration_arrow _ _ (by omega))

/-- The isomorphism `HomologicalComplex₂.rowFiltrationSpectralSequencePageXIsoEInfty` is the
epimorphism `spectralSequencePageXToEInfty` from the page object onto `E^n(⊥ ≤ q ≤ q + 1 ≤ ⊤)`. -/
lemma rowFiltrationSpectralSequencePageXIsoEInfty_hom (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = pq.1 + pq.2) (h₀ : pq.2 + 2 ≤ r) (h₃ : 2 < pq.1 + 2 * pq.2 + r) :
    (K.rowFiltrationSpectralSequencePageXIsoEInfty r hr pq n hn h₀ h₃).hom =
      K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r hr pq n hn
        (CochainComplex.isZero_spectralObject_H_bot _ _ _ _
          (Subobject.isZero_homology_of_eq_bot _ (K.rowFiltration_eq_bot _ (by omega)) _)) :=
  CochainComplex.filtrationSpectralSequencePageXIsoEInfty_hom ..

/-- The filtration of the abutment of the spectral sequence of the row filtration vanishes at
every `p ≤ 0`, the `p`th piece coming from the rows `< p`. -/
lemma isZero_rowFiltration_abutmentFiltration (p : ℤ) (hp : p ≤ 0) (n : ℤ) :
    IsZero (K.rowFiltrationSpectralObject.abutmentFiltration p n) :=
  CochainComplex.isZero_filtrationAbutmentFiltration _ _ (K.rowFiltration_eq_bot p hp) n

/-- The spectral object of the row filtration has vanishing `H^n(⊥ ≤ a)` for `a ≤ 0`, since the
rows `< 0` vanish. -/
lemma isZero_rowFiltrationSpectralObject_H_bot (a n : ℤ) (ha : a ≤ 0) :
    IsZero ((K.rowFiltrationSpectralObject.H n).obj
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (a : EInt))))) :=
  CochainComplex.isZero_spectralObject_H_bot _ _ _ _
    (Subobject.isZero_homology_of_eq_bot _ (K.rowFiltration_eq_bot _ ha) _)

/-- The filtration of the abutment of the spectral sequence of the row filtration is exhaustive
in each degree: its `b`th piece in degree `n` is everything when `-b < n`. -/
lemma isIso_rowFiltration_abutmentFiltrationι (b n : ℤ) (h : -b < n) :
    IsIso (K.rowFiltrationSpectralObject.abutmentFiltrationι b n) :=
  Abelian.SpectralObject.isIso_abutmentFiltrationι _
    (CochainComplex.isZero_spectralObject_H_top _ _ b n
      (K.isZero_homology_cokernel_rowFiltration_arrow b n h))

/-- A page `r₁ ≥ r` from which the object at `pq` of the spectral sequence of the row filtration
is its limit object (`HomologicalComplex₂.rowFiltrationSpectralSequencePageXIsoEInfty`). -/
private lemma exists_rowFiltration_stable_page (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ∃ r₁ : ℤ, r ≤ r₁ ∧ pq.2 + 2 ≤ r₁ ∧ 2 < pq.1 + 2 * pq.2 + r₁ :=
  ⟨r + 1 + pq.1.natAbs + 2 * pq.2.natAbs, by omega, by omega, by omega⟩

/-- An object of the page `r ≥ 2` of the spectral sequence of the row filtration which vanishes
has vanishing limit object: the limit object is a subquotient of it. -/
lemma isZero_rowFiltrationSpectralObject_EInfty_of_isZero (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h : IsZero ((K.rowFiltrationSpectralSequence.page r).X pq)) :
    IsZero (K.rowFiltrationSpectralObject.EInfty pq.2 (pq.1 + pq.2)) := by
  obtain ⟨r₁, h₁, h₂, h₃⟩ := exists_rowFiltration_stable_page r hr pq
  exact (K.rowFiltrationSpectralSequence.isZero_page_X_of_le hr h r₁ h₁).of_iso
    (K.rowFiltrationSpectralSequencePageXIsoEInfty r₁ (by omega) pq _ rfl h₂ h₃).symm

/-- **Degeneration in the rows `< s`.** Let `pq = (p, q)` with `0 ≤ q < s` and `n = p + q`. If the
page `r ≥ s + 1` of the spectral sequence of the row filtration vanishes in total degree `n - 1`
in the rows `≥ s`, then no differential from the page `r` on reaches `pq` (the differentials
leaving it land in the rows `< 0`), so the object at `pq` on the page `r` is the limit object: the
map `spectralSequencePageXToEInfty` from the page `r` is an isomorphism. -/
lemma isIso_rowFiltrationSpectralSequencePageXToEInfty_of_isZero (r s : ℤ) (hr : s + 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hpq₀ : 0 ≤ pq.2) (hpq₁ : pq.2 < s)
    (h : ∀ q' : ℤ, s ≤ q' →
      IsZero ((K.rowFiltrationSpectralSequence.page r).X (n - 1 - q', q'))) :
    IsIso (K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r (by omega) pq n hn
      (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by omega))) := by
  obtain ⟨r₁, h₁, -, h₃⟩ := exists_rowFiltration_stable_page r (by omega) pq
  exact K.rowFiltrationSpectralObject.isIso_spectralSequencePageXToEInfty_of_isZero
    r₁ pq n hn r (by omega) h₁
    (fun r' _ _ ↦ K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by omega))
    (CochainComplex.isZero_spectralObject_H_top _ _ _ _
      (K.isZero_homology_cokernel_rowFiltration_arrow _ _ (by omega)))
    (fun r' hr' _ ↦ ⟨by
        convert h (pq.2 + r' - 1) (by omega) using 3
        omega,
      K.isZero_rowFiltrationSpectralSequence_page_X r (by omega) _ _ (Or.inl (by omega))⟩)

/-- If the page `r ≥ 2` of the spectral sequence of the row filtration vanishes in total degree
`n` in the rows `≥ s`, then the piece `F_s H^n` of the filtration of the abutment coming from the
rows `< s` is everything. -/
lemma isIso_rowFiltration_abutmentFiltrationι_of_isZero (r : ℤ) (hr : 2 ≤ r) (s n : ℤ)
    (h : ∀ q' : ℤ, s ≤ q' → IsZero ((K.rowFiltrationSpectralSequence.page r).X (n - q', q'))) :
    IsIso (K.rowFiltrationSpectralObject.abutmentFiltrationι s n) :=
  K.rowFiltrationSpectralObject.isIso_abutmentFiltrationι_of_isZero_EInfty
    (b := s.natAbs + n.natAbs + 1) (by omega)
    (K.isIso_rowFiltration_abutmentFiltrationι _ _ (by omega))
    (fun s' h₁ _ ↦ by
      simpa using
        K.isZero_rowFiltrationSpectralObject_EInfty_of_isZero r hr (n - s', s')
          (h s' (by simpa using h₁)))

/-- If a page `r ≥ 2` of the spectral sequence of the row filtration vanishes in total degree `n`,
then so does the homology of the total complex. The term at `(-k - 2q, q)` comes from the homology
in degree `k` of the row `q`. -/
theorem isZero_total_homology_of_isZero_rowFiltration_page (r : ℤ) (hr : 2 ≤ r) (n : ℕ)
    (h : ∀ q k : ℕ, q + k = n →
      IsZero ((K.rowFiltrationSpectralSequence.page r).X (-(k : ℤ) - 2 * q, q))) :
    IsZero ((K.total (down ℕ)).homology n) := by
  -- The piece `F_0` of the filtration of the abutment, which is zero, is everything.
  have := K.isIso_rowFiltration_abutmentFiltrationι_of_isZero r hr 0 (-n) fun q hq ↦ by
    lift q to ℕ using hq
    by_cases hqn : q ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hqn
      convert h q k rfl using 3
      push_cast
      ring
    · exact K.isZero_rowFiltrationSpectralSequence_page_X r hr _ _ (Or.inr (by omega))
  exact ((K.isZero_rowFiltration_abutmentFiltration 0 le_rfl (-n)).of_iso
    (asIso (K.rowFiltrationSpectralObject.abutmentFiltrationι 0 (-n))).symm).of_iso
      (K.rowFiltrationAbutmentIso n).symm

/-- If a page `r ≥ 2` of the spectral sequence of the column filtration vanishes in total degree
`n`, then so does the homology of the total complex. The term at `(-k - 2p, p)` comes from the
homology in degree `k` of the column `p`. -/
theorem isZero_total_homology_of_isZero_columnFiltration_page (r : ℤ) (hr : 2 ≤ r) (n : ℕ)
    (h : ∀ p k : ℕ, p + k = n →
      IsZero ((K.columnFiltrationSpectralSequence.page r).X (-(k : ℤ) - 2 * p, p))) :
    IsZero ((K.total (down ℕ)).homology n) :=
  (K.flip.isZero_total_homology_of_isZero_rowFiltration_page r hr n h).of_iso
    (HomologicalComplex.homologyMapIso (K.totalFlipIso (down ℕ)) n).symm

end Abelian

section MapAbelian

variable {C : Type*} [Category* C] [Abelian C] {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)}
  (φ : K ⟶ L)

/-- The identifications `HomologicalComplex₂.totalRowHomologyIso` of the homology of the rows
placed in the degrees of the total complexes with the homology of the rows are natural. -/
@[reassoc]
lemma totalRowHomologyIso_hom_naturality (s k : ℕ) :
    HomologicalComplex.homologyMap (mapTotalRow s φ) (k + s) ≫ (L.totalRowHomologyIso s k).hom =
      (K.totalRowHomologyIso s k).hom ≫ HomologicalComplex.homologyMap
        (((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).map φ) k := by
  induction s generalizing K L with
  | zero => simp
  | succ s ih =>
    have e : ((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).map
        (rowsSuccMap φ) =
        ((HomologicalComplex.eval C (down ℕ) (s + 1)).mapHomologicalComplex (down ℕ)).map φ := by
      ext p
      exact rowsSuccMap_f_f φ p s
    have h := ih (rowsSuccMap φ)
    rw [e] at h
    simp only [mapTotalRow_succ, totalRowHomologyIso_succ, Iso.trans_hom,
      HomologicalComplex.extendHomologyIso_hom_naturality_assoc, Category.assoc]
    -- The row `s` of `K.rowsSucc` is the row `s + 1` of `K` by definition.
    exact congrArg (_ ≫ ·) h

end MapAbelian

end HomologicalComplex₂
