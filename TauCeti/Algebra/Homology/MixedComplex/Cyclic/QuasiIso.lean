/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.MixedComplex.SBI
public import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Quasi-isomorphism invariance of cyclic homology

A morphism `f : M ⟶ N` of mixed complexes is a quasi-isomorphism when it induces isomorphisms on
`b`-homology. This file shows that it then induces isomorphisms on cyclic homology: the chain map
`CC(f) : CC(M) ⟶ CC(N)` is a quasi-isomorphism. Conversely, by Connes' `SBI` sequence, `f` is a
quasi-isomorphism as soon as `CC(f)` is one.

The mixed complexes are unbounded in both directions, so an induction on the degree is not
available. Instead `CC(M)` is filtered by its columns: the subcomplex `F_p CC(M)` consists of the
columns of `u ^ 0, …, u ^ (-(p - 1))`, so that its term in degree `n` is `⊕_{i < p} M_{n - 2 i}`.
These subcomplexes are related by short exact sequences `0 ⟶ F_p ⟶ F_{p + 1} ⟶ M[2 p] ⟶ 0`,
whose quotient is the column of `u ^ (-p)`, the `b`-complex `M` renumbered by `n ↦ n - 2 p`. By
induction on `p`, the map induced by `f` on `F_p` is a quasi-isomorphism. The complex `CC(M)` is
the colimit of the `F_p`, and in an abelian category in which colimits indexed by `ℕ` are exact,
homology commutes with this colimit. This is the bounded-below column filtration argument of the
classical proof. The exactness of sequential colimits holds for instance for modules over a ring.

For mixed complexes which vanish in negative degrees, the induction on the degree through Connes'
`SBI` sequence does work, and it needs no exactness of colimits.

## Main definitions

* `TauCeti.MixedComplex.cyclicTrunc`: the subcomplex `F_p CC(M)` of the first `p` columns, with
  column inclusions `TauCeti.MixedComplex.cyclicTruncι`.
* `TauCeti.MixedComplex.cyclicTruncToCyclic`: its inclusion into `CC(M)`.
* `TauCeti.MixedComplex.cyclicTruncMapOfLE`: the inclusion `F_p CC(M) ⟶ F_q CC(M)` for `p ≤ q`.
* `TauCeti.MixedComplex.cyclicTruncMap`: the map on `F_p` induced by a morphism of mixed
  complexes.
* `TauCeti.MixedComplex.cyclicTruncDiagram`, `TauCeti.MixedComplex.cyclicTruncCocone`: the
  filtration as a diagram indexed by `ℕ`, and its cocone with point `CC(M)`.
* `TauCeti.MixedComplex.cyclicColumn`: the column of `u ^ (-p)` as a complex, `M[2 p]`.
* `TauCeti.MixedComplex.cyclicTruncToCyclicColumn`: the projection `F_{p + 1} CC(M) ⟶ M[2 p]`.
* `TauCeti.MixedComplex.cyclicTruncShortComplex`: the short complex
  `F_p CC(M) ⟶ F_{p + 1} CC(M) ⟶ M[2 p]`.

## Main results

* `TauCeti.MixedComplex.isColimitCyclicTruncCocone`: `CC(M)` is the colimit of the `F_p`.
* `TauCeti.MixedComplex.cyclicTruncShortComplex_shortExact`: the short complex is short exact.
* `TauCeti.MixedComplex.quasiIso_cyclicTruncMap`: a quasi-isomorphism of mixed complexes induces
  quasi-isomorphisms on every `F_p`.
* `TauCeti.MixedComplex.quasiIso_cyclicMap`: a quasi-isomorphism of mixed complexes induces a
  quasi-isomorphism of cyclic complexes, that is, isomorphisms on cyclic homology.
* `TauCeti.MixedComplex.quasiIso_cyclicMap_of_isZero`: the same for mixed complexes which vanish in
  negative degrees, in any abelian category with countable coproducts.
* `TauCeti.MixedComplex.quasiIso_of_quasiIso_cyclicMap`: conversely, a morphism inducing a
  quasi-isomorphism of cyclic complexes is a quasi-isomorphism, in any abelian category with
  countable coproducts.
* `TauCeti.MixedComplex.quasiIso_cyclicMap_iff`: the two statements together.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), §1, pp. 568–570 (Theorem 1.6 for the `SBI` sequence).
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproductsOfShape ℕ C]
  [HasFiniteCoproducts C] (M : MixedComplex C)

/-- The term `⊕_{i < p} M_{n - 2 i}` of the subcomplex of the first `p` columns of `CC(M)`. -/
private noncomputable abbrev cyclicTruncX (p : ℕ) (n : ℤ) : C :=
  ∐ fun i : Fin p ↦ M.complex.X (n - 2 * (i : ℕ))

/-- The inclusion `M_{n - 2 i} ⟶ ⊕_{j < p} M_{n - 2 j}` of the column of `u ^ (-i)`, for
`i < p`. -/
private noncomputable def cyclicTruncXι {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.complex.X (n - 2 * i) ⟶ M.cyclicTruncX p n :=
  Sigma.ι (fun j : Fin p ↦ M.complex.X (n - 2 * (j : ℕ))) ⟨i, hi⟩

omit [HasCoproductsOfShape ℕ C] in
private lemma cyclicTruncX_hom_ext {p : ℕ} {n : ℤ} {Z : C} {f g : M.cyclicTruncX p n ⟶ Z}
    (h : ∀ i (hi : i < p), M.cyclicTruncXι n i hi ≫ f = M.cyclicTruncXι n i hi ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun ⟨i, hi⟩ ↦ h i hi

/-- The inclusion of the first `p` columns, `⊕_{i < p} M_{n - 2 i} ⟶ CC(M)_n`. -/
private noncomputable def cyclicTruncIncl (p : ℕ) (n : ℤ) : M.cyclicTruncX p n ⟶ M.cyclic.X n :=
  Sigma.desc fun i ↦ M.cyclicι n i

/-- The projection `CC(M)_n ⟶ ⊕_{i < p} M_{n - 2 i}` onto the first `p` columns, killing the
others. It is not a chain map. -/
private noncomputable def cyclicTruncProj (p : ℕ) (n : ℤ) : M.cyclic.X n ⟶ M.cyclicTruncX p n :=
  M.cyclicDesc n fun i ↦ if hi : i < p then M.cyclicTruncXι n i hi else 0

@[reassoc]
private lemma cyclicTruncXι_cyclicTruncIncl {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.cyclicTruncXι n i hi ≫ M.cyclicTruncIncl p n = M.cyclicι n i :=
  Sigma.ι_comp_desc _ _

@[reassoc]
private lemma cyclicι_cyclicTruncProj_of_lt {p : ℕ} (n : ℤ) {i : ℕ} (hi : i < p) :
    M.cyclicι n i ≫ M.cyclicTruncProj p n = M.cyclicTruncXι n i hi := by
  simp [cyclicTruncProj, hi]

@[reassoc]
private lemma cyclicι_cyclicTruncProj_of_le {p : ℕ} (n : ℤ) {i : ℕ} (hi : p ≤ i) :
    M.cyclicι n i ≫ M.cyclicTruncProj p n = 0 := by
  simp [cyclicTruncProj, show ¬ i < p by omega]

@[reassoc]
private lemma cyclicTruncIncl_cyclicTruncProj_cyclicTruncIncl {p q : ℕ} (h : p ≤ q) (n : ℤ) :
    M.cyclicTruncIncl p n ≫ M.cyclicTruncProj q n ≫ M.cyclicTruncIncl q n =
      M.cyclicTruncIncl p n :=
  M.cyclicTruncX_hom_ext fun i hi ↦ by
    simp (disch := omega) only [cyclicTruncXι_cyclicTruncIncl_assoc,
      cyclicι_cyclicTruncProj_of_lt_assoc, cyclicTruncXι_cyclicTruncIncl]

/-- The differential of `CC(M)` maps the first `p` columns to the first `p` columns. -/
@[reassoc]
private lemma cyclicTruncIncl_d_cyclicTruncProj_cyclicTruncIncl (p : ℕ) (n m : ℤ) :
    M.cyclicTruncIncl p n ≫ M.cyclic.d n m ≫ M.cyclicTruncProj p m ≫ M.cyclicTruncIncl p m =
      M.cyclicTruncIncl p n ≫ M.cyclic.d n m := by
  refine M.cyclicTruncX_hom_ext fun i hi ↦ ?_
  rcases i with _ | i
  · simp (disch := omega) only [cyclicTruncXι_cyclicTruncIncl_assoc, cyclicι_d_zero_assoc,
      cyclicι_d_zero, cyclicι_cyclicTruncProj_of_lt_assoc, cyclicTruncXι_cyclicTruncIncl]
  · simp (disch := omega) only [cyclicTruncXι_cyclicTruncIncl_assoc, cyclicι_d_succ_assoc,
      cyclicι_d_succ, Preadditive.add_comp, Category.assoc, cyclicι_cyclicTruncProj_of_lt_assoc,
      cyclicTruncXι_cyclicTruncIncl]

/-- The subcomplex `F_p CC(M)` of the cyclic complex consisting of the columns of
`u ^ 0, …, u ^ (-(p - 1))`: its term in degree `n` is `⊕_{i < p} M_{n - 2 i}`, and its
differential is the restriction of `b + u B`. -/
noncomputable def cyclicTrunc (p : ℕ) : ChainComplex C ℤ where
  X := M.cyclicTruncX p
  d n m := M.cyclicTruncIncl p n ≫ M.cyclic.d n m ≫ M.cyclicTruncProj p m
  shape n m h := by simp [M.cyclic.shape n m h]
  d_comp_d' n m l _ _ := by
    simp only [Category.assoc]
    rw [M.cyclicTruncIncl_d_cyclicTruncProj_cyclicTruncIncl_assoc]
    simp

/-- The term of `F_p CC(M)` in degree `n` is `⊕_{i < p} M_{n - 2 i}`. -/
lemma cyclicTrunc_X (p : ℕ) (n : ℤ) :
    (M.cyclicTrunc p).X n = ∐ fun i : Fin p ↦ M.complex.X (n - 2 * (i : ℕ)) :=
  (rfl)

/-- The inclusion `M_{n - 2 i} ⟶ F_p CC(M)_n` of the column of `u ^ (-i)`, for `i < p`. -/
noncomputable def cyclicTruncι {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.complex.X (n - 2 * i) ⟶ (M.cyclicTrunc p).X n :=
  M.cyclicTruncXι n i hi

/-- Two morphisms out of `F_p CC(M)_n` agreeing on every column are equal. -/
@[ext]
lemma cyclicTrunc_hom_ext {p : ℕ} {n : ℤ} {Z : C} {f g : (M.cyclicTrunc p).X n ⟶ Z}
    (h : ∀ i (hi : i < p), M.cyclicTruncι n i hi ≫ f = M.cyclicTruncι n i hi ≫ g) : f = g :=
  M.cyclicTruncX_hom_ext h

/-- On the `u ^ 0`-column the differential of `F_p CC(M)` is `b`. -/
@[reassoc (attr := simp)]
lemma cyclicTruncι_d_zero {p : ℕ} (n m : ℤ) (hp : 0 < p) :
    M.cyclicTruncι n 0 hp ≫ (M.cyclicTrunc p).d n m =
      M.complex.d _ _ ≫ M.cyclicTruncι m 0 hp := by
  dsimp only [cyclicTrunc, cyclicTruncι]
  simp (disch := omega) only [cyclicTruncXι_cyclicTruncIncl_assoc, cyclicι_d_zero_assoc,
    cyclicι_cyclicTruncProj_of_lt]

/-- On the `u ^ (-(i + 1))`-column the differential of `F_p CC(M)` is `b` into the same column
plus `B` into the column of `u ^ (-i)`. -/
@[reassoc (attr := simp)]
lemma cyclicTruncι_d_succ {p : ℕ} (n m : ℤ) (i : ℕ) (hi : i + 1 < p) :
    M.cyclicTruncι n (i + 1) hi ≫ (M.cyclicTrunc p).d n m =
      M.complex.d _ _ ≫ M.cyclicTruncι m (i + 1) hi +
        M.B _ _ ≫ M.cyclicTruncι m i (by omega) := by
  dsimp only [cyclicTrunc, cyclicTruncι]
  simp (disch := omega) only [cyclicTruncXι_cyclicTruncIncl_assoc, cyclicι_d_succ_assoc,
    Preadditive.add_comp, Category.assoc, cyclicι_cyclicTruncProj_of_lt]
  -- Both sides now print identically. They differ only in the instance of the addition of
  -- morphisms: the statement adds in `_ ⟶ (M.cyclicTrunc p).X m`, the rewritten side in
  -- `_ ⟶ M.cyclicTruncX p m`. These hom groups agree by unfolding the `X` field of the
  -- definition `cyclicTrunc`, a default-transparency step that `simp`'s closing check
  -- (reducible transparency) does not take.
  rfl

/-- The inclusion `F_p CC(M) ⟶ CC(M)` of the first `p` columns. -/
noncomputable def cyclicTruncToCyclic (p : ℕ) : M.cyclicTrunc p ⟶ M.cyclic where
  f n := M.cyclicTruncIncl p n
  comm' n m _ := by
    simp only [cyclicTrunc, Category.assoc]
    rw [M.cyclicTruncIncl_d_cyclicTruncProj_cyclicTruncIncl]

/-- The inclusion `F_p CC(M) ⟶ CC(M)` is the identity on each column. -/
@[reassoc (attr := simp)]
lemma cyclicTruncι_cyclicTruncToCyclic_f {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.cyclicTruncι n i hi ≫ (M.cyclicTruncToCyclic p).f n = M.cyclicι n i :=
  M.cyclicTruncXι_cyclicTruncIncl n i hi

/-- The inclusion `F_p CC(M) ⟶ F_q CC(M)` of the first `p` columns into the first `q` columns,
for `p ≤ q`. -/
noncomputable def cyclicTruncMapOfLE {p q : ℕ} (h : p ≤ q) :
    M.cyclicTrunc p ⟶ M.cyclicTrunc q where
  f n := M.cyclicTruncIncl p n ≫ M.cyclicTruncProj q n
  comm' n m _ := by
    simp only [cyclicTrunc, Category.assoc]
    rw [M.cyclicTruncIncl_d_cyclicTruncProj_cyclicTruncIncl_assoc,
      M.cyclicTruncIncl_cyclicTruncProj_cyclicTruncIncl_assoc h]

/-- The inclusion `F_p CC(M) ⟶ F_q CC(M)` is the identity on each column. -/
@[reassoc (attr := simp)]
lemma cyclicTruncι_cyclicTruncMapOfLE_f {p q : ℕ} (h : p ≤ q) (n : ℤ) (i : ℕ) (hi : i < p) :
    M.cyclicTruncι n i hi ≫ (M.cyclicTruncMapOfLE h).f n =
      M.cyclicTruncι n i (lt_of_lt_of_le hi h) :=
  (M.cyclicTruncXι_cyclicTruncIncl_assoc n i hi _).trans (M.cyclicι_cyclicTruncProj_of_lt n _)

/-- The inclusions of the filtration are compatible with the inclusions into `CC(M)`. -/
@[reassoc (attr := simp)]
lemma cyclicTruncMapOfLE_cyclicTruncToCyclic {p q : ℕ} (h : p ≤ q) :
    M.cyclicTruncMapOfLE h ≫ M.cyclicTruncToCyclic q = M.cyclicTruncToCyclic p := by
  ext n i hi
  simp

/-- The column filtration `F_0 CC(M) ⟶ F_1 CC(M) ⟶ ⋯` as a diagram indexed by `ℕ`. -/
@[expose, simps]
noncomputable def cyclicTruncDiagram : ℕ ⥤ ChainComplex C ℤ where
  obj p := M.cyclicTrunc p
  map φ := M.cyclicTruncMapOfLE (leOfHom φ)
  map_id p := by
    ext n i hi
    simp
  map_comp φ ψ := by
    ext n i hi
    simp

/-- The cocone over the column filtration given by the inclusions `F_p CC(M) ⟶ CC(M)`. -/
@[expose, simps]
noncomputable def cyclicTruncCocone : Cocone M.cyclicTruncDiagram where
  pt := M.cyclic
  ι :=
    { app p := M.cyclicTruncToCyclic p
      naturality _ _ φ :=
        (M.cyclicTruncMapOfLE_cyclicTruncToCyclic (leOfHom φ)).trans (Category.comp_id _).symm }

/-- The cyclic complex `CC(M)` is the colimit of its column filtration `F_p CC(M)`: in each
degree, the coproduct `⊕_{i ≥ 0} M_{n - 2 i}` is the union of the finite coproducts
`⊕_{i < p} M_{n - 2 i}`. -/
noncomputable def isColimitCyclicTruncCocone : IsColimit M.cyclicTruncCocone :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦
    { desc s := M.cyclicDesc n fun i ↦ M.cyclicTruncι n i (Nat.lt_succ_self i) ≫ s.ι.app (i + 1)
      fac s p := M.cyclicTrunc_hom_ext fun i hi ↦ by
        have hip : i + 1 ≤ p := hi
        calc _ = M.cyclicι n i ≫ M.cyclicDesc n _ :=
              M.cyclicTruncι_cyclicTruncToCyclic_f_assoc n i hi _
          _ = M.cyclicTruncι n i (Nat.lt_succ_self i) ≫ s.ι.app (i + 1) :=
              M.cyclicι_cyclicDesc n _ i
          _ = M.cyclicTruncι n i (Nat.lt_succ_self i) ≫ (M.cyclicTruncMapOfLE hip).f n ≫
                s.ι.app p :=
              congrArg _ (s.w (homOfLE hip)).symm
          _ = _ := M.cyclicTruncι_cyclicTruncMapOfLE_f_assoc hip n i _ _
      uniq s g hg := M.cyclic_hom_ext fun i ↦
        calc _ = M.cyclicTruncι n i (Nat.lt_succ_self i) ≫
                (M.cyclicTruncToCyclic (i + 1)).f n ≫ g :=
              (M.cyclicTruncι_cyclicTruncToCyclic_f_assoc n i _ _).symm
          _ = M.cyclicTruncι n i (Nat.lt_succ_self i) ≫ s.ι.app (i + 1) := congrArg _ (hg (i + 1))
          _ = _ := (M.cyclicι_cyclicDesc n
              (fun i ↦ M.cyclicTruncι n i (Nat.lt_succ_self i) ≫ s.ι.app (i + 1)) i).symm }

variable {M} {N P : MixedComplex C}

/-- The component in degree `n` of the map `F_p CC(M) ⟶ F_p CC(N)` induced by a morphism of mixed
complexes, acting on each column. -/
private noncomputable def cyclicTruncMapF (f : M ⟶ N) (p : ℕ) (n : ℤ) :
    (M.cyclicTrunc p).X n ⟶ (N.cyclicTrunc p).X n :=
  Limits.Sigma.map fun i : Fin p ↦ f.hom.f (n - 2 * (i : ℕ))

@[reassoc]
private lemma cyclicTruncι_cyclicTruncMapF (f : M ⟶ N) {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.cyclicTruncι n i hi ≫ cyclicTruncMapF f p n = f.hom.f _ ≫ N.cyclicTruncι n i hi :=
  Limits.Sigma.ι_map (fun i : Fin p ↦ f.hom.f (n - 2 * (i : ℕ))) ⟨i, hi⟩

/-- The chain map `F_p CC(M) ⟶ F_p CC(N)` induced by a morphism of mixed complexes, acting on each
column. -/
noncomputable def cyclicTruncMap (f : M ⟶ N) (p : ℕ) : M.cyclicTrunc p ⟶ N.cyclicTrunc p where
  f n := cyclicTruncMapF f p n
  comm' n m _ := by
    refine M.cyclicTrunc_hom_ext fun i hi ↦ ?_
    rcases i with _ | i
    · simp [cyclicTruncι_cyclicTruncMapF_assoc, cyclicTruncι_cyclicTruncMapF]
    · simp [cyclicTruncι_cyclicTruncMapF_assoc, cyclicTruncι_cyclicTruncMapF,
        Preadditive.add_comp, Preadditive.comp_add]

/-- The components of the chain map induced on `F_p` by a morphism of mixed complexes. -/
@[reassoc (attr := simp)]
lemma cyclicTruncι_cyclicTruncMap_f (f : M ⟶ N) {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.cyclicTruncι n i hi ≫ (cyclicTruncMap f p).f n = f.hom.f _ ≫ N.cyclicTruncι n i hi :=
  cyclicTruncι_cyclicTruncMapF f n i hi

/-- The identity of a mixed complex induces the identity of `F_p CC`. -/
@[simp]
lemma cyclicTruncMap_id (p : ℕ) : cyclicTruncMap (𝟙 M) p = 𝟙 (M.cyclicTrunc p) := by
  ext n i hi
  simp

/-- `F_p CC` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma cyclicTruncMap_comp (f : M ⟶ N) (g : N ⟶ P) (p : ℕ) :
    cyclicTruncMap (f ≫ g) p = cyclicTruncMap f p ≫ cyclicTruncMap g p := by
  ext n i hi
  simp

/-- The inclusions of the filtration are natural in the mixed complex. -/
@[reassoc]
lemma cyclicTruncMapOfLE_naturality (f : M ⟶ N) {p q : ℕ} (h : p ≤ q) :
    cyclicTruncMap f p ≫ N.cyclicTruncMapOfLE h = M.cyclicTruncMapOfLE h ≫ cyclicTruncMap f q := by
  ext n i hi
  simp

/-- The inclusions `F_p CC ⟶ CC` are natural in the mixed complex. -/
@[reassoc]
lemma cyclicTruncToCyclic_naturality (f : M ⟶ N) (p : ℕ) :
    cyclicTruncMap f p ≫ N.cyclicTruncToCyclic p = M.cyclicTruncToCyclic p ≫ cyclicMap f := by
  ext n i hi
  simp

/-- The morphism of column filtrations induced by a morphism of mixed complexes. -/
@[expose, simps]
noncomputable def cyclicTruncDiagramMap (f : M ⟶ N) :
    M.cyclicTruncDiagram ⟶ N.cyclicTruncDiagram where
  app p := cyclicTruncMap f p
  naturality _ _ φ := (cyclicTruncMapOfLE_naturality f (leOfHom φ)).symm

variable (M)

/-- The `b`-complex `M[2 p]`: its term in degree `n` is `M_{n - 2 p}`, with the differential `b`.
It is the restriction of `(M, b)` along the renumbering `n ↦ n - 2 p`, and the quotient
`F_{p + 1} CC(M) / F_p CC(M)`, the column of `u ^ (-p)`. -/
noncomputable abbrev cyclicColumn (p : ℕ) : ChainComplex C ℤ :=
  M.complex.restriction (ComplexShape.embeddingDown'Add 1 (-(2 * p : ℤ)))

/-- The component in degree `n` of the projection `F_{p + 1} CC(M) ⟶ M[2 p]` onto the column of
`u ^ (-p)`. -/
private noncomputable def cyclicTruncToCyclicColumnF (p : ℕ) (n : ℤ) :
    (M.cyclicTrunc (p + 1)).X n ⟶ (M.cyclicColumn p).X n :=
  Sigma.desc fun i : Fin (p + 1) ↦
    if h : (i : ℕ) = p then
      (M.complex.restrictionXIso _ (by rw [ComplexShape.embeddingDown'Add_f]; omega)).inv
    else 0

@[reassoc]
private lemma cyclicTruncι_cyclicTruncToCyclicColumnF_of_lt {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.cyclicTruncι n i (by omega) ≫ M.cyclicTruncToCyclicColumnF p n = 0 :=
  (Sigma.ι_comp_desc _ (⟨i, by omega⟩ : Fin (p + 1))).trans (dite_eq_right (by simp; omega))

@[reassoc]
private lemma cyclicTruncι_cyclicTruncToCyclicColumnF_self (p : ℕ) (n : ℤ) :
    M.cyclicTruncι n p (Nat.lt_succ_self p) ≫ M.cyclicTruncToCyclicColumnF p n =
      (M.complex.restrictionXIso (ComplexShape.embeddingDown'Add 1 (-(2 * p : ℤ)))
        (by rw [ComplexShape.embeddingDown'Add_f]; omega : _ = n - 2 * (p : ℤ))).inv :=
  (Sigma.ι_comp_desc _ (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1))).trans (dite_eq_left rfl)

/-- The projection `F_{p + 1} CC(M) ⟶ M[2 p]` onto the column of `u ^ (-p)`, a chain map since the
differential of `CC(M)` only moves columns towards `u ^ 0`. -/
noncomputable def cyclicTruncToCyclicColumn (p : ℕ) :
    M.cyclicTrunc (p + 1) ⟶ M.cyclicColumn p where
  f n := M.cyclicTruncToCyclicColumnF p n
  comm' n m _ := by
    refine M.cyclicTrunc_hom_ext fun i hi ↦ ?_
    obtain hip | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [M.cyclicTruncι_cyclicTruncToCyclicColumnF_of_lt_assoc n i hip, zero_comp]
      rcases i with _ | i
      · rw [cyclicTruncι_d_zero_assoc, M.cyclicTruncι_cyclicTruncToCyclicColumnF_of_lt m 0 hip,
          comp_zero]
      · simp (disch := omega) only [cyclicTruncι_d_succ_assoc, Preadditive.add_comp,
          Category.assoc, cyclicTruncι_cyclicTruncToCyclicColumnF_of_lt, comp_zero, add_zero]
    · have hn : (ComplexShape.embeddingDown'Add 1 (-(2 * i : ℤ))).f n = n - 2 * (i : ℤ) := by
        rw [ComplexShape.embeddingDown'Add_f]; omega
      have hm : (ComplexShape.embeddingDown'Add 1 (-(2 * i : ℤ))).f m = m - 2 * (i : ℤ) := by
        rw [ComplexShape.embeddingDown'Add_f]; omega
      rw [HomologicalComplex.restriction_d_eq _ _ hn hm]
      rcases i with _ | j
      · simp only [cyclicTruncι_d_zero_assoc, cyclicTruncι_cyclicTruncToCyclicColumnF_self,
          cyclicTruncι_cyclicTruncToCyclicColumnF_self_assoc, Iso.inv_hom_id_assoc]
      · simp (disch := omega) only [cyclicTruncι_d_succ_assoc, Preadditive.add_comp,
          Category.assoc, cyclicTruncι_cyclicTruncToCyclicColumnF_self,
          cyclicTruncι_cyclicTruncToCyclicColumnF_self_assoc,
          cyclicTruncι_cyclicTruncToCyclicColumnF_of_lt, comp_zero, add_zero, Iso.inv_hom_id_assoc]

/-- The projection `F_{p + 1} CC(M) ⟶ M[2 p]` vanishes on the columns of `u ^ (-i)` for `i < p`. -/
@[reassoc (attr := simp)]
lemma cyclicTruncι_cyclicTruncToCyclicColumn_f_of_lt {p : ℕ} (n : ℤ) (i : ℕ) (hi : i < p) :
    M.cyclicTruncι n i (by omega) ≫ (M.cyclicTruncToCyclicColumn p).f n = 0 :=
  M.cyclicTruncι_cyclicTruncToCyclicColumnF_of_lt n i hi

/-- On the column of `u ^ (-p)`, the projection `F_{p + 1} CC(M) ⟶ M[2 p]` is the identification
of `M_{n - 2 p}` with the term of `M[2 p]` in degree `n`. -/
@[reassoc (attr := simp)]
lemma cyclicTruncι_cyclicTruncToCyclicColumn_f_self (p : ℕ) (n : ℤ) :
    M.cyclicTruncι n p (Nat.lt_succ_self p) ≫ (M.cyclicTruncToCyclicColumn p).f n =
      (M.complex.restrictionXIso (ComplexShape.embeddingDown'Add 1 (-(2 * p : ℤ)))
        (by rw [ComplexShape.embeddingDown'Add_f]; omega : _ = n - 2 * (p : ℤ))).inv :=
  M.cyclicTruncι_cyclicTruncToCyclicColumnF_self p n

/-- Including the first `p` columns into the first `p + 1` columns and then projecting onto the
column of `u ^ (-p)` gives zero. -/
@[reassoc (attr := simp)]
lemma cyclicTruncMapOfLE_cyclicTruncToCyclicColumn (p : ℕ) :
    M.cyclicTruncMapOfLE (Nat.le_succ p) ≫ M.cyclicTruncToCyclicColumn p = 0 := by
  ext n i hi
  simp only [HomologicalComplex.comp_f, cyclicTruncι_cyclicTruncMapOfLE_f_assoc,
    HomologicalComplex.zero_f, comp_zero]
  exact M.cyclicTruncι_cyclicTruncToCyclicColumn_f_of_lt n i hi

/-- The short complex `F_p CC(M) ⟶ F_{p + 1} CC(M) ⟶ M[2 p]`, given by the inclusion of the first
`p` columns and the projection onto the column of `u ^ (-p)`. -/
noncomputable abbrev cyclicTruncShortComplex (p : ℕ) : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk _ _ (M.cyclicTruncMapOfLE_cyclicTruncToCyclicColumn p)

/-- The projection `CC(M)_n ⟶ F_p CC(M)_n` onto the first `p` columns, killing the others: the
projection `cyclicTruncProj`, with its target written as the term of `F_p CC(M)`. It is not a
chain map. -/
private noncomputable def cyclicTruncπ (p : ℕ) (n : ℤ) : M.cyclic.X n ⟶ (M.cyclicTrunc p).X n :=
  M.cyclicTruncProj p n

@[reassoc]
private lemma cyclicι_cyclicTruncπ_of_lt {p : ℕ} (n : ℤ) {i : ℕ} (hi : i < p) :
    M.cyclicι n i ≫ M.cyclicTruncπ p n = M.cyclicTruncι n i hi :=
  M.cyclicι_cyclicTruncProj_of_lt n hi

@[reassoc]
private lemma cyclicι_cyclicTruncπ_of_le {p : ℕ} (n : ℤ) {i : ℕ} (hi : p ≤ i) :
    M.cyclicι n i ≫ M.cyclicTruncπ p n = 0 :=
  M.cyclicι_cyclicTruncProj_of_le n hi

/-- In each degree, the short complex `F_p CC(M) ⟶ F_{p + 1} CC(M) ⟶ M[2 p]` is split by the
projection onto the first `p` columns and the inclusion of the column of `u ^ (-p)`. -/
private noncomputable def cyclicTruncShortComplexSplitting (p : ℕ) (n : ℤ) :
    ((M.cyclicTruncShortComplex p).map (HomologicalComplex.eval C _ n)).Splitting where
  r := (M.cyclicTruncToCyclic (p + 1)).f n ≫ M.cyclicTruncπ p n
  s := (M.complex.restrictionXIso (ComplexShape.embeddingDown'Add 1 (-(2 * p : ℤ)))
    (by rw [ComplexShape.embeddingDown'Add_f]; omega : _ = n - 2 * (p : ℤ))).hom ≫
      M.cyclicTruncι n p (Nat.lt_succ_self p)
  f_r := by
    refine M.cyclicTrunc_hom_ext fun i hi ↦ ?_
    simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_f,
      HomologicalComplex.eval_map, cyclicTruncι_cyclicTruncMapOfLE_f_assoc,
      cyclicTruncι_cyclicTruncToCyclic_f_assoc]
    exact (M.cyclicι_cyclicTruncπ_of_lt n hi).trans (Category.comp_id _).symm
  s_g := by
    simp only [ShortComplex.map_X₃, ShortComplex.map_X₂, ShortComplex.map_g,
      HomologicalComplex.eval_map, Category.assoc, cyclicTruncι_cyclicTruncToCyclicColumn_f_self,
      Iso.hom_inv_id]
  id := by
    refine M.cyclicTrunc_hom_ext fun i hi ↦ ?_
    simp only [ShortComplex.map_X₂, ShortComplex.map_X₁, ShortComplex.map_X₃, ShortComplex.map_f,
      ShortComplex.map_g, HomologicalComplex.eval_map, Preadditive.comp_add,
      cyclicTruncι_cyclicTruncToCyclic_f_assoc, Category.assoc]
    obtain hip | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [M.cyclicι_cyclicTruncπ_of_lt_assoc n hip, cyclicTruncι_cyclicTruncMapOfLE_f,
        M.cyclicTruncι_cyclicTruncToCyclicColumn_f_of_lt_assoc n i hip, zero_comp, add_zero]
      exact (Category.comp_id _).symm
    · rw [M.cyclicι_cyclicTruncπ_of_le_assoc n le_rfl, zero_comp, zero_add,
        cyclicTruncι_cyclicTruncToCyclicColumn_f_self_assoc, Iso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm

variable {M} {N : MixedComplex C}

/-- The projection onto the column of `u ^ (-p)` is natural in the mixed complex. -/
@[reassoc]
lemma cyclicTruncToCyclicColumn_naturality (f : M ⟶ N) (p : ℕ) :
    cyclicTruncMap f (p + 1) ≫ N.cyclicTruncToCyclicColumn p =
      M.cyclicTruncToCyclicColumn p ≫ HomologicalComplex.restrictionMap f.hom _ := by
  ext n i hi
  simp only [HomologicalComplex.comp_f, cyclicTruncι_cyclicTruncMap_f_assoc]
  obtain hip | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
  · rw [N.cyclicTruncι_cyclicTruncToCyclicColumn_f_of_lt n i hip,
      M.cyclicTruncι_cyclicTruncToCyclicColumn_f_of_lt_assoc n i hip, comp_zero, zero_comp]
  · rw [cyclicTruncι_cyclicTruncToCyclicColumn_f_self,
      cyclicTruncι_cyclicTruncToCyclicColumn_f_self_assoc,
      HomologicalComplex.restrictionMap_f' _ _
        (by rw [ComplexShape.embeddingDown'Add_f]; omega : _ = n - 2 * (i : ℤ)),
      Iso.inv_hom_id_assoc]

end Preadditive

end MixedComplex


namespace MixedComplex

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproductsOfShape ℕ C]
  {M N : MixedComplex C}

variable (M) in
/-- The short complex `0 ⟶ F_p CC(M) ⟶ F_{p + 1} CC(M) ⟶ M[2 p] ⟶ 0` is short exact: it is split
in each degree. -/
lemma cyclicTruncShortComplex_shortExact (p : ℕ) : (M.cyclicTruncShortComplex p).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (M.cyclicTruncShortComplexSplitting p n).shortExact

/-- A quasi-isomorphism of mixed complexes induces a quasi-isomorphism on each subcomplex
`F_p CC` of the first `p` columns of the cyclic complexes. -/
theorem quasiIso_cyclicTruncMap {f : M ⟶ N} (hf : quasiIso C f) (p : ℕ) :
    QuasiIso (cyclicTruncMap f p) := by
  induction p with
  | zero =>
    have hX (K : MixedComplex C) (n : ℤ) : IsZero ((K.cyclicTrunc 0).X n) := by
      rw [IsZero.iff_id_eq_zero]
      exact K.cyclicTrunc_hom_ext fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_exactAt _ n
      (((M.cyclicTrunc 0).sc n).exact_of_isZero_X₂ (hX M n))).2
      (((N.cyclicTrunc 0).sc n).exact_of_isZero_X₂ (hX N n))
  | succ p ih =>
    have : QuasiIso (HomologicalComplex.restrictionMap f.hom
        (ComplexShape.embeddingDown'Add 1 (-(2 * p : ℤ)))) :=
      (HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective _
        (ComplexShape.embeddingDown'Add_f_surjective 1 _) f.hom).2 hf
    let φ : M.cyclicTruncShortComplex p ⟶ N.cyclicTruncShortComplex p :=
      { τ₁ := cyclicTruncMap f p
        τ₂ := cyclicTruncMap f (p + 1)
        τ₃ := HomologicalComplex.restrictionMap f.hom _
        comm₁₂ := cyclicTruncMapOfLE_naturality f (Nat.le_succ p)
        comm₂₃ := cyclicTruncToCyclicColumn_naturality f p }
    exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ
      (M.cyclicTruncShortComplex_shortExact p) (N.cyclicTruncShortComplex_shortExact p) ih this

/-- **Quasi-isomorphism invariance of cyclic homology.** In an abelian category with countable
coproducts in which colimits indexed by `ℕ` are exact (for instance modules over a ring), a
quasi-isomorphism of mixed complexes induces a quasi-isomorphism of cyclic complexes
`CC(f) : CC(M) ⟶ CC(N)`, that is, isomorphisms `HC_n(M) ≅ HC_n(N)` in every degree. -/
theorem quasiIso_cyclicMap [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    {f : M ⟶ N} (hf : quasiIso C f) : QuasiIso (cyclicMap f) := by
  have (p : ℕ) : QuasiIso ((cyclicTruncDiagramMap f).app p) := quasiIso_cyclicTruncMap hf p
  exact quasiIso_of_isColimit M.isColimitCyclicTruncCocone N.isColimitCyclicTruncCocone
    (cyclicTruncDiagramMap f) (cyclicMap f) fun p ↦ (cyclicTruncToCyclic_naturality f p).symm

/-- The map induced by a morphism of mixed complexes on the short complexes
`(M, b) ⟶ CC(M) ⟶ CC(M)[2]`. -/
private noncomputable abbrev cyclicShortComplexMap (f : M ⟶ N) :
    M.cyclicShortComplex ⟶ N.cyclicShortComplex where
  τ₁ := f.hom
  τ₂ := cyclicMap f
  τ₃ := HomologicalComplex.restrictionMap (cyclicMap f) _
  comm₁₂ := toCyclic_naturality f
  comm₂₃ := cyclicS_naturality f

/-- **Quasi-isomorphism invariance of cyclic homology, for mixed complexes which vanish in negative
degrees.** In this case no exactness of colimits is needed: cyclic homology is determined by
`b`-homology through Connes' `SBI` sequence, by induction on the degree. -/
theorem quasiIso_cyclicMap_of_isZero (hM : ∀ n < 0, IsZero (M.complex.X n))
    (hN : ∀ n < 0, IsZero (N.complex.X n)) {f : M ⟶ N} (hf : quasiIso C f) :
    QuasiIso (cyclicMap f) := by
  have hf' : QuasiIso (cyclicShortComplexMap f).τ₁ := hf
  have h (k : ℕ) : ∀ n : ℤ, n < k → IsIso (HomologicalComplex.homologyMap (cyclicMap f) n) := by
    induction k with
    | zero =>
      exact fun n hn ↦ ⟨0, (M.isZero_cyclic_homology_of_neg hM hn).eq_of_src _ _,
        (N.isZero_cyclic_homology_of_neg hN hn).eq_of_src _ _⟩
    | succ k ih =>
      intro n hn
      have h₃ (i : ℤ) (hi : i ≤ n + 1) :
          IsIso (HomologicalComplex.homologyMap (cyclicShortComplexMap f).τ₃ i) := by
        have := ih (i - 2) (by push_cast at hn; lia)
        have h := ChainComplex.homologyMap_restrictionMap_restrictionAddHomologyIso_hom (-2)
          (cyclicMap f) i (i - 2) (sub_eq_add_neg i 2).symm
        rw [← Iso.eq_comp_inv] at h
        rw [h]
        infer_instance
      refine HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂ (cyclicShortComplexMap f)
        M.cyclicShortComplex_shortExact N.cyclicShortComplex_shortExact n (fun i hi ↦ ?_)
        inferInstance (h₃ n (by lia)) fun _ _ ↦ inferInstance
      have := h₃ i (by rw [ComplexShape.down_Rel] at hi; lia)
      infer_instance
  rw [quasiIso_iff]
  exact fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 (h (n + 1).toNat n (by lia))

/-- A morphism of mixed complexes inducing a quasi-isomorphism of cyclic complexes is a
quasi-isomorphism: by Connes' `SBI` sequence, `b`-homology is determined by `CC` and its
renumbering `CC[2]`. -/
theorem quasiIso_of_quasiIso_cyclicMap {f : M ⟶ N} (hf : QuasiIso (cyclicMap f)) :
    quasiIso C f := by
  have : QuasiIso (HomologicalComplex.restrictionMap (cyclicMap f)
      (ComplexShape.embeddingDown'Add 1 (-2))) :=
    (HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective _
      (ComplexShape.embeddingDown'Add_f_surjective 1 _) (cyclicMap f)).2 hf
  exact HomologicalComplex.HomologySequence.quasiIso_τ₁ (cyclicShortComplexMap f)
    M.cyclicShortComplex_shortExact N.cyclicShortComplex_shortExact hf this

/-- A morphism of mixed complexes is a quasi-isomorphism if and only if it induces a
quasi-isomorphism of cyclic complexes, in an abelian category with countable coproducts in which
colimits indexed by `ℕ` are exact. -/
theorem quasiIso_cyclicMap_iff [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (f : M ⟶ N) : QuasiIso (cyclicMap f) ↔ quasiIso C f :=
  ⟨quasiIso_of_quasiIso_cyclicMap, quasiIso_cyclicMap⟩

end Abelian

end MixedComplex

end TauCeti
