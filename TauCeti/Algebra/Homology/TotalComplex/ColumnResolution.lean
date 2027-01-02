/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.HomologicalComplex.TriangularDecomposition
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.CategoryTheory.GradedObject.Projection
import TauCeti.Algebra.Homology.DerivedCategory.DegreewiseSplit
import TauCeti.Algebra.Homology.DerivedCategory.Homology.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.TriangularDecomposition
import TauCeti.Algebra.Homology.Split
import TauCeti.Algebra.Homology.TotalComplex.LowestColumn
import TauCeti.Algebra.Homology.CochainComplex.Shift
import TauCeti.CategoryTheory.Shift.CommShift.Square

/-!
# Resolving the columns of a double complex

Let `K` be a double complex in an abelian category with finitely many nonzero columns, in the
positions `-p` for `0 ≤ p < r`, and let `G p ⟶ K.X (-p)` be quasi-isomorphisms with `G p`
K-projective for `p > 0`. Its total is isomorphic in the derived category to a complex with
terms `⨁ p, (G p).X (n + p)` and block triangular differential. Its diagonal blocks are the
differentials of the shifts `(G p)⟦p⟧`, that is `(-1) ^ p` times those of `G p`. The remaining
blocks go from `(G p)⟦p⟧` to `(G q)⟦q⟧` for `q < p`. For `p = q + 1` the block comes from a chain
map `G p ⟶ G q` that represents the horizontal differential of `K` between the two columns.
Its component in degree `n + p` gives the block in degree `n` after transport to degree
`n + 1 + q` in the target. There is no extra sign.

For example, consider a complex in nonpositive degrees of quasi-coherent sheaves on a
separated scheme over a ring, with finitely many nonzero terms and a
finite affine cover. Its Čech double complex `K` has finitely many columns, each computing the
cohomology of one term. If these cohomology modules are projective over the base ring, one can
take `G p` to be the cohomology of the term in position `-p` with zero differential. Choose
the resolution maps by lifting the identity on cohomology along the surjections from cycles,
then composing with the inclusions of cycles. Complexes of projectives with zero differential are
K-projective. `HomologicalComplex₂.exists_triangularDecomposition_of_column_homologyIso` carries out
this construction. In position `0` it only needs the surjections from the cycles onto the
cohomology to split. It writes the terms as coproducts of the cohomology objects and identifies the
blocks between adjacent columns with the maps on cohomology.

## Main results

* `HomologicalComplex₂.exists_triangularDecomposition_of_column_resolutions`:
  a triangular model for the total complex of a double complex with resolved columns.
* `HomologicalComplex₂.exists_triangularDecomposition_of_column_homologyIso`: the same from the
  cohomology of the columns, if it is projective in negative positions and splits off the cycles in
  position `0`, with terms and blocks indexed by column and degree.

The induction adapts the projection invariant and the last-index case split of
`DerivedCategory.exists_triangularDecomposition_of_tower_succ`. As in that proof,
`DerivedCategory.exists_iso_Q_obj_mappingCocone` attaches the next summand.

## References

* I. M. Gelfand, M. M. Kapranov and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 2, Lemmas 5.6 and 5.7 and the
  proof of Theorem 5.5, for the motivating Koszul complex.
-/

public section

open CategoryTheory Limits Pretriangulated HomologicalComplex CochainComplex DerivedCategory

universe w

namespace HomologicalComplex₂

/-- The terms of a complex with a triangular decomposition whose `p`-th piece is the `p`-th shift
of the complex with terms `X (p, j)` and zero differential, if the `X (p, j)` with `p ≥ r` vanish:
the term in degree `n` is the coproduct of the `X (p, j)` over `j - p = n`, with the inclusions and
projections of the decomposition. -/
private theorem exists_mapObjIso_of_triangularDecomposition {C : Type*} [Category* C]
    [Preadditive C] {r : ℕ} (X : GradedObject (ℕ × ℤ) C) [X.HasMap fun i ↦ i.2 - i.1]
    (hX : ∀ p j, r ≤ p → IsZero (X (p, j))) {F : CochainComplex C ℤ}
    (T : F.TriangularDecomposition fun p : Fin r ↦
      (graded (.up ℤ) fun j ↦ X (p, j))⟦((p : ℕ) : ℤ)⟧) :
    ∃ t : ∀ n, F.X n ≅ X.mapObj (fun i ↦ i.2 - i.1) n, ∀ (p : Fin r) (n : ℤ),
      X.ιMapObj (fun i ↦ i.2 - i.1) (p, n + (p : ℕ)) n (by simp) ≫ (t n).inv = T.inc p n ∧
      (t n).hom ≫ X.πMapObj (fun i ↦ i.2 - i.1) (p, n + (p : ℕ)) n (by simp) = T.proj p n := by
  -- In degree `n` the nonzero summands of the regrading are the `X (p, n + p)` with `p < r`.
  have inj (n : ℤ) : Function.Injective fun p : Fin r ↦ ((p : ℕ), n + (p : ℕ)) :=
    fun p q h ↦ Fin.ext (Prod.ext_iff.1 h).1
  have hX' (n : ℤ) (i : ℕ × ℤ) (hi : i.2 - i.1 = n)
      (hi' : i ∉ Set.range fun p : Fin r ↦ ((p : ℕ), n + (p : ℕ))) : IsZero (X i) :=
    hX i.1 i.2 (not_lt.1 fun h ↦ hi' ⟨⟨i.1, h⟩, Prod.ext rfl (by simp; lia)⟩)
  -- The piece `(graded (.up ℤ) fun j ↦ X (p, j))⟦p⟧` has the term `X (p, n + p)` in degree `n` by
  -- definition. So `T.XIso n` and `mapObjIsoBiproduct` have the same biproduct.
  have (n : ℤ) := T.hasBiproduct n
  have (n : ℤ) : HasBiproduct fun p : Fin r ↦ X ((p : ℕ), n + (p : ℕ)) := T.hasBiproduct n
  refine ⟨fun n ↦ T.XIso n ≪≫ (X.mapObjIsoBiproduct (inj n) (fun p ↦ by simp) (hX' n)).symm,
    fun p n ↦ ⟨?_, ?_⟩⟩
  · rw [Iso.trans_inv, Iso.symm_inv,
      X.ιMapObj_mapObjIsoBiproduct_hom_assoc (inj n) (fun p ↦ by simp) (hX' n) p]
    exact T.ι_XIso_inv n p
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      X.mapObjIsoBiproduct_inv_πMapObj (inj n) (fun p ↦ by simp) (hX' n) p]
    exact T.XIso_hom_π n p

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Attaching the lowest column. If `F` represents the total complex of the other columns and `G` is
a K-projective resolution of the lowest column, an extension of the shift of `G` by `F` represents
the total complex. -/
private lemma exists_iso_Q_obj_total (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (.up ℤ))
    [K.HasTotal (.up ℤ)] (b : ℤ) (hK : ∀ p, p < -b → IsZero (K.X p))
    [(K.upperColumns b).HasTotal (.up ℤ)] {F G : CochainComplex C ℤ} [G.IsKProjective]
    (s : G ⟶ K.X (-b)) [QuasiIso s] (e : Q.obj F ≅ Q.obj ((K.upperColumns b).total (.up ℤ))) :
    ∃ (z : G⟦b⟧ ⟶ F⟦(1 : ℤ)⟧) (a : Q.obj (mappingCocone z) ≅ Q.obj (K.total (.up ℤ))),
      Q.map z ≫ (Q.commShiftIso (1 : ℤ)).hom.app F ≫ e.hom⟦(1 : ℤ)⟧' =
          Q.map (s⟦b⟧' ≫ homOfDegreewiseSplit _ (K.lowestColumnSplitting b hK)) ≫
            (Q.commShiftIso (1 : ℤ)).hom.app _ ∧
        a.hom ≫ Q.map (K.totalToColumn b hK) = Q.map (mappingCocone.fst z ≫ s⟦b⟧') := by
  let S := K.lowestColumnShortComplex b hK
  let σ := K.lowestColumnSplitting b hK
  let c : Q.obj (G⟦b⟧) ≅ Q.obj S.X₃ := asIso (Q.map (s⟦b⟧'))
  have hS : Triangle.mk (Q.map S.f) (Q.map S.g ≫ c.inv)
      (c.hom ≫ Q.map (homOfDegreewiseSplit S σ) ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁) ∈
        distTriang _ :=
    isomorphic_distinguished _
      (DerivedCategory.mapTriangle_triangleOfDegreewiseSplit_distinguished S σ) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) c (by simp) (by simp) (by simp))
  obtain ⟨z, a, hz, ha⟩ := exists_iso_Q_obj_mappingCocone e hS
  refine ⟨z, a, hz.trans ?_, ?_⟩
  · simp only [Functor.map_comp, Category.assoc, c, asIso_hom, S, σ, lowestColumnShortComplex]
  · rw [Functor.map_comp, ← ha, Category.assoc, Category.assoc]
    exact congr(a.hom ≫ $(by simp [c, S]))

/-- The induction for `exists_triangularDecomposition_of_column_resolutions`. The chain map
`w` is the projection to the lowest column, which is compared with that of `K`. -/
private theorem exists_triangularDecomposition_of_column_resolutions_succ {r : ℕ}
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ p : ℤ, p < -r → IsZero (K.X p))
    (hK' : ∀ p : ℤ, 0 < p → IsZero (K.X p))
    (G : Fin (r + 1) → CochainComplex C ℤ)
    (hG : ∀ p, 0 < p.val → (G p).IsKProjective)
    (s : ∀ p : Fin (r + 1), G p ⟶ K.X (-((p : ℕ) : ℤ))) [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex C ℤ)
      (T : TriangularDecomposition F fun p : Fin (r + 1) ↦ (G p)⟦((p : ℕ) : ℤ)⟧)
      (e : Q.obj F ≅ Q.obj (K.total (ComplexShape.up ℤ)))
      (w : F ⟶ (G (Fin.last r))⟦(r : ℤ)⟧),
      (∀ n, w.f n = T.proj (Fin.last r) n) ∧
      e.hom ≫ Q.map (K.totalToColumn r hK) = Q.map (w ≫ (s (Fin.last r))⟦(r : ℤ)⟧') ∧
      ∀ p : Fin r, ∃ φ : G p.succ ⟶ G p.castSucc,
        Q.map (φ ≫ s p.castSucc) =
          Q.map (s p.succ ≫ K.d (-((p.succ : ℕ) : ℤ)) (-((p.castSucc : ℕ) : ℤ))) ∧
        ∀ n, T.inc p.succ n ≫ F.d n (n + 1) ≫ T.proj p.castSucc (n + 1) =
          φ.f (n + ((p.succ : ℕ) : ℤ)) ≫ ((G p.castSucc).XIsoOfEq (by simp; lia)).hom := by
  induction r generalizing K with
  | zero =>
    have := K.isIso_totalToColumn_of_isZero_X _ hK (fun p hp ↦ hK' p (by lia))
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    let G' (p : Fin (0 + 1)) := (G p)⟦((p : ℕ) : ℤ)⟧
    let c := asIso (Q.map ((s 0)⟦((0 : ℕ) : ℤ)⟧'))
    exact ⟨_, .single G' 0, c ≪≫ (asIso (Q.map (K.totalToColumn _ hK))).symm, 𝟙 _,
      fun n ↦ (TriangularDecomposition.single_proj_self G' 0 n).symm, by simp [c, G'],
      fun p ↦ p.elim0⟩
  | succ r ih =>
    -- Remove the lowest column. The remaining columns still have finite support.
    let L := K.upperColumns ((r + 1 : ℕ) : ℤ)
    let ι : L ⟶ K := K.upperColumnsι ((r + 1 : ℕ) : ℤ)
    have hL' (i : ℤ) :=
      isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero K (-↑(r + 1 : ℕ) + 1) 0 hK' (i := i)
    have hL (p : ℤ) (hp : p < -r) : IsZero (L.X p) := hL' p (by lia)
    have : L.HasTotal (ComplexShape.up ℤ) := hasTotal_of_isZero_X L (-r) 0
      fun p hp ↦ hL' p (by lia)
    have hι (p : Fin (r + 1)) : IsIso (ι.f (-((p : ℕ) : ℤ))) :=
      K.isIso_ιStupidTrunc_f _ (i := (r - p : ℕ)) (by simp; lia)
    -- Transport each retained resolution along the inverse inclusion and apply induction.
    obtain ⟨F, T, e, w, hw, he, hT⟩ := ih L hL (fun i hp ↦ hL' i (.inr hp)) (fun p ↦ G p.castSucc)
      (fun p hp ↦ hG p.castSucc hp) fun p ↦ s p.castSucc ≫ inv (ι.f (-((p : ℕ) : ℤ)))
    -- Attach the lowest column by a mapping cocone, with its first map as the new projection.
    have := hG (Fin.last (r + 1)) (by simp)
    obtain ⟨z, a, hz, ha⟩ := exists_iso_Q_obj_total K _ hK (s (Fin.last (r + 1))) e
    let G' (p : Fin (r + 2)) := (G p)⟦((p : ℕ) : ℤ)⟧
    refine ⟨mappingCocone z, mappingCocone.triangularDecomposition (G := G') z T, a,
      mappingCocone.fst z, fun n ↦ ?_, ha, fun p ↦ ?_⟩
    · exact (mappingCocone.triangularDecomposition_proj_last (G := G') z T n).symm
    cases p using Fin.lastCases with
    | last =>
      -- Fin.succ_last identifies (Fin.last r).succ with Fin.last (r + 1) definitionally.
      -- Unshift the new block and compare it using the previous final projection w.
      obtain ⟨φ, hφ, hφ'⟩ := exists_shift_map_eq_comp_and_f
        (b' := r) (k := 1) (b := ((r + 1 : ℕ) : ℤ)) (by simp) z w
      have hw' : Q.map (w ≫ (s (Fin.last r).castSucc)⟦(r : ℤ)⟧') =
          e.hom ≫ Q.map (L.totalToColumn r hL ≫ (ι.f (-(r : ℤ)))⟦(r : ℤ)⟧') := by
        rw [Functor.map_comp Q (L.totalToColumn r hL), reassoc_of% he, ← Functor.map_comp,
          Category.assoc, ← Functor.map_comp]
        simp
      refine ⟨φ, Q.map_comp_eq_of_shift_comp (by simp) e.hom hφ
        (K.homOfDegreewiseSplit_comp_shift_totalToColumn _ hK (b' := r) (by simp)) hw' hz,
        fun n ↦ ?_⟩
      refine (mappingCocone.triangularDecomposition_inc_last_d_proj_castSucc (G := G') z T
        (Fin.last r) n).trans ?_
      exact hw (n + 1) ▸ hφ' n
    | cast p =>
      -- The cocone preserves the old blocks. Transport their squares back along ι.
      -- Fin.castSucc_succ identifies the source indices definitionally.
      obtain ⟨φ, hφ, hφ'⟩ := hT p
      have hd : inv (ι.f (-((p.succ : ℕ) : ℤ))) ≫
          L.d (-((p.succ : ℕ) : ℤ)) (-((p.castSucc : ℕ) : ℤ)) ≫ ι.f (-((p.castSucc : ℕ) : ℤ)) =
            K.d (-((p.succ : ℕ) : ℤ)) (-((p.castSucc : ℕ) : ℤ)) := by simp [ι.comm]
      have := congr($hφ ≫ Q.map (ι.f (-((p.castSucc : ℕ) : ℤ))))
      simp only [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hd] at this
      exact ⟨φ, this, fun n ↦ (mappingCocone.triangularDecomposition_inc_castSucc_d_proj_castSucc
        (G := G') z T p.succ p.castSucc n (n + 1)).trans (hφ' n)⟩

/-- **Resolving the columns of a double complex.** Let `K` be a double complex whose columns vanish
outside the positions `-p` for `0 ≤ p < r`, and let `s p : G p ⟶ K.X (-p)` be quasi-isomorphisms
with `G p` K-projective for `p > 0`. Then its total is isomorphic in the derived category to
a complex with block triangular differential and pieces the shifts `(G p)⟦p⟧`. For `p = q + 1` the
block from `(G p)⟦p⟧` to `(G q)⟦q⟧` is given by a chain map `φ : G p ⟶ G q`, which represents the
horizontal differential `K.X (-p) ⟶ K.X (-q)` in the derived category. -/
theorem exists_triangularDecomposition_of_column_resolutions {r : ℕ}
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ p : ℤ, p ≤ -r ∨ 0 < p → IsZero (K.X p))
    (G : Fin r → CochainComplex C ℤ)
    (hG : ∀ p, 0 < p.val → (G p).IsKProjective)
    (s : ∀ p : Fin r, G p ⟶ K.X (-((p : ℕ) : ℤ))) [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex C ℤ)
      (T : TriangularDecomposition F fun p : Fin r ↦ (G p)⟦((p : ℕ) : ℤ)⟧),
      Nonempty (Q.obj F ≅ Q.obj (K.total (ComplexShape.up ℤ))) ∧
      ∀ (p q : Fin r) (h : (p : ℕ) = q + 1), ∃ φ : G p ⟶ G q,
        Q.map (φ ≫ s q) = Q.map (s p ≫ K.d (-((p : ℕ) : ℤ)) (-((q : ℕ) : ℤ))) ∧
        ∀ n, T.inc p n ≫ F.d n (n + 1) ≫ T.proj q (n + 1) =
          φ.f (n + ((p : ℕ) : ℤ)) ≫ ((G q).XIsoOfEq (by lia)).hom := by
  cases r with
  | zero =>
    obtain ⟨F, hF⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
    have hK' (p : ℤ) : IsZero (K.X p) := hK p (by lia)
    have hT : IsZero (K.total (ComplexShape.up ℤ)) :=
      (Functor.map_isZero _ (hK' 0)).of_iso (K.shiftIsoTotalOfIsZero 0 fun p _ ↦ hK' p).symm
    exact ⟨F, .ofIsEmpty hF _, ⟨(Q.map_isZero hF).iso (Q.map_isZero hT)⟩, fun p ↦ p.elim0⟩
  | succ r =>
    obtain ⟨F, T, e, w, -, -, hT⟩ := exists_triangularDecomposition_of_column_resolutions_succ K
      (fun p hp ↦ hK p (by lia)) (fun p hp ↦ hK p (.inr hp)) G hG s
    refine ⟨F, T, ⟨e⟩, fun p q h ↦ ?_⟩
    have hq : q < Fin.last r := by
      simp only [Fin.lt_def, Fin.val_last]
      lia
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hq.ne
    obtain rfl : p = j.succ := Fin.ext h
    exact hT j

/-- **The total complex from the cohomology of the columns.** Let `K` be a double complex in an
abelian category whose columns vanish outside the positions `-p` for `0 ≤ p < r`. Suppose that for
all `p ≥ 0` and `j` the cohomology in degree `j` of the column in position `-p` is isomorphic to
`X (p, j)`, that `X (p, j)` is projective for `0 < p < r`, that the surjections from the cycles of
the column in position `0` onto its cohomology split, and that the coproducts of the `X (p, j)` over
`j - p = n` exist. Then the total complex of `K` is isomorphic in the derived category to a complex
`F` whose term in degree `n` is the coproduct of the `X (p, j)` over `j - p = n`. It has a
triangular decomposition with the same inclusions and projections, in which the piece `p` is the
`p`-th shift of the complex with terms `X (p, j)` and zero differential. The block of its
differential from `(p, j)` to `(q, i)` is zero unless `q < p`, and the block from `(p + 1, j)` to
`(p, j)` is the map on cohomology induced by the horizontal differential of `K`, under the given
isomorphisms. -/
theorem exists_triangularDecomposition_of_column_homologyIso {r : ℕ}
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ p : ℤ, p ≤ -r ∨ 0 < p → IsZero (K.X p))
    (X : GradedObject (ℕ × ℤ) C) [X.HasMap fun i ↦ i.2 - i.1]
    (hX : ∀ i : ℕ × ℤ, 0 < i.1 → i.1 < r → Projective (X i))
    (h₀ : ∀ j, IsSplitEpi ((K.X 0).homologyπ j))
    (e : ∀ (p : ℕ) (j : ℤ), (K.X (-p)).homology j ≅ X (p, j)) :
    ∃ (F : CochainComplex C ℤ)
      (T : TriangularDecomposition F fun p : Fin r ↦
        (graded (.up ℤ) fun j ↦ X (p, j))⟦((p : ℕ) : ℤ)⟧)
      (t : ∀ n, F.X n ≅ X.mapObj (fun i ↦ i.2 - i.1) n),
      Nonempty (Q.obj F ≅ Q.obj (K.total (ComplexShape.up ℤ))) ∧
      (∀ (p : Fin r) (n : ℤ),
        X.ιMapObj (fun i ↦ i.2 - i.1) (p, n + (p : ℕ)) n (by simp) ≫ (t n).inv = T.inc p n ∧
        (t n).hom ≫ X.πMapObj (fun i ↦ i.2 - i.1) (p, n + (p : ℕ)) n (by simp) = T.proj p n) ∧
      (∀ (i i' : ℕ × ℤ) (n m : ℤ) (h : i.2 - i.1 = n) (h' : i'.2 - i'.1 = m), i.1 ≤ i'.1 →
        X.ιMapObj _ i n h ≫ (t n).inv ≫ F.d n m ≫ (t m).hom ≫ X.πMapObj _ i' m h' = 0) ∧
      ∀ (p : ℕ) (j n m : ℤ) (h : j - (p + 1 : ℕ) = n) (h' : j - p = m),
        X.ιMapObj _ (p + 1, j) n h ≫ (t n).inv ≫ F.d n m ≫ (t m).hom ≫ X.πMapObj _ (p, j) m h' =
          (e (p + 1) j).inv ≫ homologyMap (K.d (-(p + 1 : ℕ)) (-p)) j ≫ (e p j).hom := by
  -- `(homologyFunctor _ _ j).obj (K.X (-p))` is `(K.X (-p)).homology j` by definition.
  have hX₀ (p : ℕ) (j : ℤ) (hp : r ≤ p) : IsZero (X (p, j)) :=
    ((HomologicalComplex.homologyFunctor _ _ j).map_isZero (hK (-p) (.inl (by lia)))).of_iso
      (e p j).symm
  have hsplit (p : Fin r) (j : ℤ) : IsSplitEpi ((K.X (-((p : ℕ) : ℤ))).homologyπ j) := by
    obtain hp | hp := Nat.eq_zero_or_pos p
    · rw [show -((p : ℕ) : ℤ) = 0 by simp [hp]]
      exact h₀ j
    · have := hX (p, j) hp p.isLt
      have := Projective.of_iso (e p j).symm this
      infer_instance
  choose s _ hs using fun p : Fin r ↦
    exists_quasiIso_graded_of_homologyIso (K.X (-((p : ℕ) : ℤ))) (e p)
  obtain ⟨F, T, hiso, hT⟩ := K.exists_triangularDecomposition_of_column_resolutions hK _
    (fun p hp ↦ have (j : ℤ) : Projective (X (p, j)) := hX (p, j) hp p.isLt
      inferInstance) s
  -- The term of `(graded (.up ℤ) fun j ↦ X (p, j))⟦p⟧` in degree `n` is `X (p, n + p)` by
  -- definition. So `T.inc p n`, `T.proj p n` and `φ.f (n + p)` below are composed with maps of
  -- the objects `X (p, j)`.
  obtain ⟨t, ht⟩ := exists_mapObjIso_of_triangularDecomposition X hX₀ T
  refine ⟨F, T, t, hiso, ht, fun ⟨p, j⟩ ⟨q, j'⟩ n m h h' hpq ↦ ?_, fun p j n m h h' ↦ ?_⟩
  · by_cases hq : q < r
    · obtain rfl : j = n + p := by lia
      obtain rfl : j' = m + q := by lia
      rw [reassoc_of% (ht ⟨p, hpq.trans_lt hq⟩ n).1, (ht ⟨q, hq⟩ m).2]
      obtain hlt | rfl := hpq.lt_or_eq
      · exact T.inc_d_proj_of_lt hlt n m
      · simp
    · exact (hX₀ q j' (not_lt.1 hq)).eq_of_tgt _ _
  by_cases hp : p + 1 < r
  · obtain ⟨φ, hφ, hφ'⟩ := hT ⟨p + 1, hp⟩ ⟨p, by lia⟩ rfl
    obtain rfl : j = n + (p + 1 : ℕ) := by lia
    obtain rfl : m = n + 1 := by lia
    have hφ₁ : φ.f (n + (p + 1 : ℕ)) ≫ (e p _).inv = (e (p + 1) _).inv ≫
        homologyMap (K.d (-(p + 1 : ℕ)) (-p)) _ := by
      have := homologyMap_eq_of_Q_map_eq hφ (n + (p + 1 : ℕ))
      rw [homologyMap_comp, homologyMap_comp] at this
      rw [← hs ⟨p, by lia⟩, ← hs ⟨p + 1, hp⟩, Category.assoc, ← this,
        XIsoHomologyOfDEqZero_hom_naturality_assoc _ _ (by simp) (by simp) (by simp) (by simp)]
    have hπ (j : ℤ) (hj : n + 1 + p = j) : (t (n + 1)).hom ≫
        X.πMapObj (fun i ↦ i.2 - i.1) (p, j) (n + 1) (by simp; lia) =
          T.proj ⟨p, by lia⟩ (n + 1) ≫
            ((graded (.up ℤ) fun j ↦ X (p, j)).XIsoOfEq hj).hom := by
      subst hj
      simpa using (ht ⟨p, by lia⟩ (n + 1)).2
    rw [← reassoc_of% hφ₁, Iso.inv_hom_id, hπ _ (by lia), reassoc_of% (ht ⟨p + 1, hp⟩ n).1,
      reassoc_of% (hφ' n)]
    simp
  · exact (hX₀ (p + 1) j (not_lt.1 hp)).eq_of_src _ _

end HomologicalComplex₂
