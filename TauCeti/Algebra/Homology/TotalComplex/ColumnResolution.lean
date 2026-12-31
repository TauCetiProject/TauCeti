/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.HomologicalComplex.TriangularDecomposition
import TauCeti.Algebra.Homology.DerivedCategory.DegreewiseSplit
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.TriangularDecomposition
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
then composing with the inclusions of cycles. These complexes are K-projective since the
cohomology vanishes above the length of the cover.

## Main results

* `HomologicalComplex₂.exists_triangularDecomposition_of_column_resolutions`:
  a triangular model for the total complex of a double complex with resolved columns.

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

end HomologicalComplex₂
