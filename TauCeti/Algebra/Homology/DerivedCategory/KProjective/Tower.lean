/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.TriangularDecomposition
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-!
# Towers in the derived category with K-projective pieces after the first

Let `0 = Y 0 ⟶ Y 1 ⟶ ⋯ ⟶ Y r` be a tower in the derived category of an abelian category, with
distinguished triangles `Y p ⟶ Y (p + 1) ⟶ G p ⟶ (Y p)⟦1⟧` where `G p` is K-projective for
`p > 0`, for instance a bounded above complex of projective objects. Then `Y r` is represented by a
complex `F` with terms `⨁ p, (G p).X n`. The differential of `F` is block triangular. Its diagonal
blocks are the differentials of the `G p`, and it has no block from `G p` to `G q` for `p < q`. A
finite filtration by subcomplexes starting at an acyclic complex gives such a tower when we
choose quasi-isomorphisms from these `G p` to the successive quotients.

Under the degreewise shift identifications, the blocks from `G (p + 1)` to `G p` are the components
of a chain map `G (p + 1) ⟶ (G p)⟦1⟧`. Its image in the derived category, after identifying shifts,
is the composite `G (p + 1) ⟶ (Y (p + 1))⟦1⟧ ⟶ (G p)⟦1⟧` from the triangles. The theorem makes
no claim about blocks that lower the index by more than one.

## Main results

* `DerivedCategory.exists_triangularDecomposition_of_tower`: the complex `F` and its triangular
  decomposition.
* `DerivedCategory.exists_triangularDecomposition_of_tower_succ`: the same for a nonempty tower,
  with the description of the blocks between consecutive pieces.
* `DerivedCategory.exists_triangularDecomposition_of_filtration`: the case of a finite filtration of
  a complex starting at an acyclic complex, with `G p` K-projective for `p > 0`.

## References

* I. M. Gelfand, M. M. Kapranov and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 2, Lemmas 5.6 and 5.7 and the proof of
  Theorem 5.5. There the successive cones assemble the strands of a Koszul complex over ℂ.
  Here K-projectivity supplies the chain maps for the successive extensions.
-/

public section

open CategoryTheory Limits Pretriangulated HomologicalComplex CochainComplex

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Assembly of a nonempty tower.** For a tower of distinguished triangles starting at zero
with K-projective pieces after the first, the last projection represents the second map in the
last triangle. Under the degreewise shift identifications, the blocks between consecutive
pieces are the components of a chain map to the shifted preceding piece. This map represents
the connecting map followed by the shifted projection. -/
theorem exists_triangularDecomposition_of_tower_succ {r : ℕ} (Y : Fin (r + 2) → DerivedCategory C)
    (hY : IsZero (Y 0)) (G : Fin (r + 1) → CochainComplex C ℤ)
    (hG : ∀ p, 0 < p.val → (G p).IsKProjective)
    (f : ∀ p, Y p.castSucc ⟶ Y p.succ) (g : ∀ p, Y p.succ ⟶ Q.obj (G p))
    (h : ∀ p, Q.obj (G p) ⟶ (Y p.castSucc)⟦(1 : ℤ)⟧)
    (hT : ∀ p, Triangle.mk (f p) (g p) (h p) ∈ distTriang _) :
    ∃ (F : CochainComplex C ℤ) (D : TriangularDecomposition F G)
      (e : Q.obj F ≅ Y (Fin.last (r + 1))) (w : F ⟶ G (Fin.last r)),
      (∀ n, w.f n = D.proj (Fin.last r) n) ∧ e.hom ≫ g (Fin.last r) = Q.map w ∧
      ∀ p : Fin r, ∃ δ : G p.succ ⟶ (G p.castSucc)⟦(1 : ℤ)⟧,
        (∀ n, D.inc p.succ n ≫ F.d n (n + 1) ≫ D.proj p.castSucc (n + 1) =
          δ.f n ≫ ((G p.castSucc).shiftFunctorObjXIso 1 n (n + 1) rfl).hom) ∧
        Q.map δ ≫ (Q.commShiftIso (1 : ℤ)).hom.app (G p.castSucc) =
          h p.succ ≫ (g p.castSucc)⟦(1 : ℤ)⟧' := by
  induction r with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have : IsIso (g 0) := (Triangle.isZero₁_iff_isIso₂ _ (hT 0)).1 hY
    exact ⟨G 0, .single G 0, (asIso (g 0)).symm, 𝟙 _,
      fun n ↦ (TriangularDecomposition.single_proj_self G 0 n).symm, by simp, fun p ↦ p.elim0⟩
  | succ r ih =>
    -- Restrict to the prefix. By Fin.castSucc_succ the restricted arrows already have
    -- the required endpoints. This equality is definitional, also in the cast case below.
    obtain ⟨F, D, a, w, hw, haw, hD⟩ := ih (fun p ↦ Y p.castSucc) hY (fun p ↦ G p.castSucc)
      (fun p hp ↦ hG p.castSucc hp) (fun p ↦ f p.castSucc)
      (fun p ↦ g p.castSucc) (fun p ↦ h p.castSucc) fun p ↦ hT p.castSucc
    have : (G (Fin.last (r + 1))).IsKProjective := hG _ (Nat.succ_pos r)
    obtain ⟨z, e, hz, he⟩ := exists_iso_Q_obj_mappingCocone a (hT (Fin.last (r + 1)))
    refine ⟨mappingCocone z, mappingCocone.triangularDecomposition z D, e, mappingCocone.fst z,
      fun n ↦ ?_, he, fun p ↦ ?_⟩
    · exact (mappingCocone.triangularDecomposition_proj_last z D n).symm
    · cases p using Fin.lastCases with
      | last =>
        refine ⟨z ≫ w⟦(1 : ℤ)⟧', fun n ↦ ?_, ?_⟩
        · refine (mappingCocone.triangularDecomposition_inc_last_d_proj_castSucc z D _ n).trans ?_
          rw [← hw]
          simp [shiftFunctorObjXIso, shiftFunctor_map_f']
        · rw [Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality]
          rw [← haw, Functor.map_comp, reassoc_of% hz]
          -- Fin.succ_last identifies the two indices definitionally.
          rfl
      | cast p =>
        obtain ⟨δ, hδ, hδ'⟩ := hD p
        exact ⟨δ, fun n ↦ (mappingCocone.triangularDecomposition_inc_castSucc_d_proj_castSucc
          z D p.succ p.castSucc n (n + 1)).trans (hδ n), hδ'⟩

/-- **Assembly of a tower.** Let `Y 0 ⟶ ⋯ ⟶ Y r` be a tower in the derived category with `Y 0` zero
and distinguished triangles `Y p ⟶ Y (p + 1) ⟶ G p ⟶ (Y p)⟦1⟧`, where `G p` is K-projective
for `p > 0`. Then `Y r` is represented by a complex with terms `⨁ p, (G p).X n` and block triangular
differential, with the differentials of the `G p` on the diagonal. -/
theorem exists_triangularDecomposition_of_tower {r : ℕ} (Y : Fin (r + 1) → DerivedCategory C)
    (hY : IsZero (Y 0)) (G : Fin r → CochainComplex C ℤ)
    (hG : ∀ p, 0 < p.val → (G p).IsKProjective)
    (f : ∀ p, Y p.castSucc ⟶ Y p.succ) (g : ∀ p, Y p.succ ⟶ Q.obj (G p))
    (h : ∀ p, Q.obj (G p) ⟶ (Y p.castSucc)⟦(1 : ℤ)⟧)
    (hT : ∀ p, Triangle.mk (f p) (g p) (h p) ∈ distTriang _) :
    ∃ F : CochainComplex C ℤ,
      Nonempty (TriangularDecomposition F G) ∧ Nonempty (Q.obj F ≅ Y (Fin.last r)) := by
  cases r with
  | zero =>
    obtain ⟨F, hF⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
    exact ⟨F, ⟨.ofIsEmpty hF G⟩, ⟨(Q.map_isZero hF).iso hY⟩⟩
  | succ r =>
    obtain ⟨F, D, e, -⟩ := exists_triangularDecomposition_of_tower_succ Y hY G hG f g h hT
    exact ⟨F, ⟨D⟩, ⟨e⟩⟩

/-- **Assembly of a finite filtration.** Let `Φ 0 ⟶ ⋯ ⟶ Φ r` be cochain complexes with `Φ 0` acyclic
and short exact sequences `0 ⟶ Φ p ⟶ Φ (p + 1) ⟶ S p ⟶ 0`. Let `s p : G p ⟶ S p` be
quasi-isomorphisms with `G p` K-projective for `p > 0`. Then `Φ r` is isomorphic in the derived
category to a complex with terms `⨁ p, (G p).X n` and block triangular differential, with the
differentials of the `G p` on the diagonal. Under the degreewise shift identifications, the
blocks from `G (p + 1)` to `G p` are the components of a chain map `G (p + 1) ⟶ (G p)⟦1⟧`.
Under the given quasi-isomorphisms, this map represents
the connecting map `S (p + 1) ⟶ (Φ (p + 1))⟦1⟧` followed by the shifted quotient projection
`(Φ (p + 1))⟦1⟧ ⟶ (S p)⟦1⟧`. -/
theorem exists_triangularDecomposition_of_filtration {r : ℕ} (Φ : Fin (r + 1) → CochainComplex C ℤ)
    (hΦ : IsZero (Q.obj (Φ 0))) {S : Fin r → CochainComplex C ℤ} {i : ∀ p, Φ p.castSucc ⟶ Φ p.succ}
    {π : ∀ p, Φ p.succ ⟶ S p} {w : ∀ p, i p ≫ π p = 0}
    (hS : ∀ p, (ShortComplex.mk (i p) (π p) (w p)).ShortExact)
    (G : Fin r → CochainComplex C ℤ)
    (hG : ∀ p, 0 < p.val → (G p).IsKProjective) (s : ∀ p, G p ⟶ S p)
    [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex C ℤ) (D : TriangularDecomposition F G),
      Nonempty (Q.obj F ≅ Q.obj (Φ (Fin.last r))) ∧
      ∀ (p : Fin r) (hp : p.val + 1 < r), let q : Fin r := ⟨p.val + 1, hp⟩
        ∃ δ : G q ⟶ (G p)⟦(1 : ℤ)⟧,
          (∀ n, D.inc q n ≫ F.d n (n + 1) ≫ D.proj p (n + 1) =
            δ.f n ≫ ((G p).shiftFunctorObjXIso 1 n (n + 1) rfl).hom) ∧
          Q.map δ ≫ (Q.commShiftIso (1 : ℤ)).hom.app (G p) ≫ (Q.map (s p))⟦(1 : ℤ)⟧' =
            Q.map (s q) ≫ (triangleOfSES (hS q)).mor₃ ≫ (Q.map (π p))⟦(1 : ℤ)⟧' := by
  cases r with
  | zero =>
    obtain ⟨F, hF⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
    exact ⟨F, .ofIsEmpty hF G, ⟨(Q.map_isZero hF).iso hΦ⟩, fun p ↦ p.elim0⟩
  | succ r =>
    let e (p : Fin (r + 1)) : Q.obj (G p) ≅ Q.obj (S p) := asIso (Q.map (s p))
    have hT (p : Fin (r + 1)) : Triangle.mk (Q.map (i p)) (Q.map (π p) ≫ (e p).inv)
        ((e p).hom ≫ (triangleOfSES (hS p)).mor₃) ∈ distTriang _ := by
      simpa using distinguished_mk_of_iso (triangleOfSES_distinguished (hS p))
        (Iso.refl _) (Iso.refl _) (e p).symm
    obtain ⟨F, D, a, -, -, -, hD⟩ := exists_triangularDecomposition_of_tower_succ
      (fun p ↦ Q.obj (Φ p)) hΦ G hG _ _ _ hT
    refine ⟨F, D, ⟨a⟩, fun p hp ↦ ?_⟩
    -- The inequality places p in the prefix, with j.succ the specified successor q.
    have h : p < Fin.last r := Nat.lt_of_succ_lt_succ hp
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h.ne
    obtain ⟨δ, hδ, hδ'⟩ := hD j
    refine ⟨δ, hδ, ?_⟩
    simpa [e, Fin.succ, ← Functor.map_comp] using congr($hδ' ≫ (Q.map (s j.castSucc))⟦(1 : ℤ)⟧')

end DerivedCategory
