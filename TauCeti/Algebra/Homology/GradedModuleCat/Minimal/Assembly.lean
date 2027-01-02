/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
public import TauCeti.Algebra.Homology.GradedModuleCat.Minimal.TriangularDecomposition
public import TauCeti.Algebra.Homology.TotalComplex.ColumnResolution
import TauCeti.Algebra.Homology.DerivedCategory.Homology.Basic
import TauCeti.Algebra.Homology.DerivedCategory.KProjective.Tower
import TauCeti.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Homology.Split

/-!
# Minimal complexes assembled from extended graded modules

Let `A → B` be a graded algebra map, with `A` commutative and `B` zero in negative degrees. The
criterion `TauCeti.GradedModuleCat.isGradedMinimal_of_extendScalars` for block triangular complexes,
together with the assembly of filtrations in the derived category, gives minimal complexes.

Suppose that a complex of graded `B`-modules has a finite filtration that starts with an acyclic
complex, and that its `p`-th quotient receives a quasi-isomorphism from the complex with zero
differential and terms `B ⊗[A] P p n`. Suppose that these terms are projective for `p > 0`
(`TauCeti.GradedModuleCat.projective_extendScalars_obj` gives this if `P p n` is projective over
`A`). If the modules `P p n` and `P q (n + 1)` have no common degree for `q < p`, the complex is
represented by a minimal complex with terms `⨁ p, B ⊗[A] P p n`. The main case is
`A = B₀`, with every `P p n` projective and concentrated in degree `p`. Then `B ⊗[A] P p n` is a
direct summand of a direct sum of copies of `B` generated in degree `p`.

## Main results

* `TauCeti.GradedModuleCat.exists_isGradedMinimal_of_filtration`: the minimal complex of a finite
  filtration.
* `TauCeti.GradedModuleCat.exists_isGradedMinimal_total`: the minimal complex of a double complex
  whose columns are resolved by extended modules.
* `TauCeti.GradedModuleCat.exists_isGradedMinimal_total_of_homologyIso`: the same from the
  cohomology of the columns, with terms and adjacent blocks indexed by column and degree. Without
  the minimality this holds in every abelian category
  (`HomologicalComplex₂.exists_triangularDecomposition_of_column_homologyIso`).

## References

* I. M. Gelfand, M. M. Kapranov and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 2, Theorem 5.5 and its proof.
-/

public section

noncomputable section

open CategoryTheory Limits Pretriangulated TauCeti TauCeti.GradedModuleCat
open scoped TensorProduct

universe v uk uA uB w

namespace TauCeti.GradedModuleCat

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

/-- The case of `isGradedMinimal_of_extendScalars` for cochain complexes whose pieces have zero
differential. -/
private theorem isGradedMinimal_of_extendScalars_of_d_eq_zero (hℬ : ∀ i < 0, ℬ i = ⊥)
    {J : Type*} [Fintype J] [LT J] [Std.Trichotomous ((· < ·) : J → J → Prop)]
    {F : CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ}
    {G : J → CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ} (D : F.TriangularDecomposition G)
    (hG : ∀ p i j, (G p).d i j = 0) (P : J → ℤ → GradedModuleCat.{v} 𝒜)
    (e : ∀ p n, (G p).X n ≅ (extendScalars hf).obj (P p n))
    (hP : ∀ p q, q < p → ∀ n d,
      (P p n).grading.piece d = ⊥ ∨ (P q (n + 1)).grading.piece d = ⊥) :
    F.IsGradedMinimal := by
  refine isGradedMinimal_of_extendScalars hf hℬ D
    (fun p ↦ HomologicalComplex.isGradedMinimal_of_d_eq_zero (hG p)) P e
    fun p q hpq i j hij d ↦ ?_
  obtain rfl : i + 1 = j := by simpa using hij
  exact hP p q hpq i d

/-- **Assembly of a minimal complex from a filtration.** Let `B` vanish in negative degrees, and let
`Φ 0 ⟶ ⋯ ⟶ Φ r` be complexes of graded `B`-modules with `Φ 0` acyclic and short exact sequences
`0 ⟶ Φ p ⟶ Φ (p + 1) ⟶ S p ⟶ 0`. Suppose that `S p` receives a quasi-isomorphism from a complex
with zero differential and terms `B ⊗[A] P p n`. Suppose also that the `B ⊗[A] P p n` with `p > 0`
are projective, and that `P p n` and `P q (n + 1)` have no common degree for `q < p`. Then
`Φ r` is isomorphic in the derived category to a minimal complex with terms `⨁ p, B ⊗[A] P p n` and
block triangular differential. The blocks from the piece `p + 1` to the piece `p` are the components
of a chain map that represents the connecting map `S (p + 1) ⟶ (S p)⟦1⟧` of the filtration. -/
theorem exists_isGradedMinimal_of_filtration
    [HasDerivedCategory.{w} (GradedModuleCat.{max uB v} ℬ)] (hℬ : ∀ i < 0, ℬ i = ⊥) {r : ℕ}
    (Φ : Fin (r + 1) → CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ)
    (hΦ : IsZero (DerivedCategory.Q.obj (Φ 0)))
    {S : Fin r → CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ}
    {i : ∀ p, Φ p.castSucc ⟶ Φ p.succ} {π : ∀ p, Φ p.succ ⟶ S p} {w : ∀ p, i p ≫ π p = 0}
    (hS : ∀ p, (ShortComplex.mk (i p) (π p) (w p)).ShortExact)
    (P : Fin r → ℤ → GradedModuleCat.{v} 𝒜)
    (hproj : ∀ p : Fin r, 0 < p.val → ∀ n, Projective ((extendScalars hf).obj (P p n)))
    (hP : ∀ p q, q < p → ∀ n d,
      (P p n).grading.piece d = ⊥ ∨ (P q (n + 1)).grading.piece d = ⊥)
    (s : ∀ p, HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P p n)) ⟶ S p)
    [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ)
      (T : F.TriangularDecomposition fun p ↦
        HomologicalComplex.graded (.up ℤ) fun n ↦ (extendScalars hf).obj (P p n)),
      F.IsGradedMinimal ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj (Φ (Fin.last r))) ∧
      ∀ (p : Fin r) (hp : p.val + 1 < r), let q : Fin r := ⟨p.val + 1, hp⟩
        ∃ δ : HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P q n)) ⟶
            (HomologicalComplex.graded (.up ℤ) fun n ↦ (extendScalars hf).obj (P p n))⟦(1 : ℤ)⟧,
          (∀ n, T.inc q n ≫ F.d n (n + 1) ≫ T.proj p (n + 1) =
            δ.f n ≫ (CochainComplex.shiftFunctorObjXIso _ 1 n (n + 1) rfl).hom) ∧
          DerivedCategory.Q.map δ ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app _ ≫
              (DerivedCategory.Q.map (s p))⟦(1 : ℤ)⟧' =
            DerivedCategory.Q.map (s q) ≫ (DerivedCategory.triangleOfSES (hS q)).mor₃ ≫
              (DerivedCategory.Q.map (π p))⟦(1 : ℤ)⟧' := by
  obtain ⟨F, T, e, hT⟩ := DerivedCategory.exists_triangularDecomposition_of_filtration Φ hΦ hS _
    (fun p hp ↦ have := hproj p hp; inferInstance) s
  -- The term of `graded (.up ℤ) X` in degree `n` is `X n` by definition.
  exact ⟨F, T, isGradedMinimal_of_extendScalars_of_d_eq_zero hf hℬ T (fun p i j ↦ by simp) P
    (fun p n ↦ Iso.refl _) hP, e, hT⟩

/-- **A minimal complex from the columns of a double complex.** Let `B` vanish in negative degrees,
and let `K` be a double complex of graded `B`-modules whose columns vanish outside the positions
`-p` for `0 ≤ p < r`. Suppose that the column in position `-p` receives a quasi-isomorphism from a
complex with zero differential and terms `B ⊗[A] P p n`. Suppose also that the `B ⊗[A] P p n` with
`p > 0` are projective, and that `P p (n + p)` and `P q (n + 1 + q)` have no common degree for
`q < p`. Then the total complex of `K` is isomorphic in the derived category to a minimal complex
with terms `⨁ p, B ⊗[A] P p (n + p)` and block triangular differential. For `p = q + 1` the block
from the `p`-th to the `q`-th piece is the map induced by the horizontal differential
`K.X (-p) ⟶ K.X (-q)` on cohomology. -/
theorem exists_isGradedMinimal_total [HasDerivedCategory.{w} (GradedModuleCat.{max uB v} ℬ)]
    (hℬ : ∀ i < 0, ℬ i = ⊥) {r : ℕ}
    (K : HomologicalComplex₂ (GradedModuleCat.{max uB v} ℬ) (.up ℤ) (.up ℤ))
    (hK : ∀ p : ℤ, p ≤ -r ∨ 0 < p → IsZero (K.X p)) (P : Fin r → ℤ → GradedModuleCat.{v} 𝒜)
    (hproj : ∀ p : Fin r, 0 < p.val → ∀ n, Projective ((extendScalars hf).obj (P p n)))
    (hP : ∀ p q : Fin r, q < p → ∀ (n d : ℤ), (P p (n + (p : ℕ))).grading.piece d = ⊥ ∨
      (P q (n + 1 + (q : ℕ))).grading.piece d = ⊥)
    (s : ∀ p : Fin r, HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P p n)) ⟶
      K.X (-((p : ℕ) : ℤ))) [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ)
      (T : F.TriangularDecomposition fun p : Fin r ↦ (HomologicalComplex.graded (.up ℤ)
        fun n ↦ (extendScalars hf).obj (P p n))⟦((p : ℕ) : ℤ)⟧),
      F.IsGradedMinimal ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj (K.total (.up ℤ))) ∧
      ∀ (p q : Fin r) (h : (p : ℕ) = q + 1),
        ∃ φ : HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P p n)) ⟶
            HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P q n)),
          (∀ m, HomologicalComplex.homologyMap φ m ≫ HomologicalComplex.homologyMap (s q) m =
            HomologicalComplex.homologyMap (s p) m ≫ HomologicalComplex.homologyMap
              (K.d (-((p : ℕ) : ℤ)) (-((q : ℕ) : ℤ))) m) ∧
          ∀ n, T.inc p n ≫ F.d n (n + 1) ≫ T.proj q (n + 1) = φ.f (n + ((p : ℕ) : ℤ)) ≫
            (HomologicalComplex.XIsoOfEq _ (by lia)).hom := by
  obtain ⟨F, T, e, hT⟩ := K.exists_triangularDecomposition_of_column_resolutions hK _
    (fun p hp ↦ have := hproj p hp; inferInstance) s
  -- The term of `(graded (.up ℤ) X)⟦p⟧` in degree `n` is `X (n + p)` by definition.
  refine ⟨F, T, isGradedMinimal_of_extendScalars_of_d_eq_zero hf hℬ T (fun p i j ↦ by simp)
    (fun p n ↦ P p (n + (p : ℕ))) (fun p n ↦ Iso.refl _) hP, e, fun p q h ↦ ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := hT p q h
  refine ⟨φ, fun m ↦ ?_, hφ'⟩
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    DerivedCategory.homologyMap_eq_of_Q_map_eq hφ]

/-- **A minimal complex from the cohomology of the columns.** Let `B` vanish in negative degrees,
and let `K` be a double complex of graded `B`-modules whose columns vanish outside the positions
`-p` for `0 ≤ p < r`. Suppose that for all `p ≥ 0` and `j` the cohomology in degree `j` of the
column in position `-p` is isomorphic to `B ⊗[A] P (p, j)`. Suppose also, for `p < r`, that
`B ⊗[A] P (p, j)` is projective, and that `P (p, j)` and `P (q, i)` have no common degree if
`q < p` and `i - q = j - p + 1`, that is, if the two lie in consecutive cohomological degrees. Then
the total complex of `K` is isomorphic in the derived category to a minimal complex of projective
graded modules whose term in degree `n` is the coproduct of the `B ⊗[A] P (p, j)` over `j - p = n`.
The block of its differential from `(p, j)` to `(q, i)` is zero unless `q < p`, and the block from
`(p + 1, j)` to `(p, j)` is the map on cohomology induced by the horizontal differential of `K`,
under the given isomorphisms. -/
theorem exists_isGradedMinimal_total_of_homologyIso
    [HasDerivedCategory.{w} (GradedModuleCat.{max uB v} ℬ)] (hℬ : ∀ i < 0, ℬ i = ⊥) {r : ℕ}
    (K : HomologicalComplex₂ (GradedModuleCat.{max uB v} ℬ) (.up ℤ) (.up ℤ))
    (hK : ∀ p : ℤ, p ≤ -r ∨ 0 < p → IsZero (K.X p)) (P : ℕ × ℤ → GradedModuleCat.{v} 𝒜)
    (hproj : ∀ i : ℕ × ℤ, i.1 < r → Projective ((extendScalars hf).obj (P i)))
    (hP : ∀ i i' : ℕ × ℤ, i.1 < r → i'.1 < i.1 → i'.2 - i'.1 = i.2 - i.1 + 1 → ∀ d,
      (P i).grading.piece d = ⊥ ∨ (P i').grading.piece d = ⊥)
    (e : ∀ (p : ℕ) (j : ℤ), (K.X (-p)).homology j ≅ (extendScalars hf).obj (P (p, j))) :
    ∃ (F : CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ)
      (t : ∀ n, F.X n ≅
        GradedObject.mapObj (fun i ↦ (extendScalars hf).obj (P i)) (fun i ↦ i.2 - i.1) n),
      F.IsGradedMinimal ∧ (∀ n, Projective (F.X n)) ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj (K.total (.up ℤ))) ∧
      (∀ (i i' : ℕ × ℤ) (n m : ℤ) (h : i.2 - i.1 = n) (h' : i'.2 - i'.1 = m), i.1 ≤ i'.1 →
        GradedObject.ιMapObj (fun i ↦ (extendScalars hf).obj (P i)) _ i n h ≫
          (t n).inv ≫ F.d n m ≫ (t m).hom ≫ GradedObject.πMapObj _ _ i' m h' = 0) ∧
      ∀ (p : ℕ) (j n m : ℤ) (h : j - (p + 1 : ℕ) = n) (h' : j - p = m),
        GradedObject.ιMapObj (fun i ↦ (extendScalars hf).obj (P i)) _ (p + 1, j) n h ≫
          (t n).inv ≫ F.d n m ≫ (t m).hom ≫ GradedObject.πMapObj _ _ (p, j) m h' =
        (e (p + 1) j).inv ≫ HomologicalComplex.homologyMap (K.d (-(p + 1 : ℕ)) (-p)) j ≫
          (e p j).hom := by
  have h₀ (j : ℤ) : IsSplitEpi ((K.X 0).homologyπ j) := by
    have : Projective ((K.X 0).homology j) := by
      obtain rfl | hr := Nat.eq_zero_or_pos r
      · -- `(homologyFunctor _ _ j).obj (K.X 0)` is `(K.X 0).homology j` by definition.
        exact ((HomologicalComplex.homologyFunctor _ _ j).map_isZero (hK 0 (by simp))).projective
      · -- `-((0 : ℕ) : ℤ)` is `0` by definition, so `e 0 j` is about `K.X 0`.
        exact .of_iso (e 0 j).symm (hproj (0, j) hr)
    infer_instance
  obtain ⟨F, T, t, hiso, -, hzero, hadj⟩ :=
    K.exists_triangularDecomposition_of_column_homologyIso hK
      (fun i ↦ (extendScalars hf).obj (P i)) (fun i _ ↦ hproj i) h₀ e
  -- The term of `(graded (.up ℤ) X)⟦p⟧` in degree `n` is `X (n + p)` by definition, also below.
  refine ⟨F, t, isGradedMinimal_of_extendScalars_of_d_eq_zero hf hℬ T (fun p i j ↦ by simp)
    (fun p n ↦ P (p, n + (p : ℕ))) (fun p n ↦ Iso.refl _)
    fun p q hpq n ↦ hP (p, n + (p : ℕ)) (q, n + 1 + (q : ℕ)) p.isLt hpq (by simp),
    fun n ↦ ?_, hiso, hzero, hadj⟩
  have (p : Fin r) : Projective (((HomologicalComplex.graded (.up ℤ) fun j ↦
      (extendScalars hf).obj (P (p, j)))⟦((p : ℕ) : ℤ)⟧).X n) := hproj (p, n + (p : ℕ)) p.isLt
  exact T.projective_X n

end TauCeti.GradedModuleCat
