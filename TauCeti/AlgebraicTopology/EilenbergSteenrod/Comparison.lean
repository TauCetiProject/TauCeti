/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.EilenbergSteenrod
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Topology.Category.TopCat.Limits.Products
import TauCeti.AlgebraicTopology.Cellular.SkeletonNeighborhood
import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Ball.Radial.Annulus
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.Topology.Category.TopPair.Excisive
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.CWComplex.Classical.OpenCells
import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood

/-!
# Comparing homology pretheories on pairs, spheres, and finite-dimensional CW complexes

Let `f : H ⟶ K` be a morphism of homology pretheories valued in an abelian category, both with
exact pair sequences. The five lemma transfers isomorphisms between absolute and relative groups
in a pair `(X, A)` (`TopPair.HomologyPretheory.Hom.isIso_homₚ_app`,
`TopPair.HomologyPretheory.Hom.isIso_homₚ_app_of_forall`,
`TopPair.HomologyPretheory.Hom.isIso_hom_fst_app`,
`TopPair.HomologyPretheory.Hom.isIso_hom_fst_app_of_forall`), with no dimension axiom.

Adding homotopy invariance, excision, and additivity yields comparison along homotopy equivalences,
excisive maps, and coproducts (including the empty space). If the complex shape assigns a
predecessor degree to every index (as `ComplexShape.down ℤ` does), then `f` is an isomorphism on a
space whenever it is an isomorphism on two subsets whose interiors cover the space and on their
intersection (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_interior_union_interior_eq_univ`).
If in addition `f` is an isomorphism on a point in every degree, then `f` is an isomorphism on:

* every finite-dimensional Euclidean or normed sphere
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_sphere`), by induction on dimension using the
  open cover by the complements of two antipodal poles;
* every skeleton of a Hausdorff relative CW complex on whose base `f` is an isomorphism
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_skeletonObj`), by induction on dimension using
  the open cover by the open skeletal neighbourhood and the union of the open cells;
* every finite-dimensional Hausdorff relative CW complex over such a base
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_relCWComplex_finiteDimensional`), every
  relative CW pair `(S, E)` with finite-dimensional ambient complex `S`
  (`TopPair.HomologyPretheory.Hom.isIso_homₚ_app_of_relCWComplex_finiteDimensional`), every
  finite-dimensional Hausdorff CW complex
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_cwComplex_finiteDimensional`), and every CW pair
  with finite-dimensional ambient complex
  (`TopPair.HomologyPretheory.Hom.isIso_homₚ_app_of_cwComplex_finiteDimensional`).

## References

* A. Hatcher, *Algebraic Topology*, Proposition 3.17, for the cohomological comparison
  theorem on CW complexes and pairs.
* Mathlib's five lemma, `CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono`.
-/

public section

open CategoryTheory ComposableArrows Limits Metric
open scoped ZeroObject

universe u

namespace TopPair.HomologyPretheory

/-! ### Five-lemma comparison on pairs -/

section PairComparison

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι} {H K : HomologyPretheory.{u} C c}
  [H.HasPairSequence] [K.HasPairSequence]

/-- For degrees `i` and `j` with `c.Rel i j`, a morphism of homology pretheories with exact
pair sequences in an abelian category induces an isomorphism on `Hᵢ(X, A)` if it induces
isomorphisms on `Hᵢ(X)` and `Hⱼ(A)`, an epimorphism on `Hᵢ(A)` and a monomorphism on `Hⱼ(X)`. -/
theorem Hom.isIso_homₚ_app (f : H ⟶ K) (P : TopPair.{u})
    (i j : ι) (hij : c.Rel i j)
    [h₀ : Epi ((f.hom i).app P.snd)] [h₁ : IsIso ((f.hom i).app P.fst)]
    [h₃ : IsIso ((f.hom j).app P.snd)] [h₄ : Mono ((f.hom j).app P.fst)] :
    IsIso ((f.homₚ i).app P) := by
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (H.exact_pair_sequence P i j hij) (K.exact_pair_sequence P i j hij)
    (homMk₄ ((f.hom i).app P.snd) ((f.hom i).app P.fst) ((f.homₚ i).app P)
      ((f.hom j).app P.snd) ((f.hom j).app P.fst)
      ((f.hom i).naturality P.map) (Hom.hFstToHₚ_comm H f i P)
      (f.w_app i j P) ((f.hom j).naturality P.map))
  simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
    homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
  exact h h₀ h₁ h₃ h₄

/-- If a morphism of homology pretheories with exact pair sequences induces isomorphisms on `P.fst`
and `P.snd` in every degree, then it induces an isomorphism on `P` in every degree. -/
theorem Hom.isIso_homₚ_app_of_forall (f : H ⟶ K) (P : TopPair.{u})
    (hX : ∀ i, IsIso ((f.hom i).app P.fst)) (hA : ∀ i, IsIso ((f.hom i).app P.snd)) (i : ι) :
    IsIso ((f.homₚ i).app P) := by
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    have := hA i; have := hX i; have := hA j; have := hX j
    exact f.isIso_homₚ_app P i j hij
  · push Not at hi
    have hEpiH := H.epi_hFstToHₚ_of_not_rel i hi P
    have hEpiK := K.epi_hFstToHₚ_of_not_rel i hi P
    have h := Abelian.isIso_of_epi_of_isIso (H.exact_fst P i) (K.exact_fst P i)
      (φ := homMk₂ ((f.hom i).app P.snd) ((f.hom i).app P.fst) ((f.homₚ i).app P)
        ((f.hom i).naturality P.map) (Hom.hFstToHₚ_comm H f i P))
    simp only [app', Fin.mk_zero, Fin.mk_one, homMk₂_app_zero, homMk₂_app_one] at h
    have := hA i; have := hX i
    exact h hEpiH hEpiK inferInstance inferInstance

private lemma Hom.isIso_hom_fst_app_of_exact (f : H ⟶ K) (P : TopPair.{u})
    (j i : ι) (hji : c.Rel j i) {A B : C} (u : (H.Hₚ i).obj P ⟶ A) (v : (K.Hₚ i).obj P ⟶ B)
    (w : A ⟶ B) (hH : (mk₂ (H.hFstToHₚ i P) u).Exact) (hK : (mk₂ (K.hFstToHₚ i P) v).Exact)
    (hw : u ≫ w = (f.homₚ i).app P ≫ v)
    [h₀ : Epi ((f.homₚ j).app P)] [h₁ : IsIso ((f.hom i).app P.snd)]
    [h₃ : IsIso ((f.homₚ i).app P)] [h₄ : Mono w] :
    IsIso ((f.hom i).app P.fst) := by
  have hEx (M : HomologyPretheory.{u} C c) [M.HasPairSequence] {E : C}
      (m : (M.Hₚ i).obj P ⟶ E) (hm : (mk₂ (M.hFstToHₚ i P) m).Exact) :
      (mk₄ ((M.δ j i).app P) ((M.H i).map P.map) (M.hFstToHₚ i P) m).Exact :=
    exact_of_δ₀ (M.exact_snd P j i hji)
      (exact_of_δ₀ (M.exact_fst P i) (by exact hm))
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hEx H u hH) (hEx K v hK)
    (homMk₄ ((f.homₚ j).app P) ((f.hom i).app P.snd) ((f.hom i).app P.fst)
      ((f.homₚ i).app P) w
      (f.w_app j i P) ((f.hom i).naturality P.map)
      (Hom.hFstToHₚ_comm H f i P) hw)
  simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
    homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
  exact h h₀ h₁ h₃ h₄

/-- For degrees `j, i, k` with `c.Rel j i` and `c.Rel i k`, a morphism of homology pretheories with
exact pair sequences in an abelian category induces an isomorphism on `Hᵢ(X)` if it induces
isomorphisms on `Hᵢ(A)` and `Hᵢ(X, A)`, an epimorphism on `Hⱼ(X, A)` and a monomorphism on
`Hₖ(A)`. -/
theorem Hom.isIso_hom_fst_app (f : H ⟶ K) (P : TopPair.{u})
    (j i k : ι) (hji : c.Rel j i) (hik : c.Rel i k)
    [Epi ((f.homₚ j).app P)] [IsIso ((f.hom i).app P.snd)]
    [IsIso ((f.homₚ i).app P)] [Mono ((f.hom k).app P.snd)] :
    IsIso ((f.hom i).app P.fst) :=
  f.isIso_hom_fst_app_of_exact P j i hji ((H.δ i k).app P) ((K.δ i k).app P) ((f.hom k).app P.snd)
    (H.exact_pair P i k hik) (K.exact_pair P i k hik) (f.w_app i k P)

/-- If every degree has a predecessor in `c` and a morphism of homology pretheories with exact
pair sequences induces isomorphisms on `P.snd` and on `P` in every degree, then it induces an
isomorphism on `P.fst` in every degree. -/
theorem Hom.isIso_hom_fst_app_of_forall (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (P : TopPair.{u}) (hA : ∀ i, IsIso ((f.hom i).app P.snd))
    (hP : ∀ i, IsIso ((f.homₚ i).app P)) (i : ι) :
    IsIso ((f.hom i).app P.fst) := by
  obtain ⟨j, hji⟩ := hprev i
  by_cases hi : ∃ k, c.Rel i k
  · obtain ⟨k, hik⟩ := hi
    have := hP j; have := hA i; have := hP i; have := hA k
    exact f.isIso_hom_fst_app P j i k hji hik
  · push Not at hi
    have hEpiH := H.epi_hFstToHₚ_of_not_rel i hi P
    have hEpiK := K.epi_hFstToHₚ_of_not_rel i hi P
    have hEx (M : HomologyPretheory.{u} C c) [M.HasPairSequence] (hE : Epi (M.hFstToHₚ i P)) :
        (mk₂ (M.hFstToHₚ i P) (0 : (M.Hₚ i).obj P ⟶ 0)).Exact :=
      ShortComplex.Exact.exact_toComposableArrows
        (S := ShortComplex.mk (M.hFstToHₚ i P) (0 : (M.Hₚ i).obj P ⟶ 0) comp_zero)
        ((ShortComplex.exact_iff_epi _ rfl).2 hE)
    have := hP j; have := hA i; have := hP i
    exact f.isIso_hom_fst_app_of_exact P j i hji (0 : (H.Hₚ i).obj P ⟶ 0)
      (0 : (K.Hₚ i).obj P ⟶ 0) (𝟙 (0 : C)) (hEx H hEpiH) (hEx K hEpiK) (by simp)

end PairComparison

/-! ### Transport along homotopy equivalences, excision, coproducts, and open covers -/

section Axioms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {ι : Type*} {c : ComplexShape ι} {H K : HomologyPretheory.{u} C c}

omit [HasZeroMorphisms C] in
private lemma isIso_app_iff_of_isIso_map {D : Type*} [Category* D] {F G : D ⥤ C}
    (α : F ⟶ G) {X Y : D} (g : X ⟶ Y) [IsIso (F.map g)] [IsIso (G.map g)] :
    IsIso (α.app X) ↔ IsIso (α.app Y) :=
  (MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    (Arrow.isoMk (asIso (F.map g)) (asIso (G.map g)) (α.naturality g))

/-- A morphism of homotopy-invariant homology pretheories is an isomorphism on the source of a
homotopy equivalence exactly when it is an isomorphism on the target. -/
lemma Hom.isIso_hom_app_iff_of_homotopyEquiv [H.IsHomotopyInvariant] [K.IsHomotopyInvariant]
    (f : H ⟶ K) {X Y : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    IsIso ((f.hom i).app X) ↔ IsIso ((f.hom i).app Y) :=
  have := H.isIso_H_map_of_homotopyEquiv e i
  have := K.isIso_H_map_of_homotopyEquiv e i
  isIso_app_iff_of_isIso_map (f.hom i) (TopCat.ofHom e.toFun)

/-- A morphism of homotopy-invariant homology pretheories that is an isomorphism on a point is an
isomorphism on every contractible space. -/
lemma Hom.isIso_hom_app_of_contractibleSpace [H.IsHomotopyInvariant] [K.IsHomotopyInvariant]
    (f : H ⟶ K) {X : TopCat.{u}} [ContractibleSpace X] (i : ι)
    (hpt : IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1}))) :
    IsIso ((f.hom i).app X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact (f.isIso_hom_app_iff_of_homotopyEquiv
    (e.trans (Homeomorph.homeomorphOfUnique Unit PUnit.{u + 1}).toHomotopyEquiv) i).2 hpt

/-- A morphism of homology pretheories satisfying excision is an isomorphism on the source of an
excisive map exactly when it is an isomorphism on the target. -/
lemma Hom.isIso_homₚ_app_iff_of_isExcisive [H.HasExcisionIso] [K.HasExcisionIso]
    (f : H ⟶ K) {V X : TopPair.{u}} (g : V ⟶ X) [TopPair.IsExcisive g] (i : ι) :
    IsIso ((f.homₚ i).app V) ↔ IsIso ((f.homₚ i).app X) :=
  have := H.isIso_of_isExcisive g i
  have := K.isIso_of_isExcisive g i
  isIso_app_iff_of_isIso_map (f.homₚ i) g

/-- A morphism of additive homology pretheories that is an isomorphism on every summand of a
small coproduct of spaces is an isomorphism on the coproduct. -/
theorem Hom.isIso_hom_app_of_isColimit [H.IsAdditive] [K.IsAdditive]
    (f : H ⟶ K) {J : Type*} [Small.{u} J] {X : J → TopCat.{u}} {s : Cofan X}
    (hs : IsColimit s) (i : ι) (hf : ∀ j, IsIso ((f.hom i).app (X j))) :
    IsIso ((f.hom i).app s.pt) :=
  TauCeti.isIso_app_coconePt_of_forall_isIso_app (f.hom i) hs fun j ↦ hf j.as

/-- A morphism of additive homology pretheories that is an isomorphism on every space in a
`Type u`-indexed family is an isomorphism on their disjoint union. -/
theorem Hom.isIso_hom_app_sigma [H.IsAdditive] [K.IsAdditive]
    (f : H ⟶ K) {J : Type u} (X : J → TopCat.{u}) (i : ι)
    (hf : ∀ j, IsIso ((f.hom i).app (X j))) :
    IsIso ((f.hom i).app (TopCat.of (Σ j, X j))) :=
  f.isIso_hom_app_of_isColimit (TopCat.sigmaCofanIsColimit X) i hf

/-- A morphism of additive homology pretheories is an isomorphism on every empty space. -/
theorem Hom.isIso_hom_app_of_isEmpty [H.IsAdditive] [K.IsAdditive]
    (f : H ⟶ K) (X : TopCat.{u}) [IsEmpty X] (i : ι) :
    IsIso ((f.hom i).app X) := by
  let c₀ : Cofan (PEmpty.elim : PEmpty.{u + 1} → TopCat.{u}) := Cofan.mk X fun j ↦ j.elim
  have hc₀ : IsColimit c₀ :=
    { desc s := TopCat.ofHom ⟨isEmptyElim, continuous_of_discreteTopology⟩
      fac s j := j.as.elim
      uniq s m _ := by
        ext (x : X)
        exact isEmptyElim x }
  exact f.isIso_hom_app_of_isColimit hc₀ i fun j ↦ j.elim

end Axioms

/-- If every degree has a predecessor in `c`, the interiors of two subsets `U` and `V` cover `X`,
and a morphism of homology pretheories with excision and exact pair sequences is an isomorphism on
`U`, on `V`, and on `U ∩ V` in every degree, then it is an isomorphism on `X` in every degree. -/
theorem Hom.isIso_hom_app_of_interior_union_interior_eq_univ {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι} (hprev : ∀ i, ∃ j, c.Rel j i)
    {H K : HomologyPretheory.{u} C c}
    [H.HasExcisionIso] [K.HasExcisionIso] [H.HasPairSequence] [K.HasPairSequence]
    (f : H ⟶ K) {X : TopCat.{u}} {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ)
    (hfU : ∀ i, IsIso ((f.hom i).app (TopCat.of U)))
    (hfV : ∀ i, IsIso ((f.hom i).app (TopCat.of V)))
    (hfUV : ∀ i, IsIso ((f.hom i).app (TopCat.of (U ∩ V : Set X)))) (i : ι) :
    IsIso ((f.hom i).app X) := by
  have h1 (k : ι) :
      IsIso ((f.homₚ k).app (TopPair.ofInclusion (X := X) (Set.inter_subset_left : U ∩ V ⊆ U))) :=
    f.isIso_homₚ_app_of_forall _ hfU hfUV k
  have := TopPair.isExcisive_restrictPreimagePairMap (X := X) id (Z := V) (S := U) hUV
  have h2 (k : ι) : IsIso ((f.homₚ k).app (TopPair.ofSubset V)) :=
    (f.isIso_homₚ_app_iff_of_isExcisive
      (TopCat.restrictPreimagePairMap (X := X) id V U) k).1 (h1 k)
  exact f.isIso_hom_fst_app_of_forall hprev (TopPair.ofSubset V) hfV h2 i

/-! ### Comparison on spheres -/

section Spheres

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι}
  {H K : HomologyPretheory.{u} C c}
  [H.IsExtraordinaryEilenbergSteenrod] [K.IsExtraordinaryEilenbergSteenrod]

private theorem isIso_hom_app_euclideanSphere (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1}))) :
    ∀ (n : ℕ) (i : ι),
      IsIso ((f.hom i).app (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))))
  | 0, i =>
    have : IsEmpty (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)) :=
      ⟨fun ⟨⟨x, hx⟩⟩ ↦ by
        rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx⟩
    f.isIso_hom_app_of_isEmpty _ i
  | n + 1, i => by
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let X : TopCat.{u} := TopCat.of (ULift.{u} S)
    let p : S := ⟨EuclideanSpace.single 0 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let U : Set X := {x | x.down ∈ ({p}ᶜ : Set S)}
    let V : Set X := {x | x.down ∈ ({-p}ᶜ : Set S)}
    have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_uliftDown
    have hV : IsOpen V := isOpen_compl_singleton.preimage continuous_uliftDown
    have hUV : U ∪ V = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_ofPred_eq,
        Set.mem_compl_iff, Set.mem_singleton_iff]
      by_cases hx : x.down = p
      · exact Or.inr (hx ▸ ne_neg_of_mem_unit_sphere ℝ p)
      · exact Or.inl hx
    have hfPole (q : S) (k : ι) :
        IsIso ((f.hom k).app (TopCat.of ({x : ULift.{u} S | x.down ∈ ({q}ᶜ : Set S)} : Set X))) :=
      have := TauCeti.contractibleSpace_sphere_compl_singleton q
      have := (Homeomorph.ulift.subtype
        (p := fun x : ULift.{u} S ↦ x.down ∈ ({q}ᶜ : Set S))
        (q := (· ∈ ({q}ᶜ : Set S))) fun _ ↦ Iff.rfl).contractibleSpace
      Hom.isIso_hom_app_of_contractibleSpace f k (hpt k)
    have hfUV (k : ι) : IsIso ((f.hom k).app (TopCat.of (U ∩ V : Set X))) := by
      have hdim : Module.finrank ℝ (ℝ ∙ (p : EuclideanSpace ℝ (Fin (n + 1))))ᗮ =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        have hadd := Submodule.finrank_add_finrank_orthogonal
          (ℝ ∙ (p : EuclideanSpace ℝ (Fin (n + 1))))
        have hspan := finrank_span_singleton (K := ℝ) (ne_zero_of_mem_unit_sphere p)
        simp only [finrank_euclideanSpace_fin] at hadd ⊢; omega
      let e := (Homeomorph.ulift.subtype
        (p := fun x : ULift.{u} S ↦ x.down ∈ ({p}ᶜ ∩ {-p}ᶜ : Set S))
        (q := (· ∈ ({p}ᶜ ∩ {-p}ᶜ : Set S))) fun _ ↦ Iff.rfl).toHomotopyEquiv.trans <|
        (TauCeti.equatorHomotopyEquiv p).trans <|
          ((TauCeti.sphereHomeomorphOfFinrankEq hdim).trans
            (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm).toHomotopyEquiv
      exact (f.isIso_hom_app_iff_of_homotopyEquiv e k).2
        (isIso_hom_app_euclideanSphere hprev f hpt n k)
    exact f.isIso_hom_app_of_interior_union_interior_eq_univ hprev
      (by rw [hU.interior_eq, hV.interior_eq]; exact hUV) (hfPole p) (hfPole (-p)) hfUV i

/-- If every degree has a predecessor in `c`, a morphism of extraordinary homology pretheories that
is an isomorphism on a point in every degree is an isomorphism on every finite-dimensional real
normed sphere. -/
theorem Hom.isIso_hom_app_sphere (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (i : ι) :
    IsIso ((f.hom i).app (TopCat.of (sphere (0 : E) 1))) := by
  have hdim : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
    simp
  let e : ContinuousMap.HomotopyEquiv
      (TopCat.of (sphere (0 : E) 1))
      (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1))) :=
    ((TauCeti.sphereHomeomorphOfFinrankEq hdim).trans
      (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm).toHomotopyEquiv
  exact (f.isIso_hom_app_iff_of_homotopyEquiv e i).2
    (isIso_hom_app_euclideanSphere hprev f hpt (Module.finrank ℝ E) i)

end Spheres

/-! ### Comparison on CW skeleta and finite-dimensional CW complexes -/

section CWComparison

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι}
  {H K : HomologyPretheory.{u} C c}
  [H.IsExtraordinaryEilenbergSteenrod] [K.IsExtraordinaryEilenbergSteenrod]

private theorem isIso_hom_app_uliftOpenAnnulus (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1}))) (n : ℕ) (i : ι) :
    IsIso ((f.hom i).app (TopCat.of
      (ULift.{u} {y : Fin n → ℝ | ‖y‖ ∈ Set.Ioo (2⁻¹ : ℝ) 1}))) := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  let eA : ContinuousMap.HomotopyEquiv
      (TopCat.of (ULift.{u} {y : Fin n → ℝ | ‖y‖ ∈ Set.Ioo (2⁻¹ : ℝ) 1}))
      (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
    (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).toHomotopyEquiv.trans <|
      (TauCeti.openAnnulusHomotopyEquiv (Fin n → ℝ) (by norm_num) (by norm_num)).trans <|
        ((TauCeti.sphereHomeomorphOfFinrankEq hdim).trans
          (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm).toHomotopyEquiv
  exact (f.isIso_hom_app_iff_of_homotopyEquiv eA i).2
    (isIso_hom_app_euclideanSphere hprev f hpt n i)

/-- If every degree has a predecessor in `c`, a morphism of extraordinary homology pretheories that
is an isomorphism on a point and on the base `D` of a Hausdorff relative CW complex `S` in every
degree is an isomorphism on every skeleton `TauCeti.skeletonObj S n` in every degree. -/
theorem Hom.isIso_hom_app_skeletonObj (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D]
    (hD : ∀ i, IsIso ((f.hom i).app (TopCat.of D))) :
    ∀ (n : ℕ) (i : ι), IsIso ((f.hom i).app (TauCeti.skeletonObj S n))
  | 0, i => by
    have h0 : (Topology.RelCWComplex.skeletonLT S (0 : ℕ∞) : Set X) = D :=
      Topology.RelCWComplex.skeletonLT_zero_eq_base
    exact (f.isIso_hom_app_iff_of_homotopyEquiv
      (Homeomorph.setCongr (by simpa using h0)).toHomotopyEquiv i).2 (hD i)
  | n + 1, i => by
    let Y : TopCat.{u} := TauCeti.skeletonObj S (n + 1)
    let U : Set Y := Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n
    let V : Set Y := (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ
    have hU : IsOpen U := TauCeti.isOpen_preimage_val_skeletonOpenNeighborhood S n
    have hV : IsOpen V :=
      ((Topology.RelCWComplex.skeletonLT S (n : ℕ∞)).closed.preimage
        continuous_subtypeVal).isOpen_compl
    have hUV : U ∪ V = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_compl_iff, Set.mem_preimage]
      by_cases hy : (y : X) ∈ (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X)
      · exact Or.inl (TauCeti.skeletonLT_subset_skeletonOpenNeighborhood n hy)
      · exact Or.inr hy
    have hfU (k : ι) : IsIso ((f.hom k).app (TopCat.of U)) :=
      (f.isIso_hom_app_iff_of_homotopyEquiv
        (TauCeti.skeletonOpenNeighborhoodHomotopyEquiv S n).symm k).2
        (isIso_hom_app_skeletonObj hprev f hpt S hD n k)
    have hfV (k : ι) : IsIso ((f.hom k).app (TopCat.of V)) := by
      let eV := (TauCeti.openCellsHomeomorph (C := S) n).trans
        (Homeomorph.sigmaCongrRight fun _ ↦ (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm)
      refine (f.isIso_hom_app_iff_of_homotopyEquiv eV.toHomotopyEquiv k).2
        (f.isIso_hom_app_sigma (fun _ : Topology.RelCWComplex.cell S n ↦
          TopCat.of (ULift.{u} (ball (0 : Fin n → ℝ) 1))) k fun _ ↦ ?_)
      have := (convex_ball (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      have := (Homeomorph.ulift : ULift.{u} (ball (0 : Fin n → ℝ) 1) ≃ₜ _).contractibleSpace
      exact Hom.isIso_hom_app_of_contractibleSpace f k (hpt k)
    let A := {y : Fin n → ℝ | ‖y‖ ∈ Set.Ioo (2⁻¹ : ℝ) 1}
    have hfUV (k : ι) : IsIso ((f.hom k).app (TopCat.of (U ∩ V : Set Y))) :=
      let eUV := (TauCeti.openCellsAnnulusHomeomorph S n).trans
        (Homeomorph.sigmaCongrRight fun _ ↦ (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm)
      (f.isIso_hom_app_iff_of_homotopyEquiv eUV.toHomotopyEquiv k).2
        (f.isIso_hom_app_sigma (fun _ : Topology.RelCWComplex.cell S n ↦ TopCat.of (ULift.{u} A))
          k fun _ ↦ isIso_hom_app_uliftOpenAnnulus hprev f hpt n k)
    exact f.isIso_hom_app_of_interior_union_interior_eq_univ hprev
      (by rw [hU.interior_eq, hV.interior_eq]; exact hUV) hfU hfV hfUV i

/-- If every degree has a predecessor in `c`, a morphism of extraordinary homology pretheories that
is an isomorphism on a point and on the base `D` in every degree is an isomorphism on every
finite-dimensional Hausdorff relative CW complex over `D`. -/
theorem Hom.isIso_hom_app_of_relCWComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] [Topology.RelCWComplex.FiniteDimensional S]
    (hD : ∀ i, IsIso ((f.hom i).app (TopCat.of D))) (i : ι) :
    IsIso ((f.hom i).app (TopCat.of S)) := by
  obtain ⟨N, hN⟩ := TauCeti.exists_skeletonLT_eq_complex S
  exact (f.isIso_hom_app_iff_of_homotopyEquiv
    (Homeomorph.setCongr (hN N le_rfl).symm).toHomotopyEquiv i).2
    (f.isIso_hom_app_skeletonObj hprev hpt S hD N i)

/-- If every degree has a predecessor in `c`, a morphism of extraordinary homology pretheories that
is an isomorphism on a point and on the base `D` in every degree is an isomorphism on every
relative CW pair `(S, E)` whose ambient relative CW complex `S` is Hausdorff and
finite-dimensional. -/
theorem Hom.isIso_homₚ_app_of_relCWComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] [Topology.RelCWComplex.FiniteDimensional S]
    (hD : ∀ i, IsIso ((f.hom i).app (TopCat.of D)))
    (E : Topology.RelCWComplex.Subcomplex S) (i : ι) :
    IsIso ((f.homₚ i).app (TopPair.ofInclusion (X := TopCat.of X) E.subset_complex)) :=
  f.isIso_homₚ_app_of_forall _
    (f.isIso_hom_app_of_relCWComplex_finiteDimensional hprev hpt S hD)
    (f.isIso_hom_app_of_relCWComplex_finiteDimensional hprev hpt (E : Set X) hD) i

/-- If every degree has a predecessor in `c`, a morphism of extraordinary homology pretheories that
is an isomorphism on a point in every degree is an isomorphism on every finite-dimensional Hausdorff
CW complex. -/
theorem Hom.isIso_hom_app_of_cwComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    (X : TopCat.{u}) [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.FiniteDimensional (Set.univ : Set X)] (i : ι) :
    IsIso ((f.hom i).app X) := by
  have hD (k : ι) : IsIso ((f.hom k).app (TopCat.of (∅ : Set X))) :=
    f.isIso_hom_app_of_isEmpty _ k
  exact (f.isIso_hom_app_iff_of_homotopyEquiv (Homeomorph.Set.univ X).symm.toHomotopyEquiv i).2
    (f.isIso_hom_app_of_relCWComplex_finiteDimensional hprev hpt (Set.univ : Set X) hD i)

/-- If every degree has a predecessor in `c`, a morphism of extraordinary homology pretheories that
is an isomorphism on a point in every degree is an isomorphism on every CW pair `(X, A)` whose
ambient CW complex `X` is Hausdorff and finite-dimensional. -/
theorem Hom.isIso_homₚ_app_of_cwComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    (X : TopCat.{u}) [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.FiniteDimensional (Set.univ : Set X)]
    (A : Topology.CWComplex.Subcomplex (Set.univ : Set X)) (i : ι) :
    IsIso ((f.homₚ i).app (TopPair.ofSubset (A : Set X))) := by
  have hD (k : ι) : IsIso ((f.hom k).app (TopCat.of (∅ : Set X))) :=
    f.isIso_hom_app_of_isEmpty _ k
  have e := TopPair.ofInclusionIsoOfSubset (X := X) A.subset_complex Set.mem_univ fun _ ↦ Iff.rfl
  exact (NatTrans.isIso_app_iff_of_iso (f.homₚ i) e).1
    (f.isIso_homₚ_app_of_relCWComplex_finiteDimensional hprev hpt (Set.univ : Set X) hD A i)

end CWComparison

end TopPair.HomologyPretheory
