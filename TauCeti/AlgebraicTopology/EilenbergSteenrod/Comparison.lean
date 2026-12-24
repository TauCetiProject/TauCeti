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
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Topology.Category.TopCat.Limits.Products
import TauCeti.AlgebraicTopology.Cellular.SkeletonNeighborhood
import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.Topology.Category.TopPair.Excisive
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.CWComplex.Classical.OpenCells
import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Homeomorph.Sigma
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Comparing homology pretheories on pairs, spheres, and finite-dimensional CW complexes

Let `f : H ⟶ K` be a morphism of homology pretheories valued in an abelian category, both with
exact pair sequences. The five lemma transfers isomorphisms between absolute and relative groups
in a pair `(X, A)` (`TopPair.HomologyPretheory.Hom.isIso_homₚ_app`,
`TopPair.HomologyPretheory.Hom.isIso_homₚ_app_of_forall`,
`TopPair.HomologyPretheory.Hom.isIso_hom_fst_app`,
`TopPair.HomologyPretheory.Hom.isIso_hom_fst_app_of_forall`), with no dimension axiom.

Adding homotopy invariance, excision, and additivity yields comparison along homotopy equivalences,
excisive maps, coproducts (including the empty space), and pairs of subsets whose interiors cover
the space (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_interior_union_eq_univ`). If the complex
shape assigns a predecessor degree to every index (as `ComplexShape.down ℤ` does) and `f` is an
isomorphism on a point in every degree, then `f` is an isomorphism on:

* every finite-dimensional Euclidean or normed sphere
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_sphere`), by induction on dimension using the
  open cover by the complements of two antipodal poles;
* every skeleton of a Hausdorff relative CW complex on whose base `f` is an isomorphism
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_skeletonObj`), by induction on dimension using
  the open cover by the open skeletal neighbourhood and the union of the open cells;
* every finite-dimensional Hausdorff relative CW complex over such a base
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_relCWComplex_finiteDimensional`), every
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

/-- For degrees `j, i, k` with `c.Rel j i` and `c.Rel i k`, a morphism of homology pretheories with
exact pair sequences in an abelian category induces an isomorphism on `Hᵢ(X)` if it induces
isomorphisms on `Hᵢ(A)` and `Hᵢ(X, A)`, an epimorphism on `Hⱼ(X, A)` and a monomorphism on
`Hₖ(A)`. -/
theorem Hom.isIso_hom_fst_app (f : H ⟶ K) (P : TopPair.{u})
    (j i k : ι) (hji : c.Rel j i) (hik : c.Rel i k)
    [h₀ : Epi ((f.homₚ j).app P)] [h₁ : IsIso ((f.hom i).app P.snd)]
    [h₃ : IsIso ((f.homₚ i).app P)] [h₄ : Mono ((f.hom k).app P.snd)] :
    IsIso ((f.hom i).app P.fst) := by
  have hEx (M : HomologyPretheory.{u} C c) [M.HasPairSequence] :
      (mk₄ ((M.δ j i).app P) ((M.H i).map P.map) (M.hFstToHₚ i P) ((M.δ i k).app P)).Exact :=
    exact_of_δ₀ (M.exact_snd P j i hji)
      (exact_of_δ₀ (M.exact_fst P i) (M.exact_pair P i k hik))
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hEx H) (hEx K)
    (homMk₄ ((f.homₚ j).app P) ((f.hom i).app P.snd) ((f.hom i).app P.fst)
      ((f.homₚ i).app P) ((f.hom k).app P.snd)
      (f.w_app j i P) ((f.hom i).naturality P.map)
      (Hom.hFstToHₚ_comm H f i P) (f.w_app i k P))
  simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
    homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
  exact h h₀ h₁ h₃ h₄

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
    have hEx (M : HomologyPretheory.{u} C c) [M.HasPairSequence]
        (hE : Epi (M.hFstToHₚ i P)) :
        (mk₄ ((M.δ j i).app P) ((M.H i).map P.map)
          (M.hFstToHₚ i P) (0 : (M.Hₚ i).obj P ⟶ 0)).Exact :=
      exact_of_δ₀ (M.exact_snd P j i hji)
        (exact_of_δ₀ (M.exact_fst P i)
          (ShortComplex.Exact.exact_toComposableArrows
            (S := ShortComplex.mk (M.hFstToHₚ i P) (0 : (M.Hₚ i).obj P ⟶ 0) comp_zero)
            ((ShortComplex.exact_iff_epi _ rfl).2 hE)))
    have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hEx H hEpiH) (hEx K hEpiK)
      (homMk₄ ((f.homₚ j).app P) ((f.hom i).app P.snd) ((f.hom i).app P.fst)
        ((f.homₚ i).app P) (𝟙 (0 : C)) (f.w_app j i P) ((f.hom i).naturality P.map)
        (Hom.hFstToHₚ_comm H f i P) (by simp))
    simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
      homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
    have := hP j; have := hA i; have := hP i
    exact h inferInstance inferInstance inferInstance inferInstance

end PairComparison

/-! ### Transport along homotopy equivalences, excision, coproducts, and open covers -/

section Axioms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {ι : Type*} {c : ComplexShape ι} {H K : HomologyPretheory.{u} C c}

/-- A morphism of homotopy-invariant homology pretheories is an isomorphism on the source of a
homotopy equivalence exactly when it is an isomorphism on the target. -/
lemma Hom.isIso_hom_app_iff_of_homotopyEquiv [H.IsHomotopyInvariant] [K.IsHomotopyInvariant]
    (f : H ⟶ K) {X Y : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    IsIso ((f.hom i).app X) ↔ IsIso ((f.hom i).app Y) := by
  have := H.isIso_H_map_of_homotopyEquiv e i
  have := K.isIso_H_map_of_homotopyEquiv e i
  have hnat := (f.hom i).naturality (TopCat.ofHom e.toFun)
  constructor <;> intro
  · rw [← isIso_comp_left_iff ((H.H i).map (TopCat.ofHom e.toFun)), hnat]
    infer_instance
  · rw [← isIso_comp_right_iff _ ((K.H i).map (TopCat.ofHom e.toFun)), ← hnat]
    infer_instance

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
    IsIso ((f.homₚ i).app V) ↔ IsIso ((f.homₚ i).app X) := by
  have := H.isIso_of_isExcisive g i
  have := K.isIso_of_isExcisive g i
  have hnat := (f.homₚ i).naturality g
  constructor <;> intro
  · rw [← isIso_comp_left_iff ((H.Hₚ i).map g), hnat]
    infer_instance
  · rw [← isIso_comp_right_iff _ ((K.Hₚ i).map g), ← hnat]
    infer_instance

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

/-- If the interiors of two subsets `U` and `V` cover `X`, and a morphism of homology pretheories
with excision and exact pair sequences is an isomorphism on `U`, on `V`, and on `U ∩ V` in every
degree, then it is an isomorphism on `X` in every degree. -/
theorem Hom.isIso_hom_app_of_interior_union_eq_univ {C : Type*} [Category* C] [Abelian C]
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
    have hUV : U ∪ V = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      by_cases hx : x.down = p
      · exact Or.inr (show x.down ≠ -p from hx ▸ ne_neg_of_mem_unit_sphere ℝ p)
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
    exact f.isIso_hom_app_of_interior_union_eq_univ hprev
      (by rw [hU.interior_eq, hV.interior_eq]; exact hUV) (hfPole p) (hfPole (-p)) hfUV i

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point in every
degree is an isomorphism on every finite-dimensional real normed sphere. -/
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

section CWHelpers

/-- The unit sphere `Sⁿ⁻¹` is homotopy equivalent to the open annulus
`{y : Fin n → ℝ | 2⁻¹ < ‖y‖ < 1}`. -/
private noncomputable def openAnnulusHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (sphere (0 : Fin n → ℝ) 1)
      {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖} := by
  let E := Fin n → ℝ
  let I : Set ℝ := Set.Ioo (2⁻¹ : ℝ) 1
  let S : Set E := {y | ‖y‖ ∈ I}
  have hS_ball : S ⊆ ball (0 : E) 1 := fun y hy ↦ mem_ball_zero_iff.2 hy.2
  have hS_ne : S ⊆ ({0}ᶜ : Set E) := fun y hy ↦ norm_pos_iff.1 (by linarith [hy.1])
  have hI_pos : I ⊆ Set.Ioi (0 : ℝ) := fun _ hy ↦ Set.mem_Ioi.2 (by linarith [hy.1])
  have hpre : {y : ball (0 : E) 1 | (2 : ℝ)⁻¹ < ‖(y : E)‖} = Subtype.val ⁻¹' S := by
    ext ⟨y, hy⟩
    simp [S, I, mem_ball_zero_iff.1 hy]
  let ePolar : ({y : ball (0 : E) 1 // (2 : ℝ)⁻¹ < ‖(y : E)‖}) ≃ₜ sphere (0 : E) 1 × I :=
    (Homeomorph.setCongr hpre).trans <|
      (Homeomorph.Set.preimageVal hS_ball).trans <|
        (Homeomorph.Set.preimageVal hS_ne).symm.trans <|
          ((homeomorphUnitSphereProd E).subtype
            (q := (· ∈ (Prod.snd ⁻¹' (Subtype.val ⁻¹' I) :
              Set (sphere (0 : E) 1 × Set.Ioi (0 : ℝ)))))
            fun x ↦ by simp [S, homeomorphUnitSphereProd_apply_snd_coe]).trans <|
            (Homeomorph.Set.preimageSnd (Subtype.val ⁻¹' I)).trans <|
              (Homeomorph.refl _).prodCongr (Homeomorph.Set.preimageVal hI_pos)
  have : ContractibleSpace I :=
    (convex_Ioo (2⁻¹ : ℝ) 1).contractibleSpace ⟨3 / 4, by constructor <;> norm_num⟩
  exact (ContinuousMap.HomotopyEquiv.prodContractibleAt (sphere (0 : E) 1)
    (⟨3 / 4, by constructor <;> norm_num⟩ : I)).trans ePolar.symm.toHomotopyEquiv

/-- The `n`-skeleton `Xⁿ⁻¹` is homotopy equivalent to its open neighbourhood
`TauCeti.skeletonOpenNeighborhood S n` inside `Xⁿ`. -/
private noncomputable def skeletonOpenNeighborhoodHomotopyEquiv
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] (n : ℕ) :
    ContinuousMap.HomotopyEquiv (TauCeti.skeletonObj S n)
      (Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n :
        Set (TauCeti.skeletonObj S (n + 1))) :=
  (TopPair.homotopyEquivSnd (TauCeti.skeletonPairToOpenNeighborhood S n)
    (TauCeti.skeletonOpenNeighborhoodToPair S n)
    ⟨TauCeti.skeletonPairToOpenNeighborhoodHomotopy S n⟩
    ⟨TauCeti.skeletonOpenNeighborhoodToPairHomotopy S n⟩).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by rw [Subtype.range_coe]; exact TauCeti.skeletonOpenNeighborhood_subset_skeletonLT_succ S n)
    ).symm.toHomotopyEquiv

/-- The complement of the `(n - 1)`-skeleton in the `n`-skeleton is homeomorphic to the disjoint
union of the open unit balls, one for each `n`-cell (each lifted to `Type u`). -/
private noncomputable def openCellsHomeomorph
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] (n : ℕ) :
    ((Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) ≃ₜ
    Σ _ : Topology.RelCWComplex.cell S n, ULift.{u} (ball (0 : Fin n → ℝ) 1) :=
  ({ toFun y := ⟨y.val.val, y.val.property, y.property⟩
     invFun z := ⟨⟨z.val, z.property.1⟩, z.property.2⟩
     left_inv _ := rfl
     right_inv _ := rfl
     continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
     continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ } :
      _ ≃ₜ ((Topology.RelCWComplex.skeletonLT S ((n + 1 : ℕ) : ℕ∞) : Set X) \
        Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X)).trans <|
    (Homeomorph.setCongr (TauCeti.skeletonLT_succ_diff_skeletonLT (C := S) n)).trans <|
      (TauCeti.iUnionOpenCellHomeomorph (C := S) n).symm.trans <|
        Homeomorph.sigmaCongrRight fun _ ↦ (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm

/-- Distributing a subset across a disjoint union of `ULift`-ed copies of a space. -/
private noncomputable def sigmaULiftSubtypeHomeomorph {κ : Type u} {α : Type*}
    [TopologicalSpace α] (P : Set α) :
    ({p : Σ _ : κ, ULift.{u} α | p.2.down ∈ P} : Set (Σ _ : κ, ULift.{u} α)) ≃ₜ
    Σ _ : κ, ULift.{u} P :=
  (Homeomorph.setCongr (by ext ⟨_, _⟩; simp :
    ({p : Σ _ : κ, ULift.{u} α | p.2.down ∈ P} : Set (Σ _ : κ, ULift.{u} α)) =
      Set.univ.sigma fun _ : κ ↦ ULift.down ⁻¹' P)).trans <|
    (Homeomorph.Set.univSigma fun _ : κ ↦ ULift.down ⁻¹' P).trans <|
      Homeomorph.sigmaCongrRight fun _ ↦
        (Homeomorph.ulift.subtype (p := (· ∈ ULift.down ⁻¹' P)) (q := (· ∈ P))
          fun _ ↦ Iff.rfl).trans (Homeomorph.ulift : ULift.{u} P ≃ₜ P).symm

/-- The intersection of the open skeletal neighbourhood with the open `n`-cells is homeomorphic
to the disjoint union of the open annuli `2⁻¹ < ‖y‖ < 1`, one for each `n`-cell. -/
private noncomputable def openCellsAnnulusHomeomorph
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] (n : ℕ) :
    ((Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n ∩
        (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) : Type u) ≃ₜ
    Σ _ : Topology.RelCWComplex.cell S n,
      ULift.{u} {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖} := by
  let eV := openCellsHomeomorph S n
  let A : Set (ball (0 : Fin n → ℝ) 1) := {y | (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}
  let P : Set (Σ _ : Topology.RelCWComplex.cell S n, ULift.{u} (ball (0 : Fin n → ℝ) 1)) :=
    {p | p.2.down ∈ A}
  have heV_symm_val (p : Σ _ : Topology.RelCWComplex.cell S n,
      ULift.{u} (ball (0 : Fin n → ℝ) 1)) :
      ((eV.symm p).val : X) = Topology.RelCWComplex.map (C := S) n p.1 p.2.down := by
    simp only [eV, openCellsHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
      Homeomorph.sigmaCongrRight_symm, Homeomorph.sigmaCongrRight_apply, Homeomorph.setCongr,
      Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]
    exact TauCeti.iUnionOpenCellHomeomorph_apply (C := S) n ⟨p.1, p.2.down⟩
  have hmem (x : ((Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n ∩
      (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) : Type u)) : eV ⟨x.val, x.property.2⟩ ∈ P := by
    have hxU : (x.val : X) ∈ TauCeti.skeletonOpenNeighborhood S n := x.property.1
    have hmap : Topology.RelCWComplex.map (C := S) n (eV ⟨x.val, x.property.2⟩).1
        (eV ⟨x.val, x.property.2⟩).2.down = x.val := by
      rw [← heV_symm_val, eV.symm_apply_apply]
    rw [← hmap, TauCeti.map_mem_skeletonOpenNeighborhood_iff (C := S) _
      (mem_ball_zero_iff.1 (eV ⟨x.val, x.property.2⟩).2.down.property).le] at hxU
    exact hxU
  have hinv (p : P) : (eV.symm p.val).val ∈
      Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n := by
    rw [Set.mem_preimage, heV_symm_val, TauCeti.map_mem_skeletonOpenNeighborhood_iff (C := S)
      p.val.1 (mem_ball_zero_iff.1 p.val.2.down.property).le]
    exact p.property
  let e1 : ((Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n ∩
      (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) : Type u) ≃ₜ P :=
    { toFun x := ⟨eV ⟨x.val, x.property.2⟩, hmem x⟩
      invFun p := ⟨(eV.symm p.val).val, hinv p, (eV.symm p.val).property⟩
      left_inv x := Subtype.ext (by simp [eV])
      right_inv p := Subtype.ext (by simp [eV])
      continuous_toFun :=
        (eV.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.comp (eV.symm.continuous.comp continuous_subtypeVal)).subtype_mk _ }
  exact e1.trans (sigmaULiftSubtypeHomeomorph A)

end CWHelpers

section CWComparison

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι}
  {H K : HomologyPretheory.{u} C c}
  [H.IsExtraordinaryEilenbergSteenrod] [K.IsExtraordinaryEilenbergSteenrod]

private theorem isIso_hom_app_uliftOpenAnnulus (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1}))) (n : ℕ) (i : ι) :
    IsIso ((f.hom i).app (TopCat.of
      (ULift.{u} {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}))) := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  let eA : ContinuousMap.HomotopyEquiv
      (TopCat.of (ULift.{u} {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}))
      (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
    (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).toHomotopyEquiv.trans <|
      (openAnnulusHomotopyEquiv n).symm.trans <|
        ((TauCeti.sphereHomeomorphOfFinrankEq hdim).trans
          (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm).toHomotopyEquiv
  exact (f.isIso_hom_app_iff_of_homotopyEquiv eA i).2
    (isIso_hom_app_euclideanSphere hprev f hpt n i)

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point and on the
base `D` of a Hausdorff relative CW complex `S` in every degree is an isomorphism on every skeleton
`TauCeti.skeletonObj S n` in every degree. -/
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
        (skeletonOpenNeighborhoodHomotopyEquiv S n).symm k).2
        (isIso_hom_app_skeletonObj hprev f hpt S hD n k)
    have hfV (k : ι) : IsIso ((f.hom k).app (TopCat.of V)) := by
      refine (f.isIso_hom_app_iff_of_homotopyEquiv
        (openCellsHomeomorph S n).toHomotopyEquiv k).2
        (f.isIso_hom_app_sigma (fun _ : Topology.RelCWComplex.cell S n ↦
          TopCat.of (ULift.{u} (ball (0 : Fin n → ℝ) 1))) k fun _ ↦ ?_)
      have := (convex_ball (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      have := (Homeomorph.ulift : ULift.{u} (ball (0 : Fin n → ℝ) 1) ≃ₜ _).contractibleSpace
      exact Hom.isIso_hom_app_of_contractibleSpace f k (hpt k)
    let A := {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}
    have hfUV (k : ι) : IsIso ((f.hom k).app (TopCat.of (U ∩ V : Set Y))) :=
      (f.isIso_hom_app_iff_of_homotopyEquiv
        (openCellsAnnulusHomeomorph S n).toHomotopyEquiv k).2
        (f.isIso_hom_app_sigma (fun _ : Topology.RelCWComplex.cell S n ↦ TopCat.of (ULift.{u} A))
          k fun _ ↦ isIso_hom_app_uliftOpenAnnulus hprev f hpt n k)
    exact f.isIso_hom_app_of_interior_union_eq_univ hprev
      (by rw [hU.interior_eq, hV.interior_eq]; exact hUV) hfU hfV hfUV i

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point and on the
base `D` in every degree is an isomorphism on every finite-dimensional Hausdorff relative CW
complex over `D`. -/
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

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point in every
degree is an isomorphism on every finite-dimensional Hausdorff CW complex. -/
theorem Hom.isIso_hom_app_of_cwComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    (X : TopCat.{u}) [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.FiniteDimensional (Set.univ : Set X)] (i : ι) :
    IsIso ((f.hom i).app X) := by
  have hD (k : ι) : IsIso ((f.hom k).app (TopCat.of (∅ : Set X))) :=
    f.isIso_hom_app_of_isEmpty _ k
  exact (f.isIso_hom_app_iff_of_homotopyEquiv (Homeomorph.Set.univ X).symm.toHomotopyEquiv i).2
    (f.isIso_hom_app_of_relCWComplex_finiteDimensional hprev hpt (Set.univ : Set X) hD i)

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point in every
degree is an isomorphism on every CW pair `(X, A)` whose ambient CW complex `X` is Hausdorff and
finite-dimensional. -/
theorem Hom.isIso_homₚ_app_of_cwComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    (X : TopCat.{u}) [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.FiniteDimensional (Set.univ : Set X)]
    (A : Topology.CWComplex.Subcomplex (Set.univ : Set X)) (i : ι) :
    IsIso ((f.homₚ i).app (TopPair.ofSubset (A : Set X))) := by
  have hX (k : ι) : IsIso ((f.hom k).app X) :=
    f.isIso_hom_app_of_cwComplex_finiteDimensional hprev hpt X k
  have hD (k : ι) : IsIso ((f.hom k).app (TopCat.of (∅ : Set X))) :=
    f.isIso_hom_app_of_isEmpty _ k
  have hA (k : ι) : IsIso ((f.hom k).app (TopCat.of (A : Set X))) :=
    f.isIso_hom_app_of_relCWComplex_finiteDimensional hprev hpt (A : Set X) hD k
  exact f.isIso_homₚ_app_of_forall (TopPair.ofSubset (A : Set X)) hX hA i

end CWComparison

end TopPair.HomologyPretheory
