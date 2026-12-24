/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ConstantFamily
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverPostcomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ConstantFamily
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Family.Right
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Product
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage

/-!
# Mapping spaces into a tuple of coCartesian lifts

Let `p : X ⟶ N(C)` be an inner fibration over the nerve of a category and `e i : s ⟶ t i` edges of
`N(C)` with coCartesian transports `T i : X_s ⟶ X_{t i}`. Suppose that, for every simplicial set
`K`, the transports jointly identify the morphisms between constant functors `K ⟶ X_s` with the
families of morphisms between their images. This holds when the `T i` are the components of a
categorical equivalence `X_s ⟶ ∏ᵢ X_{t i}`. Then, for coCartesian lifts `l i : y ⟶ c i` of the
`e i`, postcomposition with the `l i` is a weak homotopy equivalence from the space of maps `x ⟶ y`
over an edge `g` with a coCartesian lift starting at `x` to the product of the spaces of maps
`x ⟶ c i` over the composites of `g` and `e i`.

The statement is proved on homotopy classes of maps from an arbitrary simplicial set `K`, where it
is `SSet.HomotopyCategory.existsUnique_comp_homMk_eq`.

## Main results

* `SSet.rightMappingSpaceOver.isWeakHomotopyEquivalence_piLift_postcomp`: the weak homotopy
  equivalence `Hom^R(x, y)_g ⟶ ∏ᵢ Hom^R(x, c i)_{e i ∘ g}`.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.1.2.12.
* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Simplicial

namespace SSet.rightMappingSpaceOver

open HomotopyCategory rightMappingSpace

variable {X : SSet.{u}} {C : Type u} [SmallCategory C] {p : X ⟶ nerve C}

variable {ι : Type*} {s : (nerve C) _⦋0⦌} {t : ι → (nerve C) _⦋0⦌} {e : ∀ i, Edge s (t i)}
  (T : ∀ i, CoCartesianTransport p (e i)) {x y : X _⦋0⦌} {c : ι → X _⦋0⦌} {l : ∀ i, Edge y (c i)}

/-- A family of maps `b i : K ⟶ Hom^R(x, c i)_{g' i}` is, up to homotopy, the family of
postcompositions with the `l i` of a map `K ⟶ Hom^R(x, y)_g`, which is unique up to homotopy. -/
private lemma exists_lift [InnerFibration p] (K : SSet.{u})
    (hT : ∀ a b : (fiber p s : SSet) _⦋0⦌, Function.Bijective fun
      (θ : mk ((constMaps K _).app _ a) ⟶ mk ((constMaps K _).app _ b)) i ↦
        mapConstHom K (T i).functor θ)
    (hy : p.app _ y = s) (hl : ∀ i, (l i).IsCoCartesian p)
    (hle : ∀ i, ((l i).map p).edge = (e i).edge) {g : Edge (p.app _ x) (p.app _ y)}
    (hx : ∃ (x' : X _⦋0⦌) (f : Edge x x'), f.IsCoCartesian p ∧ (f.map p).edge = g.edge)
    {g' : ∀ i, Edge (p.app _ x) (p.app _ (c i))}
    (h : ∀ i, nerve.homEquiv g ≫ nerve.homEquiv ((l i).map p) = nerve.homEquiv (g' i))
    (b : ∀ i, K ⟶ (rightMappingSpaceOver p (g' i) : SSet.{u})) :
    haveI := quasicategory_of_innerFibration p
    ∃ a : K ⟶ (rightMappingSpaceOver p g : SSet.{u}),
      (∀ i, Nonempty (Homotopy (a ≫ postcomp (l i) (h i)) (b i))) ∧
      ∀ a' : K ⟶ (rightMappingSpaceOver p g : SSet.{u}),
        (∀ i, Nonempty (Homotopy (a' ≫ postcomp (l i) (h i)) (b i))) →
        Nonempty (Homotopy a' a) := by
  have := quasicategory_of_innerFibration p
  subst hy
  obtain rfl : t = fun i ↦ p.app _ (c i) := funext fun i ↦ by
    rw [← (e i).tgt_eq, ← hle, Edge.tgt_eq]
  obtain rfl : e = fun i ↦ (l i).map p := funext fun i ↦ Edge.ext (hle i).symm
  obtain ⟨x', f, hf, hfg⟩ := hx
  -- A map to the mapping space over an edge is a morphism of constant functors over that edge.
  have hb (i : ι) : (mapHomotopyCategory ((ihom K).map p)).IsHomLift
      (homMk (g.map (constMaps K _)) ≫ homMk (((l i).map p).map (constMaps K _)))
      (homMk (family (b i ≫ (rightMappingSpaceOver p (g' i)).ι))) := by
    obtain ⟨c⟩ := nerve.nonempty_compStruct_iff_homEquiv.2 (h i)
    rw [homMk_comp_homMk (c.map (constMaps K _))]
    exact (isHomLift_homMk_iff _ _).2 ((range_le_rightMappingSpaceOver_iff p _ _).1
      ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le))
  have hpost (a : K ⟶ (rightMappingSpaceOver p g : SSet.{u})) (i : ι) :
      Nonempty (Homotopy (a ≫ postcomp (l i) (h i)) (b i)) ↔
        homMk (family (a ≫ (rightMappingSpaceOver p g).ι)) ≫ homMk ((l i).map (constMaps K X)) =
          homMk (family (b i ≫ (rightMappingSpaceOver p (g' i)).ι)) := by
    rw [← homMk_family_comp_ι_eq_iff, Category.assoc, postcomp_ι, ← Category.assoc,
      homMk_family_comp_postcomp]
  have hmem (a : K ⟶ (X.rightMappingSpace x y : SSet.{u})) :
      (mapHomotopyCategory ((ihom K).map p)).IsHomLift (homMk (g.map (constMaps K _)))
        (homMk (family a)) ↔ Subcomplex.range a ≤ rightMappingSpaceOver p g :=
    (isHomLift_homMk_iff _ _).trans (range_le_rightMappingSpaceOver_iff p _ _).symm
  obtain ⟨φ, ⟨hφ, hφl⟩, hφ'⟩ := existsUnique_comp_homMk_eq T hT hf rfl hfg hl (fun _ ↦ rfl)
    fun i ↦ homMk (family (b i ≫ (rightMappingSpaceOver p (g' i)).ι))
  obtain ⟨a, rfl⟩ := exists_homMk_family_eq φ
  refine ⟨Subcomplex.lift a ((hmem a).1 hφ), fun i ↦ (hpost _ i).2 ?_, fun a' ha' ↦ ?_⟩
  · rw [Subcomplex.lift_ι]
    exact hφl i
  · rw [← homMk_family_comp_ι_eq_iff, Subcomplex.lift_ι]
    exact hφ' _ ⟨(hmem _).2
      ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le),
      fun i ↦ (hpost a' i).1 (ha' i)⟩

/-- **Mapping spaces into a tuple.** Let `p : X ⟶ N(C)` be an inner fibration and
`T i : X_s ⟶ X_{t i}` coCartesian transports along `e i : s ⟶ t i` which, for every `K`, jointly
identify the morphisms between constant functors `K ⟶ X_s` with the families of morphisms between
their images. For coCartesian lifts `l i : y ⟶ c i` of the `e i`, postcomposition with the `l i` is
a weak homotopy equivalence from the space of maps `x ⟶ y` over an edge `g` with a coCartesian lift
starting at `x` to the product of the spaces of maps `x ⟶ c i` over the composites `g' i` of `g`
with the images of the `l i`. -/
theorem isWeakHomotopyEquivalence_piLift_postcomp [InnerFibration p]
    (hT : ∀ (K : SSet.{u}) (a b : (fiber p s : SSet) _⦋0⦌), Function.Bijective fun
      (θ : mk ((constMaps K _).app _ a) ⟶ mk ((constMaps K _).app _ b)) i ↦
        mapConstHom K (T i).functor θ)
    (hy : p.app _ y = s) (hl : ∀ i, (l i).IsCoCartesian p)
    (hle : ∀ i, ((l i).map p).edge = (e i).edge) {g : Edge (p.app _ x) (p.app _ y)}
    (hx : ∃ (x' : X _⦋0⦌) (f : Edge x x'), f.IsCoCartesian p ∧ (f.map p).edge = g.edge)
    {g' : ∀ i, Edge (p.app _ x) (p.app _ (c i))}
    [HasProduct fun i ↦ (rightMappingSpaceOver p (g' i) : SSet.{u})]
    (h : ∀ i, nerve.homEquiv g ≫ nerve.homEquiv ((l i).map p) = nerve.homEquiv (g' i)) :
    haveI := quasicategory_of_innerFibration p
    IsWeakHomotopyEquivalence (Pi.lift fun i ↦ postcomp (l i) (h i)) := by
  have := quasicategory_of_innerFibration p
  let σ := Pi.lift fun i ↦ postcomp (l i) (h i)
  obtain ⟨r, hr, -⟩ := exists_lift T _ (hT _) hy hl hle hx h (Pi.π _)
  obtain ⟨a, -, ha⟩ := exists_lift T _ (hT _) hy hl hle hx h fun i ↦ postcomp (l i) (h i)
  let R (i : ι) := (hr i).some
  let R' : Homotopy (r ≫ σ) (𝟙 _) := .piLift R (fun i ↦ by simp [σ]) fun i ↦ by simp
  obtain ⟨H⟩ := ha (σ ≫ r) fun i ↦ ⟨by simpa [σ] using (R i).precomp σ⟩
  obtain ⟨H'⟩ := ha (𝟙 _) fun i ↦ ⟨.ofEq (by simp)⟩
  have : Nonempty (Homotopy (σ ≫ r) (𝟙 _)) := by
    rw [← homMk_family_comp_ι_eq_iff, (homMk_family_comp_ι_eq_iff _ _).2 ⟨H⟩,
      (homMk_family_comp_ι_eq_iff _ _).2 ⟨H'⟩]
  exact .of_homotopy _ this.some R'

end SSet.rightMappingSpaceOver
