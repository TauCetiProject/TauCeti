/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.AlgebraicTopology.Singular.CompactSupport
public import TauCeti.Topology.CWComplex.Classical.CellularApproximation
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
public import TauCeti.Topology.CWComplex.Classical.MappingCylinder
public import TauCeti.Topology.CWComplex.Classical.SequentialColimit
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation

/-!
# CW approximation of filtered spaces

Let `Y` be a space with an increasing family `X q` of subspaces, `q : ℤ`, which is constant below
some index. We construct a CW complex `W` with an increasing family of subcomplexes `W q` which
exhausts it, and a map `φ : W ⟶ Y` which carries `W q` to `X q` by a weak homotopy equivalence for
every `q` (`TauCeti.nonempty_filteredCWApproximation`). When every compact subset of `Y` lies in one
of the `X q`, the map `φ` itself is a weak homotopy equivalence
(`TauCeti.FilteredCWApproximation.isWeakHomotopyEquivalence_map`). The main example is the family of
the preimages of the skeleta of a relative CW complex `C` in `B` under a map `p : E ⟶ B`
(`TauCeti.nonempty_filteredCWApproximation_preimageSkeleton`), which defines the Serre spectral
sequence. No fibration property of `p` is needed.

The construction is a telescope. Given a CW complex `Z` and a map `f : Z → X`, lift `f` to a CW
approximation `Γ → X` up to homotopy, and make the lift `g : Z → Γ` cellular. The mapping cylinder
of `g` is a CW complex which contains `Z` as a subcomplex, and the homotopy extends `f` to a map
from the mapping cylinder to `X`, which is a weak homotopy equivalence because its restriction to
`Γ` is (`TauCeti.exists_cwComplex_isWeakHomotopyEquivalence_comp_eq`). Starting from a CW
approximation of the first stage and repeating this for `W q → X q ⊆ X (q + 1)` gives a sequence of
CW complexes, each a subcomplex of the next, with weak homotopy equivalences to the stages
(`TauCeti.exists_cwComplex_natTrans_isWeakHomotopyEquivalence`), and `W` is its union,
with the weak topology.

The relative CW approximations of `TauCeti.exists_relCWComplex_isWeakHomotopyEquivalence` are not
used: they attach cells along maps which need not be cellular, so that their result is a CW complex
relative to the source, and not a CW complex with the source as a subcomplex.

## Main definitions

* `TauCeti.FilteredCWApproximation`: a filtered CW approximation of a family `X : ℤ → Set Y`.

## Main results

* `TauCeti.exists_cwComplex_isWeakHomotopyEquivalence_comp_eq`: a map from a CW complex to a space
  is the inclusion of a subcomplex followed by a weak homotopy equivalence.
* `TauCeti.exists_cwComplex_natTrans_isWeakHomotopyEquivalence`: CW approximation of a sequence
  of spaces.
* `TauCeti.nonempty_filteredCWApproximation`: existence of filtered CW approximations.
* `TauCeti.FilteredCWApproximation.isWeakHomotopyEquivalence_map`: the total map is a weak homotopy
  equivalence when the family absorbs the compact subsets.
* `TauCeti.nonempty_filteredCWApproximation_preimageSkeleton` and
  `TauCeti.FilteredCWApproximation.isWeakHomotopyEquivalence_map_preimageSkeleton`: the case of the
  preimages of the skeleta of a relative CW complex.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4.8 (cellular
  approximation) and Section 4.1 (CW approximation).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

/-- **Every map from a CW complex is a subcomplex inclusion followed by a weak homotopy
equivalence** from a CW complex: the mapping cylinder of a cellular lift of the map to a CW
approximation of the target. The map `i` carries the characteristic maps of `Z` to
characteristic maps of `W`. -/
theorem exists_cwComplex_isWeakHomotopyEquivalence_comp_eq {Z : Type u} [TopologicalSpace Z]
    [T2Space Z] [CWComplex (univ : Set Z)] {X : TopCat.{u}} (f : C(Z, X)) :
    ∃ (W : TopCat.{u}) (_ : T2Space W) (_ : CWComplex (univ : Set W)) (i : C(Z, W)) (φ : C(W, X))
      (ι : ∀ n, cell (univ : Set Z) n → cell (univ : Set W) n),
      IsClosedEmbedding i ∧ (∀ n c, ⇑(map n (ι n c)) = i ∘ map n c) ∧ φ.comp i = f ∧
        φ.IsWeakHomotopyEquivalence := by
  have hγ := isWeakHomotopyEquivalence_sigmaCWApproximationMap X
  have := CWType.of_cwComplex_univ Z
  -- Lift `f` to the CW approximation of `X`, and make the lift cellular.
  obtain ⟨g₀, hg₀⟩ := hγ.exists_comp_homotopic f
  obtain ⟨g, hg, hgg⟩ : ∃ g : C(Z, sigmaCWApproximation X), (∀ n : ℕ, MapsTo g
      (skeletonLT (univ : Set Z) (n : ℕ∞))
        (skeletonLT (univ : Set (sigmaCWApproximation X)) (n : ℕ∞))) ∧ g₀.Homotopic g := by
    let j : C((univ : Set Z), Z) := .subtypeVal univ
    let v : C((univ : Set (sigmaCWApproximation X)), sigmaCWApproximation X) := .subtypeVal univ
    let j' : C(Z, (univ : Set Z)) := ⟨fun z ↦ ⟨z, trivial⟩, by fun_prop⟩
    let v' : C(sigmaCWApproximation X, (univ : Set (sigmaCWApproximation X))) :=
      ⟨fun z ↦ ⟨z, trivial⟩, by fun_prop⟩
    obtain ⟨g, hg, hgg⟩ := exists_isCellular_homotopic (TopCat.ofHom ((v'.comp g₀).comp j))
    exact ⟨(v.comp g.hom).comp j', fun n z hz ↦ hg n (x := ⟨z, trivial⟩) hz,
      ((ContinuousMap.Homotopic.refl v).comp hgg).comp (.refl j')⟩
  -- The mapping cylinder of `g` maps to `X` by a homotopy from `f` to the composite with `g`.
  obtain ⟨H⟩ : f.Homotopic ((sigmaCWApproximationMap X).hom.comp g) :=
    hg₀.symm.trans ((ContinuousMap.Homotopic.refl _).comp hgg)
  let φ : C(MappingCylinder g, X) :=
    MappingCylinder.lift H.toContinuousMap (sigmaCWApproximationMap X).hom H.apply_one
  have hφ : φ.comp (MappingCylinder.mkBase g) = (sigmaCWApproximationMap X).hom :=
    ContinuousMap.ext fun y ↦ MappingCylinder.lift_mkBase _ y
  let := MappingCylinder.t2Space_of_cwComplex g
  let := MappingCylinder.cwComplex g hg
  refine ⟨TopCat.of (MappingCylinder g), inferInstance, MappingCylinder.cwComplex g hg,
    MappingCylinder.incl g, φ, MappingCylinder.inclCell hg, MappingCylinder.isClosedEmbedding_incl,
    MappingCylinder.coe_map_inclCell hg, ?_, ?_⟩
  · ext x
    exact (congrArg φ (MappingCylinder.incl_apply x)).trans <|
      (MappingCylinder.lift_mkCyl (f := g) H.apply_one (0, x)).trans (H.apply_zero x)
  · have h : (MappingCylinder.mkBase g).IsWeakHomotopyEquivalence := by
      convert (MappingCylinder.homotopyEquiv g).symm.isWeakHomotopyEquivalence using 1
      exact ContinuousMap.ext fun y ↦ (MappingCylinder.homotopyEquiv_symm_apply y).symm
    exact h.of_precomp (hφ ▸ hγ)

/-- A Hausdorff CW complex with a weak homotopy equivalence to `X`. -/
private structure Approx (X : TopCat.{u}) where
  space : TopCat.{u}
  t2 : T2Space space
  cw : CWComplex (univ : Set space)
  map : C(space, X)
  isWeak : map.IsWeakHomotopyEquivalence

attribute [local instance] Approx.t2 Approx.cw

namespace Approx

variable {X Y : TopCat.{u}}

private theorem exists_next (A : Approx X) (f : X ⟶ Y) : ∃ (B : Approx Y) (i : C(A.space, B.space))
    (ι : ∀ n, cell (univ : Set A.space) n → cell (univ : Set B.space) n),
    IsClosedEmbedding i ∧ (∀ n c, ⇑(RelCWComplex.map n (ι n c)) = i ∘ RelCWComplex.map n c) ∧
      B.map.comp i = f.hom.comp A.map := by
  obtain ⟨W, h₁, h₂, i, φ, ι, hi, hι, hφ, hw⟩ :=
    exists_cwComplex_isWeakHomotopyEquivalence_comp_eq (f.hom.comp A.map)
  exact ⟨⟨W, h₁, h₂, φ, hw⟩, i, ι, hi, hι, hφ⟩

private def next (A : Approx X) (f : X ⟶ Y) : Approx Y := (A.exists_next f).choose

private def incl (A : Approx X) (f : X ⟶ Y) : C(A.space, (A.next f).space) :=
  (A.exists_next f).choose_spec.choose

private def cellMap (A : Approx X) (f : X ⟶ Y) :
    ∀ n, cell (univ : Set A.space) n → cell (univ : Set (A.next f).space) n :=
  (A.exists_next f).choose_spec.choose_spec.choose

private theorem isClosedEmbedding_incl (A : Approx X) (f : X ⟶ Y) :
    IsClosedEmbedding (A.incl f) :=
  (A.exists_next f).choose_spec.choose_spec.choose_spec.1

private theorem coe_map_cellMap (A : Approx X) (f : X ⟶ Y) (n : ℕ)
    (c : cell (univ : Set A.space) n) :
    ⇑(RelCWComplex.map n (A.cellMap f n c)) = A.incl f ∘ RelCWComplex.map n c :=
  (A.exists_next f).choose_spec.choose_spec.choose_spec.2.1 n c

private theorem map_comp_incl (A : Approx X) (f : X ⟶ Y) :
    (A.next f).map.comp (A.incl f) = f.hom.comp A.map :=
  (A.exists_next f).choose_spec.choose_spec.choose_spec.2.2

end Approx

/-- **CW approximation of a sequence of spaces.** For every sequence `G` of spaces there are a
sequence `F` of Hausdorff CW complexes, whose maps are inclusions of subcomplexes, and a map of
sequences `α : F ⟶ G` consisting of weak homotopy equivalences. -/
theorem exists_cwComplex_natTrans_isWeakHomotopyEquivalence (G : ℕ ⥤ TopCat.{u}) :
    ∃ (F : ℕ ⥤ TopCat.{u}) (_ : ∀ k, T2Space (F.obj k)) (_ : ∀ k, CWComplex (univ : Set (F.obj k)))
      (ι : ∀ k n, cell (univ : Set (F.obj k)) n → cell (univ : Set (F.obj (k + 1))) n)
      (α : F ⟶ G), (∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ))) ∧
        (∀ (k n : ℕ) c, ⇑(map n (ι k n c)) = F.map (homOfLE k.le_succ) ∘ map n c) ∧
          ∀ k, (α.app k).hom.IsWeakHomotopyEquivalence := by
  let A (k : ℕ) : Approx (G.obj k) := Nat.rec (motive := fun k ↦ Approx (G.obj k))
    ⟨sigmaCWApproximation (G.obj 0), inferInstance, inferInstance, _,
      isWeakHomotopyEquivalence_sigmaCWApproximationMap _⟩
    (fun k A ↦ A.next (G.map (homOfLE k.le_succ))) k
  let i (k : ℕ) : (A k).space ⟶ (A (k + 1)).space := TopCat.ofHom ((A k).incl _)
  let F : ℕ ⥤ TopCat.{u} := Functor.ofSequence i
  have hF (k : ℕ) : F.map (homOfLE k.le_succ) = i k := Functor.ofSequence_map_homOfLE_succ i k
  refine ⟨F, fun k ↦ (A k).t2, fun k ↦ (A k).cw, fun k ↦ (A k).cellMap _,
    NatTrans.ofSequence (fun k ↦ TopCat.ofHom (A k).map) fun k ↦ ?_, fun k ↦ ?_, fun k n c ↦ ?_,
    fun k ↦ (A k).isWeak⟩
  · rw [hF]
    exact congrArg TopCat.ofHom ((A k).map_comp_incl _)
  · rw [hF]
    exact (A k).isClosedEmbedding_incl _
  · rw [hF]
    exact (A k).coe_map_cellMap _ n c

/-- A **filtered CW approximation** of a space `Y` with a family `X q` of subspaces, `q : ℤ`: a
Hausdorff CW complex `space` with an increasing family of subcomplexes `stage q` which cover it, and
a map `space ⟶ Y` which restricts to a weak homotopy equivalence `stage q → X q` for every `q`. -/
structure FilteredCWApproximation {Y : TopCat.{u}} (X : ℤ → Set Y) where
  /-- The approximating space. -/
  space : TopCat.{u}
  /-- The approximating space is Hausdorff. -/
  t2Space : T2Space space
  /-- The CW structure of the approximating space. -/
  cwComplex : CWComplex (univ : Set space)
  /-- The stages of the filtration of the approximating space. -/
  stage : ℤ → Subcomplex (univ : Set space)
  /-- The stages increase. -/
  monotone_stage : Monotone stage
  /-- The stages cover the approximating space. -/
  iUnion_stage : ⋃ q, (stage q : Set space) = univ
  /-- The map of the approximating space to `Y`. -/
  map : space ⟶ Y
  /-- The map preserves the filtrations. -/
  mapsTo (q : ℤ) : MapsTo map (stage q) (X q)
  /-- The map is a weak homotopy equivalence on every stage. -/
  isWeakHomotopyEquivalence_restrict (q : ℤ) : ContinuousMap.IsWeakHomotopyEquivalence
    (⟨(mapsTo q).restrict, map.hom.continuous.restrict (mapsTo q)⟩ :
      C((stage q : Set space), X q))

namespace FilteredCWApproximation

attribute [instance] t2Space cwComplex

variable {Y : TopCat.{u}} {X : ℤ → Set Y}

/-- The stages of a filtered CW approximation, as subsets, increase. -/
theorem monotone_coe_stage (A : FilteredCWApproximation X) :
    Monotone fun q ↦ (A.stage q : Set A.space) :=
  fun _ _ h ↦ A.monotone_stage h

/-- Every compact subset of a filtered CW approximation lies in a stage. -/
theorem exists_subset_stage (A : FilteredCWApproximation X) {K : Set A.space} (hK : IsCompact K) :
    ∃ q, K ⊆ A.stage q :=
  exists_subset_subcomplex_of_isCompact A.monotone_stage.directed_le hK
    ((subset_univ K).trans A.iUnion_stage.ge)

/-- **The total map of a filtered CW approximation is a weak homotopy equivalence** when every
compact subset of `Y` lies in one of the subspaces `X q`. -/
theorem isWeakHomotopyEquivalence_map (A : FilteredCWApproximation X) (hX : Monotone X)
    (hXK : ∀ K : Set Y, IsCompact K → ∃ q, K ⊆ X q) : A.map.hom.IsWeakHomotopyEquivalence := by
  refine Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence_of_natTrans
    (c := subsetCocone A.monotone_coe_stage) (d := subsetCocone hX)
    (α := { app q :=
            TopCat.ofHom ⟨(A.mapsTo q).restrict, A.map.hom.continuous.restrict (A.mapsTo q)⟩ })
    (φ := A.map)
    (TopCat.isCoherentCompactApprox_of_isEmbedding (fun _ ↦ .subtypeVal) fun K hK ↦ ?_)
    (TopCat.isCoherentCompactApprox_of_isEmbedding (fun _ ↦ .subtypeVal) fun K hKc ↦ ?_)
    A.isWeakHomotopyEquivalence_restrict (fun _ ↦ rfl)
  · exact (A.exists_subset_stage hK).imp fun _ h x hx ↦ ⟨⟨x, h hx⟩, rfl⟩
  · exact (hXK K hKc).imp fun _ h x hx ↦ ⟨⟨x, h hx⟩, rfl⟩

end FilteredCWApproximation

/-- **Existence of filtered CW approximations.** An increasing family `X q` of subspaces of a space
`Y`, `q : ℤ`, which is constant below some index `a` has a filtered CW approximation: iterate the
factorization of `TauCeti.exists_cwComplex_isWeakHomotopyEquivalence_comp_eq` and pass to the
colimit. The iteration has to start somewhere, which is what the hypothesis on `a` is for. -/
theorem nonempty_filteredCWApproximation {Y : TopCat.{u}} {X : ℤ → Set Y} (hX : Monotone X) {a : ℤ}
    (ha : ∀ q ≤ a, X q = X a) : Nonempty (FilteredCWApproximation X) := by
  have hA : Monotone fun k : ℕ ↦ X (a + k) := fun _ _ h ↦ hX (by lia)
  obtain ⟨F, _, _, ι, α, hF, hι, hα⟩ :=
    exists_cwComplex_natTrans_isWeakHomotopyEquivalence (subsetDiagram hA)
  let c := colimit.cocone F
  have hc : IsColimit c := colimit.isColimit F
  let φ : c.pt ⟶ Y := hc.desc ((Cocone.precompose α).obj (subsetCocone hA))
  have hφ (k : ℕ) (x : F.obj k) : φ (c.ι.app k x) = (α.app k x).val :=
    ConcreteCategory.congr_hom (hc.fac ((Cocone.precompose α).obj (subsetCocone hA)) k) x
  let := cwComplexOfIsColimit hF hι hc
  let S := cwComplexOfIsColimitSubcomplex hF hι hc
  have hS (k : ℕ) (T : Set Y) (hT : T = X (a + k)) : ∃ h : MapsTo φ (S k) T,
      ContinuousMap.IsWeakHomotopyEquivalence
        (⟨h.restrict, φ.hom.continuous.restrict h⟩ : C((S k : Set c.pt), T)) := by
    subst hT
    -- On the stage `S k ≃ F k`, the map `φ` is `α.app k`.
    let e : S k ≃ₜ F.obj k := cwComplexOfIsColimitSubcomplexHomeomorph hF hι hc k
    have he (x : S k) : φ x = (α.app k (e x)).val :=
      (congrArg φ (ι_app_cwComplexOfIsColimitSubcomplexHomeomorph hF hι hc k x).symm).trans
        (hφ k _)
    refine ⟨fun x hx ↦ (he ⟨x, hx⟩).symm ▸ (α.app k _).property, ?_⟩
    exact (congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
      Subtype.ext (he x))).mpr ((hα k).comp e.toHomotopyEquiv.isWeakHomotopyEquivalence)
  have hq (q : ℤ) : X q = X (a + (q - a).toNat) := by
    obtain h | h := le_total q a
    · rw [ha q h, Int.toNat_of_nonpos (by lia)]
      simp
    · congr 1
      lia
  exact ⟨{
    space := c.pt
    t2Space := t2Space_of_isColimit_cwComplex hF hι hc
    cwComplex := inferInstance
    stage q := S (q - a).toNat
    monotone_stage := fun _ _ h ↦ monotone_cwComplexOfIsColimitSubcomplex hF hι hc
      (Int.toNat_le_toNat (by lia))
    iUnion_stage := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1
        ((iUnion_coe_cwComplexOfIsColimitSubcomplex hF hι hc).ge (mem_univ x))
      refine mem_iUnion.2 ⟨a + k, ?_⟩
      rwa [add_sub_cancel_left, Int.toNat_natCast]
    map := φ
    mapsTo q := (hS _ _ (hq q)).choose
    isWeakHomotopyEquivalence_restrict q := (hS _ _ (hq q)).choose_spec }⟩

section Skeleton

variable {E B : TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] (p : E ⟶ B)

/-- **Filtered CW approximation over a CW complex.** Let `C` be a relative CW complex in `B` and
`p : E ⟶ B` any map. Then `E`, with the preimages of the skeleta of `C`, has a filtered CW
approximation. -/
theorem nonempty_filteredCWApproximation_preimageSkeleton :
    Nonempty (FilteredCWApproximation (preimageSkeleton C p)) :=
  nonempty_filteredCWApproximation (monotone_preimageSkeleton p) (a := -1) fun q hq ↦ by
    rw [preimageSkeleton_of_neg p (by lia), preimageSkeleton_of_neg p (by lia)]

/-- When `p : E ⟶ B` takes values in the relative CW complex `C`, the total map of a filtered CW
approximation of `E`, with the preimages of the skeleta of `C`, is a weak homotopy equivalence. -/
theorem FilteredCWApproximation.isWeakHomotopyEquivalence_map_preimageSkeleton
    (A : FilteredCWApproximation (preimageSkeleton C p)) (hp : range p ⊆ C) :
    A.map.hom.IsWeakHomotopyEquivalence :=
  A.isWeakHomotopyEquivalence_map (monotone_preimageSkeleton p) fun _ hK ↦
    exists_subset_preimageSkeleton_of_isCompact p.hom.continuous hp hK

end Skeleton

end TauCeti
