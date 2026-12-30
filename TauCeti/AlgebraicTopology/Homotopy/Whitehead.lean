/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.ConnectedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk
public import TauCeti.Topology.Homotopy.MappingCylinder
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.CWComplex.Classical.Cylinder
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Whitehead's theorem

**Whitehead's theorem** says that a weak homotopy equivalence between CW complexes is a homotopy
equivalence (Hatcher, *Algebraic Topology*, Theorem 4.5). This file proves it for spaces of
CW type, using Mathlib's classical CW complexes as models, as
`ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv`, whose
forward map is the given weak homotopy equivalence.

The proof goes through a relative lifting statement
(`ContinuousMap.IsWeakHomotopyEquivalence.exists_extension_comp_homotopicRel`): if `f : X → Y` is a
weak homotopy equivalence and `C` is a CW complex relative to `D`, then a map `g : C → Y` with a
lift `h : D → X` of its restriction to `D` is homotopic relative to `D` to `f ∘ g'` for an extension
`g' : C → X` of `h`. It is enough that `f` is `n`-connected for every `n` such that `C` has
`n`-cells (`ContinuousMap.exists_extension_comp_homotopicRel`), and the proof is in this generality.

* In the mapping cylinder `M_f`, which contains `X` as the bottom face `incl f` and deformation
  retracts onto `Y`, the relative homotopy groups `π_{k+1}(M_f, X, x)` vanish for `k < n` when `f`
  is `n`-connected (`ContinuousMap.IsNConnected.subsingleton_relHomotopyGroup_mappingCylinder`). The
  inclusion `X ↪ M_f` composed with the retraction `M_f → Y` is `f`, so it is as connected as `f`,
  and the exact sequence of the pair `(M_f, X)` does the rest
  (`TauCeti.RelHomotopyGroup.subsingleton_of_injective_of_surjective`).
* The homotopy extension property of `D` in `C` deforms `C → Y ↪ M_f` to a map which is `incl f ∘ h`
  on `D`. The compression lemma (`TauCeti.exists_homotopicRel_range_subset_of_relHomotopyGroup`)
  then deforms it into `X` relative to `D`, and retracting back to `Y` gives the lift.

Such lifts are unique up to homotopy relative to `D`
(`ContinuousMap.IsWeakHomotopyEquivalence.homotopicRel_of_comp_homotopicRel`): for two maps
`g₀, g₁ : C → X` that agree on `D`, a homotopy `f ∘ g₀ ≃ f ∘ g₁` relative to `D` is a map
`C × I → Y` which lifts to `X` over `C × {0, 1} ∪ D × I`, and `C × I` is a CW complex relative to
this subspace (`TauCeti.relCWComplexCylinder`), so the lifting statement applies again. As an
`n`-cell of `C` gives an `(n + 1)`-cell of `C × I`, uniqueness needs `f` to be `(n + 1)`-connected
for every `n` such that `C` has `n`-cells (`ContinuousMap.homotopicRel_of_comp_homotopicRel`).

For `D = ∅` the two statements say that composition with `f` is a bijection `[K, X] → [K, Y]` of
homotopy classes for every CW complex `K` (Hatcher, Proposition 4.22), and hence for every space `K`
of CW type, by composing with a homotopy equivalence and its inverse
(`ContinuousMap.IsWeakHomotopyEquivalence.comp_homotopic_comp_iff` and
`ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic`).

Consequently a map `φ : X → Y`, together with `a : A → X` out of a space of CW type and a weak
homotopy equivalence `b : B → Y`, induces a map `A → B` making the square commute up to homotopy
(`ContinuousMap.IsWeakHomotopyEquivalence.lift`), unique up to homotopy and functorial up to
homotopy in `φ` (Hatcher, Proposition 4.18, for arbitrary CW approximations `a` and `b`).

Applied to the identity of `Y`, when `Y` has CW type, the lift is a map `g : Y → X` with
`f ∘ g ≃ id`. By two out of three, `g` is again a weak homotopy equivalence, so when `X` has CW
type `g` has a right homotopy inverse `h` in turn. Then `f ≃ f ∘ g ∘ h ≃ h`, and so
`g ∘ f ≃ g ∘ h ≃ id`. Unlike Hatcher's proof of Theorem 4.5, this argument needs neither a CW
structure on the mapping cylinder nor cellular approximation: the only cell-by-cell argument is
the skeletal induction inside the compression lemma.

## Main declarations

* `ContinuousMap.IsNConnected.subsingleton_relHomotopyGroup_mappingCylinder`: the relative
  homotopy groups of the mapping cylinder of an `n`-connected map vanish up to dimension `n`.
* `ContinuousMap.isNConnected_iff_subsingleton_relHomotopyGroup_mappingCylinder`: conversely this
  vanishing, with surjectivity on path components, makes the map `n`-connected.
* `ContinuousMap.IsWeakHomotopyEquivalence.subsingleton_relHomotopyGroup_mappingCylinder`: the
  relative homotopy groups of the mapping cylinder of a weak homotopy equivalence vanish.
* `ContinuousMap.exists_extension_comp_homotopicRel` and
  `ContinuousMap.homotopicRel_of_comp_homotopicRel`: relative lifting through a map which is
  connected enough for the dimensions of the cells of a relative CW complex, and uniqueness of the
  lifts up to relative homotopy. The variants with suffix `_subcomplex` are for a subcomplex of a
  relative CW complex.
* `ContinuousMap.IsWeakHomotopyEquivalence.exists_extension_comp_homotopicRel` and
  `ContinuousMap.IsWeakHomotopyEquivalence.homotopicRel_of_comp_homotopicRel`: the case of a weak
  homotopy equivalence, for any relative CW complex.
* `ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic`: maps out of spaces of CW
  type lift through a weak homotopy equivalence up to homotopy.
* `ContinuousMap.IsWeakHomotopyEquivalence.homotopic_of_comp_homotopic` and
  `ContinuousMap.IsWeakHomotopyEquivalence.comp_homotopic_comp_iff`: such lifts are unique up to
  homotopy.
* `ContinuousMap.IsWeakHomotopyEquivalence.lift`: the map induced on CW approximations, with
  `ContinuousMap.IsWeakHomotopyEquivalence.comp_lift_homotopic`,
  `ContinuousMap.IsWeakHomotopyEquivalence.homotopic_lift`,
  `ContinuousMap.IsWeakHomotopyEquivalence.lift_id_homotopic` and
  `ContinuousMap.IsWeakHomotopyEquivalence.lift_comp_homotopic`.
* `ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv`: **Whitehead's theorem**.
* `ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyEquiv_comp_homotopic`: CW approximations
  are unique up to homotopy equivalence.
* `TauCeti.contractibleSpace_of_subsingleton_homotopyGroup`: a weakly contractible space of CW
  type is contractible.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Theorem 4.5 (Whitehead's theorem), Lemma 4.6 (the compression lemma),
  Proposition 4.18 and the uniqueness of CW approximations stated after it, Proposition 4.22, and
  the corollary after Theorem 4.5 on weakly contractible CW complexes.
-/

public section

universe w

open Set Topology Topology.RelCWComplex
open scoped unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {f : C(X, Y)}

/-- The inclusion of the bottom face of the mapping cylinder `M_f` is `n`-connected exactly when `f`
is: composed with the homeomorphism of `X` with the bottom face and with the homotopy equivalence
`M_f → Y`, it is `f`. -/
theorem isNConnected_subtypeVal_range_mappingCylinderIncl_iff {n : ℕ} :
    (ContinuousMap.subtypeVal (range (TauCeti.MappingCylinder.incl f))).IsNConnected n ↔
      f.IsNConnected n := by
  open TauCeti.MappingCylinder in
  conv_rhs => rw [← proj_comp_subtypeVal_comp_inclHomeomorph (f := f), ← homotopyEquiv_toFun]
  rw [(homotopyEquiv f).isWeakHomotopyEquivalence.isNConnected_comp_iff]
  exact (inclHomeomorph f).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_comp_iff'.symm

/-- The relative homotopy groups `π_{k+1}(M_f, X, x)` of the mapping cylinder of an `n`-connected
map `f : X → Y`, relative to its bottom face `X`, are trivial for `k < n` at every basepoint of the
bottom face. Here `k` is the number of cube directions `N`. -/
theorem IsNConnected.subsingleton_relHomotopyGroup_mappingCylinder {n : ℕ}
    (hf : f.IsNConnected n) (N : Type w) [Finite N] (hN : Nat.card N < n)
    (b : range (TauCeti.MappingCylinder.incl f)) :
    Subsingleton (TauCeti.RelHomotopyGroup N
      ⟨TopPair.ofSubset (X := TopCat.of (TauCeti.MappingCylinder f))
        (range (TauCeti.MappingCylinder.incl f)), b⟩) :=
  have hι := isNConnected_subtypeVal_range_mappingCylinderIncl_iff.2 hf
  TauCeti.RelHomotopyGroup.subsingleton_of_injective_of_surjective
    (hι.map_injective N hN b) (hι.map_surjective (Option N) (by rw [Finite.card_option]; lia) b)

/-- **A map is `n`-connected exactly when its mapping cylinder is `n`-connected relative to its
bottom face**: `f : X → Y` is `n`-connected if and only if every point of `Y` is joined by a path to
a point of the image of `f`, and `π_{k+1}(M_f, X, x)` is trivial for every `k < n` and every
basepoint of the bottom face `X` of the mapping cylinder `M_f`. -/
theorem isNConnected_iff_subsingleton_relHomotopyGroup_mappingCylinder {n : ℕ} :
    f.IsNConnected n ↔ (∀ y, ∃ x, Joined (f x) y) ∧
      ∀ k < n, ∀ b : range (TauCeti.MappingCylinder.incl f),
        Subsingleton (TauCeti.RelHomotopyGroup (Fin k)
          ⟨TopPair.ofSubset (X := TopCat.of (TauCeti.MappingCylinder f))
            (range (TauCeti.MappingCylinder.incl f)), b⟩) := by
  refine ⟨fun h ↦ ⟨h.exists_joined, fun k hk ↦
    h.subsingleton_relHomotopyGroup_mappingCylinder _ (by simpa using hk)⟩, fun ⟨h₀, h⟩ ↦
      isNConnected_subtypeVal_range_mappingCylinderIncl_iff.1 <| isNConnected_subtypeVal_iff.2
        ⟨TauCeti.MappingCylinder.exists_mem_range_incl_joined h₀, h⟩⟩

/-- The relative homotopy groups `π_{n+1}(M_f, X, x)` of the mapping cylinder of a weak homotopy
equivalence `f : X → Y`, relative to its bottom face `X`, are trivial at every basepoint of the
bottom face. -/
theorem IsWeakHomotopyEquivalence.subsingleton_relHomotopyGroup_mappingCylinder
    (hf : f.IsWeakHomotopyEquivalence) (N : Type w) [Finite N]
    (b : range (TauCeti.MappingCylinder.incl f)) :
    Subsingleton (TauCeti.RelHomotopyGroup N
      ⟨TopPair.ofSubset (X := TopCat.of (TauCeti.MappingCylinder f))
        (range (TauCeti.MappingCylinder.incl f)), b⟩) :=
  (hf.isNConnected (Nat.card N + 1)).subsingleton_relHomotopyGroup_mappingCylinder N
    (Nat.lt_add_one _) b

section RelativeLifting

variable {X' : Type*} [TopologicalSpace X'] [T2Space X'] {C : Set X'}

/-- **Relative lifting through a connected map.** Let `C` be a relative CW complex with base `D`,
and let `f : X → Y` be `n`-connected for every `n` such that `C` has `n`-cells. If `h : D → X` is a
lift of the restriction of `g : C → Y` to `D`, that is `f ∘ h = g` on `D`, then `h` extends to a
map `g' : C → X` with `f ∘ g'` homotopic to `g` relative to `D`. -/
theorem exists_extension_comp_homotopicRel {D : Set X'} [RelCWComplex C D]
    (hf : ∀ n, Nonempty (cell C n) → f.IsNConnected n) (g : C(C, Y))
    (h : C({x : C | (x : X') ∈ D}, X)) (hh : ∀ a, f (h a) = g a) :
    ∃ g' : C(C, X), (∀ a : {x : C | (x : X') ∈ D}, g' a = h a) ∧
      (f.comp g').HomotopicRel g {x : C | (x : X') ∈ D} := by
  open TauCeti TauCeti.MappingCylinder in
  -- Over `D`, slide `mkBase f ∘ g : C → M_f` down the cylinder to `incl f ∘ h`, and extend this
  -- homotopy to a homotopy `G` over `C`.
  have hD : IsClosed {x : C | (x : X') ∈ D} :=
    (RelCWComplex.isClosedBase C).preimage continuous_subtypeVal
  let H : (((mkBase f).comp g).restrict {x : C | (x : X') ∈ D}).Homotopy ((incl f).comp h) :=
    { toFun p := mkCyl f (unitInterval.symm p.1, h p.2)
      continuous_toFun := by fun_prop
      map_zero_left a := by simp [hh]
      map_one_left a := by simp }
  obtain ⟨g₀, G, hG⟩ := (hasHomotopyExtensionProperty_base (C := C)).exists_homotopy_of_restrict
    hD ((mkBase f).comp g) H
  have hg₀ (a : {x : C | (x : X') ∈ D}) : g₀ a = incl f (h a) := by
    rw [← G.apply_one, hG, H.apply_one, ContinuousMap.comp_apply]
  -- Compress the end of `G` into the bottom face `range (incl f)`, relative to `D`.
  obtain ⟨g₁, hg₁, hrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := C) (D := D) (Y := TopCat.of (MappingCylinder f)) (B := range (incl f))
    (fun hC ↦ exists_mem_range_incl_joined (hf 0 hC).exists_joined)
    (fun n hC b ↦ (hf (n + 1) hC).subsingleton_relHomotopyGroup_mappingCylinder _ (by simp) b) g₀
    (fun a ha ↦ ⟨h ⟨a, ha⟩, (hg₀ ⟨a, ha⟩).symm⟩)
  -- Read the compressed map in `X` through the homeomorphism `X ≃ₜ range (incl f)`.
  let ψ := inclHomeomorph f
  let g' : C(C, X) := ψ.symm.toContinuousMap.comp
    ⟨fun c ↦ (⟨g₁ c, hrange (mem_range_self c)⟩ : range (incl f)), g₁.continuous.subtype_mk _⟩
  have hg' : (incl f).comp g' = g₁ := by
    ext c
    rw [ContinuousMap.comp_apply, ← inclHomeomorph_apply_coe]
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨g₁ c, hrange (mem_range_self c)⟩)
  refine ⟨g', fun a ↦ (isClosedEmbedding_incl (f := f)).injective ?_, ?_⟩
  · rw [← hg₀, ← ContinuousMap.comp_apply, hg']
    exact (hg₁.some.fst_eq_snd a.property).symm
  · -- `f ∘ g' = proj ∘ g₁ ≃ proj ∘ g₀ ≃ proj ∘ mkBase ∘ g = g`, where the projection of `G` is
    -- stationary on `D`.
    have hG' (t : I) (a : {x : C | (x : X') ∈ D}) : proj f (G (t, a)) = g a := by
      rw [hG]
      exact (proj_mkCyl _).trans (hh a)
    have hg₀' : ((proj f).comp g₀).HomotopicRel g {x : C | (x : X') ∈ D} :=
      ⟨{ toHomotopy := (((Homotopy.refl (proj f)).comp G).cast
            (by rw [← comp_assoc, proj_comp_mkBase, id_comp]) rfl).symm
         prop' t a ha := by
          simp [hG' _ ⟨a, ha⟩, hg₀ ⟨a, ha⟩, hh] }⟩
    have h₁ := hg₁.symm.comp_continuousMap (proj f)
    rw [← hg', ← comp_assoc, proj_comp_incl] at h₁
    exact h₁.trans hg₀'

/-- **Relative lifts through a connected map are unique up to homotopy.** Let `C` be a relative CW
complex with base `D`, and let `f : X → Y` be `(n + 1)`-connected for every `n` such that `C` has
`n`-cells. Two maps `g₀, g₁ : C → X` which agree on `D` are homotopic relative to `D` as soon as
`f ∘ g₀` and `f ∘ g₁` are. -/
theorem homotopicRel_of_comp_homotopicRel {D : Set X'} [RelCWComplex C D]
    (hf : ∀ n, Nonempty (cell C n) → f.IsNConnected (n + 1)) {g₀ g₁ : C(C, X)}
    (hg : ∀ x : C, (x : X') ∈ D → g₀ x = g₁ x)
    (h : (f.comp g₀).HomotopicRel (f.comp g₁) {x : C | (x : X') ∈ D}) :
    g₀.HomotopicRel g₁ {x : C | (x : X') ∈ D} := by
  classical
  obtain ⟨F⟩ := h
  -- Read `F` on the cylinder `C × I`, a CW complex relative to `C × {0, 1} ∪ D × I`. There `F`
  -- lifts to the map `L` which is `g₁` on `C × {1}` and `g₀` on `C × {0} ∪ D × I`.
  let _ := TauCeti.relCWComplexCylinder C D
  let B : Set ↥(C ×ˢ (univ : Set I)) := {p | (p : X' × I) ∈ C ×ˢ {0, 1} ∪ D ×ˢ univ}
  let π : C(↥(C ×ˢ (univ : Set I)), C) := ⟨fun p ↦ ⟨p.val.1, p.property.1⟩, by fun_prop⟩
  let Φ : C(↥(C ×ˢ (univ : Set I)), Y) := ⟨fun p ↦ F (p.val.2, π p), by fun_prop⟩
  let l : B → X := fun p ↦ if p.val.val.2 = 1 then g₁ (π p) else g₀ (π p)
  have hl₀ {p : B} (hp : p.val.val.2 = 0 ∨ p.val.val.1 ∈ D) : l p = g₀ (π p) := by
    rcases hp with hp | hp
    · simp [l, hp]
    · simp only [l, hg (π p) hp, ite_self]
  have hl₁ {p : B} (hp : p.val.val.2 = 1) : l p = g₁ (π p) := ite_eq_left hp
  have hB (p : B) : (p.val.val.2 = 0 ∨ p.val.val.1 ∈ D) ∨ p.val.val.2 = 1 := by
    have := p.property
    simp only [B, mem_ofPred_eq, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff] at this
    tauto
  have hl : Continuous l := continuousOn_univ.1 <| .mono (.union_of_isClosed
    ((g₀.comp π).continuous.comp continuous_subtypeVal |>.continuousOn.congr fun p hp ↦ hl₀ hp)
    ((g₁.comp π).continuous.comp continuous_subtypeVal |>.continuousOn.congr fun p hp ↦ hl₁ hp)
    ((isClosed_singleton.preimage (by fun_prop)).union
      ((RelCWComplex.isClosedBase C).preimage (by fun_prop)))
    (isClosed_singleton.preimage (by fun_prop))) fun p _ ↦ hB p
  -- The `(n + 1)`-cells of the cylinder are the `n`-cells of `C`, and it has no `0`-cells.
  obtain ⟨G, hG, -⟩ := exists_extension_comp_homotopicRel (fun
    | 0, ⟨c⟩ => isEmptyElim c
    | n + 1, ⟨c⟩ => hf n ⟨TauCeti.cellCylinderEquiv n c⟩) Φ ⟨l, hl⟩ fun p ↦ by
    rcases hB p with hp | hp
    · refine (congrArg f (hl₀ hp)).trans ?_
      rcases hp with hp | hp
      · simp [Φ, hp]
      · exact (F.eq_fst _ hp).symm
    · refine (congrArg f (hl₁ hp)).trans ?_
      simp [Φ, hp]
  -- The extension of `L` to `C × I` is the homotopy.
  refine ⟨{ toFun q := G ⟨(q.2, q.1), q.2.property, mem_univ _⟩
            continuous_toFun := by fun_prop
            map_zero_left c := ?_
            map_one_left c := ?_
            prop' t c hc := ?_ }⟩
  · exact (hG ⟨⟨(c, 0), c.property, mem_univ _⟩, .inl ⟨c.property, .inl rfl⟩⟩).trans
      (hl₀ (.inl rfl))
  · exact (hG ⟨⟨(c, 1), c.property, mem_univ _⟩, .inl ⟨c.property, .inr rfl⟩⟩).trans (hl₁ rfl)
  · exact (hG ⟨⟨(c, t), c.property, mem_univ _⟩, .inr ⟨hc, mem_univ _⟩⟩).trans (hl₀ (.inr hc))

section Subcomplex

variable {W : Type*} [TopologicalSpace W] [T2Space W] {D : Set W} [RelCWComplex (univ : Set W) D]
  (E : Subcomplex (univ : Set W))

/-- **Lifting through a connected map relative to a subcomplex.** Let `E` be a subcomplex of a
relative CW complex `W`, and let `f : X → Y` be `n`-connected for every `n` such that `W` has an
`n`-cell outside `E`. If `h : E → X` is a lift of the restriction of `g : W → Y` to `E`, then `h`
extends to a map `g' : W → X` with `f ∘ g'` homotopic to `g` relative to `E`. -/
theorem exists_extension_comp_homotopicRel_subcomplex
    (hf : ∀ n, (E.I n)ᶜ.Nonempty → f.IsNConnected n) (g : C(W, Y)) (h : C((E : Set W), X))
    (hh : ∀ a, f (h a) = g a) :
    ∃ g' : C(W, X), (∀ a : (E : Set W), g' a = h a) ∧ (f.comp g').HomotopicRel g E := by
  let e := Homeomorph.Set.univ W
  have hf' n : Nonempty (@cell W _ univ E E.relCWComplex n) → f.IsNConnected n :=
    fun ⟨c⟩ ↦ hf n ⟨_, (E.relCWComplexCellEquiv n c).property⟩
  let _ := E.relCWComplex
  obtain ⟨g', hg', H⟩ := exists_extension_comp_homotopicRel (D := (E : Set W)) hf'
    (g.comp e.toContinuousMap) ⟨fun a ↦ h ⟨a.val, a.property⟩, by fun_prop⟩
    fun a ↦ hh ⟨a.val, a.property⟩
  refine ⟨g'.comp e.symm.toContinuousMap, fun a ↦ hg' ⟨⟨a, mem_univ _⟩, a.property⟩,
    (homotopicRel_comp_homeomorph_iff e).1 ?_⟩
  rw [comp_assoc, comp_assoc, Homeomorph.symm_comp_toContinuousMap, comp_id]
  -- The preimage `e ⁻¹' E` is `{x | (x : W) ∈ E}` by definition.
  exact H

/-- **Lifts relative to a subcomplex are unique up to homotopy.** Let `E` be a subcomplex of a
relative CW complex `W`, and let `f : X → Y` be `(n + 1)`-connected for every `n` such that `W` has
an `n`-cell outside `E`. Two maps `g₀, g₁ : W → X` which agree on `E` are homotopic relative to `E`
as soon as `f ∘ g₀` and `f ∘ g₁` are. -/
theorem homotopicRel_of_comp_homotopicRel_subcomplex
    (hf : ∀ n, (E.I n)ᶜ.Nonempty → f.IsNConnected (n + 1))
    {g₀ g₁ : C(W, X)} (hg : EqOn g₀ g₁ E) (h : (f.comp g₀).HomotopicRel (f.comp g₁) E) :
    g₀.HomotopicRel g₁ E := by
  let e := Homeomorph.Set.univ W
  have hf' n : Nonempty (@cell W _ univ E E.relCWComplex n) → f.IsNConnected (n + 1) :=
    fun ⟨c⟩ ↦ hf n ⟨_, (E.relCWComplexCellEquiv n c).property⟩
  let _ := E.relCWComplex
  -- The preimage `e ⁻¹' E` is `{x | (x : W) ∈ E}` by definition.
  exact (homotopicRel_comp_homeomorph_iff e).1 <| homotopicRel_of_comp_homotopicRel
    (D := (E : Set W)) hf' (fun x hx ↦ hg hx) ((homotopicRel_comp_homeomorph_iff e).2 h)

end Subcomplex

end RelativeLifting

end ContinuousMap

namespace ContinuousMap.IsWeakHomotopyEquivalence

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {f : C(X, Y)}

variable {X' : Type*} [TopologicalSpace X'] [T2Space X'] {C : Set X'}

/-- **Relative lifting through a weak homotopy equivalence.** Let `f : X → Y` be a weak homotopy
equivalence and `C` a relative CW complex with base `D`. If `h : D → X` is a lift of the
restriction of `g : C → Y` to `D`, that is `f ∘ h = g` on `D`, then `h` extends to a map
`g' : C → X` with `f ∘ g'` homotopic to `g` relative to `D`. -/
theorem exists_extension_comp_homotopicRel {D : Set X'} [RelCWComplex C D]
    (hf : f.IsWeakHomotopyEquivalence) (g : C(C, Y)) (h : C({x : C | (x : X') ∈ D}, X))
    (hh : ∀ a, f (h a) = g a) :
    ∃ g' : C(C, X), (∀ a : {x : C | (x : X') ∈ D}, g' a = h a) ∧
      (f.comp g').HomotopicRel g {x : C | (x : X') ∈ D} :=
  ContinuousMap.exists_extension_comp_homotopicRel (fun n _ ↦ hf.isNConnected n) g h hh

/-- **Relative lifts through a weak homotopy equivalence are unique up to homotopy.** Let
`f : X → Y` be a weak homotopy equivalence and `C` a relative CW complex with base `D`. Two maps
`g₀, g₁ : C → X` which agree on `D` are homotopic relative to `D` as soon as `f ∘ g₀` and `f ∘ g₁`
are. -/
theorem homotopicRel_of_comp_homotopicRel {D : Set X'} [RelCWComplex C D]
    (hf : f.IsWeakHomotopyEquivalence) {g₀ g₁ : C(C, X)}
    (hg : ∀ x : C, (x : X') ∈ D → g₀ x = g₁ x)
    (h : (f.comp g₀).HomotopicRel (f.comp g₁) {x : C | (x : X') ∈ D}) :
    g₀.HomotopicRel g₁ {x : C | (x : X') ∈ D} :=
  ContinuousMap.homotopicRel_of_comp_homotopicRel (fun n _ ↦ hf.isNConnected (n + 1)) hg h

variable {K : Type*} [TopologicalSpace K] [hK : TauCeti.CWType K]

/-- Maps out of a space of CW type lift through a weak homotopy equivalence up to homotopy
(the surjectivity half of Hatcher, Proposition 4.22). -/
theorem exists_comp_homotopic (hf : f.IsWeakHomotopyEquivalence) (g : C(K, Y)) :
    ∃ g' : C(K, X), (f.comp g').Homotopic g := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := hK.exists_homotopyEquiv
  obtain ⟨g', -, hg'⟩ := hf.exists_extension_comp_homotopicRel (D := ∅)
    (g.comp e.invFun)
    ⟨fun a ↦ a.property.elim, continuous_iff_continuousAt.2 fun a ↦ a.property.elim⟩
    fun a ↦ a.property.elim
  refine ⟨g'.comp e.toFun, ?_⟩
  have h := hg'.homotopic.comp (ContinuousMap.Homotopic.refl e.toFun)
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc] at h
  exact h.trans (by simpa only [ContinuousMap.comp_id] using
    (ContinuousMap.Homotopic.refl g).comp e.left_inv)

/-- **Lifts through a weak homotopy equivalence are unique up to homotopy** (the injectivity half
of Hatcher, Proposition 4.22). If `f : X → Y` is a weak homotopy equivalence and `K` has CW type,
then two maps `g₀, g₁ : K → X` are homotopic as soon as `f ∘ g₀` and `f ∘ g₁` are. -/
theorem homotopic_of_comp_homotopic (hf : f.IsWeakHomotopyEquivalence) {g₀ g₁ : C(K, X)}
    (h : (f.comp g₀).Homotopic (f.comp g₁)) : g₀.Homotopic g₁ := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := hK.exists_homotopyEquiv
  -- Transport to the CW complex `C` along `e : K ≃ₕ C`, and back.
  have he := h.comp (ContinuousMap.Homotopic.refl e.invFun)
  rw [comp_assoc, comp_assoc] at he
  have hC := (hf.homotopicRel_of_comp_homotopicRel (D := ∅) (fun _ hx ↦ hx.elim)
    (by simpa using he)).homotopic
  have h₀ := (ContinuousMap.Homotopic.refl g₀).comp e.left_inv
  have h₁ := (ContinuousMap.Homotopic.refl g₁).comp e.left_inv
  rw [comp_id, ← comp_assoc] at h₀ h₁
  exact h₀.symm.trans ((hC.comp (ContinuousMap.Homotopic.refl e.toFun)).trans h₁)

/-- **Composition with a weak homotopy equivalence is injective on homotopy classes** of maps
out of a space of CW type (Hatcher, Proposition 4.22): `f ∘ g₀ ≃ f ∘ g₁` exactly when
`g₀ ≃ g₁`. Surjectivity is `ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic`. -/
@[simp]
theorem comp_homotopic_comp_iff (hf : f.IsWeakHomotopyEquivalence) {g₀ g₁ : C(K, X)} :
    (f.comp g₀).Homotopic (f.comp g₁) ↔ g₀.Homotopic g₁ :=
  ⟨hf.homotopic_of_comp_homotopic, (ContinuousMap.Homotopic.refl f).comp⟩

variable [TauCeti.CWType X] [TauCeti.CWType Y]

/-- **Whitehead's theorem** (Hatcher, Theorem 4.5). A weak homotopy equivalence `f` between spaces
of CW type is a homotopy equivalence. This is the homotopy equivalence whose forward map is `f`
itself (`ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun`); its homotopy inverse is a
lift of the identity through `f` given by
`ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic`. -/
noncomputable def homotopyEquiv (hf : f.IsWeakHomotopyEquivalence) : X ≃ₕ Y :=
  have hfg := (hf.exists_comp_homotopic (ContinuousMap.id Y)).choose_spec
  { toFun := f
    invFun := (hf.exists_comp_homotopic (ContinuousMap.id Y)).choose
    left_inv := by
      -- The homotopy inverse `g` is a weak homotopy equivalence by two out of three, so it has a
      -- right homotopy inverse `h`; then `f ≃ f ∘ g ∘ h ≃ h` and `g ∘ f ≃ g ∘ h ≃ id`.
      set g := (hf.exists_comp_homotopic (ContinuousMap.id Y)).choose
      obtain ⟨h, hgh⟩ := (hf.of_postcomp (IsWeakHomotopyEquivalence.id.of_homotopic hfg.symm))
        |>.exists_comp_homotopic (ContinuousMap.id X)
      have hfh : f.Homotopic h := by
        have := (ContinuousMap.Homotopic.refl f).comp hgh.symm
        have hfgh := hfg.comp (ContinuousMap.Homotopic.refl h)
        rw [comp_id, ← comp_assoc] at this
        rw [id_comp] at hfgh
        exact this.trans hfgh
      exact ((ContinuousMap.Homotopic.refl g).comp hfh).trans hgh
    right_inv := hfg }

@[simp]
theorem homotopyEquiv_toFun (hf : f.IsWeakHomotopyEquivalence) : hf.homotopyEquiv.toFun = f :=
  (rfl)

end ContinuousMap.IsWeakHomotopyEquivalence

namespace ContinuousMap.IsWeakHomotopyEquivalence

variable {A A' B D X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TauCeti.CWType A]

/-- **CW approximations are unique up to homotopy equivalence** (Hatcher, after Proposition 4.18).
If `a : A → X` and `a' : A' → X` are weak homotopy equivalences out of spaces of CW type, there is
a homotopy equivalence `e : A ≃ₕ A'` with `a' ∘ e ≃ a`. -/
theorem exists_homotopyEquiv_comp_homotopic [TauCeti.CWType A'] {a : C(A, X)} {a' : C(A', X)}
    (ha : a.IsWeakHomotopyEquivalence) (ha' : a'.IsWeakHomotopyEquivalence) :
    ∃ e : A ≃ₕ A', (a'.comp e.toFun).Homotopic a := by
  obtain ⟨g, hg⟩ := ha'.exists_comp_homotopic a
  -- `a' ∘ g ≃ a` is a weak homotopy equivalence, so `g` is one by two out of three.
  have hg' : g.IsWeakHomotopyEquivalence := ha'.of_postcomp (ha.of_homotopic hg.symm)
  exact ⟨hg'.homotopyEquiv, by rwa [homotopyEquiv_toFun]⟩

/-- The map `A → B` induced by `φ : X → Y` between spaces over `X` and `Y`: given `a : A → X` with
`A` of CW type and a weak homotopy equivalence `b : B → Y`, a lift of `φ ∘ a` through `b`, so that
the square of `φ` and the lift with `a` and `b` commutes up to homotopy
(`ContinuousMap.IsWeakHomotopyEquivalence.comp_lift_homotopic`). It is determined up to homotopy
by this property (`ContinuousMap.IsWeakHomotopyEquivalence.homotopic_lift`). -/
noncomputable def lift {b : C(B, Y)} (hb : b.IsWeakHomotopyEquivalence) (a : C(A, X))
    (φ : C(X, Y)) : C(A, B) :=
  (hb.exists_comp_homotopic (φ.comp a)).choose

/-- The square of `φ` and its lift commutes up to homotopy: `b ∘ lift ≃ φ ∘ a`. -/
theorem comp_lift_homotopic {b : C(B, Y)} (hb : b.IsWeakHomotopyEquivalence) (a : C(A, X))
    (φ : C(X, Y)) : (b.comp (hb.lift a φ)).Homotopic (φ.comp a) :=
  (hb.exists_comp_homotopic (φ.comp a)).choose_spec

/-- **Uniqueness of the lift.** Every map `ψ : A → B` with `b ∘ ψ ≃ φ ∘ a` is homotopic to the
lift of `φ`. -/
theorem homotopic_lift {b : C(B, Y)} (hb : b.IsWeakHomotopyEquivalence) {a : C(A, X)}
    {φ : C(X, Y)} {ψ : C(A, B)} (hψ : (b.comp ψ).Homotopic (φ.comp a)) :
    ψ.Homotopic (hb.lift a φ) :=
  hb.homotopic_of_comp_homotopic (hψ.trans (hb.comp_lift_homotopic a φ).symm)

/-- Homotopic maps have homotopic lifts. -/
theorem lift_homotopic_of_homotopic {b : C(B, Y)} (hb : b.IsWeakHomotopyEquivalence)
    (a : C(A, X)) {φ φ' : C(X, Y)} (h : φ.Homotopic φ') :
    (hb.lift a φ).Homotopic (hb.lift a φ') :=
  hb.homotopic_lift ((hb.comp_lift_homotopic a φ).trans (h.comp (Homotopic.refl _)))

/-- **The identity lifts to the identity up to homotopy.** -/
theorem lift_id_homotopic {a : C(A, X)} (ha : a.IsWeakHomotopyEquivalence) :
    (ha.lift a (ContinuousMap.id X)).Homotopic (ContinuousMap.id A) :=
  (ha.homotopic_lift (φ := ContinuousMap.id X) (ψ := ContinuousMap.id A)
    (by rw [comp_id, id_comp])).symm

/-- **Composites lift to composites up to homotopy**: the lift of `χ ∘ φ` is homotopic to the
composite of the lifts of `φ` and `χ`. -/
theorem lift_comp_homotopic [TauCeti.CWType B] {b : C(B, Y)} {d : C(D, Z)}
    (hb : b.IsWeakHomotopyEquivalence) (hd : d.IsWeakHomotopyEquivalence) (a : C(A, X))
    (χ : C(Y, Z)) (φ : C(X, Y)) :
    (hd.lift a (χ.comp φ)).Homotopic ((hd.lift b χ).comp (hb.lift a φ)) := by
  refine (hd.homotopic_lift ?_).symm
  -- `d ∘ lift χ ∘ lift φ ≃ χ ∘ b ∘ lift φ ≃ χ ∘ φ ∘ a`.
  have h₁ := (hd.comp_lift_homotopic b χ).comp (Homotopic.refl (hb.lift a φ))
  have h₂ := (Homotopic.refl χ).comp (hb.comp_lift_homotopic a φ)
  rw [comp_assoc] at h₁ ⊢
  exact h₁.trans h₂

/-- **The lift of `φ` is a weak homotopy equivalence exactly when `φ` is**, when `a` is also a
weak homotopy equivalence. -/
@[simp]
theorem isWeakHomotopyEquivalence_lift_iff {a : C(A, X)} {b : C(B, Y)}
    (ha : a.IsWeakHomotopyEquivalence) (hb : b.IsWeakHomotopyEquivalence) {φ : C(X, Y)} :
    (hb.lift a φ).IsWeakHomotopyEquivalence ↔ φ.IsWeakHomotopyEquivalence := by
  have h := hb.comp_lift_homotopic a φ
  refine ⟨fun hψ ↦ ha.of_precomp ((hb.comp hψ).of_homotopic h), fun hφ ↦ ?_⟩
  exact hb.of_postcomp ((hφ.comp ha).of_homotopic h.symm)

end ContinuousMap.IsWeakHomotopyEquivalence

/-- Between spaces of CW type, a map is a weak homotopy equivalence exactly when it is
the forward map of a homotopy equivalence. -/
theorem ContinuousMap.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TauCeti.CWType X] [TauCeti.CWType Y] (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence ↔ ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f :=
  ⟨fun hf ↦ ⟨hf.homotopyEquiv, hf.homotopyEquiv_toFun⟩,
    fun ⟨e, he⟩ ↦ he ▸ e.isWeakHomotopyEquivalence⟩

/-- **A weakly contractible space of CW type is contractible** (Hatcher, the corollary after
Theorem 4.5). A path-connected space of CW type whose homotopy groups in every positive dimension
vanish at one base point is contractible: its map to a point is a weak homotopy equivalence, hence
a homotopy equivalence by Whitehead's theorem. -/
theorem TauCeti.contractibleSpace_of_subsingleton_homotopyGroup {X : Type w} [TopologicalSpace X]
    [TauCeti.CWType X] [PathConnectedSpace X] (x : X)
    (h : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x)) : ContractibleSpace X := by
  let f : C(X, PUnit.{w + 1}) := ContinuousMap.const X PUnit.unit
  have hf : f.IsWeakHomotopyEquivalence := by
    refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective x).2 fun n ↦ ?_
    have : Subsingleton (π_ n X x) := by
      cases n with
      | zero => exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
      | succ n => exact h n
    exact Function.bijective_of_subsingleton' _
  exact hf.homotopyEquiv.contractibleSpace
