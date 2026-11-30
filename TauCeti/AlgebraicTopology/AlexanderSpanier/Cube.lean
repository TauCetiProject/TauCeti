/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Excision
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Suspension
public import TauCeti.Topology.Homotopy.Cube.Basic
import Mathlib.Data.Fintype.Option

/-!
# The relative suspension isomorphism and the cohomology of cube pairs

Let `W` be a compact uniform space, for instance a compact metric space, and `D ⊆ W` a closed
subspace. The **relative cylinder** over `(W, D)` is the pair `(W × I, ∂)`, `I = [0, 1]`, whose
boundary is

`∂ = W × {0, 1} ∪ D × I` (`TauCeti.AlexanderSpanier.cylinderBoundary`).

This file proves the **relative suspension isomorphism** of Alexander–Spanier cohomology

`Σ : Hⁿ(W, D; Λ) ≅ H^{n+1}(W × I, ∂; Λ)`

(`TauCeti.AlexanderSpanier.relativeSuspension`,
`TauCeti.AlexanderSpanier.bijective_relativeSuspension` and
`TauCeti.AlexanderSpanier.relativeSuspensionEquiv`). Write `L = W × {0} ∪ D × I` for the bottom
and the sides, a closed subset of `∂`. The suspension is the composite

`Hⁿ(W, D; Λ) ≅ Hⁿ(∂, L; Λ) → Hⁿ(∂; Λ) → H^{n+1}(W × I, ∂; Λ)`

of the inverse of restriction to the top `(W × {1}, D × {1})`, the map of the pair `(∂, L)` and
the connecting morphism of the pair `(W × I, ∂)`:

* restriction to the top is an isomorphism by excision for the closed cover `∂ = L ∪ W × {1}`
  (`TauCeti.AlexanderSpanier.excisionIsoOfIsClosed`), whose pieces meet in `D × {1}`;
* the cylinder `W × I` and the bottom and the sides `L` both deform onto `W × {0}`, the latter
  through `(w, t) ↦ (w, (1 - s) t)`, so every class of `W × I` is pulled back from `W`
  (`TauCeti.AlexanderSpanier.cohomologyMap_fst_surjective`) and restriction from `∂` to `L` is
  split surjective. The exact sequences of the two pairs then make the composite bijective.

The suspension is linear over the cohomology of `W` up to the Koszul sign,
`Σ (α ⌣ c) = (-1) ^ p p^* α ⌣ Σ c` for `α ∈ Hᵖ(W; Λ)` and the projection `p : W × I → W`
(`TauCeti.AlexanderSpanier.relativeSuspension_relativeCohomologyCup`). So if `π : W → Y` is
continuous and `u ∈ H^K(W, D; Λ)` makes `v ↦ π^* v ⌣ u` a bijection
`Hʲ(Y; Λ) → H^{j+K}(W, D; Λ)` in every degree `j`, then `Σ u` has the same property in degree
`K + 1` for the relative cylinder
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_relativeSuspension`). This property is
also invariant under homotopy equivalences of pairs commuting with the maps to `Y`
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_homologyMap_of_homotopicWith`).

Since `Y × [0, 1]^{N ⊕ 1}` with its boundary is the relative cylinder over
`(Y × [0, 1]^N, Y × ∂[0, 1]^N)`, induction on the number `K` of coordinates gives the **shifted
cup module of the cube pair**: for a compact uniform space `Y` there is a class
`u ∈ H^K(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)` such that

`Hʲ(Y; Λ) → H^{j+K}(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)`, `v ↦ p^* v ⌣ u`,

is bijective in every degree `j`, for the projection `p` to `Y`
(`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_cubeBoundary`). For `N` with one
element this is the suspension isomorphism of the cylinder
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_cylinderClass`), which needs no uniform
structure. For `Y` a circle, the cube pair is the model of the closing block of a chain of twist
maps and its exit set in the cup-length argument of Conley and Zehnder, where the class `u` shifts
the cohomology of the circle of diagonal roots into the relative cohomology of the block.

## Main results

* `TauCeti.AlexanderSpanier.bijective_relativeSuspension`: the relative suspension
  `Hⁿ(W, D; Λ) → H^{n+1}(W × I, W × {0, 1} ∪ D × I; Λ)` is bijective.
* `TauCeti.AlexanderSpanier.relativeSuspension_relativeCohomologyCup`: it is linear over the
  cohomology of `W`, up to sign.
* `TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_cubeBoundary`: the shifted cup
  module of the cube pair `(Y × [0, 1]^N, Y × ∂[0, 1]^N)`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4–6.6.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval Set.Notation

universe w u v

namespace TauCeti.AlexanderSpanier

variable {R : Type w} [CommRing R] {Λ : Type v} [Ring Λ] [Algebra R Λ]

/-! ### The boundary of a relative cylinder -/

section CylinderBoundary

variable {W : Type u}

/-- The **boundary of the relative cylinder** over a pair `(W, D)`: the subset
`W × {0, 1} ∪ D × I` of the cylinder `W × I`. -/
def cylinderBoundary (D : Set W) : Set (W × I) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ D}

@[simp]
theorem mem_cylinderBoundary {D : Set W} {p : W × I} :
    p ∈ cylinderBoundary D ↔ p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ D :=
  Iff.rfl

/-- The boundary of the relative cylinder over a closed subspace is closed. -/
theorem isClosed_cylinderBoundary [TopologicalSpace W] {D : Set W} (hD : IsClosed D) :
    IsClosed (cylinderBoundary D) := by
  simp only [cylinderBoundary, Set.ofPred_or]
  exact (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union (hD.preimage continuous_fst))

end CylinderBoundary

/-! ### The relative suspension isomorphism -/

section RelativeSuspension

variable {W : Type u} [UniformSpace W] (D : Set W)

/-- The bottom and the sides `W × {0} ∪ D × I`, as a subset of the boundary of the relative
cylinder. -/
private def lower : Set (cylinderBoundary D) :=
  {e | e.val.2 = 0 ∨ e.val.1 ∈ D}

/-- The top `W × {1}`, as a subset of the boundary of the relative cylinder. -/
private def upper : Set (cylinderBoundary D) :=
  {e | e.val.2 = 1}

/-- The inclusion `w ↦ (w, t)` of `W` into the boundary of the relative cylinder, at an end
`t ∈ {0, 1}`. -/
private def endMap (t : I) (ht : t = 0 ∨ t = 1) : C(W, cylinderBoundary D) :=
  ⟨fun w ↦ ⟨(w, t), by rcases ht with rfl | rfl <;> simp⟩, by fun_prop⟩

/-- The projection of the boundary of the relative cylinder to `W`. -/
private def bdFst : C(cylinderBoundary D, W) :=
  ContinuousMap.fst.comp (ContinuousMap.subtypeVal _)

private lemma bdFst_comp_endMap (t : I) (ht : t = 0 ∨ t = 1) :
    (bdFst D).comp (endMap D t ht) = ContinuousMap.id W :=
  rfl

private lemma cohomologyMap_bdFst_apply {n : ℕ} (α : cohomology R W Λ n) :
    (cohomologyMap R Λ (bdFst D) n).hom α =
      (cohomologyMap R Λ (ContinuousMap.subtypeVal _) n).hom
        ((cohomologyMap R Λ ContinuousMap.fst n).hom α) :=
  cohomologyMap_comp_apply R Λ _ _ n α

private lemma cohomologyMap_endMap_bdFst (t : I) (ht : t = 0 ∨ t = 1) {n : ℕ}
    (α : cohomology R W Λ n) :
    (cohomologyMap R Λ (endMap D t ht) n).hom ((cohomologyMap R Λ (bdFst D) n).hom α) = α := by
  rw [← cohomologyMap_comp_apply, bdFst_comp_endMap, cohomologyMap_id, ModuleCat.id_apply]

/-- The inclusion `w ↦ (w, 0)` of `W` into the bottom and the sides. -/
private def bottomMap : C(W, lower D) :=
  ⟨fun w ↦ ⟨endMap D 0 (.inl rfl) w, .inl rfl⟩, by fun_prop⟩

private lemma subtypeVal_comp_bottomMap :
    (ContinuousMap.subtypeVal (lower D)).comp (bottomMap D) = endMap D 0 (.inl rfl) :=
  rfl

/-- The point `(w, (1 - s) t)` of the bottom and the sides, for `(w, t)` in it. -/
private def squeeze (s : I) (e : lower D) : lower D :=
  ⟨⟨(e.val.val.1, ⟨(σ s : ℝ) * e.val.val.2, unitInterval.mul_mem (σ s).property
      e.val.val.2.property⟩), by
    rcases e.property with h | h
    · exact .inl (Subtype.ext (by simp [h]))
    · exact .inr (.inr h)⟩, by
    rcases e.property with h | h
    · exact .inl (Subtype.ext (by simp [h]))
    · exact .inr h⟩

/-- The deformation `(s, (w, t)) ↦ (w, (1 - s) t)` of the bottom and the sides onto the bottom. -/
private def lowerHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id (lower D))
      ((bottomMap D).comp ((bdFst D).comp (ContinuousMap.subtypeVal _))) where
  toFun p := squeeze D p.1 p.2
  continuous_toFun := by
    unfold squeeze
    fun_prop
  map_zero_left e := by
    ext
    · rfl
    · simp [squeeze]
  map_one_left e := by
    ext
    · rfl
    · simp [squeeze, bottomMap, endMap]

variable {D}

private lemma isClosed_lower (hD : IsClosed D) : IsClosed (lower D) :=
  (isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const).union
    (hD.preimage (continuous_fst.comp continuous_subtypeVal))

private lemma isClosed_upper : IsClosed (upper D) :=
  isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const

variable (D) in
/-- The inclusion `w ↦ (w, 1)` of `W` onto the top. -/
private def topMap : C(W, upper D) :=
  ⟨fun w ↦ ⟨endMap D 1 (.inr rfl) w, rfl⟩, by fun_prop⟩

variable (D) in
/-- The projection of the top onto `W`. -/
private def topFst : C(upper D, W) :=
  (bdFst D).comp (ContinuousMap.subtypeVal _)

private lemma mapsTo_topMap : Set.MapsTo (topMap D) D (upper D ↓∩ lower D) :=
  fun _ hw ↦ .inr hw

private lemma mapsTo_topFst : Set.MapsTo (topFst D) (upper D ↓∩ lower D) D := by
  rintro x (hx | hx)
  · exact absurd (x.property.symm.trans hx) one_ne_zero
  · exact hx

private lemma mapsTo_endMap_one : Set.MapsTo (endMap D 1 (.inr rfl)) D (lower D) :=
  fun _ hw ↦ .inr hw

variable [CompactSpace W]

private lemma compactSpace_cylinderBoundary (hD : IsClosed D) :
    CompactSpace (cylinderBoundary D) :=
  isCompact_iff_compactSpace.1 (isClosed_cylinderBoundary hD).isCompact

/-- Restriction to the bottom of the bottom and the sides is injective in cohomology, since the
bottom and the sides deform onto the bottom. -/
private lemma cohomologyMap_bottomMap_injective (hD : IsClosed D) (n : ℕ) :
    Function.Injective (cohomologyMap R Λ (bottomMap D) n).hom := by
  have := compactSpace_cylinderBoundary hD
  have : CompactSpace (lower D) := isCompact_iff_compactSpace.1 (isClosed_lower hD).isCompact
  have h := cohomologyMap_eq_of_homotopic R Λ ⟨lowerHomotopy D⟩ n
  refine Function.LeftInverse.injective (g :=
    (cohomologyMap R Λ ((bdFst D).comp (ContinuousMap.subtypeVal _)) n).hom) fun c ↦ ?_
  rw [← cohomologyMap_comp_apply, ← h, cohomologyMap_id, ModuleCat.id_apply]

/-- Every class of the bottom and the sides is restricted from the boundary of the cylinder, where
it is pulled back from `W`. -/
private lemma cohomologyMap_subtypeVal_lower_bdFst (hD : IsClosed D) {n : ℕ}
    (c : cohomology R (lower D) Λ n) :
    (cohomologyMap R Λ (ContinuousMap.subtypeVal (lower D)) n).hom
        ((cohomologyMap R Λ (bdFst D) n).hom ((cohomologyMap R Λ (bottomMap D) n).hom c)) = c := by
  have := compactSpace_cylinderBoundary hD
  have : CompactSpace (lower D) := isCompact_iff_compactSpace.1 (isClosed_lower hD).isCompact
  have h := cohomologyMap_eq_of_homotopic R Λ ⟨lowerHomotopy D⟩ n
  rw [← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply, ← h,
    cohomologyMap_id, ModuleCat.id_apply]

/-- The map `Hⁿ(∂, W × {0} ∪ D × I; Λ) → Hⁿ(∂; Λ)` of the boundary `∂` of the relative cylinder
is injective: the connecting morphism of this pair vanishes, since every class of the bottom and
the sides is restricted from `∂`. -/
private lemma relativeCohomologyMap_lower_injective (hD : IsClosed D) (n : ℕ) :
    Function.Injective (relativeCohomologyMap R Λ (lower D) n).hom := by
  cases n with
  | zero => exact relativeCohomologyMap_zero_injective R Λ _
  | succ m =>
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    obtain ⟨e, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (exact_relativeCohomologyMap R Λ (lower D) m) c hc
    rw [← cohomologyMap_subtypeVal_lower_bdFst hD e, ← ConcreteCategory.comp_apply,
      cohomologyMap_subtypeVal_comp_connectingHom]
    rfl

variable (R Λ) in
/-- Restriction to the top `(W × {1}, D × {1})` of the boundary of the relative cylinder, relative
to the bottom and the sides, is an isomorphism, by excision for the closed cover of the boundary
by the top and by the bottom and the sides. -/
private def topIso (hD : IsClosed D) (n : ℕ) :
    relativeCohomology R Λ (lower D) n ≅ relativeCohomology R Λ D n :=
  have := compactSpace_cylinderBoundary hD
  have : CompactSpace (upper D) := isCompact_iff_compactSpace.1 isClosed_upper.isCompact
  excisionIsoOfIsClosed R Λ ((isClosed_lower hD).inter isClosed_upper).isCompact
      (isClosed_lower hD) isClosed_upper
      (Set.eq_univ_of_forall fun e ↦ by
        rcases e.property with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)) n ≪≫
    relativeCohomologyIsoOfHomotopicWith R Λ hD
      ((isClosed_lower hD).preimage continuous_subtypeVal) mapsTo_topMap mapsTo_topFst
      (by
        rw [show (topFst D).comp (topMap D) = ContinuousMap.id W from rfl]
        exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id D))
      (by
        rw [show (topMap D).comp (topFst D) = ContinuousMap.id (upper D) from
          ContinuousMap.ext fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm))]
        exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _)) n

private lemma topIso_hom (hD : IsClosed D) (n : ℕ) :
    (topIso R Λ hD n).hom =
      homologyMap (relativeCochainComplexMap R Λ (lower D) D (endMap D 1 (.inr rfl))
        mapsTo_endMap_one) n := by
  have := compactSpace_cylinderBoundary hD
  have : CompactSpace (upper D) := isCompact_iff_compactSpace.1 isClosed_upper.isCompact
  rw [topIso, Iso.trans_hom, excisionIsoOfIsClosed_hom, relativeCohomologyIsoOfHomotopicWith_hom,
    ← homologyMap_comp]
  -- The inclusion `w ↦ (w, 1)` is the inclusion of the top after `topMap`.
  exact congrArg (homologyMap · n) (relativeCochainComplexMap_comp R Λ (lower D)
    (upper D ↓∩ lower D) D (ContinuousMap.subtypeVal _) (fun _ h ↦ h) (topMap D)
    mapsTo_topMap).symm

omit [CompactSpace W] in
/-- A class of the boundary of the relative cylinder coming from the relative cohomology of the
bottom and the sides restricts to zero on the bottom. -/
private lemma cohomologyMap_endMap_zero_relativeCohomologyMap {n : ℕ}
    (b : relativeCohomology R Λ (lower D) n) :
    (cohomologyMap R Λ (endMap D 0 (.inl rfl)) n).hom
      ((relativeCohomologyMap R Λ (lower D) n).hom b) = 0 := by
  rw [← subtypeVal_comp_bottomMap, cohomologyMap_comp_apply,
    cohomologyMap_subtypeVal_relativeCohomologyMap_apply, map_zero]

/-- The composite `Hⁿ(∂, W × {0} ∪ D × I; Λ) → Hⁿ(∂; Λ) → H^{n+1}(W × I, ∂; Λ)` is bijective, for
the boundary `∂` of the relative cylinder. Both pairs have the cylinder, respectively the bottom
and the sides, deforming onto `W`, so their exact sequences reduce to short exact pieces. -/
private lemma bijective_connectingHom_comp_relativeCohomologyMap (hD : IsClosed D) (n : ℕ) :
    Function.Bijective ((connectingHom R Λ (cylinderBoundary D) n).hom ∘ₗ
      (relativeCohomologyMap R Λ (lower D) n).hom) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun z ↦ ?_⟩
  · -- If `δ (j c) = 0`, then `j c` is restricted from the cylinder, hence pulled back from `W`; it
    -- vanishes on the bottom, so it is zero.
    rw [LinearMap.comp_apply] at hc
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 (exact_connectingHom R Λ _ n) _ hc
    obtain ⟨w, rfl⟩ := cohomologyMap_fst_surjective n a
    have hw : w = 0 := by
      have h := congrArg (cohomologyMap R Λ (endMap D 0 (.inl rfl)) n).hom ha
      rwa [← cohomologyMap_bdFst_apply, cohomologyMap_endMap_bdFst,
        cohomologyMap_endMap_zero_relativeCohomologyMap] at h
    rw [hw, map_zero, map_zero] at ha
    exact relativeCohomologyMap_lower_injective hD n (by rw [← ha, map_zero])
  · -- The relative class `z` maps to zero in the cylinder, so it is `δ b`; correcting `b` by a
    -- class pulled back from `W` makes it vanish on the bottom and the sides.
    have hjz : (relativeCohomologyMap R Λ (cylinderBoundary D) (n + 1)).hom z = 0 := by
      obtain ⟨w, hw⟩ := cohomologyMap_fst_surjective (R := R) (Λ := Λ) (n + 1)
        ((relativeCohomologyMap R Λ _ (n + 1)).hom z)
      have h := cohomologyMap_subtypeVal_relativeCohomologyMap_apply R Λ (cylinderBoundary D) z
      rw [← hw, ← cohomologyMap_bdFst_apply] at h
      have h' := congrArg (cohomologyMap R Λ (endMap D 0 (.inl rfl)) (n + 1)).hom h
      rw [cohomologyMap_endMap_bdFst, map_zero] at h'
      rw [← hw, h', map_zero]
    obtain ⟨b, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (exact_relativeCohomologyMap R Λ _ n) z hjz
    set w := (cohomologyMap R Λ (endMap D 0 (.inl rfl)) n).hom b
    obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (exact_cohomologyMap_subtypeVal R Λ (lower D) n)
      (b - (cohomologyMap R Λ (bdFst D) n).hom w) <| cohomologyMap_bottomMap_injective hD n <| by
        rw [← cohomologyMap_comp_apply, subtypeVal_comp_bottomMap, map_sub,
          cohomologyMap_endMap_bdFst, sub_self, map_zero]
    refine ⟨c, ?_⟩
    rw [LinearMap.comp_apply]
    erw [hc]
    rw [map_sub, cohomologyMap_bdFst_apply, ← ConcreteCategory.comp_apply,
      cohomologyMap_subtypeVal_comp_connectingHom]
    simp

/-- Lifting a relative class of `(W, D)` along restriction to the top is linear over the cohomology
of `W`, acting on the boundary of the relative cylinder through the projection to `W`. -/
private lemma topIso_inv_relativeCohomologyCup (hD : IsClosed D) {p q n : ℕ} (h : p + q = n)
    (α : cohomology R W Λ p) (c : relativeCohomology R Λ D q) :
    (topIso R Λ hD n).inv.hom (relativeCohomologyCup R Λ D p q n h α c) =
      relativeCohomologyCup R Λ (lower D) p q n h ((cohomologyMap R Λ (bdFst D) p).hom α)
        ((topIso R Λ hD q).inv.hom c) := by
  obtain ⟨c', rfl⟩ : ∃ c', (topIso R Λ hD q).hom.hom c' = c :=
    ⟨(topIso R Λ hD q).inv.hom c, Iso.inv_hom_id_apply _ _⟩
  rw [Iso.hom_inv_id_apply]
  conv_lhs => rw [← cohomologyMap_endMap_bdFst D 1 (.inr rfl) α]
  rw [topIso_hom hD, ← homologyMap_relativeCochainComplexMap_relativeCohomologyCup, ← topIso_hom hD,
    Iso.hom_inv_id_apply]

variable (R Λ) in
/-- **The relative suspension** `Hⁿ(W, D; Λ) → H^{n+1}(W × I, W × {0, 1} ∪ D × I; Λ)` of a compact
uniform space `W` and a closed subspace `D`. A class `c` lifts uniquely along restriction to the
top `(W × {1}, D × {1})` to a class of the boundary `∂ = W × {0, 1} ∪ D × I` relative to the bottom
and the sides `W × {0} ∪ D × I`; the suspension of `c` is the image of this lift under the
connecting morphism `Hⁿ(∂; Λ) → H^{n+1}(W × I, ∂; Λ)`. It is bijective
(`TauCeti.AlexanderSpanier.bijective_relativeSuspension`). -/
def relativeSuspension (hD : IsClosed D) (n : ℕ) :
    relativeCohomology R Λ D n →ₗ[R] relativeCohomology R Λ (cylinderBoundary D) (n + 1) :=
  (connectingHom R Λ (cylinderBoundary D) n).hom ∘ₗ (relativeCohomologyMap R Λ (lower D) n).hom ∘ₗ
    (topIso R Λ hD n).inv.hom

/-- **The relative suspension isomorphism.** The relative suspension
`Hⁿ(W, D; Λ) → H^{n+1}(W × I, W × {0, 1} ∪ D × I; Λ)` of a compact uniform space `W` and a closed
subspace `D` is bijective. -/
theorem bijective_relativeSuspension (hD : IsClosed D) (n : ℕ) :
    Function.Bijective (relativeSuspension R Λ hD n) :=
  (bijective_connectingHom_comp_relativeCohomologyMap hD n).comp
    (topIso R Λ hD n).symm.toLinearEquiv.bijective

/-- **The relative suspension is linear over the cohomology of `W`**, up to the Koszul sign:
`Σ (α ⌣ c) = (-1) ^ p p^* α ⌣ Σ c` for `α ∈ Hᵖ(W; Λ)`, where `p : W × I → W` is the projection. -/
theorem relativeSuspension_relativeCohomologyCup (hD : IsClosed D) {p q n : ℕ} (h : p + q = n)
    (α : cohomology R W Λ p) (c : relativeCohomology R Λ D q) :
    relativeSuspension R Λ hD n (relativeCohomologyCup R Λ D p q n h α c) =
      (-1 : ℤ) ^ p • relativeCohomologyCup R Λ (cylinderBoundary D) p (q + 1) (n + 1) (by omega)
        ((cohomologyMap R Λ ContinuousMap.fst p).hom α) (relativeSuspension R Λ hD q c) := by
  simp only [relativeSuspension, LinearMap.comp_apply]
  rw [topIso_inv_relativeCohomologyCup, relativeCohomologyMap_relativeCohomologyCup,
    cohomologyMap_bdFst_apply, connectingHom_cohomologyCup]

variable (R Λ) in
/-- **The relative suspension isomorphism** `Hⁿ(W, D; Λ) ≃ H^{n+1}(W × I, W × {0, 1} ∪ D × I; Λ)`
of a compact uniform space `W` and a closed subspace `D`. -/
def relativeSuspensionEquiv (hD : IsClosed D) (n : ℕ) :
    relativeCohomology R Λ D n ≃ₗ[R] relativeCohomology R Λ (cylinderBoundary D) (n + 1) :=
  LinearEquiv.ofBijective (relativeSuspension R Λ hD n) (bijective_relativeSuspension hD n)

@[simp]
theorem relativeSuspensionEquiv_apply (hD : IsClosed D) (n : ℕ)
    (c : relativeCohomology R Λ D n) :
    relativeSuspensionEquiv R Λ hD n c = relativeSuspension R Λ hD n c :=
  (rfl)

/-- **Suspension raises the shift of a cup module by one.** Let `π : W → Y` be continuous and let
`u ∈ H^K(W, D; Λ)` be such that `v ↦ π^* v ⌣ u` is a bijection `Hʲ(Y; Λ) → H^{j+K}(W, D; Λ)` in
every degree `j`. Then the suspension of `u` has the same property one degree higher, for the
pair `(W × I, W × {0, 1} ∪ D × I)` and the composite of `π` with the projection to `W`. -/
theorem bijective_relativeCohomologyCup_relativeSuspension (hD : IsClosed D) {Y : Type u}
    [TopologicalSpace Y] (π : C(W, Y)) {K : ℕ} (u : relativeCohomology R Λ D K)
    (hu : ∀ j, Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ D j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u) (j : ℕ) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (cylinderBoundary D) j (K + 1) (j + (K + 1)) rfl
        ((cohomologyMap R Λ (π.comp ContinuousMap.fst) j).hom v)
        (relativeSuspension R Λ hD K u) := by
  have key : (fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (cylinderBoundary D) j (K + 1) (j + (K + 1)) rfl
        ((cohomologyMap R Λ (π.comp ContinuousMap.fst) j).hom v) (relativeSuspension R Λ hD K u)) =
      (fun x ↦ (-1 : ℤ) ^ j • x) ∘ relativeSuspension R Λ hD (j + K) ∘ fun v ↦
        relativeCohomologyCup R Λ D j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u := by
    funext v
    rw [Function.comp_apply, Function.comp_apply, relativeSuspension_relativeCohomologyCup,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, cohomologyMap_comp_apply]
    rfl
  rw [key]
  exact (Function.Involutive.bijective fun x ↦ by simp [smul_smul, ← mul_pow]).comp
    ((bijective_relativeSuspension hD _).comp (hu j))

end RelativeSuspension

/-! ### Transport along homotopy equivalences of pairs -/

section Transport

/-- **Shifted cup modules transport along homotopy equivalences of pairs.** Let
`f : (X', A') → (X, A)` be a homotopy equivalence of pairs of compact spaces with closed
subspaces, let `π : X → Y` be continuous, and let `u ∈ H^K(X, A; Λ)` be such that
`v ↦ π^* v ⌣ u` is a bijection `Hʲ(Y; Λ) → H^{j+K}(X, A; Λ)` in every degree `j`. Then
`v ↦ (π ∘ f)^* v ⌣ f^* u` is a bijection `Hʲ(Y; Λ) → H^{j+K}(X', A'; Λ)` in every degree `j`. -/
theorem bijective_relativeCohomologyCup_homologyMap_of_homotopicWith {Y X X' : Type u}
    [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X]
    [CompactSpace X'] {A : Set X} {A' : Set X'} (hA : IsClosed A) (hA' : IsClosed A')
    {f : C(X', X)} {g : C(X, X')} (hf : Set.MapsTo f A' A) (hg : Set.MapsTo g A A')
    (hgf : (g.comp f).HomotopicWith (ContinuousMap.id X') fun k ↦ Set.MapsTo k A' A')
    (hfg : (f.comp g).HomotopicWith (ContinuousMap.id X) fun k ↦ Set.MapsTo k A A)
    (π : C(X, Y)) {K : ℕ} (u : relativeCohomology R Λ A K)
    (hu : ∀ j, Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u) (j : ℕ) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A' j K (j + K) rfl ((cohomologyMap R Λ (π.comp f) j).hom v)
        ((homologyMap (relativeCochainComplexMap R Λ A A' f hf) K).hom u) := by
  have key : (fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A' j K (j + K) rfl ((cohomologyMap R Λ (π.comp f) j).hom v)
        ((homologyMap (relativeCochainComplexMap R Λ A A' f hf) K).hom u)) =
      (homologyMap (relativeCochainComplexMap R Λ A A' f hf) (j + K)).hom ∘ fun v ↦
        relativeCohomologyCup R Λ A j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u := by
    funext v
    rw [Function.comp_apply, homologyMap_relativeCochainComplexMap_relativeCohomologyCup,
      cohomologyMap_comp_apply]
  have : IsIso (homologyMap (relativeCochainComplexMap R Λ A A' f hf) (j + K)) := by
    rw [← relativeCohomologyIsoOfHomotopicWith_hom (R := R) (M := Λ) hA' hA hf hg hgf hfg]
    infer_instance
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso _).comp (hu j)

end Transport

/-! ### Cube pairs -/

section Cube

variable {Y : Type u} [UniformSpace Y] [CompactSpace Y]

omit [CompactSpace Y] in
/-- The cohomology of a compact space `Y` is the cohomology of the product of `Y` with a point,
here the cube `[0, 1]^∅`, through the projection. -/
private lemma bijective_cohomologyMap_fst_pempty (j : ℕ) :
    Function.Bijective
      (cohomologyMap R Λ (ContinuousMap.fst : C(Y × (PEmpty.{1} → I), Y)) j).hom := by
  let s : C(Y, Y × (PEmpty.{1} → I)) := ⟨fun y ↦ (y, isEmptyElim), by fun_prop⟩
  have h₁ : (ContinuousMap.fst : C(Y × (PEmpty.{1} → I), Y)).comp s = ContinuousMap.id Y := rfl
  have h₂ : s.comp (ContinuousMap.fst : C(Y × (PEmpty.{1} → I), Y)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun p ↦ Prod.ext rfl (funext isEmptyElim)
  refine Function.bijective_iff_has_inverse.2 ⟨(cohomologyMap R Λ s j).hom, fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [← cohomologyMap_comp_apply, h₁, cohomologyMap_id, ModuleCat.id_apply]
  · rw [← cohomologyMap_comp_apply, h₂, cohomologyMap_id, ModuleCat.id_apply]

omit [CompactSpace Y] in
/-- Over the empty subspace, cup product with the class corresponding to the unit class is
pullback along `π`, read in relative cohomology: it is bijective when pullback along `π` is. -/
private lemma bijective_relativeCohomologyCup_empty {X : Type u} [TopologicalSpace X]
    (π : C(X, Y)) (hπ : ∀ j, Function.Bijective (cohomologyMap R Λ π j).hom) (j : ℕ) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (∅ : Set X) j 0 (j + 0) rfl ((cohomologyMap R Λ π j).hom v)
        ((inv (relativeCohomologyMap R Λ (∅ : Set X) 0)).hom (cohomologyOne R X Λ)) := by
  refine ((ConcreteCategory.bijective_of_isIso
    (relativeCohomologyMap R Λ (∅ : Set X) (j + 0))).of_comp_iff' _).1 ?_
  convert hπ j using 1
  funext v
  rw [Function.comp_apply, relativeCohomologyMap_relativeCohomologyCup, IsIso.inv_hom_id_apply]
  exact cohomologyCup_cohomologyOne _

variable (R Λ Y) in
/-- The cube pair `(Y × [0, 1]^N, Y × ∂[0, 1]^N)` has a class of degree `K` such that cup product
with it of pullbacks along the projection to `Y` is bijective in every degree. -/
private def HasCubeClass (N : Type) (K : ℕ) : Prop :=
  ∃ u : relativeCohomology R Λ (Set.univ ×ˢ Cube.boundary N : Set (Y × (N → I))) K,
    ∀ j, Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ _ j K (j + K) rfl ((cohomologyMap R Λ ContinuousMap.fst j).hom v) u

/-- With no coordinates the boundary of the cube is empty, and the unit class works. -/
private lemma hasCubeClass_pempty : HasCubeClass R Λ Y PEmpty.{1} 0 := by
  have hempty : (Set.univ ×ˢ Cube.boundary PEmpty.{1} : Set (Y × (PEmpty.{1} → I))) = ∅ := by
    rw [Cube.boundary_eq_empty, Set.prod_empty]
  exact ⟨_, bijective_relativeCohomologyCup_homologyMap_of_homotopicWith isClosed_empty
    (hempty ▸ isClosed_empty) (f := ContinuousMap.id _) (g := ContinuousMap.id _)
    (fun _ hp ↦ (hempty ▸ hp : _ ∈ (∅ : Set _))) (Set.mapsTo_empty _ _)
    (by rw [ContinuousMap.id_comp]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _))
    (by rw [ContinuousMap.id_comp]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _))
    ContinuousMap.fst _
    (bijective_relativeCohomologyCup_empty _ bijective_cohomologyMap_fst_pempty)⟩

/-- Cube classes transport along bijections of the coordinates. -/
private lemma HasCubeClass.of_equiv {α β : Type} [Finite α] (e : α ≃ β) {K : ℕ}
    (h : HasCubeClass R Λ Y α K) : HasCubeClass R Λ Y β K := by
  obtain ⟨u, hu⟩ := h
  have : Finite β := .of_equiv α e
  let f : C(Y × (β → I), Y × (α → I)) := ⟨fun p ↦ (p.1, p.2 ∘ e), by fun_prop⟩
  let g : C(Y × (α → I), Y × (β → I)) := ⟨fun p ↦ (p.1, p.2 ∘ e.symm), by fun_prop⟩
  have hf : Set.MapsTo f (Set.univ ×ˢ Cube.boundary β) (Set.univ ×ˢ Cube.boundary α) := by
    rintro p ⟨-, i, hi⟩
    exact ⟨trivial, e.symm i, by simpa [f] using hi⟩
  have hg : Set.MapsTo g (Set.univ ×ˢ Cube.boundary α) (Set.univ ×ˢ Cube.boundary β) := by
    rintro p ⟨-, i, hi⟩
    exact ⟨trivial, e i, by simpa [g] using hi⟩
  have hgf : g.comp f = ContinuousMap.id _ :=
    ContinuousMap.ext fun p ↦ Prod.ext rfl (funext fun b ↦ by simp [f, g])
  have hfg : f.comp g = ContinuousMap.id _ :=
    ContinuousMap.ext fun p ↦ Prod.ext rfl (funext fun a ↦ by simp [f, g])
  exact ⟨_, bijective_relativeCohomologyCup_homologyMap_of_homotopicWith
    (isClosed_univ.prod Cube.isClosed_boundary) (isClosed_univ.prod Cube.isClosed_boundary) hf hg
    (by rw [hgf]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _))
    (by rw [hfg]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _)) ContinuousMap.fst u
    hu⟩

/-- One more coordinate: suspend the cube class, and identify `[0, 1]^{Option α}` with
`[0, 1]^α × [0, 1]`. -/
private lemma HasCubeClass.option {α : Type} [Finite α] {K : ℕ} (h : HasCubeClass R Λ Y α K) :
    HasCubeClass R Λ Y (Option α) (K + 1) := by
  obtain ⟨u, hu⟩ := h
  have hD := (isClosed_univ (X := Y)).prod (Cube.isClosed_boundary (N := α))
  let f : C(Y × (Option α → I), (Y × (α → I)) × I) :=
    ⟨fun p ↦ ((p.1, fun a ↦ p.2 (some a)), p.2 none), by fun_prop⟩
  let g : C((Y × (α → I)) × I, Y × (Option α → I)) :=
    ⟨fun q ↦ (q.1.1, fun o ↦ o.elim q.2 q.1.2), (continuous_fst.comp continuous_fst).prodMk
      (continuous_pi fun o ↦ by
        cases o with
        | none => exact continuous_snd
        | some a => exact (continuous_apply a).comp (continuous_snd.comp continuous_fst))⟩
  have hf : Set.MapsTo f (Set.univ ×ˢ Cube.boundary (Option α))
      (cylinderBoundary (Set.univ ×ˢ Cube.boundary α)) := by
    rintro p ⟨-, hp⟩
    rcases Cube.boundary_option_iff.1 hp with h | h
    · exact h.elim .inl (.inr ∘ .inl)
    · exact .inr (.inr ⟨trivial, h⟩)
  have hg : Set.MapsTo g (cylinderBoundary (Set.univ ×ˢ Cube.boundary α))
      (Set.univ ×ˢ Cube.boundary (Option α)) := by
    rintro q (hq | hq | ⟨-, hq⟩)
    · exact ⟨trivial, Cube.boundary_option_iff.2 (.inl (.inl hq))⟩
    · exact ⟨trivial, Cube.boundary_option_iff.2 (.inl (.inr hq))⟩
    · exact ⟨trivial, Cube.boundary_option_iff.2 (.inr hq)⟩
  have hgf : g.comp f = ContinuousMap.id _ :=
    ContinuousMap.ext fun p ↦ Prod.ext rfl (funext fun o ↦ by cases o <;> rfl)
  have hfg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun _ ↦ rfl
  have hπ : (ContinuousMap.fst.comp ContinuousMap.fst).comp f = ContinuousMap.fst :=
    ContinuousMap.ext fun _ ↦ rfl
  have h := bijective_relativeCohomologyCup_homologyMap_of_homotopicWith
    (isClosed_cylinderBoundary hD) (isClosed_univ.prod Cube.isClosed_boundary) hf hg
    (by rw [hgf]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _))
    (by rw [hfg]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _))
    (ContinuousMap.fst.comp ContinuousMap.fst) (relativeSuspension R Λ hD _ u)
    (bijective_relativeCohomologyCup_relativeSuspension hD ContinuousMap.fst u hu)
  rw [hπ] at h
  exact ⟨_, h⟩

/-- **The shifted cup module of the cube pair.** Let `Y` be a compact uniform space, for instance a
compact metric space, and let `N` be a finite type with `K` elements. There is a class
`u ∈ H^K(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)` such that cup product with `u` of the pullback along the
projection `p : Y × [0, 1]^N → Y` is a bijection

`Hʲ(Y; Λ) → H^{j+K}(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)`, `v ↦ p^* v ⌣ u`,

in every degree `j`. Up to reordering the coordinates, the class is the `K`-fold relative
suspension (`TauCeti.AlexanderSpanier.relativeSuspension`) of the class of `(Y, ∅)` corresponding
to the unit class of `Y`. -/
theorem exists_bijective_relativeCohomologyCup_cubeBoundary (N : Type) [Fintype N] :
    ∃ u : relativeCohomology R Λ (Set.univ ×ˢ Cube.boundary N : Set (Y × (N → I)))
        (Fintype.card N),
      ∀ j, Function.Bijective fun v : cohomology R Y Λ j ↦
        relativeCohomologyCup R Λ _ j (Fintype.card N) (j + Fintype.card N) rfl
          ((cohomologyMap R Λ ContinuousMap.fst j).hom v) u := by
  suffices h : ∀ K, Fintype.card N = K → HasCubeClass R Λ Y N K from h _ rfl
  refine Fintype.induction_empty_option (P := fun N _ ↦ ∀ K, Fintype.card N = K →
    HasCubeClass R Λ Y N K) ?_ ?_ ?_ N
  · intro α β _ e ih K hK
    have : Finite α := .of_equiv β e.symm
    exact (ih K ((@Fintype.card_congr _ _ (Fintype.ofEquiv β e.symm) _ e).trans hK)).of_equiv e
  · intro K hK
    obtain rfl : K = 0 := hK.symm.trans Fintype.card_eq_zero
    exact hasCubeClass_pempty
  · intro α _ ih K hK
    rw [Fintype.card_option] at hK
    subst hK
    exact (ih _ rfl).option

end Cube

end TauCeti.AlexanderSpanier
