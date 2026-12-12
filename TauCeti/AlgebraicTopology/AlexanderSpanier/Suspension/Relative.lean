/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Excision
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Suspension.Basic

/-!
# The relative suspension isomorphism in Alexander–Spanier cohomology

Let `W` be a compact uniform space, for instance a compact metric space, and `D ⊆ W` a closed
subspace. The **relative cylinder** over `(W, D)` is the pair `(W × I, ∂)`, `I = [0, 1]`, whose
boundary is

`∂ = W × {0, 1} ∪ D × I` (`TauCeti.AlexanderSpanier.relativeCylinderBoundary`).

This file proves the **relative suspension isomorphism** of Alexander–Spanier cohomology

`Σ : Hⁿ(W, D; Λ) ≅ H^{n+1}(W × I, ∂; Λ)`

(`TauCeti.AlexanderSpanier.relativeSuspension`,
`TauCeti.AlexanderSpanier.bijective_relativeSuspension` and
`TauCeti.AlexanderSpanier.relativeSuspensionEquiv`). For `D = ∅` the relative cylinder is the
cylinder pair `(W × I, W × {0, 1})` of `TauCeti.AlexanderSpanier.cylinderSuspensionEquiv`. Write
`L = W × {0} ∪ D × I` for the bottom and the sides, a closed subset of `∂`. The suspension is the
composite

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
`Hʲ(Y; Λ) → H^{j+K}(W, D; Λ)` in degree `j`, then `Σ u` has the same property in degree `j`
with shift `K + 1`, as a map `Hʲ(Y; Λ) → H^{j+(K+1)}(W × I, ∂; Λ)` through `π ∘ p`
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_relativeSuspension`).

## Main results

* `TauCeti.AlexanderSpanier.bijective_relativeSuspension`: the relative suspension
  `Hⁿ(W, D; Λ) → H^{n+1}(W × I, W × {0, 1} ∪ D × I; Λ)` is bijective.
* `TauCeti.AlexanderSpanier.relativeSuspension_relativeCohomologyCup`: it is linear over the
  cohomology of `W`, up to sign.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4–6.6.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval Set.Notation

universe w u v

namespace TauCeti.AlexanderSpanier

variable {R : Type w} [CommRing R] {Λ : Type v} [Ring Λ] [Algebra R Λ]

/-! ### The boundary of a relative cylinder -/

section RelativeCylinderBoundary

variable {W : Type u}

/-- The **boundary of the relative cylinder** over a pair `(W, D)`: the subset
`W × {0, 1} ∪ D × I` of the cylinder `W × I`. -/
def relativeCylinderBoundary (D : Set W) : Set (W × I) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ D}

@[simp]
theorem mem_relativeCylinderBoundary {D : Set W} {p : W × I} :
    p ∈ relativeCylinderBoundary D ↔ p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ D :=
  Iff.rfl

/-- The boundary of the relative cylinder over a closed subspace is closed. -/
theorem isClosed_relativeCylinderBoundary [TopologicalSpace W] {D : Set W} (hD : IsClosed D) :
    IsClosed (relativeCylinderBoundary D) := by
  simp only [relativeCylinderBoundary, Set.ofPred_or]
  exact (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union (hD.preimage continuous_fst))

end RelativeCylinderBoundary

/-! ### The relative suspension isomorphism -/

section RelativeSuspension

variable {W : Type u} [UniformSpace W] (D : Set W)

/-- The bottom and the sides `W × {0} ∪ D × I`, as a subset of the boundary of the relative
cylinder. -/
private def lower : Set (relativeCylinderBoundary D) :=
  {e | e.val.2 = 0 ∨ e.val.1 ∈ D}

/-- The top `W × {1}`, as a subset of the boundary of the relative cylinder. -/
private def upper : Set (relativeCylinderBoundary D) :=
  {e | e.val.2 = 1}

/-- The inclusion `w ↦ (w, t)` of `W` into the boundary of the relative cylinder, at an end
`t ∈ {0, 1}`. -/
private def endMap (t : I) (ht : t = 0 ∨ t = 1) : C(W, relativeCylinderBoundary D) :=
  ⟨fun w ↦ ⟨(w, t), by rcases ht with rfl | rfl <;> simp⟩, by fun_prop⟩

/-- The projection of the boundary of the relative cylinder to `W`. -/
private def bdFst : C(relativeCylinderBoundary D, W) :=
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

private lemma topFst_comp_topMap : (topFst D).comp (topMap D) = ContinuousMap.id W :=
  rfl

private lemma topMap_comp_topFst : (topMap D).comp (topFst D) = ContinuousMap.id (upper D) :=
  ContinuousMap.ext fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm))

private lemma mapsTo_topMap : Set.MapsTo (topMap D) D (upper D ↓∩ lower D) :=
  fun _ hw ↦ .inr hw

private lemma mapsTo_topFst : Set.MapsTo (topFst D) (upper D ↓∩ lower D) D := by
  rintro x (hx | hx)
  · exact absurd (x.property.symm.trans hx) one_ne_zero
  · exact hx

private lemma mapsTo_endMap_one : Set.MapsTo (endMap D 1 (.inr rfl)) D (lower D) :=
  fun _ hw ↦ .inr hw

variable [CompactSpace W]

private lemma compactSpace_relativeCylinderBoundary (hD : IsClosed D) :
    CompactSpace (relativeCylinderBoundary D) :=
  isCompact_iff_compactSpace.1 (isClosed_relativeCylinderBoundary hD).isCompact

private lemma compactSpace_lower (hD : IsClosed D) : CompactSpace (lower D) :=
  have := compactSpace_relativeCylinderBoundary hD
  isCompact_iff_compactSpace.1 (isClosed_lower hD).isCompact

private lemma compactSpace_upper (hD : IsClosed D) : CompactSpace (upper D) :=
  have := compactSpace_relativeCylinderBoundary hD
  isCompact_iff_compactSpace.1 isClosed_upper.isCompact

/-- Every class of the bottom and the sides is restricted from the boundary of the cylinder, where
it is pulled back from `W`: the bottom and the sides deform onto the bottom. -/
private lemma cohomologyMap_subtypeVal_lower_bdFst (hD : IsClosed D) {n : ℕ}
    (c : cohomology R (lower D) Λ n) :
    (cohomologyMap R Λ (ContinuousMap.subtypeVal (lower D)) n).hom
        ((cohomologyMap R Λ (bdFst D) n).hom ((cohomologyMap R Λ (bottomMap D) n).hom c)) = c := by
  have := compactSpace_relativeCylinderBoundary hD
  have := compactSpace_lower hD
  rw [← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply,
    ← cohomologyMap_eq_of_homotopic R Λ ⟨lowerHomotopy D⟩ n, cohomologyMap_id,
    ModuleCat.id_apply]

/-- Restriction to the bottom of the bottom and the sides is injective in cohomology, since the
bottom and the sides deform onto the bottom. -/
private lemma cohomologyMap_bottomMap_injective (hD : IsClosed D) (n : ℕ) :
    Function.Injective (cohomologyMap R Λ (bottomMap D) n).hom :=
  Function.LeftInverse.injective (g := fun b ↦
    (cohomologyMap R Λ (ContinuousMap.subtypeVal (lower D)) n).hom
      ((cohomologyMap R Λ (bdFst D) n).hom b)) (cohomologyMap_subtypeVal_lower_bdFst hD)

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
    simp

variable (R Λ) in
/-- Restriction to the top `(W × {1}, D × {1})` of the boundary of the relative cylinder, relative
to the bottom and the sides, is an isomorphism, by excision for the closed cover of the boundary
by the top and by the bottom and the sides. -/
private def topIso (hD : IsClosed D) (n : ℕ) :
    relativeCohomology R Λ (lower D) n ≅ relativeCohomology R Λ D n :=
  have := compactSpace_relativeCylinderBoundary hD
  have := compactSpace_upper hD
  excisionIsoOfIsClosed R Λ ((isClosed_lower hD).inter isClosed_upper).isCompact
      (isClosed_lower hD) isClosed_upper
      (Set.eq_univ_of_forall fun e ↦ by
        rcases e.property with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)) n ≪≫
    relativeCohomologyIsoOfHomotopicWith R Λ hD
      ((isClosed_lower hD).preimage continuous_subtypeVal) mapsTo_topMap mapsTo_topFst
      (by rw [topFst_comp_topMap]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id D))
      (by rw [topMap_comp_topFst]; exact ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _)) n

private lemma topIso_hom (hD : IsClosed D) (n : ℕ) :
    (topIso R Λ hD n).hom =
      homologyMap (relativeCochainComplexMap R Λ (lower D) D (endMap D 1 (.inr rfl))
        mapsTo_endMap_one) n := by
  have := compactSpace_relativeCylinderBoundary hD
  have := compactSpace_upper hD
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
    cohomologyMap_subtypeVal_relativeCohomologyMap_apply_eq_zero, map_zero]

/-- The composite `Hⁿ(∂, W × {0} ∪ D × I; Λ) → Hⁿ(∂; Λ) → H^{n+1}(W × I, ∂; Λ)` is bijective, for
the boundary `∂` of the relative cylinder. Both pairs have the cylinder, respectively the bottom
and the sides, deforming onto `W`, so their exact sequences reduce to short exact pieces. -/
private lemma bijective_connectingHom_comp_relativeCohomologyMap (hD : IsClosed D) (n : ℕ) :
    Function.Bijective ((connectingHom R Λ (relativeCylinderBoundary D) n).hom ∘ₗ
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
    have hjz : (relativeCohomologyMap R Λ (relativeCylinderBoundary D) (n + 1)).hom z = 0 := by
      obtain ⟨w, hw⟩ := cohomologyMap_fst_surjective (R := R) (Λ := Λ) (n + 1)
        ((relativeCohomologyMap R Λ _ (n + 1)).hom z)
      have h := cohomologyMap_subtypeVal_relativeCohomologyMap_apply_eq_zero R Λ
        (relativeCylinderBoundary D) z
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
    dsimp only at hc
    rw [LinearMap.comp_apply, hc, map_sub, cohomologyMap_bdFst_apply, ← ConcreteCategory.comp_apply,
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
    relativeCohomology R Λ D n →ₗ[R] relativeCohomology R Λ (relativeCylinderBoundary D) (n + 1) :=
  (connectingHom R Λ (relativeCylinderBoundary D) n).hom ∘ₗ
    (relativeCohomologyMap R Λ (lower D) n).hom ∘ₗ (topIso R Λ hD n).inv.hom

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
      (-1 : ℤ) ^ p • relativeCohomologyCup R Λ (relativeCylinderBoundary D) p (q + 1) (n + 1)
        (by omega) ((cohomologyMap R Λ ContinuousMap.fst p).hom α)
        (relativeSuspension R Λ hD q c) := by
  simp only [relativeSuspension, LinearMap.comp_apply]
  rw [topIso_inv_relativeCohomologyCup, relativeCohomologyMap_relativeCohomologyCup,
    cohomologyMap_bdFst_apply, connectingHom_cohomologyCup]

variable (R Λ) in
/-- **The relative suspension isomorphism** `Hⁿ(W, D; Λ) ≃ H^{n+1}(W × I, W × {0, 1} ∪ D × I; Λ)`
of a compact uniform space `W` and a closed subspace `D`. -/
def relativeSuspensionEquiv (hD : IsClosed D) (n : ℕ) :
    relativeCohomology R Λ D n ≃ₗ[R] relativeCohomology R Λ (relativeCylinderBoundary D) (n + 1) :=
  LinearEquiv.ofBijective (relativeSuspension R Λ hD n) (bijective_relativeSuspension hD n)

@[simp]
theorem relativeSuspensionEquiv_apply (hD : IsClosed D) (n : ℕ)
    (c : relativeCohomology R Λ D n) :
    relativeSuspensionEquiv R Λ hD n c = relativeSuspension R Λ hD n c :=
  (rfl)

/-- **Suspension raises the shift of a cup module by one.** Let `π : W → Y` be continuous and let
`u ∈ H^K(W, D; Λ)` be such that `v ↦ π^* v ⌣ u` is a bijection `Hʲ(Y; Λ) → H^{j+K}(W, D; Λ)` in
degree `j`. Then the suspension of `u` has the same property with the shift `K + 1`, as a map
`Hʲ(Y; Λ) → H^{j+(K+1)}(W × I, W × {0, 1} ∪ D × I; Λ)` through the composite of `π` with the
projection to `W`. -/
theorem bijective_relativeCohomologyCup_relativeSuspension (hD : IsClosed D) {Y : Type u}
    [TopologicalSpace Y] (π : C(W, Y)) {K : ℕ} (u : relativeCohomology R Λ D K) {j : ℕ}
    (hu : Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ D j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (relativeCylinderBoundary D) j (K + 1) (j + (K + 1)) rfl
        ((cohomologyMap R Λ (π.comp ContinuousMap.fst) j).hom v)
        (relativeSuspension R Λ hD K u) := by
  have key : (fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (relativeCylinderBoundary D) j (K + 1) (j + (K + 1)) rfl
        ((cohomologyMap R Λ (π.comp ContinuousMap.fst) j).hom v) (relativeSuspension R Λ hD K u)) =
      (fun x ↦ (-1 : ℤ) ^ j • x) ∘ relativeSuspension R Λ hD (j + K) ∘ fun v ↦
        relativeCohomologyCup R Λ D j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u := by
    funext v
    simp only [cohomologyMap_comp, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      relativeSuspension_relativeCohomologyCup, smul_smul, ← mul_pow, mul_neg, mul_one, neg_neg,
      one_pow, one_smul]
    -- The two sides are now the same cup product, except that its degree index reads
    -- `j + (K + 1)` on the left and `j + K + 1` on the right. The index is part of the type of the
    -- cup product, so no rewrite can change it; the two indices are definitionally equal
    -- (`Nat.add_succ` holds by `rfl`), so `rfl` closes the goal.
    rfl
  rw [key]
  exact (Function.Involutive.bijective fun x ↦ by simp [smul_smul, ← mul_pow]).comp
    ((bijective_relativeSuspension hD _).comp hu)

end RelativeSuspension

end TauCeti.AlexanderSpanier
