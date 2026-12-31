/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ClosedFiber
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective.Fiber
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Closed immersions detected on fibres

A proper morphism is a closed immersion exactly when its base change along every geometric point
of the target is a closed immersion, and exactly when all its fibres over the residue fields are.
No flatness is assumed, and the target is arbitrary. So a proper morphism of schemes over a base,
for instance a morphism between two families, can be tested after base change to the algebraically
closed fields over that base.

Over a local ring the closed fibre is enough: if `f : X ⟶ Y` is proper, `X` is universally closed
over a local ring `R`, and `f` restricts to a closed immersion over the closed fibre of `Y`, then
`f` is a closed immersion. No condition on the other fibres is needed. The restriction of `f` to the
closed fibre is finite, hence so is `f`. By Nakayama's lemma, a finite morphism which is a closed
immersion on the fibre at `y₀` is one over `Spec 𝒪_{Y,y₀}`, hence on the fibres at all
generizations of `y₀`; and every point of `X` specializes to a point of the closed fibre.

## Main results

* `AlgebraicGeometry.isClosedImmersion_iff_forall_isAlgClosed`: detection on geometric fibres.
* `AlgebraicGeometry.isClosedImmersion_iff_forall_fiberToSpecResidueField`: detection on the fibres
  over the residue fields.
* `AlgebraicGeometry.isClosedImmersion_of_isPullback_residue`: Nakayama's lemma for a finite scheme
  over a local ring.
* `AlgebraicGeometry.isClosedImmersion_iff_pullback_closedFiber`: detection on the closed fibre over
  a local ring.

## References

* EGA IV₄, Proposition 17.2.6 and Corollary 18.12.6: a morphism locally of finite type is a
  monomorphism exactly when its fibres are, and a proper monomorphism is a closed immersion.
* The Stacks Project, [Tag 04XV](https://stacks.math.columbia.edu/tag/04XV) and
  [Tag 05VH](https://stacks.math.columbia.edu/tag/05VH).
-/

public section

open CategoryTheory Limits IsLocalRing TensorProduct

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Closed immersions are detected on geometric fibres.** A proper morphism is a closed
immersion if and only if its base change along every point of the target with values in an
algebraically closed field is a closed immersion. -/
theorem isClosedImmersion_iff_forall_isAlgClosed [IsProper f] :
    IsClosedImmersion f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y),
      IsClosedImmersion (pullback.snd f s) := by
  refine ⟨fun _ _ _ _ _ ↦ inferInstance, fun h ↦ ?_⟩
  -- The base change along any field-valued point descends from an algebraic closure.
  have h' (K : Type u) [Field K] (s : Spec (.of K) ⟶ Y) : IsClosedImmersion (pullback.snd f s) := by
    let q := Spec.algebraMap K (AlgebraicClosure K)
    exact MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact
      ((IsPullback.of_hasPullback f (q ≫ s)).of_right' (.of_hasPullback f s)).flip (h _ (q ≫ s))
  have : FormallyUnramified f :=
    f.formallyUnramified_of_formallyUnramified_baseChange_field fun K _ s ↦
      have := h' K s
      inferInstance
  have := (universallyInjective_iff_forall_pullback_snd f).mpr fun K _ s ↦
    have := h' K s
    inferInstance
  exact (IsClosedImmersion.iff_isProper_and_mono f).mpr
    ⟨inferInstance, (FormallyUnramified.mono_iff_universallyInjective f).mpr inferInstance⟩

/-- **Closed immersions are detected on fibres.** A proper morphism is a closed immersion if and
only if all its fibres `f⁻¹(y) ⟶ Spec κ(y)` are closed immersions. -/
theorem isClosedImmersion_iff_forall_fiberToSpecResidueField [IsProper f] :
    IsClosedImmersion f ↔ ∀ y : Y, IsClosedImmersion (f.fiberToSpecResidueField y) := by
  rw [f.forall_fiberToSpecResidueField_mem_iff @IsClosedImmersion]
  exact ⟨fun _ _ _ _ ↦ inferInstance, fun h ↦
    (isClosedImmersion_iff_forall_isAlgClosed f).mpr fun K _ _ s ↦ h K s⟩

/-- **Nakayama's lemma for finite schemes over a local ring.** A finite morphism `f` to the
spectrum of a local ring is a closed immersion if its restriction `f'` to the closed fibre is. -/
theorem isClosedImmersion_of_isPullback_residue {R : CommRingCat.{u}} [IsLocalRing R]
    {f : X ⟶ Spec R} [IsFinite f] {P : Scheme.{u}} {i : P ⟶ X}
    {f' : P ⟶ Spec (.of (ResidueField R))}
    (H : IsPullback i f' f (Spec.map (CommRingCat.ofHom (residue R))))
    (hf' : IsClosedImmersion f') : IsClosedImmersion f := by
  obtain ⟨A, φ, e, rfl, hφ, -⟩ := f.exists_iso_Spec_of_isFinite
  algebraize [φ.hom]
  have hA := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R (ResidueField R) A).flip
  have hP : IsPullback (i ≫ e.hom) f' (Spec.map φ) (Spec.map (CommRingCat.ofHom (residue R))) :=
    H.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have h : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := ResidueField R) (B := A)))) := by
    rw [← hA.isoIsPullback_hom_snd _ _ hP]
    infer_instance
  rw [MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
  -- hence `R ⟶ A` is surjective modulo the maximal ideal
  have hs : Function.Surjective ((Algebra.linearMap R A).lTensor (ResidueField R)) := fun x ↦ by
    obtain ⟨y, rfl⟩ := (IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd
      RingHom.surjective_respectsIso _).1 h x
    exact ⟨y ⊗ₜ 1, by simp⟩
  -- so it is surjective, by Nakayama's lemma
  have hne (m : Ideal R) (hm : m.IsMaximal) : m • (⊤ : Submodule R (ResidueField R)) ≠ ⊤ :=
    Ideal.smul_top_ne_top_of_le_ker_algebraMap <| by
      rw [IsLocalRing.eq_maximalIdeal hm, ResidueField.algebraMap_eq, ker_residue]
  exact IsClosedImmersion.spec_of_surjective _ <|
    ((Algebra.linearMap R A).surjective_iff_forall_surjective_lTensor
      (P := fun _ : Unit ↦ ResidueField R) fun m hm ↦ ⟨(), hne m hm⟩).mpr fun _ ↦ hs

/-- **Being a closed immersion on fibres spreads to generizations.** If the fibre of a finite
morphism `f : X ⟶ Y` at `y₀` is a closed immersion, then so is the fibre at every `y ⤳ y₀`. -/
theorem isClosedImmersion_fiberToSpecResidueField_of_specializes [IsFinite f] {y y₀ : Y}
    (h : y ⤳ y₀) (hy : IsClosedImmersion (f.fiberToSpecResidueField y₀)) :
    IsClosedImmersion (f.fiberToSpecResidueField y) := by
  -- `Spec κ(z) ⟶ Y` is defined as the composite `Spec κ(z) ⟶ Spec 𝒪_{Y,z} ⟶ Y`
  have hdef (z : Y) : Spec.map (Y.residue z) ≫ Y.fromSpecStalk z = Y.fromSpecResidueField z := rfl
  have H := (IsPullback.of_hasPullback f (Spec.map (Y.residue y₀) ≫ Y.fromSpecStalk y₀)).of_right'
    (.of_hasPullback f (Y.fromSpecStalk y₀))
  have : IsClosedImmersion (pullback.snd f (Y.fromSpecStalk y₀)) :=
    isClosedImmersion_of_isPullback_residue H (by rw [hdef]; exact hy)
  refine MorphismProperty.pullback_snd_of_comp_eq (P := @IsClosedImmersion) f (Y.fromSpecStalk y₀)
    (Spec.map (Y.presheaf.stalkSpecializes h ≫ Y.residue y)) ?_ this
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hdef]

/-- **Closed immersions over a local ring are detected on the closed fibre.** Let `f : X ⟶ Y` be a
proper morphism of schemes over a local ring `R`, with `X` universally closed over `R`. Then `f` is
a closed immersion if and only if its restriction to the closed fibre of `Y` is. -/
theorem isClosedImmersion_iff_pullback_closedFiber {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Y ⟶ Spec (.of R)) [IsProper f] [UniversallyClosed (f ≫ g)] :
    IsClosedImmersion f ↔ IsClosedImmersion (pullback.snd f (g.fiberι (closedPoint R))) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  have := f.isFinite_of_isFinite_pullback_closedFiber g inferInstance
  refine (isClosedImmersion_iff_forall_fiberToSpecResidueField f).mpr fun y ↦ ?_
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨x₀, hx₀, hx⟩ : ∃ x₀, (f ≫ g) x₀ = closedPoint R ∧ x ⤳ x₀ := by
      by_contra! hc
      have := (f ≫ g).eq_top_of_closedFiber_subset ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩
        fun x₀ hx₀ hm ↦ hc x₀ hx₀ (specializes_iff_mem_closure.mpr hm)
      exact (this.ge (Set.mem_univ x)) (subset_closure rfl)
    refine isClosedImmersion_fiberToSpecResidueField_of_specializes f (hx.map f.continuous) ?_
    refine f.fiberToSpecResidueField_mem_of_pullback_fiberι @IsClosedImmersion g _ ?_
    rwa [← Scheme.Hom.comp_apply, hx₀]
  · have : IsEmpty (f.fiber y) := ⟨fun x ↦ hy ⟨f.fiberι y x, (f.range_fiberι y).le ⟨x, rfl⟩⟩⟩
    infer_instance

end AlgebraicGeometry
