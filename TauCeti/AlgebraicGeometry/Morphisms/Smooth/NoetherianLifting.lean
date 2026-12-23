/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# The infinitesimal lifting criterion over a locally Noetherian base

Let `f : X ⟶ S` be locally of finite presentation, with `S` locally Noetherian. To prove that `f`
is smooth it is enough to lift along square-zero extensions of *Noetherian* rings, and the lifting
may be checked locally on `X`: this is what makes cohomology and base change available when
smoothness is proved by deforming line bundles, sections or divisors.

The lift is only used for one extension near each point, namely `P ⧸ J ^ 2 ⟶ P ⧸ J`, where `P` is
a polynomial ring in finitely many variables over the coordinate ring of an affine open of `S`, and
`P ⧸ J` is the coordinate ring of an affine open of `X`.

## Main results

* `Algebra.FormallySmooth.of_exists_lift_of_isNoetherianRing`: the criterion for an algebra of
  finite type over a Noetherian ring.
* `TauCeti.AlgebraicGeometry.smooth_of_exists_lift_of_isLocallyNoetherian`: the criterion for a
  morphism of schemes.

## References

* [Stacks Project, Section 37.12](https://stacks.math.columbia.edu/tag/02HW), smoothness over a
  Noetherian base. The criterion there is pointwise and tests against local rings.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- An algebra `A` of finite type over a Noetherian ring `R` is formally smooth if `R`-algebra maps
out of `A` lift along every surjection of Noetherian `R`-algebras whose kernel has square zero. -/
theorem Algebra.FormallySmooth.of_exists_lift_of_isNoetherianRing {R A : Type u} [CommRing R]
    [IsNoetherianRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (H : ∀ (B B₀ : Type u) [CommRing B] [IsNoetherianRing B] [Algebra R B] [CommRing B₀]
      [Algebra R B₀] (φ : B →ₐ[R] B₀), Function.Surjective φ → RingHom.ker φ.toRingHom ^ 2 = ⊥ →
        ∀ a : A →ₐ[R] B₀, ∃ l : A →ₐ[R] B, φ.comp l = a) :
    Algebra.FormallySmooth R A := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType R A›
  have hs : Function.Surjective f.kerSquareLift := fun a ↦ by
    obtain ⟨p, rfl⟩ := hf a
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have hk : RingHom.ker f.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨g, hg⟩ := H _ _ f.kerSquareLift hs hk (AlgHom.id R A)
  exact .of_split f g hg

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A morphism `l : Spec B ⟶ X` lands in an affine open `W` as soon as it does so after composition
with a morphism `q` which is surjective on points; it is then given by a ring map `Γ(X, W) ⟶ B`. -/
private theorem exists_map_fromSpec_eq_of_comp_eq {W : X.Opens} (hW : IsAffineOpen W)
    {B : CommRingCat.{u}} {Z : Scheme.{u}} {q : Z ⟶ Spec B} (hq : Function.Surjective q)
    {l : Spec B ⟶ X} {a : Z ⟶ Spec Γ(X, W)} (h : q ≫ l = a ≫ hW.fromSpec) :
    ∃ ψ : Γ(X, W) ⟶ B, Spec.map ψ ≫ hW.fromSpec = l := by
  have hlW : Set.range l ⊆ Set.range hW.fromSpec := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hq y
    exact ⟨a z, by rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]⟩
  exact ⟨Spec.preimage (IsOpenImmersion.lift hW.fromSpec l hlW), by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩

/-- **The infinitesimal lifting criterion with Noetherian test rings.** Let `f : X ⟶ S` be locally
of finite presentation, with `S` locally Noetherian. If every point of `X` has an open
neighbourhood `V` such that, for each surjection `B ⟶ B₀` of rings with `B` Noetherian and
square-zero kernel, every `Spec B₀ ⟶ V` extends to a morphism `Spec B ⟶ X` over any given
extension `Spec B ⟶ S` of its image in `S`, then `f` is smooth. -/
theorem smooth_of_exists_lift_of_isLocallyNoetherian (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [IsLocallyNoetherian S]
    (H : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      ∀ (B B₀ : CommRingCat.{u}) [IsNoetherianRing B] (φ : B ⟶ B₀),
        Function.Surjective φ.hom → RingHom.ker φ.hom ^ 2 = ⊥ →
        ∀ (a : Spec B₀ ⟶ V) (h : Spec B ⟶ S), Spec.map φ ≫ h = a ≫ V.ι ≫ f →
          ∃ l : Spec B ⟶ X, Spec.map φ ≫ l = a ≫ V.ι ∧ l ≫ f = h) :
    Smooth f := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth)
    (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).1]
  intro x
  obtain ⟨V, hxV, hV⟩ := H x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ V ⊓ f ⁻¹ᵁ U from ⟨hxV, hxU⟩)
  have hWV' : W ≤ V := fun y hy ↦ (hWV hy).1
  have hWU : W ≤ f ⁻¹ᵁ U := fun y hy ↦ (hWV hy).2
  refine ⟨⟨U, hU⟩, ⟨W, hW⟩, hxW, hWU, ?_⟩
  have hN : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : Algebra Γ(S, U) Γ(X, W) := (f.appLE U W hWU).hom.toAlgebra
  have hfp := f.finitePresentation_appLE hU hW hWU
  refine RingHom.smooth_def.2 ⟨?_, hfp⟩
  have : Algebra.FinitePresentation Γ(S, U) Γ(X, W) := hfp
  have : Algebra.FiniteType Γ(S, U) Γ(X, W) := inferInstance
  refine Algebra.FormallySmooth.of_exists_lift_of_isNoetherianRing
    fun B B₀ _ _ _ _ _ φ hφ hφ2 a ↦ ?_
  -- The map `a`, as a morphism to `V`, and the structure map of `B`, as a morphism to `S`.
  let a' : Spec (.of B₀) ⟶ V :=
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ hW.isoSpec.inv ≫ X.homOfLE hWV'
  have ha' : a' ≫ V.ι = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ hW.fromSpec := by
    simp [a']
  let r : Γ(S, U) ⟶ .of B := CommRingCat.ofHom (algebraMap Γ(S, U) B)
  have hr : r ≫ CommRingCat.ofHom φ.toRingHom =
      f.appLE U W hWU ≫ CommRingCat.ofHom a.toRingHom := by
    ext y
    exact (φ.commutes y).trans (a.commutes y).symm
  obtain ⟨l, hl, hlf⟩ := hV (.of B) (.of B₀) (CommRingCat.ofHom φ.toRingHom) hφ hφ2 a'
    (Spec.map r ≫ hU.fromSpec) (by
      rw [← Spec.map_comp_assoc, hr, Spec.map_comp_assoc,
        IsAffineOpen.SpecMap_appLE_fromSpec f hU hW, reassoc_of% ha'])
  rw [ha'] at hl
  -- `Spec B₀ ⟶ Spec B` is surjective, so the lift still lands in `W`.
  have hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    (IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hφ hφ2).isThickening.surj
  obtain ⟨ψ, hψ⟩ := exists_map_fromSpec_eq_of_comp_eq hW hsurj hl
  have hψr : f.appLE U W hWU ≫ ψ = r := Spec.map_injective <| by
    rw [← cancel_mono hU.fromSpec, Spec.map_comp_assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hW, reassoc_of% hψ, hlf]
  have hψa : ψ ≫ CommRingCat.ofHom φ.toRingHom = CommRingCat.ofHom a.toRingHom :=
    Spec.map_injective <| by
      rw [← cancel_mono hW.fromSpec, Spec.map_comp_assoc, hψ, hl]
  exact ⟨{ ψ.hom with commutes' := fun y ↦ congr($hψr y) }, AlgHom.ext fun y ↦ congr($hψa y)⟩

end TauCeti.AlgebraicGeometry
