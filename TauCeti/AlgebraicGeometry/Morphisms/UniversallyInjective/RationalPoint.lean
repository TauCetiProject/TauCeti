/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Universal injectivity from rational points

Over an algebraically closed field, a morphism between schemes locally of finite type
is universally injective if it is injective on rational points. If its locally closed
diagonal image misses a point, an open or closed subset of its complement has a rational point.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- For a morphism whose source is locally of finite type over an algebraically
closed field, injectivity on rational points gives universal injectivity. -/
theorem UniversallyInjective.of_injective_rationalPoints {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType (f ≫ π)]
    (h : ∀ x y : Spec (.of k) ⟶ X, x ≫ f ≫ π = 𝟙 _ → y ≫ f ≫ π = 𝟙 _ →
      x ≫ f = y ≫ f → x = y) : UniversallyInjective f := by
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  rw [UniversallyInjective.iff_diagonal]
  refine ⟨fun z ↦ ?_⟩
  by_contra hz
  let p := pullback.fst f f
  let q := pullback.snd f f
  let δ := pullback.diagonal f
  obtain ⟨U, Z, hU, hZ, hδ⟩ := δ.isLocallyClosed_range
  have hex : ∃ t : Spec (.of k) ⟶ pullback f f, t ≫ p ≫ f ≫ π = 𝟙 _ ∧
      t (IsLocalRing.closedPoint k) ∉ Set.range δ := by
    have hzRange : z ∉ Set.range δ := hz
    rw [hδ] at hzRange ⊢
    by_cases hzU : z ∈ U
    · obtain ⟨t, ht, htZ⟩ := hZ.isOpen_compl.isLocallyClosed.exists_rationalPoint_mem
        (p ≫ f ≫ π) ⟨z, fun hzZ ↦ hzRange ⟨hzU, hzZ⟩⟩
      exact ⟨t, ht, fun htUZ ↦ htZ htUZ.2⟩
    · obtain ⟨t, ht, htU⟩ := hU.isClosed_compl.isLocallyClosed.exists_rationalPoint_mem
        (p ≫ f ≫ π) ⟨z, hzU⟩
      exact ⟨t, ht, fun htUZ ↦ htU htUZ.1⟩
  obtain ⟨t, ht, htδ⟩ := hex
  have he : t ≫ p ≫ f = t ≫ q ≫ f := congrArg (t ≫ ·) pullback.condition
  have htq : (t ≫ q) ≫ f ≫ π = 𝟙 _ := calc
    (t ≫ q) ≫ f ≫ π = (t ≫ q ≫ f) ≫ π := by simp only [Category.assoc]
    _ = (t ≫ p ≫ f) ≫ π := by rw [he]
    _ = 𝟙 _ := by simpa only [Category.assoc] using ht
  have hpq : t ≫ p = t ≫ q := h _ _ (by simpa only [Category.assoc] using ht)
    htq (by simpa only [Category.assoc] using he)
  have hdiag : (t ≫ p) ≫ δ = t := by
    apply pullback.hom_ext
    · simp [δ, p]
    · simpa [δ, q] using hpq
  let point : Spec (.of k) := IsLocalRing.closedPoint k
  exact htδ ⟨(t ≫ p) point, ((t ≫ p).comp_apply δ point).symm.trans
    (congrArg (fun g : Spec (.of k) ⟶ pullback f f ↦ g point) hdiag)⟩

end AlgebraicGeometry
