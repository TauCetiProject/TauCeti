/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates

/-!
# Nonconstant first-order lifts of rational points

A point on a smooth scheme of positive relative dimension over a local ring has a
nonconstant lift over the dual numbers. Étale coordinates give such a lift by lifting an
infinitesimal displacement in affine space through the chart. In particular, the first-order
points at the identity of a positive-dimensional smooth group scheme detect more than its
rational identity point.

## References

* [Stacks Project, Tag 02HM](https://stacks.math.columbia.edu/tag/02HM) for the infinitesimal
  lifting property of étale morphisms.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- A `K`-point of a smooth scheme of positive relative dimension over a local ring `K` lifts to a
`K`-point over the dual numbers distinct from its constant lift. -/
theorem exists_ne_trivial_dualNumber_lift {K : Type u} [CommRing K] [IsLocalRing K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) {d : ℕ} [SmoothOfRelativeDimension d f] (hd : 0 < d)
    (e : Spec (.of K) ⟶ X) (he : e ≫ f = 𝟙 _) :
    ∃ x : Spec (.of (TrivSqZeroExt K K)) ⟶ X,
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K : TrivSqZeroExt K K →+* K)) ≫ x = e ∧
      x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K K))) ∧
      x ≠ Spec.map (CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K K))) ≫ e := by
  obtain ⟨V, -, hV, g, hg, hgf⟩ := SmoothOfRelativeDimension.exists_etale_affineSpace d
    (f := f) (e (IsLocalRing.closedPoint K))
  have hpre : e ⁻¹ᵁ V = ⊤ := (IsLocalRing.closedPoint_mem_iff (e ⁻¹ᵁ V)).mp hV
  let eV := IsOpenImmersion.lift V.ι e (by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (e.mem_preimage).mp (hpre.symm ▸ trivial))
  have heV : eV ≫ V.ι = e := IsOpenImmersion.lift_fac _ _ _
  let coordinates (j : ULift.{u} (Fin d)) := (Scheme.ΓSpecIso (.of K)).hom
    ((eV ≫ g).appTop (AffineSpace.coord (Spec (.of K)) j))
  have hcoordinates : AffineSpace.homOfAlgebra K coordinates = eV ≫ g := by
    refine AffineSpace.hom_ext ?_ (fun j ↦ by simp [coordinates])
    rw [AffineSpace.homOfAlgebra_over, Category.assoc, hgf, ← Category.assoc, heV, he]
    simp
  let displaced (j : ULift.{u} (Fin d)) :=
    TrivSqZeroExt.inl (M := K) (coordinates j) + TrivSqZeroExt.inr 1
  let i := Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.fstHom K K K : TrivSqZeroExt K K →+* K))
  have hred : eV ≫ g = i ≫ AffineSpace.homOfAlgebra K displaced := by
    dsimp only [i]
    rw [AffineSpace.specMap_homOfAlgebra (TrivSqZeroExt.fstHom K K K), ← hcoordinates]
    congr 1
    funext j
    simp [displaced]
  obtain ⟨x, ⟨hix, hxg⟩, -⟩ := FormallyEtale.existsUnique_lift i eV
    (AffineSpace.homOfAlgebra K displaced) hred
  refine ⟨x ≫ V.ι, by rw [← Category.assoc, hix, heV], ?_, ?_⟩
  · rw [Category.assoc, ← hgf, ← Category.assoc, hxg, AffineSpace.homOfAlgebra_over]
  · intro h
    have hx : x = Spec.map (CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K K))) ≫ eV :=
      (cancel_mono V.ι).mp (by simpa only [Category.assoc, heV] using h)
    have hconstant := AffineSpace.specMap_homOfAlgebra
      (Algebra.ofId K (TrivSqZeroExt K K)) coordinates
    rw [Algebra.toRingHom_ofId] at hconstant
    rw [hx, Category.assoc, ← hcoordinates, hconstant, AffineSpace.homOfAlgebra_inj] at hxg
    have hε := congrArg (fun c ↦ (c (ULift.up ⟨0, hd⟩) : TrivSqZeroExt K K).snd) hxg
    simp [displaced, TrivSqZeroExt.algebraMap_eq_inl] at hε

end TauCeti.AlgebraicGeometry
