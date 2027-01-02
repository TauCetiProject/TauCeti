/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Henselian
import TauCeti.RingTheory.Henselian.Flat
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Finite free refinements of flat morphisms to a Henselian local scheme

Let `A` be a Henselian local ring and `f : X ⟶ Spec A` flat and locally of finite presentation,
with the closed point in its image. Then a nonzero finite free `A`-algebra `C` has an `A`-morphism
`Spec C ⟶ X`. So every fppf covering `X ⟶ Spec A` is refined by a finite locally free one, without
the étale localization on the base of
`AlgebraicGeometry.Scheme.exists_etaleCover_isFinite_flat_surjective`.

The affine case is `TauCeti.HenselianLocalRing.exists_algHom_finite_free`. The general case follows,
because the spectrum of a local ring has one closed point: an affine open neighbourhood of a point
of the closed fibre already covers `Spec A`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_finite_free_of_henselianLocalRing`: the algebra `C` and the
  `A`-morphism `Spec C ⟶ X`.

## References

* [Stacks Project, Lemma 37.48.1](https://stacks.math.columbia.edu/tag/0DET)
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Finite free refinement of a flat morphism over a Henselian local base.** Let `A` be a
Henselian local ring and `f : X ⟶ Spec A` flat and locally of finite presentation, and let `x` be a
point of the closed fibre. Then there are a nonzero `A`-algebra `C`, finite and free as an
`A`-module, and a morphism `g : Spec C ⟶ X` over `Spec A`. In particular
`C` is faithfully flat over `A`. The image of `g` need not contain `x`. -/
theorem exists_finite_free_of_henselianLocalRing {A : CommRingCat.{u}} [HenselianLocalRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec A) [Flat f] [LocallyOfFinitePresentation f] {x : X}
    (hx : f x = closedPoint A) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : Spec (.of C) ⟶ X),
      g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A C)) ∧
        Module.Finite A C ∧ Module.Free A C ∧ Nontrivial C := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨y, rfl⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec ▸ hxV
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV.fromSpec ≫ f)
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp (hφ ▸ inferInstance)
  have hfp : φ.hom.FinitePresentation :=
    (LocallyOfFinitePresentation.SpecMap_iff φ).mp (hφ ▸ inferInstance)
  have hy : PrimeSpectrum.comap φ.hom y = closedPoint A := by
    rw [← Spec.map_apply φ y, hφ, Scheme.Hom.comp_apply]
    exact hx
  -- The prime `y` lies over the maximal ideal, so `Γ(X, V)` is faithfully flat over `A`.
  have hff : φ.hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.of_flat_of_forall_isMaximal_mem_range_comap hflat
      fun m hm ↦ ⟨y, hy.trans (PrimeSpectrum.ext (eq_maximalIdeal hm).symm)⟩
  algebraize [φ.hom]
  obtain ⟨C, _, _, ψ, hfin, hfree, hnt⟩ :=
    TauCeti.HenselianLocalRing.exists_algHom_finite_free A Γ(X, V)
  refine ⟨C, _, _, Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hV.fromSpec, ?_, hfin, hfree, hnt⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext ψ.comp_algebraMap)

end AlgebraicGeometry.Scheme.Hom
