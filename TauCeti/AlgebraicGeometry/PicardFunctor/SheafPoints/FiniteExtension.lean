/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# Representatives after finite extensions in the relative Picard sheaf

A field-valued section of the relative Picard fppf sheaf is represented by a line bundle
after a finite field extension.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

/-- A field-valued section of the relative Picard fppf sheaf is represented by a line
bundle after a finite extension of the field. -/
theorem exists_isFinite_relativePicardToFppfSheaf_app_eq {k : Type u} [Field k]
    {X S : Scheme.{u}} (f : X ⟶ S) (g : Spec (.of k) ⟶ S)
    (s : (relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) :
    ∃ (K : Type u) (_ : Field K) (e : Spec (.of K) ⟶ Spec (.of k)) (_ : IsFinite e)
      (a : LineBundleClass (pullback (e ≫ g) f)),
      (relativePicardToFppfSheaf f).app (op (Over.mk (e ≫ g)))
        (relativePicardAddPresheafMk f (op (Over.mk (e ≫ g))) a) =
          (relativePicardFppfSheaf f).obj.map
            (Over.homMk e : Over.mk (e ≫ g) ⟶ Over.mk g).op s := by
  let T : Over S := Over.mk g
  let ρ := relativePicardToFppfSheaf f
  have hl : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) ρ := inferInstance
  have hc := hl.imageSieve_mem s
  rw [GrothendieckTopology.mem_over_iff] at hc
  have : Scheme.fppfPrecoverage.HasIsos := ⟨fun d _ ↦ d.singleton_mem_fppfPrecoverage⟩
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hc
  obtain ⟨R, ⟨hsurj, hfp⟩, hR⟩ := hc
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  obtain ⟨_, _, hd, x, _⟩ := hsurj p
  cases hd with
  | @of U d hd =>
    have : LocallyOfFinitePresentation d := (hfp hd).2
    obtain ⟨K, _, e, he⟩ := d.exists_finite_extension_point x
    let z := e ≫ d
    let j : Over.mk (z ≫ g) ⟶ T := Over.homMk z
    have hj : (Presheaf.imageSieve ρ s) j :=
      (Sieve.overEquiv_iff (Presheaf.imageSieve ρ s) z).mp
        (Sieve.downward_closed _ (hR U d hd) e)
    obtain ⟨c, hc⟩ := hj
    obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ c
    exact ⟨K, inferInstance, z, he, a, hc⟩

end TauCeti.AlgebraicGeometry
