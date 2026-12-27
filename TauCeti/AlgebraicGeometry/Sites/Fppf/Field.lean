/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Fppf covers of a field

Every fppf covering of the spectrum of a field `K` is refined by a finite field extension of `K`:
some member of the covering family is nonempty and locally of finite type over `K`, so it has a
point with values in a finite extension of `K`, by Zariski's lemma. When `K` is algebraically closed
the extension is `K` itself; that case is
`AlgebraicGeometry.Scheme.eq_top_of_mem_fppfTopology_of_isAlgClosed`.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_finite_extension_of_mem_fppfTopology`: an fppf covering sieve of
  `Spec K` contains `Spec L ⟶ Spec K` for a finite field extension `L` of `K`;
* `AlgebraicGeometry.Scheme.exists_finite_extension_of_mem_fppfTopology_over`: the same for the big
  fppf site of a scheme.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (K : Type u) [Field K]

/-- **Fppf covers of a field are refined by finite extensions.** Every fppf covering sieve of
`Spec K` contains `Spec L ⟶ Spec K` for some finite field extension `L` of `K`. -/
theorem exists_finite_extension_of_mem_fppfTopology {R : Sieve (Spec (.of K))}
    (hR : R ∈ fppfTopology (Spec (.of K))) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
      R (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨P, ⟨hsurj, hP⟩, hPR⟩ := hR
  -- some member `g : Y ⟶ Spec K` of the covering family has a point `y`
  obtain ⟨_, _, hg, y, -⟩ := hsurj (IsLocalRing.closedPoint K)
  cases hg with
  | @of Y g hg =>
  have : LocallyOfFinitePresentation g := (hP hg).2
  -- an affine neighbourhood `Spec A` of `y` is of finite type over `K`
  obtain ⟨z, -⟩ := Y.affineOpenCover.covers y
  let i := Y.affineOpenCover.idx y
  let φ : CommRingCat.of K ⟶ Y.affineOpenCover.X i := Spec.preimage (Y.affineOpenCover.f i ≫ g)
  have hφ : Spec.map φ = Y.affineOpenCover.f i ≫ g := Spec.map_preimage _
  have : LocallyOfFiniteType (Spec.map φ) := by
    rw [hφ]
    infer_instance
  have hfin : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K (Y.affineOpenCover.X i) := hfin
  have : Nontrivial (Y.affineOpenCover.X i) := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨z⟩
  -- its residue field at a maximal ideal is finite over `K`, by Zariski's lemma
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.affineOpenCover.X i)
  let := Ideal.Quotient.field m
  refine ⟨Y.affineOpenCover.X i ⧸ m, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K _, ?_⟩
  have h : Spec.map (CommRingCat.ofHom (algebraMap K (Y.affineOpenCover.X i ⧸ m))) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ Y.affineOpenCover.f i) ≫ g := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp,
      IsScalarTower.algebraMap_eq K (Y.affineOpenCover.X i), CommRingCat.ofHom_comp,
      Ideal.Quotient.algebraMap_eq, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  rw [h]
  exact R.downward_closed (hPR Y g hg) _

/-- **Fppf covers of a field are refined by finite extensions**, on the big fppf site of a scheme
`S`. -/
theorem exists_finite_extension_of_mem_fppfTopology_over {S : Scheme.{u}} (g : Spec (.of K) ⟶ S)
    {R : Sieve (Over.mk g)} (hR : R ∈ (fppfTopology.over S) (Over.mk g)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
      R (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K L))) :
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ g) ⟶ Over.mk g) := by
  obtain ⟨L, hL, hKL, hfin, h⟩ := exists_finite_extension_of_mem_fppfTopology K
    ((GrothendieckTopology.mem_over_iff _ _).1 hR)
  exact ⟨L, hL, hKL, hfin, (Sieve.overEquiv_iff _ _).1 h⟩

end AlgebraicGeometry.Scheme
