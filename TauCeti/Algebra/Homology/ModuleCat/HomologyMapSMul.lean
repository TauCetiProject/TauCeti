/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Kernels of homology maps with a left inverse up to a scalar

Let `u : K ⟶ L` and `v : L ⟶ K` be chain maps of complexes of modules over a commutative ring `R`
such that `v` is a left inverse of `u` on homology up to a scalar `r : R`, that is
`homologyMap (u ≫ v) n = r • 𝟙 _`. Then `r` kills every homology class that `homologyMap u n`
kills (`HomologicalComplex.smul_eq_zero_of_homologyMap_comp_eq_smul_id`). For instance, if a map
`φ` of closed manifolds of degree `d` has a direct map `φ_*` and an Umkehr map `φ_!` with
`φ_* ∘ φ_! = d • Id` on homology, then the kernel of `φ_!` is of `d`-torsion.

The hypothesis is an equation on homology only; no chain homotopy between `u ≫ v` and `r • 𝟙 K` is
assumed.
-/

public section

open CategoryTheory

namespace HomologicalComplex

/-- If `homologyMap (u ≫ v) n = r • 𝟙 _`, then `r` kills every class that `homologyMap u n`
kills. -/
theorem smul_eq_zero_of_homologyMap_comp_eq_smul_id {R : Type*} [CommRing R]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat R) c}
    (u : K ⟶ L) (v : L ⟶ K) (r : R) (n : ι) (huv : homologyMap (u ≫ v) n = r • 𝟙 _)
    {z : K.homology n} (hz : (homologyMap u n).hom z = 0) : r • z = 0 := by
  have h := congrArg (fun w ↦ w.hom z) huv
  simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero,
    ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply] at h
  exact h.symm

end HomologicalComplex
