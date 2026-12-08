/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Invariants
public import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth

/-!
# Plurigenera of projective space

All positive plurigenera of positive-dimensional projective space over a field vanish. The
canonical line bundle is `𝒪(-n-1)`, so its positive tensor powers are negative twists and have
no nonzero global sections. In particular this gives the pluricanonical vanishing on the
projective line used when computing the plurigenera of products.

## References

* R. Hartshorne, *Algebraic Geometry*, Example II.8.20.1 and Theorem III.5.1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Module.Basis

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}

local notation "𝒮" => homogeneousSubmodule k V
local notation "ℙ" => Proj (homogeneousSubmodule k V)

/-- Positive tensor powers of the canonical bundle on projective space of dimension `n > 0`
have no nonzero global sections, so the positive plurigenera vanish. -/
theorem plurigenus_proj_eq_zero (b : Module.Basis (Fin (n + 1)) k V) (hn : 0 < n)
    {m : ℕ} (hm : 0 < m) :
    haveI : SmoothOfRelativeDimension n (ℙ ↘ Spec (.of k)) := by
      simpa [over_eq_projToSpec] using smoothOfRelativeDimension_projToSpec k b
    (ℙ).plurigenus k n m = 0 := by
  have : SmoothOfRelativeDimension n (ℙ ↘ Spec (.of k)) := by
    simpa [over_eq_projToSpec] using smoothOfRelativeDimension_projToSpec k b
  let L := (ℙ).canonicalBundle k n
  let d : ℤ := -((n : ℤ) + 1)
  let T (j : ℤ) : InvertibleSheaf ℙ := ⟨Proj.twistingSheaf 𝒮 j, inferInstance⟩
  have hL : LineBundleClass.mk L = LineBundleClass.mk (T d) :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨eqToIso ((ℙ).canonicalBundle_obj k n) ≪≫ b.differentialFormsIsoTwistingSheaf⟩
  have hpow : LineBundleClass.mk (L.objTensorPow m) = LineBundleClass.mk (T (d * m)) := by
    rw [LineBundleClass.mk_objTensorPow, hL]
    dsimp only [T]
    rw [lineBundleClass_twistingSheaf_eq_zpow k V d,
      lineBundleClass_twistingSheaf_eq_zpow k V (d * m), zpow_mul, zpow_natCast]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hpow
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hd : d * (m : ℤ) < 0 := mul_neg_of_neg_of_pos (by dsimp [d]; omega) (by exact_mod_cast hm)
  have := subsingleton_cohomology_zero_twistingSheaf_of_neg hd b
  rw [Scheme.plurigenus_def, finrank_cohomology_congr k e 0]
  exact Module.finrank_zero_of_subsingleton

end Module.Basis
