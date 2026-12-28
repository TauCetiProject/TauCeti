/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.Curves.Genus.Etale

/-!
# The genus of a one-dimensional abelian variety

A one-dimensional abelian variety has genus one. Multiplication by `2` or `3`, chosen to be
nonzero in the field, is étale of degree greater than one. The unramified Riemann–Hurwitz
formula then forces `2g - 2 = 0`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- A one-dimensional abelian variety over any field has genus one. -/
theorem genus_eq_one_of_dim_eq_one (hA : A.dim = 1) :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    letI : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
    letI : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of K)) :=
      smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hA
    letI : GeometricallyConnected (A.toScheme ↘ Spec (.of K)) := A.geometricallyConnected
    A.toScheme.genus K = 1 := by
  let : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of K)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hA
  have : GeometricallyConnected (A.toScheme ↘ Spec (.of K)) := A.geometricallyConnected
  obtain ⟨n, hn, hn₁⟩ : ∃ n : ℤ, (n : K) ≠ 0 ∧ 1 < n.natAbs := by
    by_cases h : (2 : K) = 0
    · exact ⟨3, fun h₃ ↦ one_ne_zero (α := K) (by push_cast at h₃; linear_combination h₃ - h),
        by decide⟩
    · exact ⟨2, by exact_mod_cast h, by decide⟩
  have := A.etale_mulBy_of_intCast_ne_zero hn
  have : (Hom.toSchemeHom (mulBy A n)).IsOver (Spec (.of K)) := ⟨Over.w _⟩
  have h := two_mul_genus_sub_two_eq_finrank_mul_of_etale K (Hom.toSchemeHom (mulBy A n))
    A.zeroPoint
  rw [← deg_eq_finrank (A.isIsogeny_mulBy_of_etale n), A.deg_mulBy_of_dim_eq_one hA] at h
  have hn₂ : (1 : ℤ) < (n.natAbs ^ 2 : ℕ) := by exact_mod_cast Nat.one_lt_pow two_ne_zero hn₁
  have : (2 * (A.toScheme.genus K : ℤ) - 2) = 0 := by
    by_contra h₀
    exact hn₂.ne' (mul_right_cancel₀ h₀ (by rw [← h, one_mul]))
  lia

end TauCeti.AlgebraicGeometry.AbelianVariety
