/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Curves.Genus.Etale
import TauCeti.AlgebraicGeometry.Curves.Genus.One.Weierstrass

/-!
# Abelian varieties of dimension one

An abelian variety `A` of dimension one over a field `K` is an elliptic curve: pointed by its zero
section, it has a pointed Weierstrass atlas
(`AbelianVariety.nonempty_pointedWeierstrassAtlas_of_dim_eq_one`). The field is arbitrary.

It is enough that the smooth proper curve `A` has genus `g = 1`. Let `n` be `2` or `3`, chosen to be
nonzero in `K`. Multiplication by `n` is then an étale map `A ⟶ A` of degree `n²`, so the unramified
Riemann–Hurwitz formula gives `2g - 2 = n² (2g - 2)`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.3.1 (a pointed curve of genus one has a Weierstrass equation).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- **An abelian variety of dimension one over a field is an elliptic curve**: pointed by its zero
section, it has a pointed Weierstrass atlas. -/
theorem nonempty_pointedWeierstrassAtlas_of_dim_eq_one (hA : A.dim = 1) :
    Nonempty (PointedWeierstrassAtlas A.toOver.hom A.zeroSection) := by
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
  rw [← deg_eq_finrank (isIsogeny_of_etale (mulBy A n)), A.deg_mulBy_of_dim_eq hA, mul_one] at h
  have hn₂ : (1 : ℤ) < (n.natAbs ^ 2 : ℕ) := by exact_mod_cast Nat.one_lt_pow two_ne_zero hn₁
  have hg : A.toScheme.genus K = 1 := by
    have : (2 * (A.toScheme.genus K : ℤ) - 2) = 0 := by
      by_contra h₀
      exact hn₂.ne' (mul_right_cancel₀ h₀ (by rw [← h, one_mul]))
    lia
  exact nonempty_pointedWeierstrassAtlas_of_genus_eq_one K A.toScheme hg A.zeroSection
    A.zeroSection_comp_toOver_hom

end TauCeti.AlgebraicGeometry.AbelianVariety
