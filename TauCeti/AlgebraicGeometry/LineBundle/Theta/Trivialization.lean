/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Coordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.HomogeneousCoordinates

/-!
# Theta coordinates from a trivialization along an analytic family

Let `M` be a line bundle on a scheme `X` with global sections `s i`, and let `φ` be a family of
complex points of `X`, analytic everywhere. Homogeneous coordinates of the points `φ z` are only
defined up to a factor at each `z`, but their quotients are analytic
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_div_of_isHomogeneousCoordinates`).
This gives theta coordinates from a trivialization: if `v z` are homogeneous coordinates of `φ z`
and `σ` is a function without zeros such that near every point one of the products `σ * v i` is
analytic and does not vanish, then all products `σ * v i` are entire. If they also satisfy the
functional equation of the theta functions of an Appell–Humbert datum `D`, they are theta
coordinates of type `D` along `φ`.

## Main results

* `TauCeti.AlgebraicGeometry.hasThetaCoordinates_of_analyticAt_mul`: homogeneous coordinates along
  an analytic family of complex points, multiplied by a function without zeros that makes one of
  them analytic near every point and gives them the functional equation of `D`, are theta
  coordinates of type `D`.

## References

* D. Mumford, *Abelian Varieties*, §§1–3, for the trivialization of the pull-back of a line bundle
  to the universal cover of a complex torus and for theta functions as coordinates.
* Compare `New.Uniformisation.appell_humbert` (`Lib/Shimura/Uniformisation/AppellHumbert`, in the
  folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  the theorem that projective embeddings are given by theta functions, of which this is a step.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open SchemePointTopology

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {φ : V → Points (R := ℂ) f} {M : X.Modules} {ι : Type*} {s : ι → Γ(M, ⊤)}
  {D : AppellHumbertData L}

/-- **Theta coordinates from a trivialization.** Let `φ` be a family of complex points of `X`,
analytic everywhere, let `M` be a line bundle on `X` with global sections `s i`, and let `v z` be
a vector of homogeneous coordinates of `φ z` for every `z`. Let `σ` be a function without zeros
such that near every `z` one of the products `σ * v i` is analytic and does not vanish at `z`. If
the products `σ * v i` satisfy the functional equation of the theta functions of `D`, they are a
system of theta coordinates of type `D` along `φ`. -/
theorem hasThetaCoordinates_of_analyticAt_mul [SheafOfModules.isInvertible X M]
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) {v : V → ι → ℂ}
    (hv : ∀ z, (φ z).val.IsHomogeneousCoordinates M s fun i ↦
      (Scheme.ΓSpecIso (.of ℂ)).inv (v z i))
    {σ : V → ℂ} (hσ0 : ∀ z, σ z ≠ 0)
    (hσ : ∀ z, ∃ i, v z i ≠ 0 ∧ AnalyticAt ℂ (fun w ↦ σ w * v w i) z)
    (hD : ∀ (l : L) (z : V) (i : ι), σ (z + l) * v (z + l) i = D.factor l z * (σ z * v z i)) :
    HasThetaCoordinates M s (fun z ↦ (φ z).val) D fun z i ↦ σ z * v z i where
  mem_thetaSpace j := by
    refine (D.mem_thetaSpace_iff).2 ⟨fun z ↦ ?_, fun l z ↦ hD l z j⟩
    obtain ⟨i, hi, hσi⟩ := hσ z
    -- near `z`, `σ * v j` is the analytic function `σ * v i` times the quotient `v j / v i`
    refine ((hσi.mul ((hφ z).analyticAt_div_of_isHomogeneousCoordinates hv hi j)).congr
      ?_).differentiableAt
    filter_upwards [hσi.continuousAt.eventually_ne (mul_ne_zero (hσ0 z) hi)] with w hw
    rw [Pi.mul_apply, mul_assoc, mul_div_cancel₀ _ (right_ne_zero_of_mul hw)]
  isHomogeneousCoordinates z := by
    simpa only [IsUnit.unit_spec, map_mul] using
      (hv z).units_mul ((IsUnit.mk0 (σ z) (hσ0 z)).map (Scheme.ΓSpecIso (.of ℂ)).inv.hom).unit

end TauCeti.AlgebraicGeometry
