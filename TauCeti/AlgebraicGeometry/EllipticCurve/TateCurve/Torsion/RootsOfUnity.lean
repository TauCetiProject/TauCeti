/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Laurent
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The canonical roots of unity on the Tate curve over `K⸨q⸩`

The parametrization `𝔾_m / q^ℤ ≅ Tate(q)` sends the subgroup `μ_N ⊆ 𝔾_m` into the `N`-torsion of
the Tate curve over the Laurent series (`TauCeti.tateCurveLaurent`); this is the canonical
embedding `μ_N ↪ Tate(q)[N]`. For a field `K`, on `K`-points it is the injective homomorphism

`TauCeti.tateCurveLaurentRootsOfUnityHom K N : μ_N(K) →+ Tate(q)(K⸨q⸩)[N]`,

the restriction to `μ_N(K)` of the map `TauCeti.tateCurveLaurentUnitsHom` on constant units. It
sends `1` to the origin and `ζ ≠ 1` to the affine point with parameter `ζ`. Through
`TauCeti.coe_tateCurveLaurentRootsOfUnityHom`, the coordinates of the canonical point of `ζ ≠ 1`
are the power series of `TauCeti.one_sub_sq_mul_xCoord_tateCurveLaurentUnitsHom` and
`TauCeti.one_sub_pow_three_mul_yCoord_tateCurveLaurentUnitsHom` at `u = ζ`.

## Main definitions

* `TauCeti.tateCurveLaurentRootsOfUnityHom`: the canonical map `μ_N(K) → Tate(q)(K⸨q⸩)[N]`.

## Main results

* `TauCeti.tateCurveLaurentRootsOfUnityHom_injective`: the canonical map is injective.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, §V.3.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2, where modular forms are evaluated on the Tate curve with its canonical level
  structure (p. 511).
-/

public section

open scoped LaurentSeries
open Function WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti

variable (K : Type*) [Field K] [DecidableEq K⸨X⸩] (n : ℕ)

/-- The canonical map `μ_N(K) → Tate(q)(K⸨q⸩)[N]` induced by `μ_N ⊆ 𝔾_m` and the uniformization
`𝔾_m / q^ℤ ≅ Tate(q)`. It sends `1` to the origin and `ζ ≠ 1` to the affine point with
parameter `ζ`. -/
noncomputable def tateCurveLaurentRootsOfUnityHom :
    Additive (rootsOfUnity n K) →+
      Submodule.torsionBy ℤ (tateCurveLaurent K).toAffine.Point (n : ℤ) :=
  (torsionByMap (n : ℤ) (tateCurveLaurentUnitsHom K).toIntLinearMap).toAddMonoidHom.comp
    (torsionByUnitsEquivRootsOfUnity n).symm.toAddMonoidHom

/-- The canonical point of `ζ` is the point of the constant unit `ζ`. -/
@[simp]
theorem coe_tateCurveLaurentRootsOfUnityHom (ζ : Additive (rootsOfUnity n K)) :
    (tateCurveLaurentRootsOfUnityHom K n ζ : (tateCurveLaurent K).toAffine.Point) =
      tateCurveLaurentUnitsHom K (.ofMul (ζ.toMul : Kˣ)) := by
  simp [tateCurveLaurentRootsOfUnityHom]

/-- **The canonical embedding `μ_N ↪ Tate(q)[N]`.** The canonical map
`μ_N(K) → Tate(q)(K⸨q⸩)[N]` is injective. -/
theorem tateCurveLaurentRootsOfUnityHom_injective :
    Injective (tateCurveLaurentRootsOfUnityHom K n) := by
  rw [tateCurveLaurentRootsOfUnityHom, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
    AddEquiv.coe_toAddMonoidHom]
  exact (injective_torsionByMap (f := (tateCurveLaurentUnitsHom K).toIntLinearMap)
    (tateCurveLaurentUnitsHom_injective K)).comp (torsionByUnitsEquivRootsOfUnity n).symm.injective

/-- The canonical point of `ζ` is the origin exactly when `ζ = 1`. -/
@[simp]
theorem tateCurveLaurentRootsOfUnityHom_eq_zero_iff (ζ : Additive (rootsOfUnity n K)) :
    tateCurveLaurentRootsOfUnityHom K n ζ = 0 ↔ ζ = 0 :=
  map_eq_zero_iff _ (tateCurveLaurentRootsOfUnityHom_injective K n)

end TauCeti

end
