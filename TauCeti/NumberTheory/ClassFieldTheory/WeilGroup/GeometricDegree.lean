/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter

/-!
# The geometric degree of the Weil group and the Tate character

Let `K` be a nonarchimedean local field with residue field of order `q`. The degree
`TauCeti.ClassFieldTheory.weilDegree K` of the Weil group `W_K` is arithmetic: an arithmetic
Frobenius element has degree `1`. Several sources on Langlands parameters use the geometric degree,
for which the inverse of an arithmetic Frobenius element has degree `1`. The two degrees differ by a
sign. They have the same kernel, which is the inertia subgroup.

For a unit `u` of a ring `Λ`, this file defines the **Tate character** `w ↦ u ^ (-deg_geo w)`
(`TauCeti.ClassFieldTheory.weilTateCharacter`). It is trivial on inertia, and its value at an
arithmetic Frobenius element is `u`. If `u = q` in an `ℓ`-adic ring with `ℓ ∤ q`, this is the
character by which the Weil group acts on the Tate twist `Λ(1)`. The monodromy `N` of a
Weil–Deligne parameter lies in its eigenspace: `Ad(φ(w)) N = q ^ (-deg_geo w) • N`. To drop the sign
in the exponent is the same as to replace arithmetic Frobenius by geometric Frobenius.

## Main definitions

* `TauCeti.ClassFieldTheory.weilGeometricDegree`: the geometric degree of the Weil group.
* `TauCeti.ClassFieldTheory.weilTateCharacter`: the character `w ↦ u ^ (-deg_geo w)`.

## Main results

* `TauCeti.ClassFieldTheory.inv_weilGeometricDegree` and
  `TauCeti.ClassFieldTheory.ker_weilGeometricDegree`: the comparison with the arithmetic degree.
* `TauCeti.ClassFieldTheory.weilTateCharacter_apply_of_isArithFrobeniusLift`,
  `TauCeti.ClassFieldTheory.weilTateCharacter_apply_inv_of_isArithFrobeniusLift` and
  `TauCeti.ClassFieldTheory.weilTateCharacter_inertiaToWeil`: the values at the Frobenius elements
  and on inertia.
* `TauCeti.ClassFieldTheory.coe_weilUnramifiedCharacter_eq_weilTateCharacter`: for a topological
  ring, the Tate character is the unramified character that corresponds to `u`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Definition VIII.2.4](https://arxiv.org/abs/2102.13459)
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §4.1.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### The geometric degree -/

/-- The **geometric degree** of the local Weil group: the negative of the arithmetic degree
`TauCeti.ClassFieldTheory.weilDegree`. The inverse of an arithmetic Frobenius element has geometric
degree `1`. -/
def weilGeometricDegree : WeilGroup K →* Multiplicative ℤ :=
  (weilDegree K)⁻¹

/-- The arithmetic degree is the negative of the geometric degree. -/
@[simp]
theorem inv_weilGeometricDegree : (weilGeometricDegree K)⁻¹ = weilDegree K :=
  inv_inv _

/-- The geometric and the arithmetic degree have the same kernel, which is inertia
(`TauCeti.ClassFieldTheory.ker_weilDegree`). -/
@[simp]
theorem ker_weilGeometricDegree : (weilGeometricDegree K).ker = (weilDegree K).ker := by
  ext w
  simp [weilGeometricDegree, MonoidHom.mem_ker]

theorem surjective_weilGeometricDegree : Function.Surjective (weilGeometricDegree K) :=
  (Equiv.inv _).surjective.comp (surjective_weilDegree K)

@[fun_prop]
theorem continuous_weilGeometricDegree : Continuous (weilGeometricDegree K) :=
  (continuous_weilDegree K).inv

variable {K}

theorem weilGeometricDegree_apply (w : WeilGroup K) :
    weilGeometricDegree K w = (weilDegree K w)⁻¹ :=
  (rfl)

/-- As an integer, the geometric degree is the negative of the arithmetic degree. -/
@[simp]
theorem toAdd_weilGeometricDegree (w : WeilGroup K) :
    (weilGeometricDegree K w).toAdd = -(weilDegree K w).toAdd := by
  rw [weilGeometricDegree_apply, toAdd_inv]

/-- The elements of geometric degree `1` are the inverses of the arithmetic Frobenius lifts, that
is, the geometric Frobenius lifts. -/
theorem weilGeometricDegree_eq_ofAdd_one_iff {w : WeilGroup K} :
    weilGeometricDegree K w = Multiplicative.ofAdd 1 ↔
      IsArithFrobeniusLift K (weilToAbsolute K w⁻¹) := by
  rw [← weilDegree_eq_ofAdd_one_iff, map_inv, weilGeometricDegree_apply]

/-- Inertia has geometric degree zero. -/
@[simp]
theorem weilGeometricDegree_inertiaToWeil (σ : inertiaSubgroup K) :
    weilGeometricDegree K (inertiaToWeil K σ) = 1 := by
  simp [weilGeometricDegree_apply]

/-! ### The Tate character -/

variable {Λ : Type*} [Monoid Λ]

variable (K) in
/-- The **Tate character** `w ↦ u ^ (-deg_geo w)` of the Weil group attached to a unit `u`. In the
main case `u` is the order of the residue field of `K`. -/
def weilTateCharacter (u : Λˣ) : WeilGroup K →* Λˣ :=
  (zpowersHom Λˣ u).comp (weilGeometricDegree K)⁻¹

theorem weilTateCharacter_apply (u : Λˣ) (w : WeilGroup K) :
    weilTateCharacter K u w = u ^ (-(weilGeometricDegree K w).toAdd) := by
  simp [weilTateCharacter]

/-- In terms of the arithmetic degree the Tate character is `w ↦ u ^ deg w`. -/
theorem weilTateCharacter_apply_eq_zpow_weilDegree (u : Λˣ) (w : WeilGroup K) :
    weilTateCharacter K u w = u ^ (weilDegree K w).toAdd := by
  simp [weilTateCharacter]

/-- The Tate character sends every arithmetic Frobenius lift to `u`. -/
theorem weilTateCharacter_apply_of_isArithFrobeniusLift (u : Λˣ) {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) : weilTateCharacter K u w = u := by
  simp [weilTateCharacter_apply_eq_zpow_weilDegree, weilDegree_eq_ofAdd_one_iff.mpr hw]

/-- The Tate character sends every geometric Frobenius lift to `u⁻¹`. -/
theorem weilTateCharacter_apply_inv_of_isArithFrobeniusLift (u : Λˣ) {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) : weilTateCharacter K u w⁻¹ = u⁻¹ := by
  rw [map_inv, weilTateCharacter_apply_of_isArithFrobeniusLift u hw]

/-- The Tate character is trivial on inertia. -/
@[simp]
theorem weilTateCharacter_inertiaToWeil (u : Λˣ) (σ : inertiaSubgroup K) :
    weilTateCharacter K u (inertiaToWeil K σ) = 1 := by
  simp [weilTateCharacter_apply_eq_zpow_weilDegree]

/-- The Tate character is compatible with a change of coefficients. -/
theorem map_weilTateCharacter {Λ' : Type*} [Monoid Λ'] (f : Λ →* Λ') (u : Λˣ) (w : WeilGroup K) :
    Units.map f (weilTateCharacter K u w) = weilTateCharacter K (Units.map f u) w := by
  simp [weilTateCharacter_apply_eq_zpow_weilDegree]

/-- For a topological ring, the Tate character of `u` is the unramified character of the Weil group
that sends the arithmetic Frobenius lifts to `u`. -/
theorem coe_weilUnramifiedCharacter_eq_weilTateCharacter [TopologicalSpace Λ] (u : Λˣ) :
    (GaloisRep.weilUnramifiedCharacter K u : WeilGroup K →* Λˣ) = weilTateCharacter K u := by
  ext w
  simp [weilTateCharacter_apply_eq_zpow_weilDegree]

end TauCeti.ClassFieldTheory
