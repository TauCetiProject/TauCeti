/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.FieldTheory.RatFunc.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX

/-!
# A genus-two function field whose geometric genus is one

Let `k = 𝔽₃(t)` and let `F = k(x, y)` with `y ^ 2 = (x ^ 3 - t) (x ^ 2 - 1)`. The quintic
`(X ^ 3 - t) (X ^ 2 - 1)` is squarefree over `k`, since `X ^ 3 - t` is irreducible, so `F / k`
has exact constants and genus `2` (`TauCeti.CharThreeGenusDrop.genus_curveField`).

Over an algebraically closed field `K ⊇ k` the cubic `X ^ 3 - t` becomes `(X - τ) ^ 3` with
`τ ^ 3 = t`. Thus `u = y / (x - τ)` satisfies `u ^ 2 = (x - τ) (x ^ 2 - 1)`, a squarefree cubic,
and the constant field extension `F' = F · K = K(x, u)` has genus `1`
(`TauCeti.CharThreeGenusDrop.genus_extField`). So the genus of `F` drops from `2` to `1` under
extension of the constants to `K`, the case of Rosenlicht's finiteness theorem for automorphism
groups in which `F' / K` has genus one although `F / k` has genus at least two; there the
automorphisms are controlled through their finite orbits on the nonsmooth points of a regular
model (`TauCeti.Place.finite_algEquiv_iff_finite_orbit_of_genus_constantCompositum_eq_one`).

The field `F` is the root field `k(x)[Y] / (Y ^ 2 - f(x))` and `F'` is `K(x)[U] / (U ^ 2 - g(x))`
with `g = (X - τ) (X ^ 2 - 1)`; the embedding `F → F'` sends `y` to `(x - τ) u`.

## Main results

* `TauCeti.CharThreeGenusDrop.isFunctionField_curveField`,
  `TauCeti.CharThreeGenusDrop.isIntegrallyClosedIn_curveField` and
  `TauCeti.CharThreeGenusDrop.genus_curveField`: `F / k` is a function field with exact constants
  and genus `2`.
* `TauCeti.CharThreeGenusDrop.genus_extField`: `F' / K` has genus `1`.
* `TauCeti.CharThreeGenusDrop.constantCompositum_eq_top`: `F' = F · K`.
* `TauCeti.CharThreeGenusDrop.genus_extField_lt_genus_curveField`: the genus drops.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.2.3 and Section III.6.
-/

public section

noncomputable section

namespace TauCeti.CharThreeGenusDrop

open _root_.Polynomial
open scoped _root_.IntermediateField

/-! ### The curve `y ^ 2 = (x ^ 3 - t) (x ^ 2 - 1)` over `k = 𝔽₃(t)` -/

/-- The quintic `f = (X ^ 3 - t) (X ^ 2 - 1)` over `k = 𝔽₃(t)`. -/
def quintic : (RatFunc (ZMod 3))[X] :=
  (X ^ 3 - C RatFunc.X) * (X ^ 2 - C 1)

/-- The defining formula of `TauCeti.CharThreeGenusDrop.quintic`. -/
theorem quintic_def : quintic = (X ^ 3 - C RatFunc.X) * (X ^ 2 - C 1) := (rfl)

/-- The quintic has degree five. -/
theorem natDegree_quintic : quintic.natDegree = 5 := by
  rw [quintic_def, natDegree_mul (X_pow_sub_C_ne_zero (by norm_num) _)
    (X_pow_sub_C_ne_zero (by norm_num) _), natDegree_X_pow_sub_C, natDegree_X_pow_sub_C]

/-- Every field containing `k = 𝔽₃(t)` has characteristic three. -/
private theorem charP_three (K : Type*) [Field K] [Algebra (RatFunc (ZMod 3)) K] : CharP K 3 :=
  charP_of_injective_algebraMap' (RatFunc (ZMod 3)) 3

/-- `2 ≠ 0` in every field containing `k = 𝔽₃(t)`. -/
private theorem two_ne_zero_of_algebra (K : Type*) [Field K] [Algebra (RatFunc (ZMod 3)) K] :
    (2 : K) ≠ 0 :=
  have := charP_three K
  CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two (by decide)

/-- The quintic is squarefree: `X ^ 3 - t` is irreducible, `X ^ 2 - 1` is separable, and the two
factors are coprime. -/
theorem squarefree_quintic : Squarefree quintic := by
  have hirr : Irreducible (X ^ 3 - C (RatFunc.X : RatFunc (ZMod 3))) :=
    irreducible_X_pow_sub_C_X (ZMod 3) 3
  have hsep : Squarefree (X ^ 2 - C 1 : (RatFunc (ZMod 3))[X]) :=
    (separable_X_pow_sub_C (1 : RatFunc (ZMod 3)) (two_ne_zero_of_algebra _) one_ne_zero).squarefree
  have hndvd : ¬ (X ^ 3 - C (RatFunc.X : RatFunc (ZMod 3))) ∣ X ^ 2 - C 1 := fun h ↦ by
    have := natDegree_le_of_dvd h (X_pow_sub_C_ne_zero (by norm_num) _)
    rw [natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at this
    omega
  rw [quintic_def, squarefree_mul_iff]
  exact ⟨((hirr.coprime_iff_not_dvd).mpr hndvd).isRelPrime, hirr.squarefree, hsep⟩

/-- The quadratic equation `Y ^ 2 - f(x)` over `k(x)`. -/
def equation : (RatFunc (RatFunc (ZMod 3)))[X] :=
  X ^ 2 - C (algebraMap (RatFunc (ZMod 3))[X] (RatFunc (RatFunc (ZMod 3))) quintic)

/-- The defining formula of `TauCeti.CharThreeGenusDrop.equation`. -/
theorem equation_def : equation =
    X ^ 2 - C (algebraMap (RatFunc (ZMod 3))[X] (RatFunc (RatFunc (ZMod 3))) quintic) := (rfl)

/-- The function field `F = k(x)[Y] / (Y ^ 2 - f(x))` of `y ^ 2 = (x ^ 3 - t) (x ^ 2 - 1)`. -/
abbrev CurveField := AdjoinRoot equation

/-- `Y ^ 2 - f(x)` is irreducible over `k(x)`, since `f` has odd degree. -/
instance : Fact (Irreducible equation) :=
  ⟨irreducible_X_pow_sub_C_algebraMap_ratFunc_of_coprime_natDegree two_ne_zero
    (by rw [natDegree_quintic]; decide)⟩

/-- `F` is a finite extension of `k(x)`. -/
instance : FiniteDimensional (RatFunc (RatFunc (ZMod 3))) CurveField :=
  (monic_X_pow_sub_C _ two_ne_zero).finite_adjoinRoot

/-- `F` is an algebraic function field over `k = 𝔽₃(t)`. -/
theorem isFunctionField_curveField : IsFunctionField (RatFunc (ZMod 3)) CurveField :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- The coordinate `y` of `F`. -/
def genY : CurveField := AdjoinRoot.root equation

/-- `y` is the root of the defining equation. -/
theorem genY_def : genY = AdjoinRoot.root equation := (rfl)

/-- The defining equation `y ^ 2 = f(x)`. -/
theorem genY_sq : genY ^ 2 = algebraMap (RatFunc (RatFunc (ZMod 3))) CurveField
    (algebraMap (RatFunc (ZMod 3))[X] (RatFunc (RatFunc (ZMod 3))) quintic) := by
  have hroot := root_X_pow_sub_C_pow 2
    (algebraMap (RatFunc (ZMod 3))[X] (RatFunc (RatFunc (ZMod 3))) quintic)
  rw [← equation_def] at hroot
  simpa only [genY_def, AdjoinRoot.algebraMap_eq] using hroot

/-- `y` generates `F` over `k(x)`. -/
theorem adjoin_genY_eq_top : (RatFunc (RatFunc (ZMod 3)))⟮genY⟯ = ⊤ := by
  rw [genY_def]
  exact IntermediateField.adjoin_root_eq_top equation

/-- `k = 𝔽₃(t)` is the exact constant field of `F`. -/
theorem isIntegrallyClosedIn_curveField : IsIntegrallyClosedIn (RatFunc (ZMod 3)) CurveField :=
  isIntegrallyClosedIn_of_sq_eq (two_ne_zero_of_algebra _) squarefree_quintic
    (by rw [natDegree_quintic]; decide) adjoin_genY_eq_top genY_sq

/-- **`y ^ 2 = (x ^ 3 - t) (x ^ 2 - 1)` has genus two over `𝔽₃(t)`.** -/
theorem genus_curveField : genus (RatFunc (ZMod 3)) CurveField = 2 := by
  rw [genus_eq_of_sq_eq (two_ne_zero_of_algebra _) squarefree_quintic
    (by rw [natDegree_quintic]; decide)
    adjoin_genY_eq_top genY_sq, natDegree_quintic]

/-! ### The constant field extension to an algebraically closed field -/

variable (K : Type*) [Field K] [Algebra (RatFunc (ZMod 3)) K] [IsAlgClosed K]

/-- A cube root `τ` of `t` in the algebraically closed field `K`. -/
def cubeRoot : K :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc (ZMod 3)) K RatFunc.X) three_pos).choose

/-- `τ ^ 3 = t`. -/
theorem cubeRoot_pow_three : cubeRoot K ^ 3 = algebraMap (RatFunc (ZMod 3)) K RatFunc.X :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc (ZMod 3)) K RatFunc.X) three_pos).choose_spec

/-- `τ ^ 2 ≠ 1`: otherwise `t ^ 2 = τ ^ 6 = 1` in `k`, but `t ^ 2` is not constant. -/
theorem cubeRoot_sq_ne_one : cubeRoot K ^ 2 ≠ 1 := by
  intro h
  have h6 : algebraMap (RatFunc (ZMod 3)) K (RatFunc.X ^ 2) =
      algebraMap (RatFunc (ZMod 3)) K 1 := by
    rw [map_pow, ← cubeRoot_pow_three, ← pow_mul, mul_comm, pow_mul, h, one_pow, map_one]
  have h2 := congrArg RatFunc.intDegree ((algebraMap (RatFunc (ZMod 3)) K).injective h6)
  rw [RatFunc.intDegree_one, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
    natDegree_X_pow] at h2
  norm_num at h2

/-- The cubic `g = (X - τ) (X ^ 2 - 1)` over `K`. -/
def cubic : K[X] :=
  (X - C (cubeRoot K)) * (X ^ 2 - C 1)

/-- The defining formula of `TauCeti.CharThreeGenusDrop.cubic`. -/
theorem cubic_def : cubic K = (X - C (cubeRoot K)) * (X ^ 2 - C 1) := (rfl)

/-- The cubic has degree three. -/
theorem natDegree_cubic : (cubic K).natDegree = 3 := by
  rw [cubic_def, natDegree_mul (X_sub_C_ne_zero _) (X_pow_sub_C_ne_zero (by norm_num) _),
    natDegree_X_sub_C, natDegree_X_pow_sub_C]

/-- The cubic is squarefree: `X ^ 2 - 1` is separable and `τ` is not one of its roots. -/
theorem squarefree_cubic : Squarefree (cubic K) := by
  have hsep : Squarefree (X ^ 2 - C 1 : K[X]) :=
    (separable_X_pow_sub_C (1 : K) (two_ne_zero_of_algebra K) one_ne_zero).squarefree
  have hndvd : ¬ (X - C (cubeRoot K)) ∣ X ^ 2 - C 1 := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact cubeRoot_sq_ne_one K
  rw [cubic_def, squarefree_mul_iff]
  exact ⟨((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr hndvd).isRelPrime,
    (irreducible_X_sub_C _).squarefree, hsep⟩

/-- The quadratic equation `U ^ 2 - g(x)` over `K(x)`. -/
def extEquation : (RatFunc K)[X] :=
  X ^ 2 - C (algebraMap K[X] (RatFunc K) (cubic K))

/-- The defining formula of `TauCeti.CharThreeGenusDrop.extEquation`. -/
theorem extEquation_def : extEquation K = X ^ 2 - C (algebraMap K[X] (RatFunc K) (cubic K)) :=
  (rfl)

/-- The function field `F' = K(x)[U] / (U ^ 2 - g(x))`. -/
abbrev ExtField := AdjoinRoot (extEquation K)

/-- `U ^ 2 - g(x)` is irreducible over `K(x)`, since `g` has odd degree. -/
instance : Fact (Irreducible (extEquation K)) :=
  ⟨irreducible_X_pow_sub_C_algebraMap_ratFunc_of_coprime_natDegree two_ne_zero
    (by rw [natDegree_cubic]; decide)⟩

/-- The coordinate `u` of `F'`. -/
def genU : ExtField K := AdjoinRoot.root (extEquation K)

/-- `u` is the root of the defining equation. -/
theorem genU_def : genU K = AdjoinRoot.root (extEquation K) := (rfl)

/-- The defining equation `u ^ 2 = g(x)`. -/
theorem genU_sq : genU K ^ 2 =
    algebraMap (RatFunc K) (ExtField K) (algebraMap K[X] (RatFunc K) (cubic K)) := by
  have hroot := root_X_pow_sub_C_pow 2 (algebraMap K[X] (RatFunc K) (cubic K))
  rw [← extEquation_def] at hroot
  simpa only [genU_def, AdjoinRoot.algebraMap_eq] using hroot

/-- `u` generates `F'` over `K(x)`. -/
theorem adjoin_genU_eq_top : (RatFunc K)⟮genU K⟯ = ⊤ := by
  rw [genU_def]
  exact IntermediateField.adjoin_root_eq_top (extEquation K)

/-- **`u ^ 2 = (x - τ) (x ^ 2 - 1)` has genus one over `K`.** -/
theorem genus_extField : genus K (ExtField K) = 1 := by
  rw [genus_eq_of_sq_eq (two_ne_zero_of_algebra K) (squarefree_cubic K)
    (by rw [natDegree_cubic]; decide)
    (adjoin_genU_eq_top K) (genU_sq K), natDegree_cubic]

/-! ### The embedding `F → F'` and the compositum -/

/-- `(X - τ) ^ 2 (X - τ) (X ^ 2 - 1) = (X ^ 3 - t) (X ^ 2 - 1)` over `K`, because
`(X - τ) ^ 3 = X ^ 3 - τ ^ 3` in characteristic three. -/
theorem sq_X_sub_C_mul_cubic :
    (X - C (cubeRoot K)) ^ 2 * cubic K = quintic.map (algebraMap (RatFunc (ZMod 3)) K) := by
  have := charP_three K
  have h3 : (3 : K[X]) = 0 := CharP.ofNat_eq_zero K[X] 3
  have hτ : C (cubeRoot K) ^ 3 = C (algebraMap (RatFunc (ZMod 3)) K RatFunc.X) := by
    rw [← map_pow, cubeRoot_pow_three]
  rw [cubic_def, quintic_def]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one,
    map_X, map_C, map_one]
  linear_combination (-(X ^ 2 - 1)) * hτ +
    (X ^ 2 - 1) * (-X ^ 2 * C (cubeRoot K) + X * C (cubeRoot K) ^ 2) * h3

/-- The element `(x - τ) u` of `F'`, the image of `y`. -/
def imageY : ExtField K :=
  algebraMap (RatFunc K) (ExtField K) (algebraMap K[X] (RatFunc K) (X - C (cubeRoot K))) * genU K

/-- The defining formula of `TauCeti.CharThreeGenusDrop.imageY`. -/
theorem imageY_def : imageY K =
    algebraMap (RatFunc K) (ExtField K) (algebraMap K[X] (RatFunc K) (X - C (cubeRoot K))) *
      genU K := (rfl)

/-- `(x - τ) u` satisfies the equation `Y ^ 2 = f(x)` of `F`. -/
theorem imageY_sq : imageY K ^ 2 = algebraMap (RatFunc K) (ExtField K)
    (ratFuncMapRingHom (RatFunc (ZMod 3)) K
      (algebraMap (RatFunc (ZMod 3))[X] (RatFunc (RatFunc (ZMod 3))) quintic)) := by
  rw [imageY_def, mul_pow, genU_sq, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    sq_X_sub_C_mul_cubic, ratFuncMapRingHom_algebraMap]

/-- The embedding `F → F'`, extending `k(x) → K(x)` by `y ↦ (x - τ) u`. -/
def curveFieldHom : CurveField →+* ExtField K :=
  AdjoinRoot.lift ((algebraMap (RatFunc K) (ExtField K)).comp
    (ratFuncMapRingHom (RatFunc (ZMod 3)) K)) (imageY K) (by
      rw [equation_def, eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, imageY_sq,
        sub_self])

/-- `F'` is an extension of `F` through `TauCeti.CharThreeGenusDrop.curveFieldHom`. -/
instance : Algebra CurveField (ExtField K) :=
  (curveFieldHom K).toAlgebra

/-- The algebra map `F → F'` is `TauCeti.CharThreeGenusDrop.curveFieldHom`. -/
theorem algebraMap_curveField_apply (z : CurveField) :
    algebraMap CurveField (ExtField K) z = curveFieldHom K z := (rfl)

/-- The embedding `F → F'` sends `y` to `(x - τ) u`. -/
@[simp]
theorem algebraMap_genY : algebraMap CurveField (ExtField K) genY = imageY K := by
  rw [algebraMap_curveField_apply, curveFieldHom, genY_def, AdjoinRoot.lift_root]

/-- The embedding `F → F'` restricts to `k(x) → K(x)` on `k(x)`. -/
theorem algebraMap_algebraMap_ratFunc (r : RatFunc (RatFunc (ZMod 3))) :
    algebraMap CurveField (ExtField K) (algebraMap (RatFunc (RatFunc (ZMod 3))) CurveField r) =
      algebraMap (RatFunc K) (ExtField K) (ratFuncMapRingHom (RatFunc (ZMod 3)) K r) := by
  rw [algebraMap_curveField_apply, curveFieldHom, AdjoinRoot.algebraMap_eq (f := equation),
    AdjoinRoot.lift_of,
    RingHom.comp_apply]

/-- The embedding `F → F'` is `k`-linear. -/
instance : IsScalarTower (RatFunc (ZMod 3)) CurveField (ExtField K) :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (RatFunc (ZMod 3)) (RatFunc (RatFunc (ZMod 3))) CurveField,
      algebraMap_algebraMap_ratFunc, RatFunc.algebraMap_eq_C, ratFuncMapRingHom_C,
      IsScalarTower.algebraMap_apply (RatFunc (ZMod 3)) K (ExtField K),
      IsScalarTower.algebraMap_apply K (RatFunc K) (ExtField K), RatFunc.algebraMap_eq_C]

/-- **`F' = F · K`**: the field `F'` is the constant field extension of `F` by `K`. -/
theorem constantCompositum_eq_top : constantCompositum CurveField K (ExtField K) = ⊤ := by
  set E := constantCompositum CurveField K (ExtField K)
  -- `E` contains `x` and the constants `K`, hence the image of `K(x)`
  have hx : algebraMap (RatFunc K) (ExtField K) RatFunc.X ∈ E := by
    rw [← ratFuncMapRingHom_X (RatFunc (ZMod 3)) K, ← algebraMap_algebraMap_ratFunc]
    exact E.algebraMap_mem _
  have hK : ∀ r : RatFunc K, algebraMap (RatFunc K) (ExtField K) r ∈ E := by
    intro r
    let φ := IsScalarTower.toAlgHom K (RatFunc K) (ExtField K)
    have hr : φ r ∈ (K⟮(RatFunc.X : RatFunc K)⟯).map φ :=
      (IntermediateField.map_mem_map _ _).mpr (by rw [RatFunc.adjoin_X]; trivial)
    rw [IntermediateField.adjoin_map, Set.image_singleton] at hr
    have hle : (K⟮φ RatFunc.X⟯).toSubfield ≤ E.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        exact algebraMap_mem_constantCompositum _ _ _ c
      · simpa [φ] using hx
    exact hle hr
  -- `E` contains `u = y / (x - τ)`
  have hne : algebraMap (RatFunc K) (ExtField K) (algebraMap K[X] (RatFunc K)
      (X - C (cubeRoot K))) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _))
  have hu : genU K ∈ E := by
    have hy : imageY K ∈ E := algebraMap_genY K ▸ E.algebraMap_mem genY
    rw [show genU K = imageY K / algebraMap (RatFunc K) (ExtField K)
        (algebraMap K[X] (RatFunc K) (X - C (cubeRoot K))) by
      rw [imageY_def, mul_div_cancel_left₀ _ hne]]
    exact div_mem hy (hK _)
  -- and `F' = K(x)(u)`
  have hle : ((RatFunc K)⟮genU K⟯).toSubfield ≤ E.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨r, rfl⟩
      exact hK r
    · simpa using hu
  rw [adjoin_genU_eq_top, IntermediateField.top_toSubfield] at hle
  exact eq_top_iff.mpr fun z _ ↦ hle (Subfield.mem_top z)

/-- **The genus drops from two to one** under the extension of constants from `𝔽₃(t)` to the
algebraically closed field `K`. -/
theorem genus_extField_lt_genus_curveField :
    genus K (ExtField K) < genus (RatFunc (ZMod 3)) CurveField := by
  rw [genus_extField, genus_curveField]
  norm_num

end TauCeti.CharThreeGenusDrop
