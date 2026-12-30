/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# Coefficient maps of rational function fields

For commutative rings `K` and `L`, a ring isomorphism `σ : K ≃+* L` induces the isomorphism
`TauCeti.RatFunc.mapRingEquiv σ : RatFunc K ≃+* RatFunc L`. Over integral domains, it applies `σ`
to the coefficients and fixes `X`. In particular, automorphisms of the constant field act on its
rational function field. For an injective algebra map into a commutative ring without zero
divisors, `TauCeti.ratFuncMapRingHom K L` gives the corresponding homomorphism.

Both constructions agree with Mathlib's `RatFunc.mapRingHom` on the induced polynomial maps.
The tower lemmas compare the resulting maps into a common algebra by checking the images of
the coefficients and the indeterminate; in particular, any `K`-algebra map `K(X) → L(X)` sending
`X` to `X` coincides with `TauCeti.ratFuncMapRingHom K L`
(`TauCeti.algebraMap_eq_ratFuncMapRingHom`).

For example, let `F(X) → K(X)` be an `F`-algebra map sending `X` to `X`. If an automorphism of
`K` fixes the image of `F` pointwise, its coefficient automorphism of `K(X)` fixes the image
of `F(X)` pointwise (`RatFunc.mapRingEquiv_algebraMap_ratFunc`).

`TauCeti.ratFuncMapAlgebra K L` packages `TauCeti.ratFuncMapRingHom K L` as an algebra structure
`Algebra K(X) L(X)`, compatible with the constants by `TauCeti.isScalarTower_ratFuncMapAlgebra`.
-/

public section

open scoped Polynomial
open RatFunc (C X algebraMap_C algebraMap_X algebraMap_eq_C aeval_X_left_eq_algebraMap
  coe_mapRingHom_eq_coe_map map_apply_div mapRingHom)

namespace TauCeti

namespace RatFunc

section MapRingHom

variable {K L : Type*} [CommRing K] [IsDomain K] [CommRing L] [IsDomain L]

/-- The lift of a polynomial ring homomorphism to rational functions agrees with it on
polynomials. -/
@[simp]
theorem mapRingHom_algebraMap {G : Type*} [FunLike G K[X] L[X]] [RingHomClass G K[X] L[X]]
    (φ : G) (hφ : nonZeroDivisors K[X] ≤ (nonZeroDivisors L[X]).comap φ) (p : K[X]) :
    mapRingHom φ hφ (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (φ p) := by
  simpa [coe_mapRingHom_eq_coe_map] using map_apply_div φ hφ p 1

end MapRingHom

/-! ## Coefficient isomorphisms -/

section Equiv

variable {K L : Type*} [CommRing K] [CommRing L]

/-- The isomorphism `K(X) ≃+* L(X)` induced by a ring isomorphism `σ : K ≃+* L`. Over integral
domains it applies `σ` to the coefficients and fixes `X`. -/
noncomputable def mapRingEquiv (σ : K ≃+* L) : RatFunc K ≃+* RatFunc L :=
  (RatFunc.toFractionRingRingEquiv K).trans <|
    (IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)).trans
      (RatFunc.toFractionRingRingEquiv L).symm

/-- The coefficient map of `σ` is Mathlib's `RatFunc.mapRingHom` of `Polynomial.mapRingHom σ`. -/
theorem coe_mapRingEquiv (σ : K ≃+* L) :
    ⇑(mapRingEquiv σ) = mapRingHom (Polynomial.mapRingHom (σ : K →+* L))
      (Submonoid.le_comap_of_map_le _ (by
        rintro _ ⟨p, hp, rfl⟩
        exact (MulEquivClass.map_nonZeroDivisors (Polynomial.mapEquiv σ)).le
          (Submonoid.mem_map.mpr ⟨p, hp, by simp⟩))) := by
  suffices ∀ hσ : nonZeroDivisors K[X] ≤ (nonZeroDivisors L[X]).comap
      (Polynomial.mapRingHom (σ : K →+* L)),
      ⇑(mapRingEquiv σ) = mapRingHom (Polynomial.mapRingHom (σ : K →+* L)) hσ from this _
  intro hσ
  have h : (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing K[X]) (L := FractionRing L[X])
      (Polynomial.mapEquiv σ)).toRingHom =
      ((RatFunc.toFractionRingRingEquiv L).toRingHom.comp
        (mapRingHom (Polynomial.mapRingHom (σ : K →+* L)) hσ)).comp
          (RatFunc.toFractionRingRingEquiv K).symm.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (RingHom.ext fun p ↦ ?_)
    have hsymm : (RatFunc.toFractionRingRingEquiv K).symm (Localization.mk p 1) =
        RatFunc.ofFractionRing (Localization.mk p 1) :=
      (RatFunc.toFractionRingRingEquiv K).injective (by simp)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap, Polynomial.mapEquiv_apply,
      coe_mapRingHom_eq_coe_map]
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, hsymm,
      RatFunc.map_apply_ofFractionRing_mk, RatFunc.toFractionRingRingEquiv_apply]
    simp only [Polynomial.coe_mapRingHom, OneMemClass.coe_one, Polynomial.map_one]
    exact congrArg (Localization.mk _) (Subtype.ext (OneMemClass.coe_one _))
  funext x
  apply (RatFunc.toFractionRingRingEquiv L).injective
  have hx := RingHom.congr_fun h (RatFunc.toFractionRingRingEquiv K x)
  simpa [mapRingEquiv, -RatFunc.toFractionRingRingEquiv_apply] using hx

/-- The coefficient map of the identity is the identity. -/
@[simp]
theorem mapRingEquiv_refl : mapRingEquiv (RingEquiv.refl K) = RingEquiv.refl (RatFunc K) := by
  have h : Polynomial.mapEquiv (RingEquiv.refl K) = RingEquiv.refl K[X] :=
    RingEquiv.ext fun p ↦ by simp
  ext x
  simp [mapRingEquiv, h, -RatFunc.toFractionRingRingEquiv_apply]

/-- The inverse of the coefficient map of `σ` is the coefficient map of `σ⁻¹`. -/
@[simp]
theorem mapRingEquiv_symm (σ : K ≃+* L) : (mapRingEquiv σ).symm = mapRingEquiv σ.symm := by
  have h : (Polynomial.mapEquiv σ).symm = Polynomial.mapEquiv σ.symm :=
    RingEquiv.ext fun p ↦ by simp
  ext x
  simp [mapRingEquiv, h]

/-- The coefficient map of a composite is the composite of the coefficient maps. -/
theorem mapRingEquiv_trans {M : Type*} [CommRing M] (σ : K ≃+* L) (τ : L ≃+* M) :
    mapRingEquiv (σ.trans τ) = (mapRingEquiv σ).trans (mapRingEquiv τ) := by
  have h : Polynomial.mapEquiv (σ.trans τ) =
      (Polynomial.mapEquiv σ).trans (Polynomial.mapEquiv τ) :=
    RingEquiv.ext fun p ↦ by simp [Polynomial.map_map]
  ext x
  simp [mapRingEquiv, h, IsFractionRing.ringEquivOfRingEquiv_comp (FractionRing K[X])
    (FractionRing L[X]) (FractionRing M[X])]

end Equiv

section EquivDomain

variable {K L : Type*} [CommRing K] [IsDomain K] [CommRing L] [IsDomain L]

/-- On polynomials, the coefficient map of `σ` is `Polynomial.map σ`. -/
@[simp]
theorem mapRingEquiv_algebraMap (σ : K ≃+* L) (p : K[X]) :
    mapRingEquiv σ (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (p.map σ) := by
  rw [coe_mapRingEquiv, mapRingHom_algebraMap, Polynomial.coe_mapRingHom]

/-- The coefficient map fixes the variable. -/
@[simp]
theorem mapRingEquiv_X (σ : K ≃+* L) : mapRingEquiv σ X = X := by
  rw [← algebraMap_X, mapRingEquiv_algebraMap, Polynomial.map_X, algebraMap_X]

/-- The coefficient map acts on the constants by `σ`. -/
@[simp]
theorem mapRingEquiv_C (σ : K ≃+* L) (c : K) : mapRingEquiv σ (C c) = C (σ c) := by
  rw [← algebraMap_C, mapRingEquiv_algebraMap, Polynomial.map_C, RingHom.coe_coe, algebraMap_C]

/-- The coefficient map carries the image of `K` in `K(X)` onto the image of `L` along `σ`. -/
theorem mapRingEquiv_algebraMap_const (σ : K ≃+* L) (c : K) :
    mapRingEquiv σ (algebraMap K (RatFunc K) c) = algebraMap L (RatFunc L) (σ c) := by
  rw [algebraMap_eq_C, algebraMap_eq_C, mapRingEquiv_C]

/-- An algebra map preserving the given action on constants is compatible with the scalar
tower through the rational function field. -/
theorem isScalarTower_of_algebraMap_C [Algebra K L] [Algebra (RatFunc K) (RatFunc L)]
    (hC : ∀ c : K, algebraMap (RatFunc K) (RatFunc L) (C c) = C (algebraMap K L c)) :
    IsScalarTower K (RatFunc K) (RatFunc L) := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [IsScalarTower.algebraMap_apply K L (RatFunc L), algebraMap_eq_C, algebraMap_eq_C, hC]

end EquivDomain

end RatFunc

/-- A function between algebras agreeing with the coefficient isomorphism on rational functions also
agrees with the underlying isomorphism on constants. -/
theorem apply_algebraMap_eq_of_mapRingEquiv {K L F F' : Type*}
    [CommRing K] [IsDomain K] [CommRing L] [IsDomain L] [Semiring F] [Semiring F']
    [Algebra (RatFunc K) F] [Algebra (RatFunc L) F'] [Algebra K F] [Algebra L F']
    [IsScalarTower K (RatFunc K) F] [IsScalarTower L (RatFunc L) F']
    (σ : K ≃+* L) (τ : F → F')
    (hτ : ∀ x, τ (algebraMap (RatFunc K) F x) =
      algebraMap (RatFunc L) F' (RatFunc.mapRingEquiv σ x)) (c : K) :
    τ (algebraMap K F c) = algebraMap L F' (σ c) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) F, hτ,
    RatFunc.mapRingEquiv_algebraMap_const, ← IsScalarTower.algebraMap_apply]

/-! ## Coefficient homomorphisms -/

section Hom

variable (K L : Type*) [CommRing K] [CommRing L] [NoZeroDivisors L] [Algebra K L]
  [FaithfulSMul K L]

/-- The coefficient map induced by an injective algebra map from `K` to a commutative ring
`L` without zero divisors. -/
noncomputable def ratFuncMapRingHom : RatFunc K →+* RatFunc L :=
  mapRingHom (Polynomial.mapRingHom (algebraMap K L))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective K L)))

/-- The coefficient homomorphism is the lift of the polynomial coefficient map. -/
theorem ratFuncMapRingHom_eq_mapRingHom :
    ratFuncMapRingHom K L = mapRingHom (Polynomial.mapRingHom (algebraMap K L))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective K L))) := by
  rw [ratFuncMapRingHom]

/-- The algebra structure induced by `TauCeti.ratFuncMapRingHom K L`. Choose it locally since
`RatFunc L` can carry other `RatFunc K`-algebra structures. -/
noncomputable abbrev ratFuncMapAlgebra : Algebra (RatFunc K) (RatFunc L) :=
  (ratFuncMapRingHom K L).toAlgebra

/-- The algebra map of `TauCeti.ratFuncMapAlgebra` is `TauCeti.ratFuncMapRingHom`. -/
@[simp]
theorem algebraMap_ratFuncMapAlgebra :
    letI := ratFuncMapAlgebra K L
    algebraMap (RatFunc K) (RatFunc L) = ratFuncMapRingHom K L :=
  RingHom.algebraMap_toAlgebra _

end Hom

section Evaluation

variable (K L : Type*) [CommRing K] [IsDomain K] [CommRing L] [IsDomain L] [Algebra K L]
  [FaithfulSMul K L]

/-- On polynomials, `TauCeti.ratFuncMapRingHom` applies `Polynomial.map (algebraMap K L)`. -/
@[simp]
theorem ratFuncMapRingHom_algebraMap (p : K[X]) :
    ratFuncMapRingHom K L (algebraMap K[X] (RatFunc K) p) =
      algebraMap L[X] (RatFunc L) (p.map (algebraMap K L)) := by
  rw [ratFuncMapRingHom_eq_mapRingHom, RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom]

/-- `TauCeti.ratFuncMapRingHom` fixes the indeterminate `X`. -/
@[simp]
theorem ratFuncMapRingHom_X : ratFuncMapRingHom K L X = X := by
  rw [← algebraMap_X, ratFuncMapRingHom_algebraMap, Polynomial.map_X, algebraMap_X]

/-- `TauCeti.ratFuncMapRingHom` acts on constants via `algebraMap K L`. -/
@[simp]
theorem ratFuncMapRingHom_C (c : K) :
    ratFuncMapRingHom K L (C c) = C (algebraMap K L c) := by
  rw [← algebraMap_C, ratFuncMapRingHom_algebraMap, Polynomial.map_C, algebraMap_C]

/-- The coefficient-map algebra structure `TauCeti.ratFuncMapAlgebra` is compatible with the
constants: `K → K(X) → L(X)` is `K → L → L(X)`. -/
theorem isScalarTower_ratFuncMapAlgebra :
    letI := ratFuncMapAlgebra K L
    IsScalarTower K (RatFunc K) (RatFunc L) :=
  letI := ratFuncMapAlgebra K L
  RatFunc.isScalarTower_of_algebraMap_C (ratFuncMapRingHom_C K L)

end Evaluation

/-! ## Comparing algebra maps in towers -/

variable {K L : Type*} [CommRing K] [IsDomain K] [CommRing L] [IsDomain L] [Algebra K L]

section Towers

variable {F Q : Type*} [CommSemiring F] [Semiring Q]
  [Algebra K F] [Algebra K Q] [Algebra L Q] [Algebra F Q]
  [IsScalarTower K L Q] [IsScalarTower K F Q]
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [Algebra (RatFunc L) Q] [IsScalarTower L (RatFunc L) Q]

variable [Algebra (RatFunc K) (RatFunc L)] [IsScalarTower K (RatFunc K) (RatFunc L)] in
/-- Suppose the `K`-algebra map `K(X) → L(X)` sends `X` to `X`. If the route `K(X) → F → Q`
sends `X` to the image of `X` from `L(X)`, the two routes agree on all of `K(X)`. -/
theorem algebraMap_ratFunc_apply_eq
    (hX : algebraMap (RatFunc K) (RatFunc L) X = X)
    (hX' : algebraMap F Q (algebraMap (RatFunc K) F X) = algebraMap (RatFunc L) Q X)
    (w : RatFunc K) :
    algebraMap (RatFunc L) Q (algebraMap (RatFunc K) (RatFunc L) w) =
      algebraMap F Q (algebraMap (RatFunc K) F w) := by
  have hhom :
      ((IsScalarTower.toAlgHom L (RatFunc L) Q).restrictScalars K).comp
          (IsScalarTower.toAlgHom K (RatFunc K) (RatFunc L)) =
        (IsScalarTower.toAlgHom K F Q).comp (IsScalarTower.toAlgHom K (RatFunc K) F) :=
    RatFunc.algHom_ext (by simp [hX, hX'])
  exact congr($hhom w)

variable (hX : algebraMap F Q (algebraMap (RatFunc K) F X) = algebraMap (RatFunc L) Q X)

include hX

/-- A polynomial over `K` has the same image in `Q` through `F` as through `L(X)` when both
routes agree on `X`. -/
theorem algebraMap_algebraMap_polynomial (p : K[X]) :
    algebraMap F Q (algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p)) =
      algebraMap (RatFunc L) Q (algebraMap L[X] (RatFunc L) (p.map (algebraMap K L))) := by
  simp only [← aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algebraMap_apply, hX]
  rw [Polynomial.aeval_map_algebraMap]

/-- If the two routes into `Q` agree on `X`, the coefficient homomorphism commutes with
the algebra maps into `Q`. -/
theorem algebraMap_ratFuncMapRingHom [FaithfulSMul K L] (r : RatFunc K) :
    algebraMap (RatFunc L) Q (ratFuncMapRingHom K L r) =
      algebraMap F Q (algebraMap (RatFunc K) F r) := by
  let _ := ratFuncMapAlgebra K L
  have := isScalarTower_ratFuncMapAlgebra K L
  exact algebraMap_ratFunc_apply_eq (ratFuncMapRingHom_X K L) hX r

end Towers

variable [Algebra (RatFunc K) (RatFunc L)] [IsScalarTower K (RatFunc K) (RatFunc L)]

/-- A `K`-algebra map `K(X) → L(X)` sending `X` to `X` maps a polynomial over `K` to the same
polynomial with its coefficients read in `L`. -/
theorem algebraMap_ratFunc_algebraMap_polynomial
    (hX : algebraMap (RatFunc K) (RatFunc L) X = X)
    (f : K[X]) :
    algebraMap (RatFunc K) (RatFunc L) (algebraMap K[X] (RatFunc K) f) =
      algebraMap L[X] (RatFunc L) (f.map (algebraMap K L)) := by
  simpa using algebraMap_algebraMap_polynomial (K := K) (L := L) (F := RatFunc K)
    (Q := RatFunc L) (by simpa using hX) f

/-- A `K`-algebra map `K(X) → L(X)` sending `X` to `X` is the canonical coefficient
homomorphism `TauCeti.ratFuncMapRingHom K L`. -/
theorem algebraMap_eq_ratFuncMapRingHom [FaithfulSMul K L]
    (hX : algebraMap (RatFunc K) (RatFunc L) X = X) :
    algebraMap (RatFunc K) (RatFunc L) = ratFuncMapRingHom K L :=
  RingHom.ext fun r ↦ (algebraMap_ratFuncMapRingHom (K := K) (L := L) (F := RatFunc K)
    (Q := RatFunc L) (by simpa using hX) r).symm

end TauCeti

namespace RatFunc

open TauCeti.RatFunc

variable {F K : Type*} [CommRing F] [IsDomain F] [CommRing K] [IsDomain K] [Algebra F K]
  [Algebra (RatFunc F) (RatFunc K)] [IsScalarTower F (RatFunc F) (RatFunc K)]

/-- A coefficient automorphism of `K(X)` whose automorphism `σ` of `K` fixes the image of `F`
fixes the image of `F(X)`, for any `F`-algebra map `F(X) → K(X)` sending `X` to `X`. -/
theorem mapRingEquiv_algebraMap_ratFunc
    (hX : algebraMap (RatFunc F) (RatFunc K) X = X)
    {σ : K ≃+* K} (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (w : RatFunc F) :
    mapRingEquiv σ (algebraMap (RatFunc F) (RatFunc K) w) =
      algebraMap (RatFunc F) (RatFunc K) w := by
  have h : (mapRingEquiv σ : RatFunc K →+* RatFunc K).comp
      (algebraMap (RatFunc F) (RatFunc K)) = algebraMap (RatFunc F) (RatFunc K) := by
    refine IsFractionRing.ringHom_ext (A := F[X]) fun p ↦ ?_
    have hp : (p.map (algebraMap F K)).map (σ : K →+* K) = p.map (algebraMap F K) := by
      ext n
      simp [hσ]
    rw [RingHom.comp_apply, RingHom.coe_coe, TauCeti.algebraMap_ratFunc_algebraMap_polynomial hX,
      mapRingEquiv_algebraMap, hp]
  exact congr($h w)

end RatFunc
