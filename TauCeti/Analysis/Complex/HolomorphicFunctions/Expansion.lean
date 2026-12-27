/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.LocalRing
public import TauCeti.Analysis.Meromorphic.LaurentSeries
import TauCeti.RingTheory.AdicCompletion.MvPowerSeries
public import TauCeti.RingTheory.PowerSeries.Jet.Basic

/-!
# Taylor and Laurent expansions of holomorphic functions at a point

Let `U ⊆ ℂ` be open and `a ∈ U`, and write `s = z - a` for the local coordinate. This file
constructs the scalar maps that compare the ring `holomorphicFunctions U`, its local ring
`R = 𝒪(U)_{𝔪_a}` at `a` and its fraction field `K` with formal power series and formal Laurent
series in `s`:

* the **Taylor expansion** `𝒪(U) → ℂ⟦s⟧`, a `ℂ`-algebra map sending `f` to its Taylor series at
  `a`, which turns the analytic order at `a` into the order of a power series;
* the **germ map** `𝒪(U) → ℂ({s})` to the field `ℂ({s})` of meromorphic germs at `a`;
* on a connected `U`, the Taylor expansion of the local ring, `R → ℂ⟦s⟧`, which identifies the
  normalized valuation of the discrete valuation ring `R` with the order of a power series;
* on a connected `U`, the **Laurent expansion** `K → ℂ⸨s⸩`, an injective field map through the
  meromorphic germs;
* the **Taylor-jet isomorphisms** `R / 𝔪^N ≃ ℂ[s] / (s^N)`, sending the class
  of `x` to the `N`-jet `PowerSeries.jet`, the truncation below degree `N`, of its Taylor
  expansion.

The Laurent expansion is not surjective: `ℂ⸨s⸩` contains divergent series. These maps are the
scalar maps along which a finite algebra over `K` is compared with its completion at `a`, the
setting in which a finite cover of a punctured disc is compared with the places of an algebraic
function field above a point.

## Main definitions

* `TauCeti.HolomorphicFunctions.taylorSeries`: the Taylor expansion at `a`.
* `TauCeti.HolomorphicFunctions.toMeromorphicGerm`: the meromorphic germ at `a`.
* `TauCeti.HolomorphicFunctions.localTaylorSeries`: the Taylor expansion of the local ring at `a`.
* `TauCeti.HolomorphicFunctions.fractionRingToMeromorphicGerm`: the meromorphic germ at `a` of an
  element of the fraction field.
* `TauCeti.HolomorphicFunctions.laurentSeries`: the Laurent expansion of the fraction field at `a`.
* `TauCeti.HolomorphicFunctions.localJetEquiv`: the Taylor-jet isomorphism
  `R / 𝔪^N ≃ ℂ[s] / (s^N)`.

## Main results

* `TauCeti.HolomorphicFunctions.order_taylorSeries`: the order of the Taylor expansion is the
  analytic order at `a`.
* `TauCeti.HolomorphicFunctions.taylorSeries_injective`,
  `TauCeti.HolomorphicFunctions.toMeromorphicGerm_injective`: on a connected domain, a holomorphic
  function is determined by its Taylor expansion, and by its germ, at any point.
* `TauCeti.HolomorphicFunctions.order_localTaylorSeries`: the order of the Taylor expansion of the
  local ring is its normalized additive valuation.
* `TauCeti.HolomorphicFunctions.laurentSeries_injective`,
  `TauCeti.HolomorphicFunctions.laurentSeries_not_surjective`: the Laurent expansion of the
  fraction field is injective but not surjective.
* `TauCeti.HolomorphicFunctions.mem_maximalIdeal_pow_iff`: an element of the local ring lies in
  `𝔪^N` exactly when its Taylor expansion is divisible by `s^N`.
* `TauCeti.HolomorphicFunctions.localJetEquiv_mk`: the jet isomorphism is the jet, that is the
  truncation, of the Taylor expansion.
-/

public noncomputable section

open Filter Topology TopologicalSpace IsLocalRing HahnSeries

namespace TauCeti.HolomorphicFunctions

variable {U : Opens ℂ} {a : ℂ}

/-! ### The Taylor expansion -/

section Taylor

variable (ha : a ∈ U)

/-- The **Taylor expansion** at a point `a` of the domain: the `ℂ`-algebra map sending a
holomorphic function to its Taylor series at `a`, a formal power series in the coordinate
`z - a`. -/
def taylorSeries : holomorphicFunctions U →ₐ[ℂ] PowerSeries ℂ where
  toFun f := TauCeti.taylorSeries (extend f) a
  map_one' := by
    rw [← map_one (algebraMap ℂ (holomorphicFunctions U)),
      taylorSeries_congr (extend_algebraMap_eventuallyEq ha 1), taylorSeries_const, map_one]
  map_mul' f g := by
    rw [extend_mul, TauCeti.taylorSeries_mul (analyticOnNhd_extend le_rfl f a ha)
      (analyticOnNhd_extend le_rfl g a ha)]
  map_zero' := by rw [extend_zero, taylorSeries_zero]
  map_add' f g := by
    rw [extend_add, TauCeti.taylorSeries_add (analyticOnNhd_extend le_rfl f a ha)
      (analyticOnNhd_extend le_rfl g a ha)]
  commutes' c := by
    rw [taylorSeries_congr (extend_algebraMap_eventuallyEq ha c), taylorSeries_const,
      PowerSeries.algebraMap_eq]

theorem taylorSeries_apply (f : holomorphicFunctions U) :
    taylorSeries ha f = TauCeti.taylorSeries (extend f) a := (rfl)

/-- The constant coefficient of the Taylor expansion is the value at the point. -/
@[simp]
theorem constantCoeff_taylorSeries (f : holomorphicFunctions U) :
    PowerSeries.constantCoeff (taylorSeries ha f) = eval a ha f := by
  rw [taylorSeries_apply, TauCeti.constantCoeff_taylorSeries, eval_apply, extend_apply f ⟨a, ha⟩]

/-- The Taylor expansion of the coordinate `z - a` is the variable. -/
theorem taylorSeries_coordinate_sub :
    taylorSeries ha (coordinate U - algebraMap ℂ _ a) = PowerSeries.X := by
  rw [taylorSeries_apply, taylorSeries_congr (extend_coordinate_sub_eventuallyEq ha),
    taylorSeries_sub_const]

/-- The Taylor expansion of the coordinate `z` at `a` is `X + a`. -/
@[simp]
theorem taylorSeries_coordinate :
    taylorSeries ha (coordinate U) = PowerSeries.X + PowerSeries.C a := by
  rw [← sub_eq_iff_eq_add, ← PowerSeries.algebraMap_eq, ← AlgHom.commutes (taylorSeries ha),
    ← map_sub, taylorSeries_coordinate_sub]

/-- The order of the Taylor expansion at `a` is the analytic order at `a`. -/
@[simp]
theorem order_taylorSeries (f : holomorphicFunctions U) :
    (taylorSeries ha f).order = analyticOrderAt (extend f) a := by
  have hf := analyticOnNhd_extend le_rfl f a ha
  cases h : analyticOrderAt (extend f) a with
  | top =>
    rw [PowerSeries.order_eq_top, taylorSeries_apply,
      taylorSeries_congr (analyticOrderAt_eq_top.mp h), taylorSeries_const, map_zero]
  | coe n =>
    obtain ⟨g, hg, hga, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp h
    have hu : IsUnit (TauCeti.taylorSeries g a) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hga)
    have hs : AnalyticAt ℂ (fun z ↦ z - a) a := by fun_prop
    have he : TauCeti.taylorSeries (extend f) a =
        PowerSeries.X ^ n * TauCeti.taylorSeries g a := by
      rw [taylorSeries_congr (g := (fun z ↦ z - a) ^ n * g) (hfg.mono fun z hz ↦ by simpa using hz),
        TauCeti.taylorSeries_mul (hs.pow n) hg, TauCeti.taylorSeries_pow hs,
        taylorSeries_sub_const]
    rw [taylorSeries_apply, he, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_isUnit hu, add_zero]

/-- On a connected domain, a holomorphic function is determined by its Taylor expansion at any
point. -/
theorem taylorSeries_injective [PreconnectedSpace U] :
    Function.Injective (taylorSeries (U := U) ha) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
  rw [← analyticOrderAt_extend_eq_top_iff ha, ← order_taylorSeries ha, hf,
    PowerSeries.order_zero]

end Taylor

/-! ### The meromorphic germ -/

section Germ

variable (ha : a ∈ U)

/-- The germ at a point `a` of the domain, as a `ℂ`-algebra map from holomorphic functions to the
field of meromorphic germs at `a`. -/
def toMeromorphicGerm : holomorphicFunctions U →ₐ[ℂ] meromorphicGerms ℂ a where
  toFun f := meromorphicGerms.mk (extend f) (analyticOnNhd_extend le_rfl f a ha).meromorphicAt
  map_one' := by
    rw [← meromorphicGerms.mk_one, meromorphicGerms.mk_eq_mk_iff, ← map_one (algebraMap ℂ _)]
    exact nhdsWithin_le_nhds (extend_algebraMap_eventuallyEq ha 1)
  map_mul' f g := by
    rw [← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff, extend_mul]
  map_zero' := by
    rw [← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff, extend_zero]
    rfl
  map_add' f g := by
    rw [← meromorphicGerms.mk_add, meromorphicGerms.mk_eq_mk_iff, extend_add]
  commutes' c := by
    rw [← meromorphicGerms.mk_const, meromorphicGerms.mk_eq_mk_iff]
    exact nhdsWithin_le_nhds (extend_algebraMap_eventuallyEq ha c)

theorem toMeromorphicGerm_apply (f : holomorphicFunctions U) :
    toMeromorphicGerm ha f =
      meromorphicGerms.mk (extend f) (analyticOnNhd_extend le_rfl f a ha).meromorphicAt := (rfl)

/-- The germ of the coordinate `z - a` is the coordinate germ. -/
theorem toMeromorphicGerm_coordinate_sub :
    toMeromorphicGerm ha (coordinate U - algebraMap ℂ _ a) = meromorphicGerms.coordinate a := by
  rw [toMeromorphicGerm_apply, meromorphicGerms.coordinate_eq_mk, meromorphicGerms.mk_eq_mk_iff]
  exact nhdsWithin_le_nhds (extend_coordinate_sub_eventuallyEq ha)

/-- The germ of the coordinate `z` at `a` is the coordinate germ plus `a`. -/
@[simp]
theorem toMeromorphicGerm_coordinate :
    toMeromorphicGerm ha (coordinate U) = meromorphicGerms.coordinate a + algebraMap ℂ _ a := by
  rw [← sub_eq_iff_eq_add, ← AlgHom.commutes (toMeromorphicGerm ha), ← map_sub,
    toMeromorphicGerm_coordinate_sub]

/-- The Laurent expansion of the germ of a holomorphic function is its Taylor expansion. -/
@[simp]
theorem laurentSeries_toMeromorphicGerm (f : holomorphicFunctions U) :
    meromorphicGerms.laurentSeries a (toMeromorphicGerm ha f) =
      ofPowerSeries ℤ ℂ (taylorSeries ha f) :=
  meromorphicGerms.laurentSeries_mk_of_analyticAt (analyticOnNhd_extend le_rfl f a ha)

/-- The order of the germ of a holomorphic function is its analytic order at `a`. -/
@[simp]
theorem order_toMeromorphicGerm (f : holomorphicFunctions U) :
    meromorphicGerms.order (toMeromorphicGerm ha f) =
      (analyticOrderAt (extend f) a).map (↑) := by
  rw [toMeromorphicGerm_apply, meromorphicGerms.order_mk,
    (analyticOnNhd_extend le_rfl f a ha).meromorphicOrderAt_eq]

/-- On a connected domain, a holomorphic function is determined by its germ at any point. -/
theorem toMeromorphicGerm_injective [PreconnectedSpace U] :
    Function.Injective (toMeromorphicGerm (U := U) ha) := by
  intro f g h
  apply taylorSeries_injective ha
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [← laurentSeries_toMeromorphicGerm, ← laurentSeries_toMeromorphicGerm, h]

end Germ

/-! ### The local ring -/

section LocalRing

variable (ha : a ∈ U) (R : Type*) [CommRing R] [Algebra (holomorphicFunctions U) R]
  [IsLocalization.AtPrime R (RingHom.ker (eval a ha : holomorphicFunctions U →+* ℂ))]
  [Algebra ℂ R] [IsScalarTower ℂ (holomorphicFunctions U) R]

/-- The Taylor expansion of the local ring of holomorphic functions at `a`: the extension of
`TauCeti.HolomorphicFunctions.taylorSeries` to the localization, which exists because a function
not vanishing at `a` has a Taylor series with nonzero constant coefficient. -/
def localTaylorSeries : R →ₐ[ℂ] PowerSeries ℂ :=
  IsLocalization.liftAlgHom
    (M := (RingHom.ker (eval a ha : holomorphicFunctions U →+* ℂ)).primeCompl)
    (f := taylorSeries ha) fun y ↦ PowerSeries.isUnit_iff_constantCoeff.mpr <| by
      rw [constantCoeff_taylorSeries, isUnit_iff_ne_zero]
      exact fun h ↦ y.property (RingHom.mem_ker.mpr h)

@[simp]
theorem localTaylorSeries_algebraMap (f : holomorphicFunctions U) :
    localTaylorSeries ha R (algebraMap _ R f) = taylorSeries ha f :=
  IsLocalization.lift_eq _ f

/-- The constant coefficient of the Taylor expansion of the local ring is the residue, identified
with a complex number. -/
@[simp]
theorem constantCoeff_localTaylorSeries [IsLocalRing R] (x : R) :
    PowerSeries.constantCoeff (localTaylorSeries ha R x) =
      residueFieldEquiv ha R (residue R x) := by
  have h : (PowerSeries.constantCoeff.comp (localTaylorSeries ha R : R →+* PowerSeries ℂ)) =
      ((residueFieldEquiv ha R : ResidueField R →+* ℂ).comp (residue R)) :=
    IsLocalization.ringHom_ext
      (RingHom.ker (eval a ha : holomorphicFunctions U →+* ℂ)).primeCompl <| RingHom.ext fun f ↦ by
        simp
  exact congr($h x)

/-- The Taylor expansion of the uniformizer `z - a` of the local ring is the variable. -/
theorem localTaylorSeries_algebraMap_coordinate_sub :
    localTaylorSeries ha R (algebraMap _ R (coordinate U - algebraMap ℂ _ a)) = PowerSeries.X := by
  rw [localTaylorSeries_algebraMap, taylorSeries_coordinate_sub]

/-- The Taylor expansion of a polynomial in the uniformizer `z - a` is that polynomial. -/
theorem localTaylorSeries_aeval (P : Polynomial ℂ) :
    localTaylorSeries ha R (Polynomial.aeval (algebraMap _ R (coordinate U - algebraMap ℂ _ a)) P) =
      (P : PowerSeries ℂ) := by
  rw [← Polynomial.aeval_algHom_apply, localTaylorSeries_algebraMap_coordinate_sub,
    Polynomial.aeval_def, PowerSeries.algebraMap_eq, Polynomial.eval₂_C_X_eq_coe]

/-- An element of the local ring at `a` lies in the `N`-th power of the maximal ideal exactly when
its Taylor expansion is divisible by `(z - a) ^ N`. -/
theorem mem_maximalIdeal_pow_iff [IsLocalRing R] (x : R) (N : ℕ) :
    x ∈ maximalIdeal R ^ N ↔ PowerSeries.X ^ N ∣ localTaylorSeries ha R x := by
  have hc : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap ℂ R)) :=
    fun y ↦ ⟨residueFieldEquiv ha R y, (residueFieldEquiv ha R).injective <| by
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℂ (holomorphicFunctions U) R]
      exact (residueFieldEquiv_residue_algebraMap ha R _).trans (AlgHom.commutes _ _)⟩
  rw [← comap_pow_span_range_X (T := (localTaylorSeries ha R).toRingHom)
    (z := fun _ ↦ algebraMap _ R (coordinate U - algebraMap ℂ _ a))
    (by rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, MvPowerSeries.c_eq_algebraMap])
    (fun _ ↦ localTaylorSeries_algebraMap_coordinate_sub ha R)
    (by rw [Set.range_const, maximalIdeal_eq_span_coordinate_sub ha R]) hc N,
    Ideal.mem_comap, Set.range_unique, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PUnit.default_eq_unit]

variable [ConnectedSpace U]

/-- The order of the Taylor expansion of the local ring at `a` is its normalized additive
valuation. -/
@[simp]
theorem order_localTaylorSeries [IsDomain R] [IsDiscreteValuationRing R] (x : R) :
    (localTaylorSeries ha R x).order = IsDiscreteValuationRing.addVal R x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hϖ := irreducible_algebraMap_coordinate_sub ha R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  rw [IsDiscreteValuationRing.addVal_def _ u hϖ n rfl, map_mul, map_pow,
    localTaylorSeries_algebraMap_coordinate_sub, PowerSeries.order_mul, PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_isUnit ((Units.isUnit u).map _), zero_add]

/-- The Taylor expansion of the local ring at `a` is injective. -/
theorem localTaylorSeries_injective : Function.Injective (localTaylorSeries ha R) := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors R
    (RingHom.ker (eval a ha : holomorphicFunctions U →+* ℂ)).primeCompl_le_nonZeroDivisors
  have := isDiscreteValuationRing ha R
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  rw [← IsDiscreteValuationRing.addVal_eq_top_iff, ← order_localTaylorSeries ha, hx,
    PowerSeries.order_zero]

end LocalRing

/-! ### The Taylor-jet isomorphisms -/

section Jet

variable (ha : a ∈ U) (R : Type*) [CommRing R] [Algebra (holomorphicFunctions U) R]
  [IsLocalization.AtPrime R (RingHom.ker (eval a ha : holomorphicFunctions U →+* ℂ))]
  [Algebra ℂ R] [IsScalarTower ℂ (holomorphicFunctions U) R] [IsLocalRing R] (N : ℕ)

private theorem ker_jet_comp_localTaylorSeries :
    RingHom.ker ((PowerSeries.jet ℂ N).comp (localTaylorSeries ha R) :
      R →+* AdjoinRoot ((Polynomial.X : Polynomial ℂ) ^ N)) =
      maximalIdeal R ^ N := by
  ext x
  rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply, PowerSeries.jet_eq_zero_iff,
    mem_maximalIdeal_pow_iff ha]

omit [IsLocalRing R] in
private theorem jet_comp_localTaylorSeries_surjective :
    Function.Surjective ((PowerSeries.jet ℂ N).comp (localTaylorSeries ha R)) := fun y ↦ by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨Polynomial.aeval (algebraMap _ R (coordinate U - algebraMap ℂ _ a)) P, by
    rw [AlgHom.comp_apply, localTaylorSeries_aeval, PowerSeries.jet_coe]⟩

/-- The **Taylor-jet isomorphism**: the quotient of the local ring of holomorphic functions at `a`
by the `N`-th power of its maximal ideal is the ring `ℂ[s] / (s ^ N)` of truncated polynomials in
the coordinate `s = z - a`. The class of `x` goes to the `N`-jet of its Taylor expansion, that is,
to its truncation below degree `N` (`TauCeti.HolomorphicFunctions.localJetEquiv_mk`). -/
def localJetEquiv :
    (R ⧸ maximalIdeal R ^ N) ≃ₐ[ℂ] AdjoinRoot ((Polynomial.X : Polynomial ℂ) ^ N) :=
  (Ideal.quotientEquivAlgOfEq ℂ (ker_jet_comp_localTaylorSeries ha R N)).symm.trans
    (Ideal.quotientKerAlgEquivOfSurjective (jet_comp_localTaylorSeries_surjective ha R N))

/-- The jet isomorphism sends the class of `x` to the `N`-jet of its Taylor expansion. -/
@[simp]
theorem localJetEquiv_mk (x : R) :
    localJetEquiv ha R N (Ideal.Quotient.mk _ x) =
      PowerSeries.jet ℂ N (localTaylorSeries ha R x) := (rfl)

/-- The inverse jet isomorphism evaluates a polynomial at the uniformizer `z - a`. -/
@[simp]
theorem localJetEquiv_symm_mk (P : Polynomial ℂ) :
    (localJetEquiv ha R N).symm (AdjoinRoot.mk _ P) = Ideal.Quotient.mk _
      (Polynomial.aeval (algebraMap _ R (coordinate U - algebraMap ℂ _ a)) P) := by
  rw [AlgEquiv.symm_apply_eq, localJetEquiv_mk, localTaylorSeries_aeval, PowerSeries.jet_coe]

end Jet

/-! ### The Laurent expansion of the fraction field -/

section Laurent

variable (ha : a ∈ U) [ConnectedSpace U] (K : Type*) [Field K]
  [Algebra (holomorphicFunctions U) K] [IsFractionRing (holomorphicFunctions U) K]
  [Algebra ℂ K] [IsScalarTower ℂ (holomorphicFunctions U) K]

/-- The meromorphic germ at `a` of an element of the fraction field of holomorphic functions on a
connected domain: the field map extending `TauCeti.HolomorphicFunctions.toMeromorphicGerm`. -/
def fractionRingToMeromorphicGerm : K →ₐ[ℂ] meromorphicGerms ℂ a :=
  IsFractionRing.liftAlgHom (toMeromorphicGerm_injective ha)

@[simp]
theorem fractionRingToMeromorphicGerm_algebraMap (f : holomorphicFunctions U) :
    fractionRingToMeromorphicGerm ha K (algebraMap _ K f) = toMeromorphicGerm ha f :=
  IsFractionRing.lift_algebraMap (toMeromorphicGerm_injective ha) f

/-- The **Laurent expansion** at `a` of the fraction field of holomorphic functions on a connected
domain: the field map to formal Laurent series in `z - a` given by the Laurent expansion of the
meromorphic germ at `a`. -/
def laurentSeries : K →ₐ[ℂ] LaurentSeries ℂ :=
  (meromorphicGerms.laurentSeries a).comp (fractionRingToMeromorphicGerm ha K)

theorem laurentSeries_apply (x : K) :
    laurentSeries ha K x =
      meromorphicGerms.laurentSeries a (fractionRingToMeromorphicGerm ha K x) := (rfl)

/-- On holomorphic functions, the Laurent expansion is the Taylor expansion. -/
@[simp]
theorem laurentSeries_algebraMap (f : holomorphicFunctions U) :
    laurentSeries ha K (algebraMap _ K f) = ofPowerSeries ℤ ℂ (taylorSeries ha f) := by
  rw [laurentSeries_apply, fractionRingToMeromorphicGerm_algebraMap,
    laurentSeries_toMeromorphicGerm]

/-- The Laurent expansion of the coordinate `z - a` is the variable. -/
theorem laurentSeries_algebraMap_coordinate_sub :
    laurentSeries ha K (algebraMap _ K (coordinate U - algebraMap ℂ _ a)) = single 1 1 := by
  rw [laurentSeries_algebraMap, taylorSeries_coordinate_sub, ofPowerSeries_X]

/-- The Laurent expansion is injective, as is every field map. -/
theorem laurentSeries_injective : Function.Injective (laurentSeries ha K) :=
  (laurentSeries ha K).toRingHom.injective

/-- The Laurent expansion is not surjective: not every formal Laurent series in `z - a` is the
expansion of an element of the fraction field. -/
theorem laurentSeries_not_surjective : ¬ Function.Surjective (laurentSeries ha K) := fun h ↦
  meromorphicGerms.laurentSeries_not_surjective fun y ↦
    let ⟨x, hx⟩ := h y
    ⟨fractionRingToMeromorphicGerm ha K x, (laurentSeries_apply ha K x).symm.trans hx⟩

/-- The order of the Laurent expansion of a holomorphic function is its analytic order at `a`. -/
theorem orderTop_laurentSeries_algebraMap (f : holomorphicFunctions U) :
    (laurentSeries ha K (algebraMap _ K f)).orderTop =
      (analyticOrderAt (extend f) a).map (↑) := by
  rw [laurentSeries_apply, meromorphicGerms.orderTop_laurentSeries,
    fractionRingToMeromorphicGerm_algebraMap, order_toMeromorphicGerm]

end Laurent

end TauCeti.HolomorphicFunctions
