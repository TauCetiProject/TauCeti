/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.PoincareMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.IntegrableMul
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Level.Trace

/-!
# The Bessel period and the Poincaré map at an archimedean point

Let `V` be a hermitian space over a CM field `E` with a grading `Y`, that is a definite block `X`
and a string of odd length, and let `R(𝔸) ⊆ G(s)` be its adelic Bessel group. An algebraic modular
form `φ` on the definite unitary group `U(X)` with values in a representation `ρ`, and a linear form
`t` on these values, give the function `𝒲_φ` on `R(𝔸)` with
`𝒲_φ(u σ(a)) = ψ_U(u) t(ρ(a_∞)⁻¹ φ(a_f))` (`TauCeti.FramedHermitianSpace.besselSourceFn` of
`Representation.adelicFunction ρ t φ`). For a point `g` of the archimedean group `G_∞(s)`, the
**Bessel period** of `φ` against a bounded automorphic function `y` on `G(s)` is

`∫_{[R]} 𝒲_φ(r) conj(y(r g)) dr`, where `[R] = R(E) \ R(𝔸)`.

It is linear in `φ` and conjugate linear in `y`. When the space `𝒜(V, e, K)` of forms of
archimedean type `e` and level `K` is finite-dimensional, the period is represented on it in the
Petersson inner product, and the **Poincaré map** sends `φ` to the representing form
`𝒫φ ∈ 𝒜(V, e, K)`. It carries algebraic forms on the definite group `U(X)` to automorphic forms on
the larger group `U(V)`. The type is given by any kernel `e` on `G_∞(s)`. At the principal residue
level, `TauCeti.FramedHermitianSpace.principalFormsEquiv` identifies `𝒜(V, e, K)` with
`TauCeti.FramedHermitianSpace.principalForms`.

The integral of `𝒫φ` against a form `z` of the conjugate type and of another level `J` unfolds to a
sum of Bessel integrals of `z` over the cosets of `K / (J ∩ K)`: this is how `𝒫φ` is paired with
theta lifts, whose levels vary.

## Main definitions

* `TauCeti.FramedHermitianSpace.besselPeriod`: the Bessel period, as a sesquilinear form.
* `TauCeti.FramedHermitianSpace.besselPoincareMap`: the Poincaré map.

## Main results

* `TauCeti.FramedHermitianSpace.peterssonForm_besselPoincareMap`: `⟨y, 𝒫φ⟩` is the Bessel period of
  `φ` against `y`, and `TauCeti.FramedHermitianSpace.eq_besselPoincareMap_iff` /
  `TauCeti.FramedHermitianSpace.eq_besselPoincareMap_apply_iff`: this determines `𝒫` (and each
  value `𝒫φ`).
* `TauCeti.FramedHermitianSpace.besselPoincareMap_smul`: `𝒫` is homogeneous in the linear form `t`.
* `TauCeti.FramedHermitianSpace.relIndex_mul_integral_mul_besselPoincareMap`: the integral of `𝒫φ`
  against a form of the conjugate type and any level.

## Attribution

Adapted from `New.Data.besselPeriod`, `New.Data.besselPeriod_apply`, `New.Data.poincareAt`,
`New.Data.inner_poincareAt`, `New.Data.poincareAt_smul` and `New.Data.integral_mul_poincareAt` in
`grh/src/New/UpperBound/Objects/PoincareMap.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
spaces, the weight, the archimedean type and the level are those of the admissible data; here they
are parameters, as is the additive character.
-/

public section
noncomputable section

open LinearMap MeasureTheory NumberField Representation
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι X M : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype X] [DecidableEq X] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {m : ℕ}
  {N c : E} (Y : V.gram.Grading X m N c) [MeasurableSpace (V.besselGroup Y)]
  [BorelSpace (V.besselGroup Y)] (η : Measure (V.besselGroup Y)) [η.IsHaarMeasure] (hm : Odd m)
  {ψ : AddChar 𝔸[E] ℂ} (hψc : Continuous ψ) (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1)
  [AddCommMonoid M] [Module ℂ M]
  {ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : X → ℤˣ)) M} {t : M →ₗ[ℂ] ℂ}
  (ht : ∀ v, Continuous fun z ↦ t (ρ z v)) (g : infiniteAdelicUnitaryGroup E s)

/-! ### The Bessel period -/

variable (ψ ρ t) in
/-- The linear map `φ ↦ 𝒲_φ` from the algebraic modular forms on `U(X)` to functions on `R(𝔸)`. -/
private def besselSourceMap :
    ((standard E X).algebraicModularForms ρ).toSubmodule →ₗ[ℂ] (V.besselGroup Y → ℂ) :=
  V.besselSourceFnLinear Y ψ ∘ₗ adelicFunction ρ t ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _

omit [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)] in
private theorem besselSourceMap_apply
    (φ : ((standard E X).algebraicModularForms ρ).toSubmodule) :
    V.besselSourceMap Y ψ ρ t φ = V.besselSourceFn Y ψ (adelicFunction ρ t φ.val.val) := by
  simp [besselSourceMap]

omit [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)] in
private theorem besselSourceMap_smul (a : ℂ) :
    V.besselSourceMap Y ψ ρ (a • t) = a • V.besselSourceMap Y ψ ρ t := by
  ext φ r
  rw [LinearMap.smul_apply, Pi.smul_apply, besselSourceMap_apply, besselSourceMap_apply,
    besselSourceFn_apply, besselSourceFn_apply, adelicFunction_apply, adelicFunction_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

include hm hψc hψ ht in
private theorem integrable_besselSourceMap_mul_conj
    (φ : ((standard E X).algebraicModularForms ρ).toSubmodule) (y : V.BoundedAutomorphicFunction) :
    Integrable (fun r : V.besselGroup Y ↦ V.besselSourceMap Y ψ ρ t φ r *
        conj (y (r * adelicUnitaryGroup.ofInfinite E s g)))
      (((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure η) := by
  rw [besselSourceMap_apply]
  exact V.integrable_besselSourceFn_adelicFunction_mul Y hm hψc hψ ht φ
    (y.isAutomorphicFunction.map Complex.continuous_conj) _

/-- The **Bessel period** `∫_{[R]} 𝒲_φ(r) conj(y(r g)) dr` at an archimedean point `g`, as a form
that is linear in the algebraic modular form `φ` on `U(X)` and conjugate linear in the bounded
automorphic function `y` on `G(s)`. Here `𝒲_φ` is formed with the additive character `ψ` and the
linear form `t` on the values of `φ`, and `η` is a Haar measure on `R(𝔸)`. The hypotheses on `m`,
`ψ` and `t` make `𝒲_φ` continuous and left invariant under `R(E)`, so that the integrand is a
function on `[R]`. -/
def besselPeriod : ((standard E X).algebraicModularForms ρ).toSubmodule →ₗ[ℂ]
    V.BoundedAutomorphicFunction →ₗ⋆[ℂ] ℂ :=
  have hint := V.integrable_besselSourceMap_mul_conj Y η hm hψc hψ ht g
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun φ y ↦ ∫ r : V.besselGroup Y, V.besselSourceMap Y ψ ρ t φ r *
        conj (y (r * adelicUnitaryGroup.ofInfinite E s g))
      ∂((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure η)
    (fun φ φ' y ↦ by
      simp only [map_add, Pi.add_apply, add_mul, integral_add (hint φ y) (hint φ' y)])
    (fun a φ y ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
        RingHom.id_apply])
    (fun φ y y' ↦ by
      simp only [Submodule.coe_add, add_apply, map_add, mul_add,
        integral_add (hint φ y) (hint φ y')])
    (fun a φ y ↦ by
      simp only [Submodule.coe_smul, smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (conj a),
        integral_const_mul])

/-- The Bessel period of `φ` against `y` is `∫_{[R]} 𝒲_φ(r) conj(y(r g)) dr`. -/
@[simp]
theorem besselPeriod_apply (φ : ((standard E X).algebraicModularForms ρ).toSubmodule)
    (y : V.BoundedAutomorphicFunction) :
    V.besselPeriod Y η hm hψc hψ ht g φ y =
      ∫ r : V.besselGroup Y, V.besselSourceFn Y ψ (adelicFunction ρ t φ.val.val) r *
          conj (y (r * adelicUnitaryGroup.ofInfinite E s g))
        ∂((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure η := by
  rw [← besselSourceMap_apply]
  rfl

/-! ### The Poincaré map -/

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι))
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  (ν : Measure (adelicUnitaryGroup E s)) [ν.IsHaarMeasure]

/-- The restriction `y ↦ (r ↦ y(r g))` of the forms of type `e` and level `K` to `R(𝔸)`. -/
private def besselRestrict : V.formsOfTypeOfLevel μ e K →ₗ[ℂ] (V.besselGroup Y → ℂ) where
  toFun y r := y.val (r * adelicUnitaryGroup.ofInfinite E s g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)] in
private theorem besselRestrict_apply (y : V.formsOfTypeOfLevel μ e K) (r : V.besselGroup Y) :
    V.besselRestrict Y g μ e K y r = y.val (r * adelicUnitaryGroup.ofInfinite E s g) :=
  rfl

variable [FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K)]

/-- The **Poincaré map** `𝒫 = 𝒫_{g,t}` at an archimedean point `g`, for a linear form `t` on the
values of the algebraic modular forms on `U(X)`: the form `𝒫φ` of type `e` and level `K`
represents the Bessel period of `φ` in the Petersson product over `Γ_V \ G(s)`
(`peterssonForm_besselPoincareMap`).

The forms of type `e` and level `K` have to make up a finite-dimensional space. This holds for a
cusp kernel `e` and an open `K` (`finiteDimensional_formsOfTypeOfLevel_of_isCuspKernel`). -/
def besselPoincareMap :
    ((standard E X).algebraicModularForms ρ).toSubmodule →ₗ[ℂ] V.formsOfTypeOfLevel μ e K :=
  -- the forms with the Petersson product as inner product, instead of the supremum norm
  let B := (V.peterssonForm (V.rationalPoints.cutoffMeasure ν)).domRestrict₁₂
    (V.formsOfTypeOfLevel μ e K) (V.formsOfTypeOfLevel μ e K)
  have : B.IsPosDef := V.isPosDef_domRestrict_peterssonForm ν _
  have : FiniteDimensional ℂ (PairingSpace B) := Module.Finite.equiv (PairingSpace.equiv B)
  (PairingSpace.equiv B).symm.toLinearMap ∘ₗ poincareMapOfPeriod
    (μ := ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure η)
    (V.besselRestrict Y g μ e K ∘ₗ (PairingSpace.equiv B).symm.toLinearMap)
    (V.besselSourceMap Y ψ ρ t) fun φ y ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, besselRestrict_apply] using
        V.integrable_besselSourceMap_mul_conj Y η hm hψc hψ ht g φ
          ((PairingSpace.equiv B).symm y).val

/-- The Poincaré map is the only linear map `P` to the forms of type `e` and level `K` such
that `⟨y, Pφ⟩` is the Bessel period of `φ` against `y`. -/
theorem eq_besselPoincareMap_iff
    (P : ((standard E X).algebraicModularForms ρ).toSubmodule →ₗ[ℂ] V.formsOfTypeOfLevel μ e K) :
    P = V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν ↔ ∀ φ (y : V.formsOfTypeOfLevel μ e K),
      V.peterssonForm (V.rationalPoints.cutoffMeasure ν) y.val (P φ).val =
        V.besselPeriod Y η hm hψc hψ ht g φ y.val := by
  let B := (V.peterssonForm (V.rationalPoints.cutoffMeasure ν)).domRestrict₁₂
    (V.formsOfTypeOfLevel μ e K) (V.formsOfTypeOfLevel μ e K)
  have : B.IsPosDef := V.isPosDef_domRestrict_peterssonForm ν _
  have : FiniteDimensional ℂ (PairingSpace B) := Module.Finite.equiv (PairingSpace.equiv B)
  rw [besselPoincareMap, LinearEquiv.eq_toLinearMap_symm_comp, eq_poincareMapOfPeriod_iff]
  refine forall_congr' fun φ ↦ (PairingSpace.equiv B).surjective.forall.trans ?_
  simp only [B, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, PairingSpace.inner_def, LinearMap.domRestrict₁₂_apply,
    besselPeriod_apply, besselSourceMap_apply, besselRestrict_apply]

/-- **The defining property of the Poincaré map.** For a form `y` of type `e` and level `K`,
the Petersson product `⟨y, 𝒫φ⟩` over `Γ_V \ G(s)` is the Bessel period of `φ` against `y`. -/
theorem peterssonForm_besselPoincareMap
    (φ : ((standard E X).algebraicModularForms ρ).toSubmodule) (y : V.formsOfTypeOfLevel μ e K) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure ν) y.val
        (V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ).val =
      V.besselPeriod Y η hm hψc hψ ht g φ y.val :=
  (V.eq_besselPoincareMap_iff Y η hm hψc hψ ht g μ e K ν _).1 rfl φ y

/-- A form `F` of type `e` and level `K` equals `𝒫φ` if and only if `⟨y, F⟩` is the Bessel
period of `φ` against `y` for every `y` of type `e` and level `K`. -/
theorem eq_besselPoincareMap_apply_iff
    (φ : ((standard E X).algebraicModularForms ρ).toSubmodule) (F : V.formsOfTypeOfLevel μ e K) :
    F = V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ ↔
      ∀ y : V.formsOfTypeOfLevel μ e K,
        V.peterssonForm (V.rationalPoints.cutoffMeasure ν) y.val F.val =
          V.besselPeriod Y η hm hψc hψ ht g φ y.val := by
  refine ⟨fun h y ↦ h ▸ V.peterssonForm_besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ y,
    fun h ↦ Subtype.ext <| sub_eq_zero.mp <|
      (V.peterssonForm_cutoffMeasure_self_eq_zero_iff (μ := ν) _).1 ?_⟩
  have hsub := h (F - V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ)
  have hP := V.peterssonForm_besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ
    (F - V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ)
  rw [map_sub, ← Submodule.coe_sub, hsub, hP, sub_self]

/-- **Scaling the linear form scales the Poincaré map**: `𝒫_{g, a t} = a 𝒫_{g, t}`. In particular a
change of the Haar measure on `R(𝔸)` can be absorbed in `t`. -/
theorem besselPoincareMap_smul (a : ℂ) :
    V.besselPoincareMap Y η hm hψc hψ (t := a • t) (fun v ↦ (ht v).const_smul a) g μ e K ν =
      a • V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν := by
  let B := (V.peterssonForm (V.rationalPoints.cutoffMeasure ν)).domRestrict₁₂
    (V.formsOfTypeOfLevel μ e K) (V.formsOfTypeOfLevel μ e K)
  have : B.IsPosDef := V.isPosDef_domRestrict_peterssonForm ν _
  have : FiniteDimensional ℂ (PairingSpace B) := Module.Finite.equiv (PairingSpace.equiv B)
  simp only [besselPoincareMap, besselSourceMap_smul]
  rw [poincareMapOfPeriod_smul, LinearMap.comp_smul]

/-! ### Forms of another level -/

/-- **The Poincaré map against forms of any level.** Let `z` be a form of the conjugate type
`conj e` and of level `J`, and let the `γ i` be representatives of `K / (J ∩ K)`. Then

`[K : J ∩ K] ∫_{Γ_V \ G(s)} z · 𝒫φ = ∑ i, ∫_{[R]} 𝒲_φ(r) z(r g γ_i) dr`. -/
theorem relIndex_mul_integral_mul_besselPoincareMap
    (φ : ((standard E X).algebraicModularForms ρ).toSubmodule)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} {z : V.BoundedAutomorphicFunction}
    (hz : z ∈ V.formsOfTypeOfLevel μ (star e) J) {α : Type*} [Fintype α]
    (γ : α → K) (hγ : Function.Bijective fun i ↦ (γ i : K ⧸ J.subgroupOf K)) :
    (J.relIndex K : ℂ) *
        ∫ x, z x * (V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ).val x
          ∂V.rationalPoints.cutoffMeasure ν =
      ∑ i, ∫ r : V.besselGroup Y, V.besselSourceFn Y ψ (adelicFunction ρ t φ.val.val) r *
          z (r * (adelicUnitaryGroup.ofInfinite E s g * adelicUnitaryGroup.ofFinite E s (γ i)))
        ∂((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure η := by
  have : Fintype (K ⧸ J.subgroupOf K) := .ofBijective _ hγ
  have : ν.IsMulRightInvariant :=
    V.rationalPoints.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
  set P := V.besselPoincareMap Y η hm hψc hψ ht g μ e K ν φ
  -- `z'` is the conjugate of `z`, and the level trace `y` of `z'` is of level `K`.
  rw [mem_formsOfTypeOfLevel_iff] at hz
  let z' := conjForm (star_star e).symm ⟨z, hz.1⟩
  have hz'_apply (x) : z'.val x = conj (z x) := congrFun (coe_conjForm _ _) x
  have hz'z (x) : conj (z'.val x) = z x := by rw [hz'_apply, Complex.conj_conj]
  have hz' : z'.val ∈ V.formsOfTypeOfLevel μ e J := (mem_formsOfTypeOfLevel_iff _ _).2
    ⟨z'.property, fun k hk x ↦ by rw [hz'_apply, hz'_apply, hz.2 k hk x]⟩
  let y : V.formsOfTypeOfLevel μ e K :=
    ⟨V.levelTrace J K z'.val, V.levelTrace_mem_formsOfTypeOfLevel μ e J K hz'⟩
  have hyx (x) : conj (y.val x) = ∑ i, z (x * adelicUnitaryGroup.ofFinite E s (γ i)) := by
    rw [levelTrace_apply_eq_sum_of_bijective
      ((V.mem_boundedAutomorphicFunctionsOfLevel_iff _ _).2
        ((mem_formsOfTypeOfLevel_iff _ _).1 hz').2) γ hγ, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hz'z _
  calc _ = (J.relIndex K : ℂ) *
        V.peterssonForm (V.rationalPoints.cutoffMeasure ν) z'.val P.val := by
        simp only [peterssonForm_apply, adelicUnitaryGroup.petersson_def, hz'z]
    _ = V.peterssonForm (V.rationalPoints.cutoffMeasure ν) y.val P.val := by
        rw [← (V.isSymm_peterssonForm _).eq P.val, ← (V.isSymm_peterssonForm _).eq P.val y.val,
          V.peterssonForm_levelTrace J K ((V.mem_boundedAutomorphicFunctionsOfLevel_iff K _).2
            ((mem_formsOfTypeOfLevel_iff _ _).1 P.property).2), map_mul,
          Complex.conj_natCast]
    _ = _ := by
        rw [peterssonForm_besselPoincareMap, besselPeriod_apply]
        simp only [hyx, Finset.mul_sum, mul_assoc]
        exact integral_finsetSum _ fun i _ ↦ V.integrable_besselSourceFn_adelicFunction_mul Y hm
          hψc hψ ht φ z.isAutomorphicFunction _

end TauCeti.FramedHermitianSpace
