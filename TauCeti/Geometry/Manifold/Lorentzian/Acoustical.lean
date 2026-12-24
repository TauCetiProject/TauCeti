/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.AcousticalBilinear
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Acoustical metrics on open subsets of `ℝ × N`

Let `h` be a Riemannian metric on `N`, and on an open subset `U` of `ℝ × N`, with time coordinate
`t`, let `c` be a nowhere vanishing function and `v` a time-dependent vector field on `N`, so
`v t x ∈ T_x N`. When `h`, `c` and `v` are of class `C^k`, for any `k` including `k = 0`, the
acoustical field

`g ((a, X), (b, Y)) = -c² a b + h (X - a v, Y - b v)`

is a Lorentzian metric of class `C^k` on `U`. The *material field* `B = ∂_t + v` is a continuous
timelike vector field, `g (B, B) = -c²`, and `g (X, B) = -c² dt(X)` for every `X`. The spacetime is
time oriented by `[B]`, for which a causal vector is future-directed exactly when its time
component is positive.

The causal cones are the *sound cones*: `(a, X)` is future-directed causal exactly when `0 < a`
and `|X - a v|_h ≤ |c| a`. The coordinate field `∂_t` is timelike only where the flow is subsonic,
`|v|_h < |c|`, so in general `B` and not `∂_t` defines the time orientation.

Tangent vectors of `U` are split into their time component in `ℝ` and their space component in
`T_x N` by `TauCeti.Manifold.openTangentSpaceTimeProdEquiv`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.acousticalMetric`: the acoustical metric on `U`.
* `Bundle.ContMDiffRiemannianMetric.acousticalMaterialField`: the timelike vector field
  `B = ∂_t + v` on `U`, the restriction of `TauCeti.timeDependentSuspensionField`.
* `Bundle.ContMDiffRiemannianMetric.acousticalTimeOrientation`: the time orientation `[B]`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.isCausal_acousticalMetric_symm_mk_one_iff`,
  `Bundle.ContMDiffRiemannianMetric.isNull_acousticalMetric_symm_mk_one_iff`: the sound cone.
* `Bundle.ContMDiffRiemannianMetric.isSpacelike_acousticalMetric_of_fst_eq_zero`: the slices
  `t = const` are spacelike.
* `Bundle.ContMDiffRiemannianMetric.isFutureCausal_acousticalTimeOrientation_iff` and
  `Bundle.ContMDiffRiemannianMetric.isFutureTimelike_acousticalTimeOrientation_iff`: the
  future-directed vectors.
* `Bundle.ContMDiffRiemannianMetric.isFutureTimelike_acousticalTimeOrientation_symm_mk_one_zero_iff`
  states that `∂_t` is future-directed timelike exactly where the flow is subsonic.

## References

* W. G. Unruh, *Experimental black-hole evaporation?*, Phys. Rev. Lett. **46** (1981), 1351–1353.
* M. Visser, *Acoustic black holes: horizons, ergospheres and Hawking radiation*, Classical
  Quantum Gravity **15** (1998), 1767–1791, §2.
* D. Christodoulou, *The Formation of Shocks in 3-Dimensional Fluids*, EMS Monographs in
  Mathematics, 2007, Chapter 1.
-/

public section

open Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold

noncomputable section

open TauCeti TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {k : ℕ∞ω}

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N] {U : Opens (ℝ × N)}
  (h : ContMDiffRiemannianMetric J k F (fun x : N ↦ TangentSpace J x))
  {c : ℝ × N → ℝ} {v : ℝ → (x : N) → TangentSpace J x}

omit [FiniteDimensional ℝ F] in
/-- At a point of `U`, the restricted acoustical field is the acoustical form, read through the
splitting into time and space components. -/
private theorem toBilinForm_restrict_acoustical (p : U) :
    (restrictOpenTangentSpaceBilinear
        (acousticalTangentSpaceBilinear c v h.inner) U p).toBilinForm =
      LinearMap.BilinForm.congr (openTangentSpaceTimeProdEquiv (J := J) p).symm.toLinearEquiv
        ((h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2)) := by
  ext u w
  rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.acousticalForm_apply,
    ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
    acousticalTangentSpaceBilinear_apply]
  simp [openTangentSpaceTimeProdEquiv_apply]

omit [FiniteDimensional ℝ F] in
/-- The restricted acoustical field pairs a vector with itself as the acoustical form pairs its
components. -/
private theorem toBilinForm_restrict_acoustical_apply_self (p : U)
    (w : TangentSpace (𝓘(ℝ).prod J) p) :
    (restrictOpenTangentSpaceBilinear
        (acousticalTangentSpaceBilinear c v h.inner) U p).toBilinForm w w =
      (h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2)
        (openTangentSpaceTimeProdEquiv p w) (openTangentSpaceTimeProdEquiv p w) := by
  rw [toBilinForm_restrict_acoustical, LinearMap.BilinForm.congr_apply,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv]

/-- The pointwise acoustical form is Lorentzian where `c ≠ 0`. -/
private theorem isLorentzian_acousticalForm_inner {p : ℝ × N} (hc₀ : c p ≠ 0) :
    ((h.inner p.2).toBilinForm.acousticalForm (c p) (v p.1 p.2)).IsLorentzian :=
  have : FiniteDimensional ℝ (TangentSpace J p.2) := inferInstanceAs (FiniteDimensional ℝ F)
  LinearMap.BilinForm.isLorentzian_acousticalForm_iff.mpr
    ⟨hc₀, h.toRiemannianMetric.isSymm_toBilinForm_inner p.2,
      h.toRiemannianMetric.posDef_toQuadraticMap_toBilinForm_inner p.2⟩

variable (hc : ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ) k c U)
  (hv : ContMDiffOn (𝓘(ℝ).prod J) J.tangent k
    (fun p : ℝ × N ↦ TotalSpace.mk' F (E := TangentSpace J) p.2 (v p.1 p.2)) U)
  (hc₀ : ∀ p ∈ U, c p ≠ 0)

/-- The nondegenerate metric underlying the acoustical metric. -/
private def acousticalNondegenerateMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod J) (M := U) k where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (acousticalTangentSpaceBilinear c v h.inner) U, fun p ↦
      contMDiffAt_restrictOpenTangentSpaceBilinear <|
        contMDiffAt_acousticalTangentSpaceBilinear
          (hc.contMDiffAt (U.isOpen.mem_nhds p.property))
          (hv.contMDiffAt (U.isOpen.mem_nhds p.property))
          (h.contMDiff p.val.2)⟩
  -- The section above coerces to the restricted acoustical field by definition, so the fibrewise
  -- laws are proved for that field and then supplied with `exact`.
  symm p := by
    have key : (restrictOpenTangentSpaceBilinear
        (acousticalTangentSpaceBilinear c v h.inner) U p).toBilinForm.IsSymm := by
      rw [toBilinForm_restrict_acoustical]
      exact ⟨fun u w ↦ (isLorentzian_acousticalForm_inner h (hc₀ p p.property)).isSymm.eq _ _⟩
    exact key
  nondegenerate p := by
    have key : (restrictOpenTangentSpaceBilinear
        (acousticalTangentSpaceBilinear c v h.inner) U p).toBilinForm.Nondegenerate := by
      rw [toBilinForm_restrict_acoustical]
      exact (isLorentzian_acousticalForm_inner h (hc₀ p p.property)).nondegenerate.congr _
    exact key

private theorem acousticalNondegenerateMetric_eq (p : U) :
    acousticalNondegenerateMetric h hc hv hc₀ p =
      restrictOpenTangentSpaceBilinear (acousticalTangentSpaceBilinear c v h.inner) U p :=
  (rfl)

private theorem isLorentzian_acousticalNondegenerateMetric :
    (acousticalNondegenerateMetric h hc hv hc₀).IsLorentzian :=
  (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).2 fun p ↦ by
    rw [ContMDiffNondegenerateMetric.signature_snd, acousticalNondegenerateMetric_eq]
    refine .trans (QuadraticMap.Equivalent.sigNeg_eq
      ⟨{ toLinearEquiv := (openTangentSpaceTimeProdEquiv (J := J) p).toLinearEquiv
         map_app' := fun w ↦ ?_ }⟩)
      (isLorentzian_acousticalForm_inner (v := v) h (hc₀ p p.property)).sigNeg_eq_one
    rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      toBilinForm_restrict_acoustical_apply_self]
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv]

/-- The **acoustical metric** on an open subset `U` of `ℝ × N`, of sound speed `c` and velocity
`v` over a Riemannian metric `h` on `N`: the Lorentzian metric
`-c² dt² + h (dx - v dt, dx - v dt)`. It is of class `C^k` when `h` is, and when `c` and `v` are
on `U`; only `c ≠ 0` is needed on `U`, not `c > 0`. -/
def acousticalMetric : LorentzianMetric (𝓘(ℝ).prod J) U k :=
  ⟨acousticalNondegenerateMetric h hc hv hc₀,
    isLorentzian_acousticalNondegenerateMetric h hc hv hc₀⟩

private theorem acousticalMetric_eq_restrict (p : U) :
    acousticalMetric h hc hv hc₀ p =
      restrictOpenTangentSpaceBilinear (acousticalTangentSpaceBilinear c v h.inner) U p := by
  rw [← LorentzianMetric.val_apply, acousticalMetric, acousticalNondegenerateMetric_eq]

/-- At a point, the acoustical metric is the acoustical form, read through the splitting into time
and space components. -/
theorem toBilinForm_acousticalMetric (p : U) :
    (acousticalMetric h hc hv hc₀ p).toBilinForm =
      LinearMap.BilinForm.congr (openTangentSpaceTimeProdEquiv (J := J) p).symm.toLinearEquiv
        ((h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2)) := by
  rw [acousticalMetric_eq_restrict, toBilinForm_restrict_acoustical]

/-- The acoustical metric is the restriction to `U` of the acoustical field on `ℝ × N`. -/
theorem acousticalMetric_apply_eq_acousticalTangentSpaceBilinear (p : U)
    (u w : TangentSpace (𝓘(ℝ).prod J) p) :
    acousticalMetric h hc hv hc₀ p u w =
      acousticalTangentSpaceBilinear c v h.inner p (tangentSpaceOpenEquiv p u)
        (tangentSpaceOpenEquiv p w) := by
  rw [acousticalMetric_eq_restrict, restrictOpenTangentSpaceBilinear_apply]

/-- The acoustical metric pairs `(a, X)` and `(b, Y)` to `-c² a b + h (X - a v, Y - b v)`. -/
theorem acousticalMetric_apply (p : U) (u w : TangentSpace (𝓘(ℝ).prod J) p) :
    acousticalMetric h hc hv hc₀ p u w =
      -(c p ^ 2 *
          ((openTangentSpaceTimeProdEquiv p u).1 * (openTangentSpaceTimeProdEquiv p w).1)) +
        h.inner p.val.2
          ((openTangentSpaceTimeProdEquiv p u).2 -
            (openTangentSpaceTimeProdEquiv p u).1 • v p.val.1 p.val.2)
          ((openTangentSpaceTimeProdEquiv p w).2 -
            (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2) := by
  rw [acousticalMetric_apply_eq_acousticalTangentSpaceBilinear,
    acousticalTangentSpaceBilinear_apply]
  simp only [openTangentSpaceTimeProdEquiv_apply]

/-- The acoustical metric, evaluated on vectors given by their time and space components, is the
acoustical form. -/
@[simp]
theorem acousticalMetric_apply_symm (p : U) (u w : ℝ × TangentSpace J p.val.2) :
    acousticalMetric h hc hv hc₀ p ((openTangentSpaceTimeProdEquiv p).symm u)
        ((openTangentSpaceTimeProdEquiv p).symm w) =
      (h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2) u w := by
  simp [acousticalMetric_apply]

/-- Lowering the regularity class of the data does not change the values of the acoustical
metric. -/
@[simp]
theorem acousticalMetric_ofLE_apply {l : ℕ∞ω} (hlk : l ≤ k) (p : U)
    (u w : TangentSpace (𝓘(ℝ).prod J) p) :
    acousticalMetric (h.ofLE hlk) (hc.of_le hlk) (hv.of_le hlk) hc₀ p u w =
      acousticalMetric h hc hv hc₀ p u w := by
  simp only [acousticalMetric_apply, ContMDiffRiemannianMetric.ofLE_inner]

/-! ### Causal character -/

section Causal

variable {p : U} {w : TangentSpace (𝓘(ℝ).prod J) p}

/-- The pairing of a vector with itself is that of its components for the acoustical form. -/
private theorem toBilinForm_apply_self (w : TangentSpace (𝓘(ℝ).prod J) p) :
    (acousticalMetric h hc hv hc₀ p).toBilinForm w w =
      (h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2)
        (openTangentSpaceTimeProdEquiv p w) (openTangentSpaceTimeProdEquiv p w) := by
  rw [acousticalMetric_eq_restrict, toBilinForm_restrict_acoustical_apply_self]

/-- A vector is timelike for the acoustical metric exactly when its components are for the
acoustical form. -/
theorem isTimelike_acousticalMetric_iff_acousticalForm :
    (acousticalMetric h hc hv hc₀ p).toBilinForm.IsTimelike w ↔
      ((h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2)).IsTimelike
        (openTangentSpaceTimeProdEquiv p w) := by
  rw [LinearMap.BilinForm.isTimelike_iff, LinearMap.BilinForm.isTimelike_iff,
    toBilinForm_apply_self]

/-- A vector is causal for the acoustical metric exactly when its components are for the
acoustical form. -/
theorem isCausal_acousticalMetric_iff_acousticalForm :
    (acousticalMetric h hc hv hc₀ p).toBilinForm.IsCausal w ↔
      ((h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2)).IsCausal
        (openTangentSpaceTimeProdEquiv p w) := by
  rw [LinearMap.BilinForm.isCausal_iff, LinearMap.BilinForm.isCausal_iff, toBilinForm_apply_self,
    map_ne_zero_iff _ (openTangentSpaceTimeProdEquiv p).injective]

/-- A vector is null for the acoustical metric exactly when its components are for the acoustical
form. -/
theorem isNull_acousticalMetric_iff_acousticalForm :
    (acousticalMetric h hc hv hc₀ p).toBilinForm.IsNull w ↔
      ((h.inner p.val.2).toBilinForm.acousticalForm (c p) (v p.val.1 p.val.2)).IsNull
        (openTangentSpaceTimeProdEquiv p w) := by
  rw [LinearMap.BilinForm.isNull_iff, LinearMap.BilinForm.isNull_iff, toBilinForm_apply_self,
    map_ne_zero_iff _ (openTangentSpaceTimeProdEquiv p).injective]

/-- **The open sound cone.** The vector `∂_t + Y` is timelike exactly when `|Y - v|_h < |c|`. -/
theorem isTimelike_acousticalMetric_symm_mk_one_iff (Y : TangentSpace J p.val.2) :
    (acousticalMetric h hc hv hc₀ p).toBilinForm.IsTimelike
        ((openTangentSpaceTimeProdEquiv p).symm (1, Y)) ↔
      h.inner p.val.2 (Y - v p.val.1 p.val.2) (Y - v p.val.1 p.val.2) < c p ^ 2 := by
  rw [isTimelike_acousticalMetric_iff_acousticalForm, ContinuousLinearEquiv.apply_symm_apply,
    LinearMap.BilinForm.isTimelike_acousticalForm_mk_one_iff, ContinuousLinearMap.toBilinForm_apply]

/-- **The closed sound cone.** The vector `∂_t + Y` is causal exactly when `|Y - v|_h ≤ |c|`. -/
theorem isCausal_acousticalMetric_symm_mk_one_iff (Y : TangentSpace J p.val.2) :
    (acousticalMetric h hc hv hc₀ p).toBilinForm.IsCausal
        ((openTangentSpaceTimeProdEquiv p).symm (1, Y)) ↔
      h.inner p.val.2 (Y - v p.val.1 p.val.2) (Y - v p.val.1 p.val.2) ≤ c p ^ 2 := by
  rw [isCausal_acousticalMetric_iff_acousticalForm, ContinuousLinearEquiv.apply_symm_apply,
    LinearMap.BilinForm.isCausal_acousticalForm_mk_one_iff, ContinuousLinearMap.toBilinForm_apply]

/-- **The sound cone.** The vector `∂_t + Y` is null exactly when `|Y - v|_h = |c|`. -/
theorem isNull_acousticalMetric_symm_mk_one_iff (Y : TangentSpace J p.val.2) :
    (acousticalMetric h hc hv hc₀ p).toBilinForm.IsNull
        ((openTangentSpaceTimeProdEquiv p).symm (1, Y)) ↔
      h.inner p.val.2 (Y - v p.val.1 p.val.2) (Y - v p.val.1 p.val.2) = c p ^ 2 := by
  rw [isNull_acousticalMetric_iff_acousticalForm, ContinuousLinearEquiv.apply_symm_apply,
    LinearMap.BilinForm.isNull_acousticalForm_mk_one_iff, ContinuousLinearMap.toBilinForm_apply]

/-- **Causal vectors are transverse to the slices**: a causal vector has nonzero time
component. -/
theorem fst_ne_zero_of_isCausal_acousticalMetric
    (hw : (acousticalMetric h hc hv hc₀ p).toBilinForm.IsCausal w) :
    (openTangentSpaceTimeProdEquiv p w).1 ≠ 0 :=
  LinearMap.BilinForm.fst_ne_zero_of_isCausal_acousticalForm
    (h.toRiemannianMetric.posDef_toQuadraticMap_toBilinForm_inner p.val.2)
    ((isCausal_acousticalMetric_iff_acousticalForm h hc hv hc₀).mp hw)

/-- **The slices `t = const` are spacelike**: every vector with zero time component is
spacelike. -/
theorem isSpacelike_acousticalMetric_of_fst_eq_zero
    (hw : (openTangentSpaceTimeProdEquiv p w).1 = 0) :
    (acousticalMetric h hc hv hc₀ p).toBilinForm.IsSpacelike w := by
  have := LinearMap.BilinForm.isSpacelike_acousticalForm_of_mem_ker_fst
    (h := (h.inner p.val.2).toBilinForm) (c := c p) (v := v p.val.1 p.val.2)
    (h.toRiemannianMetric.posDef_toQuadraticMap_toBilinForm_inner p.val.2)
    (p := openTangentSpaceTimeProdEquiv p w) (LinearMap.mem_ker.mpr hw)
  rwa [LinearMap.BilinForm.isSpacelike_iff, ← toBilinForm_apply_self h hc hv hc₀,
    map_eq_zero_iff _ (openTangentSpaceTimeProdEquiv p).injective,
    ← LinearMap.BilinForm.isSpacelike_iff] at this

/-- The acoustical metric induces `h` on the slices `t = const`. Not `@[simp]`: `simp` proves it
from `acousticalMetric_apply_symm`. -/
theorem acousticalMetric_apply_symm_mk_zero (X Y : TangentSpace J p.val.2) :
    acousticalMetric h hc hv hc₀ p ((openTangentSpaceTimeProdEquiv p).symm (0, X))
        ((openTangentSpaceTimeProdEquiv p).symm (0, Y)) = h.inner p.val.2 X Y := by
  simp [acousticalMetric_apply_symm]

end Causal

/-! ### The material field and the time orientation -/

/-- The **material field** `B = ∂_t + v` of an acoustical metric, a continuous timelike vector
field with `g (B, B) = -c²`: the restriction to `U` of
`TauCeti.timeDependentSuspensionField`. -/
def acousticalMaterialField : (acousticalMetric h hc hv hc₀).TimelikeVectorField where
  toFun p := (tangentSpaceOpenEquiv p).symm (timeDependentSuspensionField v p)
  continuous_toFun :=
    (contMDiff_zero_iff (I := 𝓘(ℝ).prod J) (I' := (𝓘(ℝ).prod J).tangent)).mp fun p ↦
      contMDiffAt_restrictOpen_vectorField <|
        (contMDiffOn_timeDependentSuspensionField (hv.of_le bot_le)).contMDiffAt
          (U.isOpen.mem_nhds p.property)
  isTimelike_toFun p := by
    rw [isTimelike_acousticalMetric_iff_acousticalForm, openTangentSpaceTimeProdEquiv_apply,
      ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceTimeProdEquiv_timeDependentSuspensionField]
    exact LinearMap.BilinForm.isTimelike_acousticalForm_mk_one_velocity_iff.2 (hc₀ p p.property)

/-- The material field on `U` is the restriction of the suspension of `v` on `ℝ × N`. -/
theorem acousticalMaterialField_apply (p : U) :
    acousticalMaterialField h hc hv hc₀ p =
      (tangentSpaceOpenEquiv p).symm (timeDependentSuspensionField v p) :=
  (rfl)

/-- The material field has time component `1` and space component `v`. -/
@[simp]
theorem openTangentSpaceTimeProdEquiv_acousticalMaterialField (p : U) :
    openTangentSpaceTimeProdEquiv p (acousticalMaterialField h hc hv hc₀ p) =
      (1, v p.val.1 p.val.2) := by
  rw [acousticalMaterialField_apply, openTangentSpaceTimeProdEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply, tangentSpaceTimeProdEquiv_timeDependentSuspensionField]

/-- The material field pairs with every vector `w` to `-c² dt(w)`. -/
theorem acousticalMetric_apply_acousticalMaterialField (p : U) (w : TangentSpace (𝓘(ℝ).prod J) p) :
    acousticalMetric h hc hv hc₀ p w (acousticalMaterialField h hc hv hc₀ p) =
      -(c p ^ 2 * (openTangentSpaceTimeProdEquiv p w).1) := by
  rw [acousticalMetric_apply, openTangentSpaceTimeProdEquiv_acousticalMaterialField]
  simp

/-- The material field has square `-c²`. -/
@[simp]
theorem acousticalMetric_acousticalMaterialField_self (p : U) :
    acousticalMetric h hc hv hc₀ p (acousticalMaterialField h hc hv hc₀ p)
      (acousticalMaterialField h hc hv hc₀ p) = -c p ^ 2 := by
  rw [acousticalMetric_apply_acousticalMaterialField,
    openTangentSpaceTimeProdEquiv_acousticalMaterialField, mul_one]

/-- The **time orientation `[B]`** of an acoustical metric, the class of the material field
`B = ∂_t + v`. -/
def acousticalTimeOrientation : (acousticalMetric h hc hv hc₀).TimeOrientation :=
  LorentzianMetric.TimeOrientation.mk (acousticalMaterialField h hc hv hc₀)

/-- The time orientation of an acoustical metric is the class of the material field. -/
theorem acousticalTimeOrientation_eq_mk :
    acousticalTimeOrientation h hc hv hc₀ =
      LorentzianMetric.TimeOrientation.mk (acousticalMaterialField h hc hv hc₀) :=
  (rfl)

/-- An acoustical metric is time-orientable. -/
instance instNonemptyTimeOrientationAcousticalMetric :
    Nonempty (acousticalMetric h hc hv hc₀).TimeOrientation :=
  ⟨acousticalTimeOrientation h hc hv hc₀⟩

section Future

variable {p : U} {w : TangentSpace (𝓘(ℝ).prod J) p}

/-- The square of a vector `(a, X)` is `-(c a)² + h (X - a v, X - a v)`. -/
private theorem toBilinForm_acousticalMetric_apply_self :
    (acousticalMetric h hc hv hc₀ p).toBilinForm w w =
      -(c p * (openTangentSpaceTimeProdEquiv p w).1) ^ 2 +
        h.inner p.val.2
          ((openTangentSpaceTimeProdEquiv p w).2 -
            (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2)
          ((openTangentSpaceTimeProdEquiv p w).2 -
            (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2) := by
  rw [ContinuousLinearMap.toBilinForm_apply, acousticalMetric_apply, mul_pow,
    sq (openTangentSpaceTimeProdEquiv p w).1]

/-- A vector is future-directed causal for `[B]` exactly when it is causal and its time component
is positive. -/
theorem isFutureCausal_acousticalTimeOrientation_iff_fst_pos :
    (acousticalTimeOrientation h hc hv hc₀).IsFutureCausal w ↔
      (acousticalMetric h hc hv hc₀ p).toBilinForm.IsCausal w ∧
        0 < (openTangentSpaceTimeProdEquiv p w).1 := by
  rw [acousticalTimeOrientation_eq_mk, LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff,
    acousticalMetric_apply_acousticalMaterialField, neg_lt_zero,
    mul_pos_iff_of_pos_left (sq_pos_iff.mpr (hc₀ p p.property))]

/-- **Future-directed causal vectors of an acoustical metric.** The vector `(a, X)` is
future-directed causal for `[B]` exactly when `0 < a` and `|X - a v|_h ≤ |c| a`. -/
theorem isFutureCausal_acousticalTimeOrientation_iff :
    (acousticalTimeOrientation h hc hv hc₀).IsFutureCausal w ↔
      0 < (openTangentSpaceTimeProdEquiv p w).1 ∧
        h.inner p.val.2
            ((openTangentSpaceTimeProdEquiv p w).2 -
              (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2)
            ((openTangentSpaceTimeProdEquiv p w).2 -
              (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2) ≤
          (c p * (openTangentSpaceTimeProdEquiv p w).1) ^ 2 := by
  rw [isFutureCausal_acousticalTimeOrientation_iff_fst_pos, and_comm]
  refine and_congr_right fun ha ↦ ?_
  have hw : w ≠ 0 := fun hw ↦ ha.ne' (by simp [hw])
  rw [LinearMap.BilinForm.isCausal_iff, and_iff_left hw, toBilinForm_acousticalMetric_apply_self,
    neg_add_nonpos_iff]

/-- **Future-directed timelike vectors of an acoustical metric.** The vector `(a, X)` is
future-directed timelike for `[B]` exactly when `0 < a` and `|X - a v|_h < |c| a`. -/
theorem isFutureTimelike_acousticalTimeOrientation_iff :
    (acousticalTimeOrientation h hc hv hc₀).IsFutureTimelike w ↔
      0 < (openTangentSpaceTimeProdEquiv p w).1 ∧
        h.inner p.val.2
            ((openTangentSpaceTimeProdEquiv p w).2 -
              (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2)
            ((openTangentSpaceTimeProdEquiv p w).2 -
              (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2) <
          (c p * (openTangentSpaceTimeProdEquiv p w).1) ^ 2 := by
  have key : (acousticalMetric h hc hv hc₀ p).toBilinForm.IsTimelike w ↔ h.inner p.val.2
      ((openTangentSpaceTimeProdEquiv p w).2 -
        (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2)
      ((openTangentSpaceTimeProdEquiv p w).2 -
        (openTangentSpaceTimeProdEquiv p w).1 • v p.val.1 p.val.2) <
        (c p * (openTangentSpaceTimeProdEquiv p w).1) ^ 2 := by
    rw [LinearMap.BilinForm.isTimelike_iff, toBilinForm_acousticalMetric_apply_self,
      neg_add_lt_iff_lt_add, add_zero]
  rw [LorentzianMetric.TimeOrientation.isFutureTimelike_iff,
    isFutureCausal_acousticalTimeOrientation_iff, key]
  exact ⟨fun hw ↦ ⟨hw.2.1, hw.1⟩, fun hw ↦ ⟨hw.2, hw.1, hw.2.le⟩⟩

/-- **Subsonic flow.** The coordinate vector `∂_t` is future-directed timelike for `[B]` exactly
where the flow is subsonic, `|v|_h < |c|`. -/
theorem isFutureTimelike_acousticalTimeOrientation_symm_mk_one_zero_iff :
    (acousticalTimeOrientation h hc hv hc₀).IsFutureTimelike
        ((openTangentSpaceTimeProdEquiv p).symm (1, 0)) ↔
      h.inner p.val.2 (v p.val.1 p.val.2) (v p.val.1 p.val.2) < c p ^ 2 := by
  rw [isFutureTimelike_acousticalTimeOrientation_iff, ContinuousLinearEquiv.apply_symm_apply]
  simp

end Future

end Bundle.ContMDiffRiemannianMetric
