/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Energy
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Periodic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Holomorphic cylinders in `ℝ × V`

Let `α` be a one-form and `ω` a two-form on a manifold `V`. A **cylindrical almost complex
structure** on `ℝ × V` for `(α, ω)` is a family `J x` of complex structures on `ℝ × T_x V`,
independent of the `ℝ`-coordinate, each of which is cylindrical for `α_x` and `ω_x`
(`TauCeti.SmoothForm.IsCylindricalComplexStructure`): it sends `∂_s` to the characteristic vector
field `R` and is compatible with `ω` on `ker α`.

A map `u = (a, f)` of the plane into `ℝ × V` has the differential field
`TauCeti.cylinderMapDeriv I a f`, whose components are the differentials of `a` and of `f`
(`TauCeti.cylinderMapDeriv_eq_mfderiv`). It is a **periodic `C¹ × C²` cylinder over a set `S`** of
values of `s` (`TauCeti.IsContDiffCylinderOn`) when `a` is `C¹`, `f` is `C²` and both are
`1`-periodic in `t` at the points `(s, t)` with `s ∈ S`, and a **holomorphic cylinder over `S`**
(`TauCeti.IsHolomorphicCylinderOn`) when moreover `∂_t u = J ∂_s u` there.

The energy densities of `(a, f)` (`TauCeti.SmoothForm.omegaEnergyDensity`,
`TauCeti.SmoothForm.endEnergyDensity`) are the coefficients of the pullbacks `f^*ω` and
`da ∧ f^*α` (`TauCeti.SmoothForm.omegaEnergyDensity_cylinderMapDeriv_eq_mpullback`,
`TauCeti.SmoothForm.endEnergyDensity_cylinderMapDeriv_eq_mpullback`), so they are continuous on a
cylinder (`TauCeti.SmoothForm.continuousOn_omegaEnergyDensity_cylinderMapDeriv`,
`TauCeti.SmoothForm.continuousOn_endEnergyDensity_cylinderMapDeriv`). So where `f` is `C¹` and
the ω-energy density is nonnegative, the ω-energy over an open set vanishes exactly when the
density vanishes there (`TauCeti.SmoothForm.omegaEnergy_restrict_eq_zero_iff`). By periodicity,
both energies of a cylinder over `ℝ` are the same over every period of `t`
(`TauCeti.IsContDiffCylinderOn.omegaEnergy_restrict_Icc_add`,
`TauCeti.IsContDiffCylinderOn.endEnergy_restrict_Icc_add`).

Where `(a, f)` is holomorphic for a cylindrical `J`, the `ℝ`-component of the Cauchy–Riemann
equation and its value under `α` are `α(∂_s f) = -∂_t a` and `α(∂_t f) = ∂_s a`
(`TauCeti.SmoothForm.apply_mfderiv_real_eq_neg_fderiv`,
`TauCeti.SmoothForm.apply_mfderiv_imag_eq_fderiv`), so the end-energy density is
`(∂_s a)² + (∂_t a)²` (`TauCeti.SmoothForm.endEnergyDensity_cylinderMapDeriv_eq_sq_add_sq`).

The trivial cylinder over a closed orbit of the characteristic vector field is a holomorphic
cylinder over `ℝ` for every cylindrical `J`
(`TauCeti.SmoothForm.isHolomorphicCylinderOn_trivialCylinder`).

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2 and §5.3.
-/

public section

noncomputable section

open MeasureTheory Set Module
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The differential of a map into `ℝ × M` -/

/-- `TauCeti.cylinderMapDeriv I a f` is the manifold derivative of the map `z ↦ (a z, f z)` into
`ℝ × M`, where `a` and `f` are differentiable. -/
theorem cylinderMapDeriv_eq_mfderiv {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z) (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f z) (v : ℝ × ℝ) :
    cylinderMapDeriv I a f z v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) (fun z ↦ (a z, f z)) z v := by
  rw [cylinderMapDeriv_apply, mfderiv_prodMk ha.mdifferentiableAt hf, mfderiv_eq_fderiv]
  -- The right side is `fderiv ℝ a z` conjugated by the identifications
  -- `NormedSpace.fromTangentSpace` of `ℝ × ℝ` and `ℝ` with their tangent spaces, which are the
  -- identity, paired with `mfderiv f z`. It is typed between the `TangentSpace` type synonyms,
  -- where `ContinuousLinearMap.prod_apply` and `cylinderMapDeriv_apply` do not match, so the two
  -- sides agree by `rfl`.
  rfl

/-- The differential field of the cylinder `(s, t) ↦ (c s, γ (c t))` over an integral curve `γ` of
`R` is `TauCeti.trivialCylinderDeriv R γ c`. -/
theorem cylinderMapDeriv_trivialCylinder {R : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ R) (c : ℝ) (z : ℝ × ℝ) :
    cylinderMapDeriv I (fun z ↦ c * z.1) (fun z ↦ γ (c * z.2)) z =
      trivialCylinderDeriv R γ c z := by
  have h := hasMFDerivAt_trivialCylinder hγ c z
  refine LinearMap.ext fun v ↦ ?_
  rw [cylinderMapDeriv_eq_mfderiv (differentiableAt_fst.const_mul c) h.mdifferentiableAt.snd v,
    h.mfderiv]
  -- Both sides apply `trivialCylinderDeriv R γ c z` to `v`, on the left as a map between the
  -- `TangentSpace` type synonyms of `ℝ × ℝ` and `ℝ × TangentSpace I _`, so they agree by `rfl`.
  rfl

/-! ### Cylinders -/

variable (I) in
/-- `u = (a, f)` is a **periodic `C¹ × C²` cylinder over `S`**: at the points `(s, t)` with `s ∈ S`,
the function `a` is `C¹`, the map `f` into `M` is `C²`, and both are `1`-periodic in `t`. So `u` is
a map of `S × S¹` into `ℝ × M`. The regularity is that of a map on a neighbourhood of the points of
`S × ℝ`. -/
structure IsContDiffCylinderOn (a : ℝ × ℝ → ℝ) (f : ℝ × ℝ → M) (S : Set ℝ) : Prop where
  /-- The function `a` is `C¹`. -/
  contDiffAt : ∀ s ∈ S, ∀ t, ContDiffAt ℝ 1 a (s, t)
  /-- The map `f` is `C²`. -/
  contMDiffAt : ∀ s ∈ S, ∀ t, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 f (s, t)
  /-- The function `a` is `1`-periodic in `t`. -/
  periodic_fst : ∀ s ∈ S, ∀ t, a (s, t + 1) = a (s, t)
  /-- The map `f` is `1`-periodic in `t`. -/
  periodic_snd : ∀ s ∈ S, ∀ t, f (s, t + 1) = f (s, t)

/-- A cylinder over `T` restricts to a cylinder over every subset of `T`. -/
theorem IsContDiffCylinderOn.mono {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {S T : Set ℝ}
    (h : IsContDiffCylinderOn I a f T) (hST : S ⊆ T) : IsContDiffCylinderOn I a f S where
  contDiffAt s hs := h.contDiffAt s (hST hs)
  contMDiffAt s hs := h.contMDiffAt s (hST hs)
  periodic_fst s hs := h.periodic_fst s (hST hs)
  periodic_snd s hs := h.periodic_snd s (hST hs)

/-- The `ℝ`-component of a cylinder over the whole line is `C¹`. -/
theorem IsContDiffCylinderOn.contDiff_fst {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}
    (h : IsContDiffCylinderOn I a f univ) : ContDiff ℝ 1 a :=
  contDiff_iff_contDiffAt.2 fun z ↦ h.contDiffAt z.1 (mem_univ _) z.2

/-- The `M`-component of a cylinder over the whole line is `C²`. -/
theorem IsContDiffCylinderOn.contMDiff_snd {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}
    (h : IsContDiffCylinderOn I a f univ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f :=
  fun z ↦ h.contMDiffAt z.1 (mem_univ _) z.2

/-- The `M`-component of a cylinder over the whole line is periodic of period `(0, 1)`. -/
theorem IsContDiffCylinderOn.function_periodic_snd {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}
    (h : IsContDiffCylinderOn I a f univ) : Function.Periodic f (0, 1) := fun z ↦ by
  rw [show z + (0, 1) = (z.1, z.2 + 1) from Prod.ext (add_zero _) rfl]
  exact h.periodic_snd z.1 (mem_univ _) z.2

variable (I) in
/-- `u = (a, f)` is a **holomorphic cylinder over `S`** for a family `J` of complex structures on
the spaces `ℝ × T_x M`: it is a periodic cylinder over `S` with `∂_t u = J ∂_s u` at the points
`(s, t)` with `s ∈ S`. The family `J`, read as an almost complex structure on `ℝ × M`, does not
depend on the `ℝ`-coordinate. -/
structure IsHolomorphicCylinderOn (J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x))
    (a : ℝ × ℝ → ℝ) (f : ℝ × ℝ → M) (S : Set ℝ) : Prop extends IsContDiffCylinderOn I a f S where
  /-- The Cauchy–Riemann equation `∂_t u = J ∂_s u`. -/
  apply_imag : ∀ s ∈ S, ∀ t, cylinderMapDeriv I a f (s, t) stdComplexLineImag =
    J (f (s, t)) (cylinderMapDeriv I a f (s, t) stdComplexLineReal)

/-- A holomorphic cylinder over `T` restricts to one over every subset of `T`. -/
theorem IsHolomorphicCylinderOn.mono {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)}
    {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {S T : Set ℝ}
    (h : IsHolomorphicCylinderOn I J a f T) (hST : S ⊆ T) :
    IsHolomorphicCylinderOn I J a f S where
  toIsContDiffCylinderOn := h.toIsContDiffCylinderOn.mono hST
  apply_imag s hs := h.apply_imag s (hST hs)

namespace SmoothForm

variable [IsManifold I 1 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)}
  {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {S : Set ℝ}

/-! ### Cylindrical almost complex structures -/

variable (α ω J) in
/-- A family `J` of complex structures on the spaces `ℝ × T_x M` is **cylindrical** for a one-form
`α` and a two-form `ω` when each `J x` is cylindrical for the covector `α_x` and the bilinear form
`ω_x` (`Module.Dual.IsCylindricalComplexStructure`). Such a family is an almost complex structure
on `ℝ × M` invariant under translations of the `ℝ` factor. -/
def IsCylindricalComplexStructure : Prop :=
  ∀ x, Module.Dual.IsCylindricalComplexStructure
    (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) (ω.bilinFormAt x) (J x)

theorem isCylindricalComplexStructure_def :
    α.IsCylindricalComplexStructure ω J ↔
      ∀ x, Module.Dual.IsCylindricalComplexStructure
        (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) (ω.bilinFormAt x) (J x) :=
  Iff.rfl

/-- For a cylindrical `J`, `ω(v, J v) > 0` for every nonzero `v` in the kernel of `α`. -/
theorem IsCylindricalComplexStructure.apply_pos (hJ : α.IsCylindricalComplexStructure ω J)
    {x : M} {v : TangentSpace I x} (hv : α.val x ![v] = 0) (hv0 : v ≠ 0) :
    0 < ω.val x ![v, (J x (0, v)).2] := by
  rw [← degreeOneEquiv_coe_apply] at hv
  rw [← SmoothBundleForm.eval₂_apply, ← bilinFormAt_apply]
  exact (hJ x).pos v hv hv0

/-- For a cylindrical `J`, `ω(v, J v) ≥ 0` for every `v` in the kernel of `α`. -/
theorem IsCylindricalComplexStructure.apply_nonneg (hJ : α.IsCylindricalComplexStructure ω J)
    {x : M} {v : TangentSpace I x} (hv : α.val x ![v] = 0) :
    0 ≤ ω.val x ![v, (J x (0, v)).2] := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [← SmoothBundleForm.eval₂_apply, ← bilinFormAt_apply, map_zero, LinearMap.zero_apply]
  · exact (hJ.apply_pos hv hv0).le

/-! ### The densities of a map -/

variable (α a f) in
/-- The end-energy density of `(a, f)` in terms of the partial derivatives of `a` and the pullback
`f^*α`. -/
theorem endEnergyDensity_cylinderMapDeriv_eq_mpullback (z : ℝ × ℝ) :
    α.endEnergyDensity f (cylinderMapDeriv I a f) z =
      fderiv ℝ a z (1, 0) * TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z ![(0, 1)] -
        fderiv ℝ a z (0, 1) * TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z ![(1, 0)] := by
  have h (v : ℝ × ℝ) : TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z ![v] =
      α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v] := TauCeti.mpullback_apply_one f α.val z v
  rw [endEnergyDensity_def, h, h]
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq, cylinderMapDeriv_apply,
    degreeOneEquiv_coe_apply]

variable (ω a f) in
/-- The ω-energy density of `(a, f)` is the coefficient of the pullback `f^*ω`. -/
theorem omegaEnergyDensity_cylinderMapDeriv_eq_mpullback (z : ℝ × ℝ) :
    ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z =
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f ω.val z ![(1, 0), (0, 1)] := by
  simp only [omegaEnergyDensity_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
    cylinderMapDeriv_apply, bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  exact (TauCeti.mpullback_apply_pair f ω.val z (1, 0) (0, 1)).symm

/-- The ω-energy density of `(a, f)` is continuous where `f` is `C¹`. -/
theorem continuousAt_omegaEnergyDensity_cylinderMapDeriv {z : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 f z) :
    ContinuousAt (ω.omegaEnergyDensity f (cylinderMapDeriv I a f)) z := by
  have h := ((ω.isSmoothForm.of_le (m := 0) (by simp)).contDiffAt_mpullback
    (by simpa using hf)).continuousAt
  exact (h.eval_const ![(1, 0), (0, 1)]).congr
    (.of_forall fun z ↦ (omegaEnergyDensity_cylinderMapDeriv_eq_mpullback ω a f z).symm)

/-- The end-energy density of `(a, f)` is continuous where `a` and `f` are `C¹`. -/
theorem continuousAt_endEnergyDensity_cylinderMapDeriv {z : ℝ × ℝ} (ha : ContDiffAt ℝ 1 a z)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 f z) :
    ContinuousAt (α.endEnergyDensity f (cylinderMapDeriv I a f)) z := by
  have h := ((α.isSmoothForm.of_le (m := 0) (by simp)).contDiffAt_mpullback
    (by simpa using hf)).continuousAt
  have h' := ha.continuousAt_fderiv one_ne_zero
  exact (((h'.clm_apply continuousAt_const).mul (h.eval_const ![(0, 1)])).sub
    ((h'.clm_apply continuousAt_const).mul (h.eval_const ![(1, 0)]))).congr
    (.of_forall fun z ↦ (endEnergyDensity_cylinderMapDeriv_eq_mpullback α a f z).symm)

/-- The ω-energy density of a cylinder over `S` is continuous on `S × ℝ`. -/
theorem continuousOn_omegaEnergyDensity_cylinderMapDeriv (h : IsContDiffCylinderOn I a f S) :
    ContinuousOn (ω.omegaEnergyDensity f (cylinderMapDeriv I a f)) (S ×ˢ univ) := fun z hz ↦
  (continuousAt_omegaEnergyDensity_cylinderMapDeriv
    ((h.contMDiffAt z.1 hz.1 z.2).of_le one_le_two)).continuousWithinAt

/-- The end-energy density of a cylinder over `S` is continuous on `S × ℝ`. -/
theorem continuousOn_endEnergyDensity_cylinderMapDeriv (h : IsContDiffCylinderOn I a f S) :
    ContinuousOn (α.endEnergyDensity f (cylinderMapDeriv I a f)) (S ×ˢ univ) := fun z hz ↦
  (continuousAt_endEnergyDensity_cylinderMapDeriv (h.contDiffAt z.1 hz.1 z.2)
    ((h.contMDiffAt z.1 hz.1 z.2).of_le one_le_two)).continuousWithinAt

/-- **Vanishing of the ω-energy.** Over an open set `U` on which `f` is `C¹` and the ω-energy
density of `(a, f)` is nonnegative, the ω-energy vanishes exactly when the density vanishes on
`U`. -/
theorem omegaEnergy_restrict_eq_zero_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f U)
    (hnonneg : ∀ z ∈ U, 0 ≤ ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z) :
    ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict U) = 0 ↔
      ∀ z ∈ U, ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z = 0 := by
  have hc : ContinuousOn
      (fun z ↦ ENNReal.ofReal (ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z)) U :=
    fun z hz ↦ ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (continuousAt_omegaEnergyDensity_cylinderMapDeriv
        (hf.contMDiffAt (hU.mem_nhds hz))).continuousWithinAt
  rw [omegaEnergy_def]
  refine ⟨fun h z hz ↦ ?_, fun h ↦
    setLIntegral_eq_zero hU.measurableSet fun z hz ↦ by simp [h z hz]⟩
  rw [lintegral_eq_zero_iff' (hc.aemeasurable hU.measurableSet)] at h
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  exact (ENNReal.ofReal_eq_zero.1 (Measure.eqOn_open_of_ae_eq h hU hc
    continuous_zero.continuousOn hz)).antisymm (hnonneg z hz)

/-! ### The energies over a period -/

/-- **The ω-energy of a cylinder does not depend on the choice of a period.** -/
theorem _root_.TauCeti.IsContDiffCylinderOn.omegaEnergy_restrict_Icc_add
    (hu : IsContDiffCylinderOn I a f univ) (τ : ℝ) :
    ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict (univ ×ˢ Icc τ (τ + 1))) =
      ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict (univ ×ˢ Icc 0 1)) := by
  rw [omegaEnergy_def, omegaEnergy_def, Measure.volume_eq_prod]
  refine setLIntegral_univ_prod_Icc_add_eq_of_periodic one_pos
    (ENNReal.continuous_ofReal.comp (continuous_omegaEnergyDensity_cylinderMapDeriv ω a
      (hu.contMDiff_snd.of_le one_le_two))).measurable (fun s t ↦ ?_) τ
  have hω := hu.function_periodic_snd.mpullback_apply ω.val ![(1, 0), (0, 1)] (s, t)
  rw [Prod.mk_add_mk, add_zero] at hω
  simp only [Function.comp_apply, omegaEnergyDensity_cylinderMapDeriv_eq_mpullback]
  exact congrArg ENNReal.ofReal hω

/-- **The end energy of a cylinder does not depend on the choice of a period.** -/
theorem _root_.TauCeti.IsContDiffCylinderOn.endEnergy_restrict_Icc_add
    (hu : IsContDiffCylinderOn I a f univ) (τ : ℝ) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc τ (τ + 1))) =
      α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) := by
  rw [endEnergy_def, endEnergy_def, Measure.volume_eq_prod]
  refine biSup_congr fun φ hφ ↦ setLIntegral_univ_prod_Icc_add_eq_of_periodic one_pos
    (ENNReal.continuous_ofReal.comp
      (((mem_endEnergyTestFunctions.1 hφ).1.continuous.comp hu.contDiff_fst.continuous).mul
        (continuous_endEnergyDensity_cylinderMapDeriv α hu.contDiff_fst
          (hu.contMDiff_snd.of_le one_le_two)))).measurable (fun s t ↦ ?_) τ
  have hα (v : ℝ × ℝ) : α.val (f (s, t + 1)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, t + 1) v] =
      α.val (f (s, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, t) v] := by
    have h := hu.function_periodic_snd.apply_mfderiv (α := α.val) v (s, t)
    rwa [Prod.mk_add_mk, add_zero] at h
  simp only [Pi.mul_apply, Function.comp_apply, endEnergyDensity_cylinderMapDeriv, hα,
    fderiv_add_snd_of_periodic_snd (𝕜 := ℝ) (fun s t ↦ hu.periodic_fst s (mem_univ _) t) s t,
    hu.periodic_fst s (mem_univ _) t]

/-! ### The Cauchy–Riemann equations -/

section CauchyRiemann

variable [FiniteDimensional ℝ E] {z : ℝ × ℝ} {J : AlmostComplexStructure (ℝ × TangentSpace I (f z))}

/-- The Cauchy–Riemann equations of a map `(a, f)` which is holomorphic at `z`, for the function
`a`: `α(∂_s f) = -∂_t a`. -/
theorem apply_mfderiv_real_eq_neg_fderiv
    (hc : Module.Dual.IsContact (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      (ω.bilinFormAt (f z)))
    (hJ : Module.Dual.IsCylindricalComplexStructure
      (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) (ω.bilinFormAt (f z)) J)
    (hu : cylinderMapDeriv I a f z stdComplexLineImag =
      J (cylinderMapDeriv I a f z stdComplexLineReal)) :
    α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((1, 0) : ℝ × ℝ)] = -fderiv ℝ a z (0, 1) := by
  have h1 := congrArg Prod.fst hu
  rw [cylinderMapDeriv_apply, cylinderMapDeriv_apply, hJ.fst_apply hc] at h1
  rw [stdComplexLineReal_eq, stdComplexLineImag_eq, degreeOneEquiv_coe_apply] at h1
  exact neg_eq_iff_eq_neg.1 h1.symm

/-- The Cauchy–Riemann equations of a map `(a, f)` which is holomorphic at `z`, for the function
`a`: `α(∂_t f) = ∂_s a`. -/
theorem apply_mfderiv_imag_eq_fderiv
    (hc : Module.Dual.IsContact (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      (ω.bilinFormAt (f z)))
    (hJ : Module.Dual.IsCylindricalComplexStructure
      (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) (ω.bilinFormAt (f z)) J)
    (hu : cylinderMapDeriv I a f z stdComplexLineImag =
      J (cylinderMapDeriv I a f z stdComplexLineReal)) :
    α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((0, 1) : ℝ × ℝ)] = fderiv ℝ a z (1, 0) := by
  have h2 := congrArg (fun x ↦ (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) x.2) hu
  simp only [cylinderMapDeriv_apply, hJ.apply_snd_apply hc] at h2
  rw [stdComplexLineReal_eq, stdComplexLineImag_eq] at h2
  rw [← degreeOneEquiv_coe_apply, h2]

/-- The end-energy density of a map `(a, f)` which is holomorphic at `z` is
`(∂_s a)² + (∂_t a)²`. -/
theorem endEnergyDensity_cylinderMapDeriv_eq_sq_add_sq
    (hc : Module.Dual.IsContact (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      (ω.bilinFormAt (f z)))
    (hJ : Module.Dual.IsCylindricalComplexStructure
      (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) (ω.bilinFormAt (f z)) J)
    (hu : cylinderMapDeriv I a f z stdComplexLineImag =
      J (cylinderMapDeriv I a f z stdComplexLineReal)) :
    α.endEnergyDensity f (cylinderMapDeriv I a f) z =
      fderiv ℝ a z (1, 0) ^ 2 + fderiv ℝ a z (0, 1) ^ 2 := by
  rw [endEnergyDensity_cylinderMapDeriv, apply_mfderiv_real_eq_neg_fderiv hc hJ hu,
    apply_mfderiv_imag_eq_fderiv hc hJ hu]
  ring

end CauchyRiemann

end SmoothForm

/-! ### Trivial cylinders -/

namespace SmoothForm

variable [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)}

/-- **Trivial cylinders are holomorphic.** Let `γ` be a `C²` integral curve of the characteristic
vector field of `(α, ω)` with period `T`. Then `(s, t) ↦ (T s, γ (T t))` is a holomorphic cylinder
over `ℝ` for every cylindrical `J`. -/
theorem isHolomorphicCylinderOn_trivialCylinder (hJ : α.IsCylindricalComplexStructure ω J)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω))
    (hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) {T : ℝ} (hT : Function.Periodic γ T) :
    IsHolomorphicCylinderOn I J (fun z ↦ T * z.1) (fun z ↦ γ (T * z.2)) univ where
  contDiffAt s _ t := by fun_prop
  contMDiffAt s _ t := (hγ2.comp (ContDiff.contMDiff (by fun_prop :
    ContDiff ℝ 2 fun z : ℝ × ℝ ↦ T * z.2))).contMDiffAt
  periodic_fst s _ t := rfl
  periodic_snd s _ t := by simp only [mul_add, mul_one, hT (T * t)]
  apply_imag s _ t := by
    have h1 : ((T, 0) : ℝ × TangentSpace I (γ (T * t))) = T • (1, 0) := by simp
    have hJ' := (isCylindricalComplexStructure_def.1 hJ (γ (T * t))).apply_one_zero
    rw [cylinderMapDeriv_trivialCylinder hγ]
    simp only [ContinuousLinearMap.coe_coe, trivialCylinderDeriv_apply, stdComplexLineReal_eq,
      stdComplexLineImag_eq, mul_one, mul_zero, zero_smul]
    rw [h1, AlmostComplexStructure.apply_smul, hJ', characteristicVectorField_def, Prod.smul_mk,
      smul_zero]

end SmoothForm

end TauCeti
