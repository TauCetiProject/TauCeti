/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Fourier projections along circle orbits

For an action of the circle of period `T`, `TauCeti.orbitFourierProj T k` extracts
the part of a continuous function that transforms by the character `AddCircle.fourier k`.
We use positive time and Haar probability measure. In particular on the translation
circle the character of index `k` survives at index `k`.

The underlying coefficient `TauCeti.orbitFourierCoeff` takes any function on the space
and uses the orbit based at the evaluation point. Translation
of coefficients (`TauCeti.fourierCoeff_comp_add_right`) accounts for changing the
base point, so no choice of orbit representatives or freeness assumption is needed.
On a compact space the projections are contractions for the uniform norm.
-/

public section

noncomputable section

open MeasureTheory
open scoped Topology
open AddCircle (haarAddCircle)

namespace TauCeti

variable {Y : Type*}

/-- A function of mode `k` transforms by the `k`-th character under positive time. -/
def IsCircleMode (T : ℝ) [VAdd (AddCircle T) Y] (k : ℤ) (u : Y → ℂ) : Prop :=
  ∀ (y : Y) (t : AddCircle T), u (t +ᵥ y) = AddCircle.fourier k t * u y

variable {T : ℝ} {k : ℤ}

theorem isCircleMode_iff [VAdd (AddCircle T) Y] {u : Y → ℂ} :
    IsCircleMode T k u ↔
      ∀ (y : Y) (t : AddCircle T), u (t +ᵥ y) = AddCircle.fourier k t * u y :=
  Iff.rfl

section Modes

variable [VAdd (AddCircle T) Y] {u v : Y → ℂ}

theorem IsCircleMode.add (hu : IsCircleMode T k u) (hv : IsCircleMode T k v) :
    IsCircleMode T k (u + v) := by
  intro y t
  rw [Pi.add_apply, hu, hv, Pi.add_apply, mul_add]

theorem IsCircleMode.smul {R : Type*} [SMul R ℂ] [SMulCommClass R ℂ ℂ]
    (hu : IsCircleMode T k u) (c : R) : IsCircleMode T k (c • u) := by
  intro y t
  rw [Pi.smul_apply, hu, Pi.smul_apply, mul_smul_comm]

/-- Multiplication adds the mode indices. -/
theorem IsCircleMode.mul {j : ℤ} (hu : IsCircleMode T k u) (hv : IsCircleMode T j v) :
    IsCircleMode T (k + j) (u * v) := by
  intro y t
  rw [Pi.mul_apply, hu, hv, Pi.mul_apply, AddCircle.fourier_add, mul_mul_mul_comm]

/-- Complex conjugation negates the mode index. -/
theorem IsCircleMode.star (hu : IsCircleMode T k u) : IsCircleMode T (-k) (star u) := by
  intro y t
  rw [Pi.star_apply, hu, star_mul', Pi.star_apply, AddCircle.fourier_neg, Complex.star_def]

end Modes

/-- On the translation circle the index agrees with the index of the character. -/
@[simp]
theorem isCircleMode_fourier (T : ℝ) (k : ℤ) :
    IsCircleMode T k (AddCircle.fourier k (T := T)) :=
  fun y t ↦ fourier_apply_add k t y

/-- The `k`-th Fourier coefficient of the orbit through `y`, with positive time and
Haar probability measure. No topology on `Y` is needed. -/
def orbitFourierCoeff (T : ℝ) [Fact (0 < T)] [VAdd (AddCircle T) Y]
    (k : ℤ) (u : Y → ℂ) (y : Y) : ℂ :=
  AddCircle.fourierCoeff (fun t : AddCircle T ↦ u (t +ᵥ y)) k

section Coefficients

variable [Fact (0 < T)]

section

variable [VAdd (AddCircle T) Y]

theorem orbitFourierCoeff_apply (k : ℤ) (u : Y → ℂ) (y : Y) :
    orbitFourierCoeff T k u y = AddCircle.fourierCoeff (fun t : AddCircle T ↦ u (t +ᵥ y)) k :=
  (rfl)

/-- Projection preserves a pure mode at its own index and kills it at every other index. -/
theorem IsCircleMode.orbitFourierCoeff_eq {u : Y → ℂ} (hu : IsCircleMode T k u) (j : ℤ) :
    orbitFourierCoeff T j u = if j = k then u else 0 := by
  funext y
  rw [orbitFourierCoeff_apply]
  simp_rw [hu y, mul_comm _ (u y)]
  rw [AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier]
  by_cases h : j = k <;> simp [h]

/-- Pullback by an equivariant map commutes with each projection. -/
theorem orbitFourierCoeff_comp {Z : Type*} [VAdd (AddCircle T) Z]
    (k : ℤ) (u : Y → ℂ) (f : Z → Y)
    (hf : ∀ (t : AddCircle T) (z : Z), f (t +ᵥ z) = t +ᵥ f z) :
    orbitFourierCoeff T k (u ∘ f) = orbitFourierCoeff T k u ∘ f := by
  funext z
  simp only [orbitFourierCoeff_apply, Function.comp_apply, hf]

/-- Complex conjugation reverses the mode index. -/
@[simp]
theorem orbitFourierCoeff_star (k : ℤ) (u : Y → ℂ) :
    orbitFourierCoeff T k (star u) = star (orbitFourierCoeff T (-k) u) := by
  funext y
  simp only [orbitFourierCoeff_apply, Pi.star_apply, fourierCoeff_star]

/-- A factor of mode `k` shifts the projection index by `k`. -/
theorem IsCircleMode.orbitFourierCoeff_mul {f : Y → ℂ} (hf : IsCircleMode T k f)
    (j : ℤ) (u : Y → ℂ) :
    orbitFourierCoeff T j (f * u) = f * orbitFourierCoeff T (j - k) u := by
  funext y
  simp only [orbitFourierCoeff_apply, Pi.mul_apply, hf y, AddCircle.fourierCoeff,
    smul_eq_mul, ← integral_const_mul]
  congr 1
  funext t
  rw [neg_sub, sub_eq_add_neg, AddCircle.fourier_add]
  ring

end

variable [AddAction (AddCircle T) Y]

/-- Changing the origin on an orbit multiplies its coefficient by the positive character. -/
@[simp]
theorem isCircleMode_orbitFourierCoeff (k : ℤ) (u : Y → ℂ) :
    IsCircleMode T k (orbitFourierCoeff T k u) := by
  intro y t
  simp only [orbitFourierCoeff_apply, ← add_vadd]
  exact fourierCoeff_comp_add_right (fun s : AddCircle T ↦ u (s +ᵥ y)) t k

/-- A function equals its `k`-th orbit coefficient precisely when it has mode `k`. -/
@[simp]
theorem orbitFourierCoeff_eq_self_iff {u : Y → ℂ} :
    orbitFourierCoeff T k u = u ↔ IsCircleMode T k u :=
  ⟨fun h ↦ h ▸ isCircleMode_orbitFourierCoeff k u, fun h ↦ by
    rw [h.orbitFourierCoeff_eq, ite_eq_left rfl]⟩

/-- The projections are mutually annihilating idempotents. -/
theorem orbitFourierCoeff_orbitFourierCoeff (j k : ℤ) (u : Y → ℂ) :
    orbitFourierCoeff T j (orbitFourierCoeff T k u) =
      if j = k then orbitFourierCoeff T k u else 0 :=
  (isCircleMode_orbitFourierCoeff k u).orbitFourierCoeff_eq j

@[simp]
theorem orbitFourierCoeff_idem (k : ℤ) (u : Y → ℂ) :
    orbitFourierCoeff T k (orbitFourierCoeff T k u) = orbitFourierCoeff T k u :=
  orbitFourierCoeff_eq_self_iff.mpr (isCircleMode_orbitFourierCoeff k u)

/-- Only the constant coefficient can be nonzero at a fixed point. -/
theorem orbitFourierCoeff_apply_of_mem_fixedPoints (k : ℤ) (u : Y → ℂ) {y : Y}
    (hy : y ∈ AddAction.fixedPoints (AddCircle T) Y) :
    orbitFourierCoeff T k u y = if k = 0 then u y else 0 := by
  rw [orbitFourierCoeff_apply]
  simp_rw [AddAction.mem_fixedPoints.mp hy]
  rw [AddCircle.fourierCoeff_const, Pi.single_apply]

end Coefficients

variable [TopologicalSpace Y]

/-- The continuous complex-linear projection onto mode `k`. For the compact-open
topology, control on the union of the orbits through a compact set suffices. -/
def orbitFourierProj (T : ℝ) [Fact (0 < T)] [AddAction (AddCircle T) Y]
    [ContinuousVAdd (AddCircle T) Y] (k : ℤ) : C(Y, ℂ) →L[ℂ] C(Y, ℂ) :=
  let P : C(Y, ℂ) →ₗ[ℂ] C(Y, ℂ) := {
    toFun u := ⟨orbitFourierCoeff T k u, by
      apply continuous_parametric_integral_of_compactSpace haarAddCircle
        (f := fun y t ↦ AddCircle.fourier (-k) t • u (t +ᵥ y))
      unfold Function.uncurry
      fun_prop⟩
    map_add' u v := by
      ext y
      exact congrFun (AddCircle.fourierCoeff_add
        (f := fun t : AddCircle T ↦ u (t +ᵥ y)) (g := fun t ↦ v (t +ᵥ y))
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))) k
    map_smul' c u := by
      ext y
      exact AddCircle.fourierCoeff_const_smul (fun t : AddCircle T ↦ u (t +ᵥ y)) c k }
  { P with
    cont := by
      apply continuous_of_continuousAt_zero P
      rw [ContinuousAt, map_zero, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K hK
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      have h := (isCompact_univ.prod hK).image
        (f := fun p : AddCircle T × Y ↦ p.1 +ᵥ p.2) (by fun_prop)
      have hlim := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
        (Filter.tendsto_id (x := 𝓝 (0 : C(Y, ℂ)))) _ h
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε / 2) (half_pos hε)] with u hu
      intro y hy
      rw [zero_apply, dist_zero_left]
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      have hP : P u y = AddCircle.fourierCoeff (fun t : AddCircle T ↦ u (t +ᵥ y)) k := rfl
      rw [hP, fourierCoeff_eq_fourierCoeffOn 0]
      refine norm_fourierCoeffOn_le _ (fun t _ ↦ ?_) k
      simpa using (hu _ ⟨((t : AddCircle T), y), ⟨Set.mem_univ _, hy⟩, rfl⟩).le }

variable [Fact (0 < T)] [AddAction (AddCircle T) Y] [ContinuousVAdd (AddCircle T) Y]

@[simp]
theorem orbitFourierProj_apply (k : ℤ) (u : C(Y, ℂ)) (y : Y) :
    orbitFourierProj T k u y = AddCircle.fourierCoeff (fun t : AddCircle T ↦ u (t +ᵥ y)) k :=
  (rfl)

/-- The underlying function of the continuous projection is the orbit coefficient. -/
theorem coe_orbitFourierProj (k : ℤ) (u : C(Y, ℂ)) :
    ⇑(orbitFourierProj T k u) = orbitFourierCoeff T k u :=
  (rfl)

/-- Changing the origin on an orbit multiplies its coefficient by the positive character. -/
@[simp]
theorem isCircleMode_orbitFourierProj (k : ℤ) (u : C(Y, ℂ)) :
    IsCircleMode T k (orbitFourierProj T k u) := by
  rw [coe_orbitFourierProj]
  exact isCircleMode_orbitFourierCoeff k u

/-- Projection preserves a pure mode at its own index and kills it at every other index. -/
theorem IsCircleMode.orbitFourierProj_eq {u : C(Y, ℂ)} (hu : IsCircleMode T k u) (j : ℤ) :
    orbitFourierProj T j u = if j = k then u else 0 := by
  apply ContinuousMap.coe_injective
  rw [coe_orbitFourierProj, hu.orbitFourierCoeff_eq, apply_ite DFunLike.coe, FunLike.coe_zero]

/-- The fixed functions of a projection are exactly the functions of that mode. -/
@[simp]
theorem orbitFourierProj_eq_self_iff {u : C(Y, ℂ)} :
    orbitFourierProj T k u = u ↔ IsCircleMode T k u := by
  rw [← ContinuousMap.coe_injective.eq_iff, coe_orbitFourierProj, orbitFourierCoeff_eq_self_iff]

/-- The range of the projection is the space of continuous functions of mode `k`. -/
@[simp high] -- Apply before LinearMap.mem_range' expands membership in an arbitrary range.
theorem mem_range_orbitFourierProj_iff {u : C(Y, ℂ)} :
    u ∈ LinearMap.range (orbitFourierProj T k).toLinearMap ↔ IsCircleMode T k u := by
  constructor
  · rintro ⟨v, rfl⟩
    exact isCircleMode_orbitFourierProj k v
  · exact fun h ↦ ⟨u, orbitFourierProj_eq_self_iff.mpr h⟩

/-- The projections are mutually annihilating idempotents. -/
theorem orbitFourierProj_orbitFourierProj (j k : ℤ) (u : C(Y, ℂ)) :
    orbitFourierProj T j (orbitFourierProj T k u) = if j = k then orbitFourierProj T k u else 0 :=
  (isCircleMode_orbitFourierProj k u).orbitFourierProj_eq j

@[simp]
theorem orbitFourierProj_idem (k : ℤ) (u : C(Y, ℂ)) :
    orbitFourierProj T k (orbitFourierProj T k u) = orbitFourierProj T k u :=
  orbitFourierProj_eq_self_iff.mpr (isCircleMode_orbitFourierProj k u)

/-- Only the constant coefficient can be nonzero at a fixed point. -/
theorem orbitFourierProj_apply_of_mem_fixedPoints (k : ℤ) (u : C(Y, ℂ)) {y : Y}
    (hy : y ∈ AddAction.fixedPoints (AddCircle T) Y) :
    orbitFourierProj T k u y = if k = 0 then u y else 0 := by
  rw [coe_orbitFourierProj]
  exact orbitFourierCoeff_apply_of_mem_fixedPoints k u hy

/-- Pullback by a continuous equivariant map commutes with each projection. -/
theorem orbitFourierProj_comp {Z : Type*} [TopologicalSpace Z] [AddAction (AddCircle T) Z]
    [ContinuousVAdd (AddCircle T) Z] (k : ℤ) (u : C(Y, ℂ)) (f : C(Z, Y))
    (hf : ∀ (t : AddCircle T) (z : Z), f (t +ᵥ z) = t +ᵥ f z) :
    orbitFourierProj T k (u.comp f) = (orbitFourierProj T k u).comp f := by
  apply ContinuousMap.coe_injective
  simp only [coe_orbitFourierProj, ContinuousMap.coe_comp, orbitFourierCoeff_comp k u f hf]

/-- Complex conjugation reverses the mode index. -/
@[simp]
theorem orbitFourierProj_star (k : ℤ) (u : C(Y, ℂ)) :
    orbitFourierProj T k (star u) = star (orbitFourierProj T (-k) u) := by
  apply ContinuousMap.coe_injective
  simp only [coe_orbitFourierProj, ContinuousMap.coe_star, orbitFourierCoeff_star]

/-- A factor of mode `k` shifts the projection index by `k`. -/
theorem IsCircleMode.orbitFourierProj_mul {f : C(Y, ℂ)} (hf : IsCircleMode T k f)
    (j : ℤ) (u : C(Y, ℂ)) :
    orbitFourierProj T j (f * u) = f * orbitFourierProj T (j - k) u := by
  apply ContinuousMap.coe_injective
  simp only [coe_orbitFourierProj, FunLike.coe_mul, hf.orbitFourierCoeff_mul]

/-- Continuous functions are determined by their projections, even on noncompact spaces. -/
theorem eq_of_forall_orbitFourierProj_eq {u v : C(Y, ℂ)}
    (h : ∀ k, orbitFourierProj T k u = orbitFourierProj T k v) : u = v := by
  ext y
  let g : C(AddCircle T, ℂ) := ⟨fun t ↦ (u - v) (t +ᵥ y), by fun_prop⟩
  have hg : g = 0 := g.eq_zero_iff_forall_fourierCoeff_eq_zero.mpr fun k ↦ by
    have he := ContinuousMap.congr_fun (map_sub (orbitFourierProj T k) u v) y
    rw [h k, sub_self, zero_apply, orbitFourierProj_apply] at he
    exact he
  simpa [g, sub_eq_zero] using ContinuousMap.congr_fun hg 0

/-- A series of modes converging in the compact-open topology has unique summands. -/
theorem _root_.HasSum.orbitFourierProj_eq {u : C(Y, ℂ)} {F : ℤ → C(Y, ℂ)}
    (h : HasSum F u) (hF : ∀ k, IsCircleMode T k (F k)) (j : ℤ) :
    orbitFourierProj T j u = F j := by
  have hs := (orbitFourierProj T j).hasSum h
  simp only [fun k ↦ (hF k).orbitFourierProj_eq j] at hs
  simpa only [tsum_ite_eq'] using hs.tsum_eq.symm

section Compact

variable [CompactSpace Y]

/-- Averaging against a character does not increase the uniform norm, even at index zero. -/
theorem norm_orbitFourierProj_le (k : ℤ) (u : C(Y, ℂ)) :
    ‖orbitFourierProj T k u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y ↦ ?_
  rw [orbitFourierProj_apply, fourierCoeff_eq_fourierCoeffOn 0]
  exact norm_fourierCoeffOn_le _ (fun _ _ ↦ u.norm_coe_le_norm _) k

/-- Each orbit Fourier projection has operator norm at most one. -/
theorem opNorm_orbitFourierProj_le (k : ℤ) :
    ‖orbitFourierProj (Y := Y) T k‖ ≤ 1 :=
  (orbitFourierProj (Y := Y) T k).opNorm_le_bound zero_le_one fun u ↦ by
    rw [one_mul]
    exact norm_orbitFourierProj_le k u

end Compact

end TauCeti
