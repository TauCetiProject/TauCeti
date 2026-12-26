/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.FractionalIdeal.Norm
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The generalised index of a finite adele of a number field

For a number field `K` with finite adeles `𝔸_f` and integral finite adeles `Ô`, the *generalised
index* `[a]` of a finite adele `a` is the absolute norm of its fractional ideal when `a` is a unit,
and `0` otherwise (`NumberField.FiniteAdeleRing.genIndex`). It is multiplicative, it is
`|N_{K/ℚ} x|` on the diagonal image of `x ∈ K`, on a finite idele `t` it is the inverse
`‖t‖⁻¹ = (∏ᶠ v, ‖t_v‖)⁻¹` of its norm, the product of the norms of the components, and for an
integral adele `g` that is a unit of `𝔸_f` it is the index `[Ô : gÔ]`. It is invariant under ring
automorphisms of `𝔸_f` that preserve `Ô`, and the determinant of a square matrix over `Ô` that is
invertible over `Ô` has index `1`.

## Main declarations

* `NumberField.FiniteAdeleRing.genIndex`: the generalised index `𝔸_f →*₀ ℚ`.
* `NumberField.FiniteAdeleRing.genIndex_units_eq_inv_norm`: `[t] = ‖t‖⁻¹` for a finite idele `t`.
* `NumberField.FiniteAdeleRing.absNorm_toFractionalIdeal_eq_inv_finprod_norm`: the fractional ideal
  of a finite idele `t` has absolute norm `(∏ᶠ v, ‖t_v‖)⁻¹`.
* `NumberField.FiniteAdeleRing.mem_finiteAdelicIdeal_iff_forall_norm_le`: a finite adele `x` lies in
  the adelic extension of the fractional ideal of `t` exactly when `‖x_v‖ ≤ ‖t_v‖` at every finite
  place `v`.
* `NumberField.FiniteAdeleRing.mem_toFractionalIdeal_iff_forall_norm_le`: `a` lies in the
  fractional ideal of `t` exactly when `‖a‖_v ≤ ‖t_v‖` at every finite place `v`.
* `NumberField.FiniteAdeleRing.exists_units_forall_norm_apply_eq`: a finite idele with prescribed
  norms of its components.
* `NumberField.FiniteAdeleRing.exists_forall_norm_sub_le`,
  `NumberField.FiniteAdeleRing.forall_norm_sub_le_iff_sub_mem`: the elements `a` of `K` with
  `‖a - c_v‖_v ≤ ‖t_v‖` at every finite place, for a finite adele `c` and a finite idele `t`, form a
  nonempty coset of the fractional ideal of `t`.
* `NumberField.FiniteAdeleRing.genIndex_unitsOfAdicCompletion`: the generalised index of a finite
  idele that is `1` away from one place.
* `TauCeti.GlobalNumberFields.coe_ideleClassNorm_ofFiniteIdele`: the idele class with finite part
  `t` and infinite part `1` has norm `[t]⁻¹`.
* `NumberField.FiniteAdeleRing.genIndex_algebraMap`: `[x] = |N_{K/ℚ} x|` for `x ∈ K`.
* `NumberField.FiniteAdeleRing.genIndex_eq_cardQuot`: `[g] = [Ô : gÔ]`.
* `NumberField.FiniteAdeleRing.cardQuot_span_singleton_ne_zero`: `[Ô : gÔ] ≠ 0` for `g` a unit
  of `𝔸_f`.
* `NumberField.FiniteAdeleRing.absNorm_le_genIndex_of_mem_completedIdeal`: `N(I) ≤ [a]` when
  `a ∈ IÔ` and `a` is a unit of `𝔸_f`.
* `NumberField.FiniteAdeleRing.genIndex_map`: invariance under automorphisms preserving `Ô`.
* `NumberField.FiniteAdeleRing.genIndex_det_map_eq_one`: `[det U] = 1` for `U ∈ GL_r(Ô)`.
* `NumberField.FiniteAdeleRing.genIndex_det_eq_one_of_mul_eq_one`: the same for a matrix over
  `𝔸_f` with entries in `Ô` and a right inverse with entries in `Ô`.
* `NumberField.FiniteAdeleRing.genIndex_det_map_val_eq_one`: the same for the image in
  `GL_r(𝔸_f)` of `k ∈ GL_r(Ô)`.

## Attribution

The generalised index is `New.genIndex` in the file `src/Lib/General/Measure/HaarModulus.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where
it is defined as the inverse of the factor by which multiplication scales a Haar measure. Its
properties `genIndex_eq_cardQuot`, `genIndex_det_map_eq_one` and `genIndex_map` are adapted from
`New.genIndex_eq_card`, `New.genIndex_det_eq_one` and `New.genIndex_star` in the same file; here
they come from the fractional ideal of a finite idele instead.
`genIndex_units_eq_inv_norm` is adapted from
https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213.
`exists_forall_norm_sub_le` and `forall_norm_sub_le_iff_sub_mem` are the treatment of the finite
places in the proof of Lemma 16.3 (pp. 78–79) of OpenAI, *Arithmetic tensor geometry*, December 11,
2026 edition; not peer reviewed.
-/

public section
noncomputable section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
variable (K) in
/-- The **generalised index** `[a]` of a finite adele `a` of a number field: the absolute norm of
the fractional ideal of `a` if `a` is a unit, and `0` otherwise. -/
def genIndex : 𝔸ᶠ[K] →*₀ ℚ where
  toFun a := if h : IsUnit a then
    FractionalIdeal.absNorm ((toFractionalIdeal h.unit : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) else 0
  map_zero' := dite_eq_right not_isUnit_zero
  map_one' := by
    rw [dite_eq_left isUnit_one, IsUnit.unit_one, map_one, Units.val_one,
      map_one]
  map_mul' a b := by
    by_cases ha : IsUnit a
    · by_cases hb : IsUnit b
      · rw [dite_eq_left (ha.mul hb), dite_eq_left ha, dite_eq_left hb, ← map_mul,
          ← Units.val_mul, ← map_mul, IsUnit.unit_mul]
      · rw [dite_eq_right (fun h ↦ hb (isUnit_of_mul_isUnit_right h)), dite_eq_right hb, mul_zero]
    · rw [dite_eq_right (fun h ↦ ha (isUnit_of_mul_isUnit_left h)), dite_eq_right ha, zero_mul]

/-- The generalised index of a finite idele is the absolute norm of its fractional ideal. -/
@[simp]
theorem genIndex_units (t : 𝔸ᶠ[K]ˣ) :
    genIndex K t = FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) := by
  simp only [genIndex, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, dite_eq_left t.isUnit,
    IsUnit.unit_of_val_units]

/-- The generalised index of the finite idele with component `u` at `v` and `1` elsewhere is the
power of the norm of `v` given by the order of `u`. -/
theorem genIndex_unitsOfAdicCompletion (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    genIndex K (unitsOfAdicCompletion K v u) =
      (v.asIdeal.absNorm : ℚ) ^ (-WithZero.log (Valued.v (u : v.adicCompletion K))) := by
  rw [genIndex_units, toFractionalIdeal_unitsOfAdicCompletion, Units.val_zpow_eq_zpow_val,
    map_zpow₀, HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.coeIdeal_absNorm]

/-- The generalised index of a finite idele `t` is the inverse of its norm,
`[t] = ‖t‖⁻¹ = (∏ᶠ v, ‖t_v‖)⁻¹`. -/
theorem genIndex_units_eq_inv_norm (t : 𝔸ᶠ[K]ˣ) :
    (genIndex K t : ℝ) = ‖(t : 𝔸ᶠ[K])‖⁻¹ := by
  have hnorm (v : HeightOneSpectrum (𝓞 K)) :
      ‖(t : 𝔸ᶠ[K]) v‖ = ((Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) ^ adicOrd t v)⁻¹ := by
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v (coe_units_apply_ne_zero t v),
      adicOrd_def, zpow_neg, inv_inv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [FiniteAdeleRing.norm_eq_finprod_of_unit, genIndex_units,
    ← FractionalIdeal.finprod_zpow_count_units_eq_absNorm (toFractionalIdeal t),
    ← Rat.coe_castHom,
    map_finprod (Rat.castHom ℝ) (FractionalIdeal.hasFiniteMulSupport_zpow_count _ _),
    finprod_congr hnorm, finprod_inv_distrib, inv_inv]
  simp

/-- The absolute norm of the fractional ideal of a finite idele `t` is `(∏ᶠ v, ‖t_v‖)⁻¹`. -/
theorem absNorm_toFractionalIdeal_eq_inv_finprod_norm (t : 𝔸ᶠ[K]ˣ) :
    (FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (∏ᶠ v, ‖(t : 𝔸ᶠ[K]) v‖)⁻¹ := by
  rw [← genIndex_units, genIndex_units_eq_inv_norm, norm_eq_finprod_of_unit]

/-- **Membership in the adelic ideal of a finite idele, through norms.** A finite adele `x` lies in
the finite adelic extension of the fractional ideal of the finite idele `t` exactly when
`‖x_v‖ ≤ ‖t_v‖` at every finite place `v`. -/
theorem mem_finiteAdelicIdeal_iff_forall_norm_le (t : 𝔸ᶠ[K]ˣ) {x : 𝔸ᶠ[K]} :
    x ∈ finiteAdelicIdeal (toFractionalIdeal t) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), ‖x v‖ ≤ ‖(t : 𝔸ᶠ[K]) v‖ := by
  rw [mem_finiteAdelicIdeal_iff t rfl, mem_integralAdeles]
  refine forall_congr' fun v ↦ ?_
  have ht : 0 < ‖(t : 𝔸ᶠ[K]) v‖ := norm_pos_iff.2 (coe_units_apply_ne_zero t v)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff,
    IsDedekindDomain.FiniteAdeleRing.mul_apply, coe_units_inv_apply, norm_mul, norm_inv,
    inv_mul_le_iff₀ ht, mul_one]

/-- **Membership in the fractional ideal of a finite idele, through norms.** An element `a` of `K`
lies in the fractional ideal of the finite idele `t` exactly when `‖a‖_v ≤ ‖t_v‖` in the
completion at every finite place `v`. -/
theorem mem_toFractionalIdeal_iff_forall_norm_le (t : 𝔸ᶠ[K]ˣ) {a : K} :
    a ∈ (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), ‖(a : v.adicCompletion K)‖ ≤ ‖(t : 𝔸ᶠ[K]) v‖ := by
  simp_rw [← algebraMap_mem_finiteAdelicIdeal_iff, mem_finiteAdelicIdeal_iff_forall_norm_le,
    algebraMap_apply]

/-- **The finite balls of a finite adele meet `K`.** For a finite adele `c` and a finite idele `t`,
some `y ∈ K` has `‖y - c_v‖_v ≤ ‖t_v‖` at every finite place `v`: `K` is dense in the finite
adeles (`IsDedekindDomain.FiniteAdeleRing.exists_sub_algebraMap_mem_finiteAdelicIdeal`). -/
theorem exists_forall_norm_sub_le (c : 𝔸ᶠ[K]) (t : 𝔸ᶠ[K]ˣ) :
    ∃ y : K, ∀ v : HeightOneSpectrum (𝓞 K),
      ‖(y : v.adicCompletion K) - c v‖ ≤ ‖(t : 𝔸ᶠ[K]) v‖ := by
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_finiteAdelicIdeal (toFractionalIdeal t) c
  refine ⟨y, fun v ↦ ?_⟩
  simpa only [IsDedekindDomain.FiniteAdeleRing.sub_apply, algebraMap_apply, norm_sub_rev] using
    (mem_finiteAdelicIdeal_iff_forall_norm_le t).mp hy v

/-- **The finite balls of a finite adele cut out a coset.** Let `c` be a finite adele, `t` a
finite idele and `y₀ ∈ K` with `‖y₀ - c_v‖_v ≤ ‖t_v‖` at every finite place `v`. Then `a ∈ K` has
`‖a - c_v‖_v ≤ ‖t_v‖` at every finite place exactly when `a - y₀` lies in the fractional ideal of
`t`, by the ultrametric inequality. -/
theorem forall_norm_sub_le_iff_sub_mem {c : 𝔸ᶠ[K]} {t : 𝔸ᶠ[K]ˣ} {y₀ : K}
    (hy₀ : ∀ v : HeightOneSpectrum (𝓞 K), ‖(y₀ : v.adicCompletion K) - c v‖ ≤ ‖(t : 𝔸ᶠ[K]) v‖)
    {a : K} :
    (∀ v : HeightOneSpectrum (𝓞 K), ‖(a : v.adicCompletion K) - c v‖ ≤ ‖(t : 𝔸ᶠ[K]) v‖) ↔
      a - y₀ ∈ (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [mem_toFractionalIdeal_iff_forall_norm_le]
  refine forall_congr' fun v ↦ ?_
  have hcoe (b : K) : algebraMap K (v.adicCompletion K) b = b := by
    simp [HeightOneSpectrum.algebraMap_adicCompletion]
  have hsub : ((a - y₀ : K) : v.adicCompletion K) = (a : v.adicCompletion K) - y₀ := by
    rw [← hcoe, map_sub, hcoe, hcoe]
  rw [hsub]
  simpa only [Metric.mem_closedBall, dist_eq_norm] using Set.ext_iff.mp
    (IsUltrametricDist.closedBall_eq_of_mem (mem_closedBall_iff_norm.mpr (hy₀ v)))
    (a : v.adicCompletion K)

/-- **Finite ideles of prescribed norms.** If `R v` is the norm of a nonzero element of the
completion at every finite place `v`, and `R v = 1` at all but finitely many `v`, then some finite
idele `t` has `‖t_v‖ = R v` at every finite place. -/
theorem exists_units_forall_norm_apply_eq {R : HeightOneSpectrum (𝓞 K) → ℝ}
    (hR : ∀ v, ∃ y : v.adicCompletion K, y ≠ 0 ∧ ‖y‖ = R v)
    (hcof : ∀ᶠ v in Filter.cofinite, R v = 1) :
    ∃ t : 𝔸ᶠ[K]ˣ, ∀ v, ‖(t : 𝔸ᶠ[K]) v‖ = R v := by
  classical
  choose y hy0 hy using hR
  refine ⟨∏ v ∈ (Filter.eventually_cofinite.mp hcof).toFinset,
    unitsOfAdicCompletion K v (Units.mk0 (y v) (hy0 v)), fun v ↦ ?_⟩
  rw [← coe_unitsProj_apply, unitsProj_prod_unitsOfAdicCompletion]
  split_ifs with hv
  · exact hy v
  · simpa [eq_comm] using (Set.Finite.mem_toFinset _).not.mp hv

/-- The generalised index of a finite adele that is not a unit is `0`. -/
theorem genIndex_of_not_isUnit {a : 𝔸ᶠ[K]} (ha : ¬ IsUnit a) : genIndex K a = 0 := by
  simp only [genIndex, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, dite_eq_right ha]

/-- The generalised index of a finite idele is positive. -/
theorem genIndex_units_pos (t : 𝔸ᶠ[K]ˣ) : 0 < genIndex K t := by
  rw [genIndex_units]
  refine (FractionalIdeal.absNorm_nonneg _).lt_of_ne' fun h ↦ ?_
  exact (toFractionalIdeal t).ne_zero (FractionalIdeal.absNorm_eq_zero_iff.1 h)

/-- The generalised index is nonnegative. -/
theorem genIndex_nonneg (a : 𝔸ᶠ[K]) : 0 ≤ genIndex K a := by
  by_cases ha : IsUnit a
  · exact (genIndex_units_pos ha.unit).le
  · exact (genIndex_of_not_isUnit ha).ge

/-- The generalised index of a finite adele vanishes exactly when it is not a unit. -/
theorem genIndex_eq_zero_iff {a : 𝔸ᶠ[K]} : genIndex K a = 0 ↔ ¬ IsUnit a :=
  ⟨fun h ha ↦ (genIndex_units_pos ha.unit).ne' h, genIndex_of_not_isUnit⟩

/-- The generalised index of the diagonal image of `x ∈ K` is `|N_{K/ℚ} x|`. -/
@[simp]
theorem genIndex_algebraMap (x : K) : genIndex K (algebraMap K 𝔸ᶠ[K] x) = |Algebra.norm ℚ x| := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have h := genIndex_units (unitEmbedding (𝓞 K) K (Units.mk0 x hx))
  rw [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal, Units.val_mk0,
    FractionalIdeal.absNorm_span_singleton] at h
  exact h

/-- Let `g` be an integral finite adele that is a unit of the finite adeles. Its generalised index
is the index `[Ô : gÔ]` of the ideal it generates in the integral finite adeles `Ô`. -/
theorem genIndex_eq_cardQuot {g : integralAdeles (𝓞 K) K} (hg : IsUnit (g : 𝔸ᶠ[K])) :
    genIndex K g = (Ideal.span {g}).cardQuot := by
  obtain ⟨N, hN⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1
    ((toFractionalIdeal_le_one_iff hg.unit).2 g.property)
  have hN0 : N ≠ ⊥ := by
    rintro rfl
    exact (toFractionalIdeal hg.unit).ne_zero (by rw [← hN, FractionalIdeal.coeIdeal_bot])
  have ht : toFractionalIdeal hg.unit =
      FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩ :=
    Units.ext (by rw [FractionalIdeal.coe_mk0, hN])
  have h_span : Ideal.span {g} = completedIdeal K N := by
    rw [completedIdeal_eq_span_singleton hN0 ht]
    exact congrArg (fun y ↦ Ideal.span {y}) (Subtype.ext hg.unit_spec.symm)
  calc genIndex K g
    _ = FractionalIdeal.absNorm (N : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [hN, ← genIndex_units, IsUnit.unit_spec]
    _ = Nat.card (𝓞 K ⧸ N) := by
      rw [FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = (Ideal.span {g}).cardQuot := by
      rw [h_span, cardQuot_completedIdeal K hN0, Submodule.cardQuot_apply]

/-- An integral finite adele `g` that is a unit of `𝔸_f` generates an ideal of finite index in
`Ô`: the index is the generalised index of `g` (`genIndex_eq_cardQuot`), which is not zero. -/
theorem cardQuot_span_singleton_ne_zero {g : integralAdeles (𝓞 K) K} (hg : IsUnit (g : 𝔸ᶠ[K])) :
    (Ideal.span {g}).cardQuot ≠ 0 := by
  have h := genIndex_eq_zero_iff.not.2 (not_not.2 hg)
  rw [genIndex_eq_cardQuot hg] at h
  exact_mod_cast h

/-- If an integral finite idele belongs to a completed ideal, its index is at least the
absolute norm of that ideal. -/
theorem absNorm_le_genIndex_of_mem_completedIdeal {I : Ideal (𝓞 K)}
    {a : integralAdeles (𝓞 K) K} (ha : IsUnit (a : 𝔸ᶠ[K])) (h : a ∈ completedIdeal K I) :
    (Ideal.absNorm I : ℚ) ≤ genIndex K a := by
  by_cases hI : I = ⊥
  · simpa [hI] using genIndex_nonneg (a : 𝔸ᶠ[K])
  have hle : Ideal.span {a} ≤ completedIdeal K I := (Ideal.span_singleton_le_iff_mem _).mpr h
  have hdvd : (completedIdeal K I).cardQuot ∣ (Ideal.span {a}).cardQuot := by
    rw [Submodule.cardQuot, Submodule.cardQuot]
    exact AddSubgroup.index_dvd_of_le ((Submodule.toAddSubgroup_le _ _).mpr hle)
  rw [genIndex_eq_cardQuot ha, Ideal.absNorm_apply, ← cardQuot_completedIdeal K hI]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (cardQuot_span_singleton_ne_zero ha)) hdvd

/-- The generalised index is invariant under a ring automorphism `σ` of the finite adeles that
preserves the integral finite adeles. -/
theorem genIndex_map (σ : 𝔸ᶠ[K] ≃+* 𝔸ᶠ[K])
    (hσ : ∀ x, σ x ∈ integralAdeles (𝓞 K) K ↔ x ∈ integralAdeles (𝓞 K) K) (a : 𝔸ᶠ[K]) :
    genIndex K (σ a) = genIndex K a := by
  by_cases ha : IsUnit a
  swap
  · rw [genIndex_of_not_isUnit ha, genIndex_of_not_isUnit (by rwa [isUnit_map_iff])]
  -- Reduce to an integral multiple `m a`, on which the index is that of an ideal of `Ô`.
  obtain ⟨m, hm, hma⟩ := exists_natCast_mul_mem_integralAdeles a
  have hm' : IsUnit (m : 𝔸ᶠ[K]) := by
    simpa using (Nat.cast_ne_zero.2 hm : (m : K) ≠ 0).isUnit.map (algebraMap K 𝔸ᶠ[K])
  let τ := σ.restrict (integralAdeles (𝓞 K) K) (integralAdeles (𝓞 K) K) fun x ↦ (hσ x).symm
  have h_int : genIndex K (σ ((m : 𝔸ᶠ[K]) * a)) = genIndex K ((m : 𝔸ᶠ[K]) * a) := by
    have h₁ := genIndex_eq_cardQuot (g := τ ⟨_, hma⟩) ((isUnit_map_iff σ _).2 (hm'.mul ha))
    have h₂ := genIndex_eq_cardQuot (g := ⟨_, hma⟩) (hm'.mul ha)
    rw [← Set.image_singleton, ← RingHom.coe_coe τ, ← Ideal.map_span,
      Ideal.cardQuot_map_of_ringEquiv] at h₁
    exact h₁.trans h₂.symm
  rw [map_mul, map_natCast, map_mul, map_mul] at h_int
  exact mul_left_cancel₀ ((genIndex_units_pos hm'.unit).ne') h_int

/-- A square matrix `U` over the integral finite adeles with a right inverse over the integral
finite adeles has a determinant of generalised index `1`. -/
theorem genIndex_det_map_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n (integralAdeles (𝓞 K) K)} (h : U * V = 1) :
    genIndex K (U.map (algebraMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K])).det = 1 := by
  have h_unit : IsUnit U.det := .of_mul_eq_one V.det (by rw [← Matrix.det_mul, h, Matrix.det_one])
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Subalgebra.algebraMap_apply,
    genIndex_eq_cardQuot (h_unit.map (algebraMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K])),
    Ideal.span_singleton_eq_top.2 h_unit, Submodule.cardQuot_top, Nat.cast_one]

/-- A square matrix `M` over `𝔸_f` with entries in `Ô` and a right inverse with entries in `Ô` has
a determinant of generalised index `1`: `genIndex_det_map_eq_one` in `𝔸_f` coordinates. -/
theorem genIndex_det_eq_one_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M M' : Matrix n n 𝔸ᶠ[K]} (hM : ∀ i j, M i j ∈ integralAdeles (𝓞 K) K)
    (hM' : ∀ i j, M' i j ∈ integralAdeles (𝓞 K) K) (h : M * M' = 1) : genIndex K M.det = 1 := by
  obtain ⟨U, rfl⟩ := Subalgebra.exists_map_algebraMap_eq hM
  obtain ⟨V, rfl⟩ := Subalgebra.exists_map_algebraMap_eq hM'
  refine genIndex_det_map_eq_one (V := V) (Matrix.map_injective
    (FaithfulSMul.algebraMap_injective (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]) ?_)
  dsimp only
  rw [Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The image in `GL_n(𝔸_f)` of a matrix `k ∈ GL_n(Ô)` has a determinant of generalised index `1`.
-/
theorem genIndex_det_map_val_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (k : GL n (integralAdeles (𝓞 K) K)) :
    genIndex K (Matrix.GeneralLinearGroup.map (integralAdeles (𝓞 K) K).val.toRingHom k :
      Matrix n n 𝔸ᶠ[K]).det = 1 :=
  genIndex_det_eq_one_of_mul_eq_one
    (M' := Matrix.GeneralLinearGroup.map (integralAdeles (𝓞 K) K).val.toRingHom k⁻¹)
    (Subalgebra.mem_matrix.1 (Matrix.GeneralLinearGroup.coe_map_val_mem_matrix _))
    (Subalgebra.mem_matrix.1 (Matrix.GeneralLinearGroup.coe_map_val_mem_matrix _))
    (by rw [← Units.val_mul, Matrix.GeneralLinearGroup.map_mul_map_inv, Units.val_one])

end NumberField.FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

open IsDedekindDomain NumberField NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of the idele class with finite part `x` and infinite part `1` is `[x]⁻¹`, where
`[x] = |x|⁻¹` is the generalised index of `x`. -/
theorem coe_ideleClassNorm_ofFiniteIdele (x : 𝔸ᶠ[K]ˣ) :
    (((ideleClassNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K x : IdeleClassGroup (𝓞 K) K) : NNReal) :
      ℝ)) = (genIndex K (x : 𝔸ᶠ[K]) : ℝ)⁻¹ := by
  rw [ideleClassNorm_mk, coe_ideleNorm_ofFiniteIdele, genIndex_units_eq_inv_norm, inv_inv]

end TauCeti.GlobalNumberFields
