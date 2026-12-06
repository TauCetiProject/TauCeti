/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-!
# The unit action on the archimedean parameters

Hecke's proof of the functional equation of a partial zeta function integrates a theta series
with one positive parameter `y_w` per infinite place `w` of a number field `K`. Those parameters
are the points of Mathlib's `NumberField.mixedEmbedding.realSpace K` with positive coordinates.
A unit `u` acts on them by `y_w ↦ |u|_w² y_w`: this is the substitution that carries the Gaussian
`exp (-π ∑_w y_w |(u • x)_w|²)` back to the point `x`, and it is the only place where the unit
group enters the theta series of an ideal lattice. Integrating over a fundamental domain for this
action on the norm-one hypersurface cuts the sum over lattice points down to a sum over ideals.

This file sets up that action and its fundamental domains:

* `archNorm y = ∏_w y_w ^ mult w` is the norm of a parameter, so that a complex place counts
  twice. It is the determinant of the quadratic form `x ↦ ∑_w y_w |x_w|²` on the mixed space.
  The parameter `(mult w ^ 2)_w` has norm `16 ^ r₂` (`archNorm_mult_sq`).
* `unitScale u y` is the action `y_w ↦ |u|_w² y_w` of a unit. It is continuous
  (`continuous_unitScale`), preserves the norm (`archNorm_unitScale`), and its kernel on parameters
  with nonzero coordinates is the torsion (`unitScale_eq_self_iff`,
  `unitScale_eq_self_of_mem_torsion`).
* `normOneSurface K` is the hypersurface `S = {y > 0 | N(y) = 1}` on which the units act.
  Coordinatewise inversion and translation by a point of `S` give the self-homeomorphisms
  `surfaceInv` and `surfaceMul`. A bounded set of parameters meets `S` inside a box `[C⁻¹, C]`
  (`exists_forall_mem_Icc_of_isBounded`), so a bounded subset of `S` stays uniformly away from
  the coordinate hyperplanes (`exists_pos_le_of_isBounded_normOneSurface`).
* `IsUnitFundamentalDomain K D` says that `D` is a bounded measurable subset of `S` meeting every
  unit orbit, and meeting the orbit of each of its points exactly in the torsion translates.
* `unitFundamentalDomain K` is the set of points of `S` whose coordinatewise square root lies in
  Mathlib's `NumberField.mixedEmbedding.fundamentalCone K`. It is a unit fundamental domain
  (`isUnitFundamentalDomain_unitFundamentalDomain`), bounded because Mathlib's
  `NumberField.mixedEmbedding.fundamentalCone.isBounded_normLeOne` is.
* Inversion and translation by a point of `S` carry unit fundamental domains to unit fundamental
  domains (`IsUnitFundamentalDomain.inv`, `IsUnitFundamentalDomain.mul`).

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

public section

open Bornology Finset NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units
open scoped Pointwise

namespace TauCeti.LFunctions

variable {K : Type*} [Field K]

/-! ### The action of the units -/

/-- The action `y_w ↦ |u|_w² y_w` of a unit `u` on the archimedean parameters, Neukirch's
`|ε|² y`. It is the square of the action `x ↦ u • x` on the mixed space read on absolute values
(`unitScale_sq_normAtPlace`), squared because a Gaussian is quadratic in `x`. -/
noncomputable def unitScale (u : (𝓞 K)ˣ) (y : realSpace K) : realSpace K :=
  fun w ↦ w (u : K) ^ 2 * y w

@[simp]
theorem unitScale_apply (u : (𝓞 K)ˣ) (y : realSpace K) (w : InfinitePlace K) :
    unitScale u y w = w (u : K) ^ 2 * y w := (rfl)

@[simp]
theorem unitScale_one (y : realSpace K) : unitScale 1 y = y := by
  ext w
  simp

theorem unitScale_unitScale (u v : (𝓞 K)ˣ) (y : realSpace K) :
    unitScale u (unitScale v y) = unitScale (u * v) y := by
  ext w
  simp only [unitScale_apply, Units.val_mul, map_mul]
  ring

/-- The unit action commutes with the coordinatewise multiplication of parameters. -/
theorem unitScale_mul (u : (𝓞 K)ˣ) (c y : realSpace K) :
    unitScale u (c * y) = c * unitScale u y := by
  ext w
  simp only [unitScale_apply, Pi.mul_apply]
  ring

/-- The unit action on inverted parameters is the action of the inverse unit, inverted. -/
theorem unitScale_inv (u : (𝓞 K)ˣ) (y : realSpace K) :
    unitScale u y⁻¹ = (unitScale u⁻¹ y)⁻¹ := by
  ext w
  have hu : w ((u⁻¹ : (𝓞 K)ˣ) : K) = (w (u : K))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one]
  rw [Pi.inv_apply, unitScale_apply, unitScale_apply, Pi.inv_apply, hu, mul_inv, inv_pow, inv_inv]

/-- On absolute values, the unit action on parameters is the square of the action of `u` on the
mixed space. -/
theorem unitScale_sq_normAtPlace (u : (𝓞 K)ˣ) (x : mixedSpace K) :
    unitScale u (fun w ↦ normAtPlace w x ^ 2) = fun w ↦ normAtPlace w (u • x) ^ 2 := by
  ext w
  rw [unitScale_apply, unitSMul_smul, map_mul, normAtPlace_apply, mul_pow]

theorem unitScale_pos {y : realSpace K} {w : InfinitePlace K} (hy : 0 < y w) (u : (𝓞 K)ˣ) :
    0 < unitScale u y w :=
  mul_pos (pow_pos (pos_iff.mpr (by simp)) 2) hy

/-- Scaling by a fixed unit is continuous on `realSpace K`. -/
@[fun_prop]
theorem continuous_unitScale (u : (𝓞 K)ˣ) : Continuous (unitScale u : realSpace K → realSpace K) :=
  (continuous_const_mul (unitScale u 1)).congr fun y ↦ by
    ext w
    simp

variable [NumberField K]

/-! ### The norm of a parameter -/

/-- The norm `N(y) = ∏_w y_w ^ mult w` of an archimedean parameter, a complex place counting
twice. For a positive parameter it is the determinant of the quadratic form
`x ↦ ∑_w y_w |x_w|²` on the mixed space, a complex coordinate being two real ones. -/
noncomputable def archNorm : realSpace K →*₀ ℝ where
  toFun y := ∏ w, y w ^ mult w
  map_zero' := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact prod_eq_zero (mem_univ w) (zero_pow mult_ne_zero)
  map_one' := by simp
  map_mul' y z := by simp [mul_pow, prod_mul_distrib]

theorem archNorm_apply (y : realSpace K) : archNorm y = ∏ w, y w ^ mult w := (rfl)

/-- The norm of the coordinatewise absolute values of a point of the mixed space is Mathlib's
`mixedEmbedding.norm` of that point. -/
@[simp]
theorem archNorm_normAtAllPlaces (x : mixedSpace K) :
    archNorm (normAtAllPlaces x) = mixedEmbedding.norm x := (rfl)

theorem archNorm_pos {y : realSpace K} (hy : ∀ w, 0 < y w) : 0 < archNorm y :=
  prod_pos fun w _ ↦ pow_pos (hy w) _

/-- The coordinatewise square root of a nonnegative parameter, read in the mixed space, has
mixed norm `√(archNorm y)`. -/
theorem norm_mixedSpaceOfRealSpace_sqrt {y : realSpace K} (hy : ∀ w, 0 ≤ y w) :
    mixedEmbedding.norm (mixedSpaceOfRealSpace fun w ↦ √(y w)) = √(archNorm y) := by
  have hsq : archNorm (fun w ↦ √(y w)) ^ 2 = archNorm y := by
    rw [← map_pow]
    congr 1
    ext w
    exact Real.sq_sqrt (hy w)
  rw [← archNorm_normAtAllPlaces, normAtAllPlaces_mixedSpaceOfRealSpace fun _ ↦ Real.sqrt_nonneg _,
    ← hsq, Real.sqrt_sq]
  exact prod_nonneg fun w _ ↦ pow_nonneg (Real.sqrt_nonneg _) _

theorem archNorm_inv (y : realSpace K) : archNorm y⁻¹ = (archNorm y)⁻¹ := by
  simp [archNorm_apply, inv_pow, prod_inv_distrib]

/-- Scaling every coordinate by `c` multiplies the norm by `c ^ [K : ℚ]`, since the multiplicities
of the places add up to the degree. -/
@[simp]
theorem archNorm_smul (c : ℝ) (y : realSpace K) :
    archNorm (c • y) = c ^ Module.finrank ℚ K * archNorm y := by
  simp [archNorm_apply, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, sum_mult_eq]

/-- The constant parameter `c` has norm `c ^ [K : ℚ]`. -/
@[simp]
theorem archNorm_const (c : ℝ) : archNorm (fun _ ↦ c : realSpace K) = c ^ Module.finrank ℚ K := by
  simp [archNorm_apply, prod_pow_eq_pow_sum, sum_mult_eq]

variable (K) in
/-- The norm of `(mult w ^ 2)_w` is `16 ^ r₂`: a complex place contributes `(2 ^ 2) ^ 2`. -/
theorem archNorm_mult_sq :
    archNorm (fun w : InfinitePlace K ↦ (mult w : ℝ) ^ 2) = 16 ^ nrComplexPlaces K := by
  classical
  rw [archNorm_apply, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, one_pow, Finset.prod_const_one, one_mul,
    Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  norm_num

@[fun_prop]
theorem continuous_archNorm : Continuous (archNorm : realSpace K → ℝ) :=
  (continuous_finsetProd univ fun w _ ↦ (continuous_apply w).pow (mult w)).congr
    fun y ↦ (archNorm_apply y).symm

/-- A unit has norm `±1`, so its action preserves the norm of a parameter. -/
@[simp]
theorem archNorm_unitScale (u : (𝓞 K)ˣ) (y : realSpace K) :
    archNorm (unitScale u y) = archNorm y := by
  have hu : ∏ w : InfinitePlace K, (w (u : K) ^ 2) ^ mult w = 1 := by
    simp_rw [← pow_mul, mul_comm 2, pow_mul, prod_pow, prod_eq_abs_norm, Units.norm, Rat.cast_one,
      one_pow]
  simp only [archNorm_apply, unitScale_apply, mul_pow, prod_mul_distrib, hu, one_mul]

/-- Roots of unity have absolute value `1` at every infinite place, so they act trivially on all
archimedean parameters. -/
theorem unitScale_eq_self_of_mem_torsion {u : (𝓞 K)ˣ} (hu : u ∈ torsion K) (y : realSpace K) :
    unitScale u y = y := by
  rw [mem_torsion] at hu
  ext w
  rw [unitScale_apply, hu w, one_pow, one_mul]

/-- The kernel of the unit action on parameters with nonzero coordinates, positive ones in
particular, is the torsion: a unit fixes such a parameter exactly when all its absolute values
are `1`. -/
theorem unitScale_eq_self_iff {y : realSpace K} (hy : ∀ w, y w ≠ 0) (u : (𝓞 K)ˣ) :
    unitScale u y = y ↔ u ∈ torsion K := by
  rw [mem_torsion, funext_iff]
  refine forall_congr' fun w ↦ ?_
  rw [unitScale_apply, mul_eq_right₀ (hy w),
    pow_eq_one_iff_of_nonneg (apply_nonneg _ _) two_ne_zero]

/-! ### The norm-one hypersurface -/

variable (K) in
/-- The norm-one hypersurface `S = {y | ∀ w, 0 < y w, N(y) = 1}` of the positive archimedean
parameters, on which the unit group acts through `unitScale` (`unitScale_mem_normOneSurface`). -/
def normOneSurface : Set (realSpace K) :=
  {y | (∀ w, 0 < y w) ∧ archNorm y = 1}

theorem mem_normOneSurface {y : realSpace K} :
    y ∈ normOneSurface K ↔ (∀ w, 0 < y w) ∧ archNorm y = 1 := Iff.rfl

variable (K) in
theorem measurableSet_normOneSurface : MeasurableSet (normOneSurface K) := by
  have hpos : MeasurableSet {y : realSpace K | ∀ w, 0 < y w} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w ↦ measurableSet_lt measurable_const (measurable_pi_apply w)
  exact hpos.inter (measurableSet_eq_fun (continuous_archNorm (K := K)).measurable
    measurable_const)

@[simp]
theorem unitScale_mem_normOneSurface {y : realSpace K} (u : (𝓞 K)ˣ) :
    unitScale u y ∈ normOneSurface K ↔ y ∈ normOneSurface K := by
  simp only [mem_normOneSurface, archNorm_unitScale, unitScale_apply]
  exact and_congr_left fun _ ↦ forall_congr' fun w ↦
    mul_pos_iff_of_pos_left (pow_pos (pos_iff.mpr (by simp)) 2)

theorem inv_mem_normOneSurface {y : realSpace K} (hy : y ∈ normOneSurface K) :
    y⁻¹ ∈ normOneSurface K :=
  ⟨fun w ↦ inv_pos.mpr (hy.1 w), by rw [archNorm_inv, hy.2, inv_one]⟩

theorem mul_mem_normOneSurface {y z : realSpace K} (hy : y ∈ normOneSurface K)
    (hz : z ∈ normOneSurface K) : y * z ∈ normOneSurface K :=
  ⟨fun w ↦ mul_pos (hy.1 w) (hz.1 w), by rw [map_mul, hy.2, hz.2, one_mul]⟩

variable (K) in
/-- Coordinatewise inversion as a homeomorphism of the norm-one hypersurface. -/
noncomputable def surfaceInv : normOneSurface K ≃ₜ normOneSurface K where
  toFun x := ⟨(x : realSpace K)⁻¹, inv_mem_normOneSurface x.property⟩
  invFun x := ⟨(x : realSpace K)⁻¹, inv_mem_normOneSurface x.property⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)
  continuous_toFun := (continuous_pi fun w ↦
    ((continuous_apply w).comp continuous_subtypeVal).inv₀
      fun x ↦ ((mem_normOneSurface.mp x.property).1 w).ne').subtype_mk _
  continuous_invFun := (continuous_pi fun w ↦
    ((continuous_apply w).comp continuous_subtypeVal).inv₀
      fun x ↦ ((mem_normOneSurface.mp x.property).1 w).ne').subtype_mk _

@[simp]
theorem surfaceInv_apply (x : normOneSurface K) :
    (surfaceInv K x : realSpace K) = (x : realSpace K)⁻¹ := (rfl)

@[simp]
theorem surfaceInv_symm : (surfaceInv K).symm = surfaceInv K := (rfl)

@[simp]
theorem surfaceInv_surfaceInv (x : normOneSurface K) : surfaceInv K (surfaceInv K x) = x := by
  simpa only [surfaceInv_symm] using (surfaceInv K).symm_apply_apply x

/-- Translation by a norm-one parameter as a homeomorphism of the norm-one hypersurface. -/
noncomputable def surfaceMul (c : normOneSurface K) :
    normOneSurface K ≃ₜ normOneSurface K where
  toFun x := ⟨(c : realSpace K) * x, mul_mem_normOneSurface c.property x.property⟩
  invFun x := ⟨(c : realSpace K)⁻¹ * x,
    mul_mem_normOneSurface (inv_mem_normOneSurface c.property) x.property⟩
  left_inv x := Subtype.ext (by
    ext w
    simp [((mem_normOneSurface.mp c.property).1 w).ne'])
  right_inv x := Subtype.ext (by
    ext w
    simp [((mem_normOneSurface.mp c.property).1 w).ne'])
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _

@[simp]
theorem surfaceMul_apply (c x : normOneSurface K) :
    (surfaceMul c x : realSpace K) = (c : realSpace K) * x := (rfl)

@[simp]
theorem surfaceMul_symm (c : normOneSurface K) :
    (surfaceMul c).symm = surfaceMul (surfaceInv K c) := by
  ext x : 1
  rfl

/-- A point of the norm-one hypersurface with coordinates at most `C` has inverse coordinates at
most `C ^ [K : ℚ]`: the other coordinates cannot make up for a small one. -/
theorem inv_le_pow_finrank_of_mem_normOneSurface {y : realSpace K} (hy : y ∈ normOneSurface K)
    {C : ℝ} (hyC : ∀ w, y w ≤ C) (w : InfinitePlace K) :
    (y w)⁻¹ ≤ C ^ Module.finrank ℚ K := by
  classical
  -- the coordinatewise bound `y v ≤ C` bounds every partial product
  have hbound (s : Finset (InfinitePlace K)) : ∏ v ∈ s, y v ^ mult v ≤ ∏ v ∈ s, C ^ mult v :=
    prod_le_prod₀ (fun v _ ↦ pow_nonneg (hy.1 v).le _)
      fun v _ ↦ pow_le_pow_left₀ (hy.1 v).le (hyC v) _
  -- the full product is the norm `1`, so `1 ≤ C ^ [K : ℚ]`
  have h1 : 1 ≤ C ^ Module.finrank ℚ K := by
    have h := hbound univ
    rwa [← archNorm_apply, hy.2, prod_pow_eq_pow_sum, sum_mult_eq] at h
  have hC : 1 ≤ C :=
    (one_le_pow_iff_of_nonneg ((hy.1 w).le.trans (hyC w)) Module.finrank_pos.ne').1 h1
  have hmul := mul_prod_erase univ (fun v ↦ y v ^ mult v) (mem_univ w)
  rw [← archNorm_apply, hy.2] at hmul
  have hpow : (y w)⁻¹ ^ mult w ≤ C ^ Module.finrank ℚ K := by
    rw [inv_pow, inv_eq_of_mul_eq_one_right hmul, ← sum_mult_eq, ← prod_pow_eq_pow_sum]
    calc ∏ v ∈ univ.erase w, y v ^ mult v
        ≤ ∏ v ∈ univ.erase w, C ^ mult v := hbound _
      _ ≤ C ^ mult w * ∏ v ∈ univ.erase w, C ^ mult v :=
          le_mul_of_one_le_left (prod_nonneg fun v _ ↦ by positivity) (one_le_pow₀ hC)
      _ = ∏ v, C ^ mult v := mul_prod_erase univ (fun v ↦ C ^ mult v) (mem_univ w)
  rcases le_or_gt (y w)⁻¹ 1 with h | h
  · exact h.trans h1
  · exact (le_self_pow₀ h.le mult_ne_zero).trans hpow

/-- A bounded set of parameters meets the norm-one hypersurface inside a box `[C⁻¹, C]`: on `S` an
upper bound on the coordinates is also a positive lower bound. -/
theorem exists_forall_mem_Icc_of_isBounded {D : Set (realSpace K)} (hD : IsBounded D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ D, y ∈ normOneSurface K → ∀ w, y w ∈ Set.Icc C⁻¹ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hD
  have hC' : 1 ≤ max C 1 := le_max_right _ _
  refine ⟨max C 1 ^ Module.finrank ℚ K, one_le_pow₀ hC', fun y hy hyS w ↦ ⟨?_, ?_⟩⟩
  · have hle (v : InfinitePlace K) : y v ≤ max C 1 :=
      (Real.le_norm_self _).trans ((norm_le_pi_norm y v).trans ((hC y hy).trans (le_max_left _ _)))
    rw [inv_le_comm₀ (by positivity) (hyS.1 w)]
    exact inv_le_pow_finrank_of_mem_normOneSurface hyS hle w
  · exact (Real.le_norm_self _).trans ((norm_le_pi_norm y w).trans ((hC y hy).trans
      ((le_max_left _ _).trans (le_self_pow₀ hC' Module.finrank_pos.ne'))))

/-- A bounded subset of the norm-one surface stays uniformly away from every coordinate
hyperplane. This makes Gaussian estimates uniform on unit fundamental domains. -/
theorem exists_pos_le_of_isBounded_normOneSurface {D : Set (realSpace K)}
    (hD : IsBounded D) (hS : D ⊆ normOneSurface K) :
    ∃ b > 0, ∀ x ∈ D, ∀ w, b ≤ x w := by
  obtain ⟨C, hC1, hC⟩ := exists_forall_mem_Icc_of_isBounded hD
  exact ⟨C⁻¹, inv_pos.mpr (zero_lt_one.trans_le hC1), fun x hx w ↦ (hC x hx (hS hx) w).1⟩

/-- The points of `normOneSurface K` with all coordinates in `[(k + 1)⁻¹, k + 1]`. These boxes
are compact, have finite `surfaceHaar` mass, and exhaust `normOneSurface K`. -/
noncomputable def surfaceBox (k : ℕ) : Set (normOneSurface K) :=
  Subtype.val ⁻¹' Set.univ.pi fun _ ↦ Set.Icc ((k + 1 : ℝ)⁻¹) (k + 1)

/-- Membership in `surfaceBox k` means every coordinate lies in `[(k + 1)⁻¹, k + 1]`. -/
theorem mem_surfaceBox {k : ℕ} {x : normOneSurface K} :
    x ∈ surfaceBox k ↔ ∀ w, (x : realSpace K) w ∈ Set.Icc ((k + 1 : ℝ)⁻¹) (k + 1) := by
  simp [surfaceBox, Pi.le_def, forall_and]

/-- Each coordinate box `surfaceBox k` is measurable in `normOneSurface K`. -/
theorem measurableSet_surfaceBox (k : ℕ) : MeasurableSet (surfaceBox (K := K) k) :=
  measurable_subtypeVal (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

/-- Each coordinate box `surfaceBox k` is compact in `normOneSurface K`. -/
theorem isCompact_surfaceBox (k : ℕ) : IsCompact (surfaceBox (K := K) k) := by
  classical
  let B : Set (realSpace K) :=
    Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Icc ((k + 1 : ℝ)⁻¹) (k + 1)) ∩ archNorm ⁻¹' {1}
  have hk : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_singleton.preimage continuous_archNorm)
  have hrange : B ⊆ Set.range (Subtype.val : normOneSurface K → realSpace K) := by
    rintro y ⟨hy, hN⟩
    exact ⟨⟨y, mem_normOneSurface.mpr ⟨fun w ↦ hk.trans_le (hy w trivial).1, hN⟩⟩, rfl⟩
  have hpre : Subtype.val ⁻¹' B = surfaceBox k := by
    ext x
    exact and_iff_left (mem_normOneSurface.mp x.property).2
  simpa only [hpre] using Topology.IsInducing.subtypeVal.isCompact_preimage' hB hrange

/-- Every bounded set of archimedean parameters meets `normOneSurface K` inside some coordinate
box `surfaceBox k`. -/
theorem exists_subset_surfaceBox_of_isBounded {D : Set (realSpace K)} (hD : IsBounded D) :
    ∃ k : ℕ, Subtype.val ⁻¹' D ⊆ surfaceBox k := by
  obtain ⟨C, hC1, hC⟩ := exists_forall_mem_Icc_of_isBounded hD
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have hCk : C ≤ k + 1 := hk.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨k, fun x hx ↦ mem_surfaceBox.mpr fun w ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC x hx x.property w
  exact ⟨(inv_anti₀ (zero_lt_one.trans_le hC1) hCk).trans h1, h2.trans hCk⟩

/-- Every bounded set `D` of archimedean parameters has preimage on `normOneSurface K` enclosed
in a compact subset of `normOneSurface K`. -/
theorem exists_isCompact_superset_preimage {D : Set (realSpace K)} (hD : IsBounded D) :
    ∃ S : Set (normOneSurface K), IsCompact S ∧ Subtype.val ⁻¹' D ⊆ S :=
  let ⟨k, hk⟩ := exists_subset_surfaceBox_of_isBounded hD
  ⟨surfaceBox k, isCompact_surfaceBox k, hk⟩

/-! ### Unit fundamental domains -/

variable (K) in
/-- A fundamental domain for the unit action on the norm-one hypersurface: a bounded measurable
subset `D` of `S` meeting every orbit of `unitScale`, such that a unit carries a point of `D`
back into `D` exactly when it is a root of unity. Boundedness, which Neukirch's fundamental domain
has, gives `D` compact closure in the open positive orthant. -/
structure IsUnitFundamentalDomain (D : Set (realSpace K)) : Prop where
  subset : D ⊆ normOneSurface K
  measurableSet : MeasurableSet D
  isBounded : IsBounded D
  exists_unitScale_mem : ∀ y ∈ normOneSurface K, ∃ u : (𝓞 K)ˣ, unitScale u y ∈ D
  unitScale_mem_iff : ∀ y ∈ D, ∀ u : (𝓞 K)ˣ, unitScale u y ∈ D ↔ u ∈ torsion K

variable (K) in
/-- The unit fundamental domain taken from Mathlib: the points of `S` whose coordinatewise square
root, read as a point of the mixed space, lies in `NumberField.mixedEmbedding.fundamentalCone K`.
Since the cone depends only on the absolute values of the coordinates and `unitScale u` is
`x ↦ u • x` read on `|x|²`, it is a fundamental domain for the unit action
(`isUnitFundamentalDomain_unitFundamentalDomain`). -/
def unitFundamentalDomain : Set (realSpace K) :=
  {y ∈ normOneSurface K | mixedSpaceOfRealSpace (fun w ↦ √(y w)) ∈ fundamentalCone K}

theorem mem_unitFundamentalDomain {y : realSpace K} :
    y ∈ unitFundamentalDomain K ↔
      y ∈ normOneSurface K ∧ mixedSpaceOfRealSpace (fun w ↦ √(y w)) ∈ fundamentalCone K :=
  Iff.rfl

omit [NumberField K] in
/-- The square root of `unitScale u y` is the square root of `y` moved by `u` in the mixed
space, up to the coordinatewise absolute values that the fundamental cone ignores. -/
private theorem normAtPlace_sqrt_unitScale (u : (𝓞 K)ˣ) (y : realSpace K) (w : InfinitePlace K) :
    normAtPlace w (mixedSpaceOfRealSpace (fun v ↦ √(unitScale u y v))) =
      normAtPlace w (u • mixedSpaceOfRealSpace (fun v ↦ √(y v))) := by
  rw [normAtPlace_mixedSpaceOfRealSpace (Real.sqrt_nonneg _), unitScale_apply, unitSMul_smul,
    map_mul, normAtPlace_apply, normAtPlace_mixedSpaceOfRealSpace (Real.sqrt_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (apply_nonneg _ _)]

private theorem unitScale_mem_fundamentalCone_iff (u : (𝓞 K)ˣ) (y : realSpace K) :
    mixedSpaceOfRealSpace (fun v ↦ √(unitScale u y v)) ∈ fundamentalCone K ↔
      u • mixedSpaceOfRealSpace (fun v ↦ √(y v)) ∈ fundamentalCone K :=
  ⟨fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h fun w ↦ (normAtPlace_sqrt_unitScale u y w).symm,
    fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h (normAtPlace_sqrt_unitScale u y)⟩

/-- The square root of a point of `S`, read in the mixed space, has norm `1`. -/
private theorem norm_sqrt_of_mem_normOneSurface {y : realSpace K} (hy : y ∈ normOneSurface K) :
    mixedEmbedding.norm (mixedSpaceOfRealSpace (fun v ↦ √(y v))) = 1 := by
  rw [norm_mixedSpaceOfRealSpace_sqrt fun v ↦ (hy.1 v).le, hy.2, Real.sqrt_one]

private theorem measurableSet_unitFundamentalDomain :
    MeasurableSet (unitFundamentalDomain K) :=
  (measurableSet_normOneSurface K).inter <| measurableSet_fundamentalCone K |>.preimage <|
    mixedSpaceOfRealSpace.continuous.measurable.comp <|
      Measurable.of_eval fun w ↦ (measurable_pi_apply w).sqrt

private theorem isBounded_unitFundamentalDomain : IsBounded (unitFundamentalDomain K) := by
  classical
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (fundamentalCone.isBounded_normLeOne K)
  refine isBounded_iff_forall_norm_le.mpr ⟨C ^ 2, fun y hy ↦ ?_⟩
  have hx := hC _
    (fundamentalCone.mem_normLeOne.mpr ⟨hy.2, (norm_sqrt_of_mem_normOneSurface hy.1).le⟩)
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg C)).mpr fun w ↦ ?_
  have hw : normAtPlace w (mixedSpaceOfRealSpace (fun v ↦ √(y v))) ≤ C := by
    refine le_trans ?_ hx
    rw [norm_eq_sup'_normAtPlace]
    exact le_sup' (fun v ↦ normAtPlace v _) (mem_univ w)
  rw [normAtPlace_mixedSpaceOfRealSpace (Real.sqrt_nonneg _)] at hw
  rw [Real.norm_of_nonneg (hy.1.1 w).le, ← Real.sq_sqrt (hy.1.1 w).le]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2

/-- **Mathlib's fundamental cone gives a unit fundamental domain.** -/
theorem isUnitFundamentalDomain_unitFundamentalDomain :
    IsUnitFundamentalDomain K (unitFundamentalDomain K) where
  subset _ hy := hy.1
  measurableSet := measurableSet_unitFundamentalDomain
  isBounded := isBounded_unitFundamentalDomain
  exists_unitScale_mem y hy := by
    obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
      (by rw [norm_sqrt_of_mem_normOneSurface hy]; exact one_ne_zero)
    exact ⟨u, (unitScale_mem_normOneSurface u).mpr hy,
      (unitScale_mem_fundamentalCone_iff u y).mpr hu⟩
  unitScale_mem_iff y hy u := by
    rw [← fundamentalCone.unit_smul_mem_iff_mem_torsion hy.2 u,
      ← unitScale_mem_fundamentalCone_iff]
    exact and_iff_right ((unitScale_mem_normOneSurface u).mpr hy.1)

namespace IsUnitFundamentalDomain

variable {D : Set (realSpace K)}

/-- Inversion of `S` carries unit fundamental domains to unit fundamental domains. -/
theorem inv (hD : IsUnitFundamentalDomain K D) : IsUnitFundamentalDomain K D⁻¹ where
  subset y hy := by simpa using inv_mem_normOneSurface (hD.subset hy)
  measurableSet := hD.measurableSet.preimage <|
    Measurable.of_eval fun w ↦ (measurable_pi_apply w).inv
  isBounded := by
    obtain ⟨C, hC1, hC⟩ := exists_forall_mem_Icc_of_isBounded hD.isBounded
    refine isBounded_iff_forall_norm_le.mpr ⟨C, fun y hy ↦ ?_⟩
    have hy' : y⁻¹ ∈ normOneSurface K := hD.subset hy
    refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC1)).mpr fun w ↦ ?_
    have hpos : 0 < y w := inv_pos.mp (hy'.1 w)
    rw [Real.norm_of_nonneg hpos.le]
    exact (inv_le_inv₀ (zero_lt_one.trans_le hC1) hpos).mp (hC _ hy hy' w).1
  exists_unitScale_mem y hy := by
    obtain ⟨u, hu⟩ := hD.exists_unitScale_mem _ (inv_mem_normOneSurface hy)
    refine ⟨u⁻¹, ?_⟩
    rwa [Set.mem_inv, ← inv_inv u, ← unitScale_inv, inv_inv]
  unitScale_mem_iff y hy u := by
    have h := hD.unitScale_mem_iff _ (Set.mem_inv.mp hy) u⁻¹
    rw [Set.mem_inv]
    rwa [inv_mem_iff, ← inv_inv (unitScale u⁻¹ y⁻¹), ← unitScale_inv, inv_inv] at h

/-- Translation by a point `c` of `S` carries unit fundamental domains to unit fundamental
domains. -/
theorem mul (hD : IsUnitFundamentalDomain K D) {c : realSpace K} (hc : c ∈ normOneSurface K) :
    IsUnitFundamentalDomain K ((c * ·) '' D) := by
  have hcc : c * c⁻¹ = 1 := funext fun w ↦ mul_inv_cancel₀ (hc.1 w).ne'
  have himage : (c * ·) '' D = (c⁻¹ * ·) ⁻¹' D :=
    congrFun (Set.image_eq_preimage_of_inverse (f := (c * ·)) (g := (c⁻¹ * ·))
      (fun y ↦ by simp only [← mul_assoc, mul_comm c⁻¹ c, hcc, one_mul])
      (fun y ↦ by simp only [← mul_assoc, hcc, one_mul])) D
  have hmem : ∀ y, y ∈ (c * ·) '' D ↔ c⁻¹ * y ∈ D := fun y ↦ by rw [himage]; rfl
  refine
    { subset := fun y hy ↦ ?_
      measurableSet := ?_
      isBounded := ?_
      exists_unitScale_mem := fun y hy ↦ ?_
      unitScale_mem_iff := fun y hy u ↦ ?_ }
  · obtain ⟨z, hz, rfl⟩ := hy
    exact mul_mem_normOneSurface hc (hD.subset hz)
  · rw [himage]
    exact hD.measurableSet.preimage (measurable_const.mul measurable_id)
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hD.isBounded
    refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_mul_le c z).trans (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c))
  · obtain ⟨u, hu⟩ := hD.exists_unitScale_mem _
      (mul_mem_normOneSurface (inv_mem_normOneSurface hc) hy)
    exact ⟨u, (hmem _).mpr (by rwa [unitScale_mul] at hu)⟩
  · rw [hmem, ← unitScale_mul]
    exact hD.unitScale_mem_iff _ ((hmem y).mp hy) u

end IsUnitFundamentalDomain

end TauCeti.LFunctions
