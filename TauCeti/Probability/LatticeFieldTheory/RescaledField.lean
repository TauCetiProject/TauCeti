/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
public import TauCeti.Probability.LatticeFieldTheory.Box

/-!
# The rescaled lattice field and the block second moment

A lattice field `φ` on `ℤ^d` is seen at a real scale `L ≥ 1` by placing the site `x` at the point
`x / L = L⁻¹ • TauCeti.latticePoint x` of `ℝ^d` and pairing the field with functions
`f : ℝ^d → ℝ`. In the box `V_R` this gives the random variables
`T_{f,L,Σ}(φ) = Σ ^ (-1/2) ∑_{x ∈ V_R} f (x / L) φ_x`. The normalisation used for scaling limits
takes for `Σ` the second moment of the sum of the spins over the block `[-L, L]^d ∩ ℤ^d`, so that
the field of the indicator function of `[-1, 1]^d` has second moment `1`. The scaling limits of φ⁴
and Ising systems are the limits of the joint laws of these variables.

## Main declarations

* `TauCeti.LatticeFieldTheory.rescaledField L R s f ω`: the rescaled field `T_{f,L,s}(ω)` in the
  box `V_R`. It is linear in `f` and in `ω`, depends only on the values of `f` on `L⁻¹ V_R`
  (`rescaledField_congr`), and transforms under signed permutations of the coordinates by
  `rescaledField_comp_signedPerm`.
* `TauCeti.LatticeFieldTheory.blockSecondMoment d J ρ L R`: the second moment of the sum of the
  spins over the block of scale `L` under the free-boundary Gibbs measure on `V_R`.
* `TauCeti.LatticeFieldTheory.integral_rescaledField_mul`: for square integrable spins and `0 ≤ s`,
  the second-moment identity `⟨T_f T_g⟩ = s⁻¹ ∑_{x, y} f (x / L) g (y / L) ⟨φ_x φ_y⟩`.
* `TauCeti.LatticeFieldTheory.integral_rescaledField_indicator_sq`: normalised by a nonzero block
  second moment, the field of the indicator function of `[-1, 1]^d` has second moment `1`.
* `TauCeti.LatticeFieldTheory.blockSecondMoment_eq_zero_iff`: for a stable triple with a
  probability single-site measure `ρ` and square integrable spins, the block second moment vanishes
  only for `ρ = δ₀`.

## Implementation notes

With Lean's conventions `√0 = 0` and `0⁻¹ = 0`, the rescaled field with normalisation `s = 0` is
identically zero.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.14)–(1.15).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {d : ℕ}

/-! ### Rescaled lattice points -/

/-- At a positive scale `L`, the rescaled lattice points `x / L` in the cube `[-1, 1]^d` are those
of the block `[-L, L]^d ∩ ℤ^d`, which is the box of radius `⌊L⌋`. -/
theorem abs_inv_smul_latticePoint_le_one_iff_mem_Icc {L : ℝ} (hL : 0 < L) {x : Fin d → ℤ} :
    (∀ i, |(L⁻¹ • latticePoint x) i| ≤ 1) ↔ x ∈ Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊ := by
  rw [mem_Icc_neg_iff_forall_abs_le]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.natCast_apply, PiLp.smul_apply, latticePoint_apply, smul_eq_mul, inv_mul_eq_div, abs_div,
    abs_of_pos hL, div_le_one hL, ← Int.cast_abs, Int.natCast_floor_eq_floor hL.le, Int.le_floor]

/-! ### The rescaled field -/

/-- The rescaled lattice field `T_{f,L,s}(ω) = s ^ (-1/2) ∑_{x ∈ V_R} f (x / L) ω_x` of a function
`f : ℝ^d → ℝ` at the scale `L` in the box `V_R`, evaluated on a configuration `ω` of `ℤ^d`. -/
def rescaledField (L : ℝ) (R : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : (Fin d → ℤ) → ℝ) : ℝ :=
  (√s)⁻¹ * ∑ x ∈ Icc (-(R : Fin d → ℤ)) R, f (L⁻¹ • latticePoint x) * ω x

variable (L : ℝ) (R : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) (ω η : (Fin d → ℤ) → ℝ)

/-- The rescaled field as a normalised sum over the box. -/
theorem rescaledField_def :
    rescaledField L R s f ω =
      (√s)⁻¹ * ∑ x ∈ Icc (-(R : Fin d → ℤ)) R, f (L⁻¹ • latticePoint x) * ω x := by
  rw [rescaledField]

/-- With normalisation `0`, the rescaled field vanishes. -/
@[simp]
theorem rescaledField_zero_normalization : rescaledField L R 0 f ω = 0 := by
  simp [rescaledField]

/-- The rescaled field of the zero function vanishes. -/
@[simp]
theorem rescaledField_zero_left : rescaledField L R s 0 ω = 0 := by
  simp [rescaledField]

/-- The rescaled field is additive in the function. -/
@[simp]
theorem rescaledField_add_left :
    rescaledField L R s (f + g) ω = rescaledField L R s f ω + rescaledField L R s g ω := by
  simp [rescaledField, add_mul, sum_add_distrib, mul_add]

/-- The rescaled field is homogeneous in the function. -/
@[simp]
theorem rescaledField_smul_left (c : ℝ) :
    rescaledField L R s (c • f) ω = c * rescaledField L R s f ω := by
  simp only [rescaledField, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

/-- The rescaled field of `-f` is the negative of the rescaled field of `f`. -/
@[simp]
theorem rescaledField_neg_left : rescaledField L R s (-f) ω = -rescaledField L R s f ω := by
  simp [rescaledField, sum_neg_distrib]

/-- The rescaled field is subtractive in the function. -/
@[simp]
theorem rescaledField_sub_left :
    rescaledField L R s (f - g) ω = rescaledField L R s f ω - rescaledField L R s g ω := by
  simp [sub_eq_add_neg]

/-- The rescaled field vanishes at the zero configuration. -/
@[simp]
theorem rescaledField_zero_right : rescaledField L R s f 0 = 0 := by
  simp [rescaledField]

/-- The rescaled field is additive in the configuration. -/
@[simp]
theorem rescaledField_add_right :
    rescaledField L R s f (ω + η) = rescaledField L R s f ω + rescaledField L R s f η := by
  simp [rescaledField, mul_add, sum_add_distrib]

/-- The rescaled field is homogeneous in the configuration. -/
@[simp]
theorem rescaledField_smul_right (c : ℝ) :
    rescaledField L R s f (c • ω) = c * rescaledField L R s f ω := by
  simp only [rescaledField, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum]

/-- The rescaled field of `-ω` is the negative of the rescaled field of `ω`. -/
@[simp]
theorem rescaledField_neg_right : rescaledField L R s f (-ω) = -rescaledField L R s f ω := by
  simp [rescaledField, sum_neg_distrib]

/-- The rescaled field is subtractive in the configuration. -/
@[simp]
theorem rescaledField_sub_right :
    rescaledField L R s f (ω - η) = rescaledField L R s f ω - rescaledField L R s f η := by
  simp [sub_eq_add_neg]

variable {f g ω η} in
/-- The rescaled field depends only on the values of the function on `L⁻¹ V_R` and on the spins in
`V_R`. -/
theorem rescaledField_congr
    (hf : ∀ x ∈ Icc (-(R : Fin d → ℤ)) R, f (L⁻¹ • latticePoint x) = g (L⁻¹ • latticePoint x))
    (hω : ∀ x ∈ Icc (-(R : Fin d → ℤ)) R, ω x = η x) :
    rescaledField L R s f ω = rescaledField L R s g η := by
  rw [rescaledField, rescaledField]
  congr 1
  exact sum_congr rfl fun x hx ↦ by rw [hf x hx, hω x hx]

/-- The rescaled field is continuous in the configuration. -/
@[fun_prop]
theorem continuous_rescaledField : Continuous (rescaledField L R s f) := by
  unfold rescaledField
  fun_prop

/-- The rescaled field is measurable in the configuration. -/
@[fun_prop]
theorem measurable_rescaledField : Measurable (rescaledField L R s f) :=
  (continuous_rescaledField L R s f).measurable

/-- **Equivariance.** Let a permutation `e` of `ℤ^d` preserve the box `V_R`, and let `G` be a map of
`ℝ^d` with `G (x / L) = (e x) / L` for `x` in the box. Then `T_{f ∘ G}(ω) = T_f(ω ∘ e⁻¹)`. -/
theorem rescaledField_comp (e : Equiv.Perm (Fin d → ℤ))
    (he : ∀ x, e x ∈ Icc (-(R : Fin d → ℤ)) R ↔ x ∈ Icc (-(R : Fin d → ℤ)) R)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : ∀ x ∈ Icc (-(R : Fin d → ℤ)) R, G (L⁻¹ • latticePoint x) = L⁻¹ • latticePoint (e x)) :
    rescaledField L R s (f ∘ G) ω = rescaledField L R s f (ω ∘ e.symm) := by
  rw [rescaledField, rescaledField]
  congr 1
  refine sum_equiv e (fun x ↦ (he x).symm) fun x hx ↦ ?_
  simp [hG x hx]

/-- **Equivariance under signed permutations.** For a permutation `σ` of the coordinates and signs
`ε`, let `(g y)_i = ε_i y_{σ i}`, a linear isometry of `ℝ^d` that preserves `ℤ^d` and every box.
Then `T_{f ∘ g}(ω) = T_f(ω ∘ g⁻¹)`, where `(g⁻¹ x)_i = ε_{σ⁻¹ i} x_{σ⁻¹ i}`. -/
theorem rescaledField_comp_signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) :
    rescaledField L R s (fun y ↦ f (WithLp.toLp 2 fun i ↦ ((ε i : ℤ) : ℝ) * y (σ i))) ω =
      rescaledField L R s f fun x ↦ ω fun i ↦ ε (σ.symm i) * x (σ.symm i) := by
  let e : Equiv.Perm (Fin d → ℤ) :=
    { toFun := fun x i ↦ ε i * x (σ i)
      invFun := fun x i ↦ ε (σ.symm i) * x (σ.symm i)
      left_inv := fun x ↦ by ext i; simp [← mul_assoc, ← Units.val_mul]
      right_inv := fun x ↦ by ext i; simp [← mul_assoc, ← Units.val_mul] }
  refine rescaledField_comp L R s f ω e (fun x ↦ ?_) fun x _ ↦ ?_
  · simp only [mem_Icc_neg_iff_forall_abs_le, Pi.natCast_apply, e, Equiv.coe_fn_mk, abs_mul,
      Int.abs_eq_natAbs (ε _ : ℤ), Int.units_natAbs, Nat.cast_one, one_mul]
    exact σ.forall_congr_right (q := fun i ↦ |x i| ≤ R)
  · ext i
    simp [e, mul_left_comm]

/-! ### Second moments -/

/-- The block second moment `⟨(∑_{x ∈ Λ_L} φ_x)²⟩` at the scale `L`, under the free-boundary Gibbs
measure on the box `V_R`. For `L ≥ 0` the block `Λ_L = [-L, L]^d ∩ ℤ^d` is the box of radius
`⌊L⌋`. It is the variance of the block spin when `ρ` is even. The value is meaningful when the
spins are square integrable. -/
def blockSecondMoment (d : ℕ) (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ) (L : ℝ) (R : ℕ) : ℝ :=
  ∫ ω, (∑ x ∈ Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊, ω x) ^ 2 ∂boxGibbs d J ρ R

variable (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ)

/-- The block second moment as an expectation. -/
theorem blockSecondMoment_def :
    blockSecondMoment d J ρ L R =
      ∫ ω, (∑ x ∈ Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊, ω x) ^ 2 ∂boxGibbs d J ρ R := by
  rw [blockSecondMoment]

/-- The block second moment is nonnegative. -/
theorem blockSecondMoment_nonneg : 0 ≤ blockSecondMoment d J ρ L R :=
  integral_nonneg fun _ ↦ sq_nonneg _

variable {J ρ R}

/-- The block second moment is the sum of the two-point functions over the block. -/
theorem blockSecondMoment_eq_sum (h2 : ∀ x, MemLp (fun ω ↦ ω x) 2 (boxGibbs d J ρ R)) :
    blockSecondMoment d J ρ L R =
      ∑ x ∈ Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊, ∑ y ∈ Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊,
        ∫ ω, ω x * ω y ∂boxGibbs d J ρ R := by
  have hint (x y : Fin d → ℤ) : Integrable (fun ω ↦ ω x * ω y) (boxGibbs d J ρ R) :=
    (h2 x).integrable_mul (h2 y)
  simp_rw [blockSecondMoment, sq, sum_mul_sum]
  rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
  exact sum_congr rfl fun x _ ↦ integral_finsetSum _ fun y _ ↦ hint x y

variable {s} in
/-- **The second-moment identity.** If the spins are square integrable and `0 ≤ s`, then
`⟨T_f T_g⟩ = s⁻¹ ∑_{x, y ∈ V_R} f (x / L) g (y / L) ⟨φ_x φ_y⟩`. For even `ρ` this is the covariance
of the rescaled field. -/
theorem integral_rescaledField_mul (h2 : ∀ x, MemLp (fun ω ↦ ω x) 2 (boxGibbs d J ρ R))
    (hs : 0 ≤ s) :
    ∫ ω, rescaledField L R s f ω * rescaledField L R s g ω ∂boxGibbs d J ρ R =
      s⁻¹ * ∑ x ∈ Icc (-(R : Fin d → ℤ)) R, ∑ y ∈ Icc (-(R : Fin d → ℤ)) R,
        f (L⁻¹ • latticePoint x) * g (L⁻¹ • latticePoint y) * ∫ ω, ω x * ω y ∂boxGibbs d J ρ R := by
  have hint (x y : Fin d → ℤ) : Integrable
      (fun ω ↦ f (L⁻¹ • latticePoint x) * g (L⁻¹ • latticePoint y) * (ω x * ω y))
      (boxGibbs d J ρ R) :=
    ((h2 x).integrable_mul (h2 y)).const_mul _
  have h (ω : (Fin d → ℤ) → ℝ) : rescaledField L R s f ω * rescaledField L R s g ω =
      s⁻¹ * ∑ x ∈ Icc (-(R : Fin d → ℤ)) R, ∑ y ∈ Icc (-(R : Fin d → ℤ)) R,
        f (L⁻¹ • latticePoint x) * g (L⁻¹ • latticePoint y) * (ω x * ω y) := by
    rw [rescaledField, rescaledField, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hs,
      sum_mul_sum]
    simp only [mul_mul_mul_comm]
  simp_rw [h, integral_const_mul]
  rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
  simp_rw [integral_finsetSum _ fun y _ ↦ hint _ y, integral_const_mul]

/-- For `0 < L`, the rescaled field of the indicator function of the cube `[-1, 1]^d` in the box
`V_R` is the normalised sum of the spins over the part of the block of scale `L` in `V_R`, which is
the whole block when `L ≤ R`. -/
theorem rescaledField_indicator (hL : 0 < L) :
    rescaledField L R s ({y | ∀ i, |y i| ≤ 1}.indicator 1) ω =
      (√s)⁻¹ * ∑ x ∈ Icc (-((min ⌊L⌋₊ R : ℕ) : Fin d → ℤ)) (min ⌊L⌋₊ R : ℕ), ω x := by
  rw [rescaledField, ← Icc_neg_natCast_inter_Icc_neg_natCast, inter_comm, ← filter_mem_eq_inter,
    sum_filter]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  simp_rw [← abs_inv_smul_latticePoint_le_one_iff_mem_Icc hL]
  simp [Set.indicator]

/-- **Normalisation.** For `0 < L`, normalised by the block second moment when this is not zero,
the rescaled field of the indicator function of the cube `[-1, 1]^d` has second moment `1`. -/
theorem integral_rescaledField_indicator_sq (hL : 0 < L)
    (h : blockSecondMoment d J ρ L R ≠ 0) :
    ∫ ω, rescaledField L R (blockSecondMoment d J ρ L R)
      ({y | ∀ i, |y i| ≤ 1}.indicator 1) ω ^ 2 ∂boxGibbs d J ρ R = 1 := by
  have hblock : ∫ ω, (∑ x ∈ Icc (-((min ⌊L⌋₊ R : ℕ) : Fin d → ℤ)) (min ⌊L⌋₊ R : ℕ), ω x) ^ 2
      ∂boxGibbs d J ρ R = blockSecondMoment d J ρ L R := by
    rw [blockSecondMoment]
    refine integral_congr_ae ?_
    filter_upwards [ae_boxGibbs_sum_Icc_eq J ρ ⌊L⌋₊] with ω hω
    rw [hω]
  simp_rw [rescaledField_indicator L _ _ hL, mul_pow, integral_const_mul, inv_pow,
    Real.sq_sqrt (blockSecondMoment_nonneg L R J ρ), hblock]
  exact inv_mul_cancel₀ h

/-- A probability measure on `ℝ` that gives no mass to either open half-line at `0` is `δ₀`. -/
private theorem eq_dirac_zero_of_measure_Ioi_eq_zero_of_measure_Iio_eq_zero
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hpos : ρ (Set.Ioi 0) = 0)
    (hneg : ρ (Set.Iio 0) = 0) : ρ = Measure.dirac 0 := by
  have hae : (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ 0 :=
    measure_mono_null (fun t ht ↦ (lt_or_gt_of_ne ht).symm) (measure_union_null hpos hneg)
  rw [← Measure.map_id (μ := ρ), Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- Almost every configuration of independent spins with law `δ₀` vanishes. -/
private theorem ae_pi_dirac_zero_eq_zero {ι : Type*} [Fintype ι] :
    ∀ᵐ φ ∂Measure.pi fun _ : ι ↦ Measure.dirac (0 : ℝ), φ = 0 := by
  have h (x : ι) : ∀ᵐ φ ∂Measure.pi fun _ : ι ↦ Measure.dirac (0 : ℝ), φ x = 0 :=
    (Measure.tendsto_eval_ae_ae (i := x)).eventually (p := fun t ↦ t = 0) (by simp [ae_dirac_eq])
  filter_upwards [ae_all_iff.mpr h] with φ hφ using funext hφ

/-- For a stable triple with a probability single-site measure `ρ` and square integrable spins,
the block second moment vanishes exactly for `ρ = δ₀`. -/
theorem blockSecondMoment_eq_zero_iff [IsProbabilityMeasure ρ]
    (hZ : partitionFunction (J ∘ Sym2.map ((↑) : Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ ≠ ∞)
    (h2 : ∀ x, MemLp (fun ω ↦ ω x) 2 (boxGibbs d J ρ R)) :
    blockSecondMoment d J ρ L R = 0 ↔ ρ = Measure.dirac 0 := by
  -- The Gibbs measure and the product measure have the same null sets, so the block second moment
  -- vanishes exactly when the block spin vanishes almost surely for the product measure.
  rw [blockSecondMoment, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (memLp_finsetSum _ fun x _ ↦ h2 x).integrable_sq]
  simp only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff]
  rw [ae_boxGibbs_iff hZ (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  constructor
  · intro h
    -- An open half-line at `0` is `ρ`-null: otherwise all spins lie in it with positive
    -- probability, and then the block spin is not zero.
    have hsign (c : ℝ) : ρ {t | 0 < c * t} = 0 := by
      have h0 : Measure.pi (fun _ : Icc (-(R : Fin d → ℤ)) R ↦ ρ)
          (Set.univ.pi fun _ ↦ {t | 0 < c * t}) = 0 := by
        refine measure_mono_null (fun φ hφ ↦ ?_) (ae_iff.mp h)
        rw [Set.mem_ofPred_eq]
        intro h0
        have h0R (n : ℕ) : (0 : Fin d → ℤ) ∈ Icc (-(n : Fin d → ℤ)) n :=
          mem_Icc_neg_iff_forall_abs_le.mpr fun _ ↦ by simp
        have hpos :
            0 < ∑ x ∈ Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊, c * Function.extend Subtype.val φ 0 x := by
          refine sum_pos' (fun x _ ↦ ?_) ⟨0, h0R _, ?_⟩
          · by_cases hx : x ∈ Icc (-(R : Fin d → ℤ)) R
            · exact (Function.extend_val_apply hx).symm ▸ (hφ _ trivial).le
            · rw [Function.extend_val_apply' hx, Pi.zero_apply, mul_zero]
          · exact (Function.extend_val_apply (h0R R)).symm ▸ hφ _ trivial
        rw [← mul_sum, h0, mul_zero] at hpos
        exact hpos.false
      rw [Measure.pi_pi, prod_const] at h0
      exact eq_zero_of_pow_eq_zero h0
    exact eq_dirac_zero_of_measure_Ioi_eq_zero_of_measure_Iio_eq_zero
      ((congrArg ρ (by ext; simp)).trans (hsign 1))
      ((congrArg ρ (by ext; simp)).trans (hsign (-1)))
  · rintro rfl
    filter_upwards [ae_pi_dirac_zero_eq_zero] with φ rfl
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ Icc (-(R : Fin d → ℤ)) R
    · rw [Function.extend_val_apply hx, Pi.zero_apply]
    · exact Function.extend_val_apply' hx

end TauCeti.LatticeFieldTheory
