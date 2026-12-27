/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Hilbert.Holomorphy
public import TauCeti.NumberTheory.ModularForms.Hilbert.Slash
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# The unitary slash for Hilbert modular forms

The unitary normalization uses the positive real power of the determinant at each place
with exponent `k w / 2`, as in the transformation law of the LMFDB knowl `mf.hilbert`.
The denominator has integral exponent even at odd weights. We keep the notation `f ∣[k] g`
for the arithmetic normalization of Dembélé and Voight, *Explicit methods for Hilbert
modular forms*, §7 (7.10), and write `unitarySlash k g f` for the other right action.

The ratio of the two multipliers is a power of the field norm of the determinant.
The two transformation laws therefore agree on groups whose determinants are units of the
ring of integers. Under the unitary action the weighted height of a function transforms
by precomposition alone, also for matrices outside those groups.
-/

public section

open NumberField UpperHalfPlane
open scoped ModularForm Manifold

namespace TauCeti.HilbertModularForm

variable {F : Type*} [Field F] [Fintype (InfinitePlace F)]

section Unitary

variable [IsTotallyReal F]

/-- The unitary multiplier at weight `k`, with real determinant powers. -/
noncomputable def unitarySlashFactor (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) : ℂ :=
  ∏ w, ((w.realEmbedding (det₀ g) ^ ((k w : ℝ) / 2) : ℝ) : ℂ) *
    denom (w.toGLReal g.val) (z w) ^ (-k w)

/-- The unitary multiplier is a product of local factors over the infinite places. -/
theorem unitarySlashFactor_def (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) :
    unitarySlashFactor k g z =
      ∏ w, ((w.realEmbedding (det₀ g) ^ ((k w : ℝ) / 2) : ℝ) : ℂ) *
        denom (w.toGLReal g.val) (z w) ^ (-k w) := (rfl)

/-- The identity has unitary multiplier one. -/
@[simp]
theorem unitarySlashFactor_one (k : Weight F) (z : UpperHalfSpace F) :
    unitarySlashFactor k 1 z = 1 := by
  simp [unitarySlashFactor_def, denom_one]

/-- The unitary multiplier satisfies the cocycle law for the Hilbert action. -/
theorem unitarySlashFactor_mul (k : Weight F) (g h : gl2Pos F) (z : UpperHalfSpace F) :
    unitarySlashFactor k (g * h) z =
      unitarySlashFactor k g (h • z) * unitarySlashFactor k h z := by
  simp only [unitarySlashFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hp (a : gl2Pos F) : 0 ≤ w.realEmbedding (det₀ a) := by
    rw [← det_toGLReal]
    exact (det_toGLReal_pos a w).le
  rw [denom_toGLReal_mul, det₀_mul, map_mul, Real.mul_rpow (hp g) (hp h), Complex.ofReal_mul,
    mul_zpow]
  ring

/-- The unitary multiplier is nonzero everywhere on Hilbert upper half-space. -/
theorem unitarySlashFactor_ne_zero (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) :
    unitarySlashFactor k g z ≠ 0 := by
  have h := unitarySlashFactor_mul k g⁻¹ g z
  simp only [inv_mul_cancel, unitarySlashFactor_one] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

/-- The multiplier is holomorphic as a function of the point in Hilbert upper half-space. -/
theorem isHolomorphic_unitarySlashFactor (k : Weight F) (g : gl2Pos F) :
    IsHolomorphic (unitarySlashFactor k g) := by
  rw [isHolomorphic_iff_mdifferentiable]
  simp only [funext (unitarySlashFactor_def k g)]
  refine ContMDiff.mdifferentiable (n := 1) ?_ one_ne_zero
  refine contMDiff_finsetProd fun w _ ↦ contMDiff_const.mul ?_
  exact (contMDiff_denom_zpow _ _).comp (contMDiff_apply (i := w))

/-- The unitary slash by `g` as a complex-linear operator on functions. -/
noncomputable def unitarySlash (k : Weight F) (g : gl2Pos F) :
    Module.End ℂ (UpperHalfSpace F → ℂ) :=
  LinearMap.pi fun z ↦ unitarySlashFactor k g z • LinearMap.proj (g • z)

/-- Evaluate the unitary slash using the multiplier and the Hilbert action. -/
theorem unitarySlash_apply (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) :
    unitarySlash k g f z = unitarySlashFactor k g z * f (g • z) := (rfl)

/-- The identity matrix acts trivially. -/
@[simp]
theorem unitarySlash_one (k : Weight F) : unitarySlash k 1 = LinearMap.id := by
  ext f z
  simp [unitarySlash_apply]

/-- The unitary slash is a right action. -/
theorem unitarySlash_mul (k : Weight F) (g h : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    unitarySlash k (g * h) f = unitarySlash k h (unitarySlash k g f) := by
  funext z
  simp only [unitarySlash_apply, unitarySlashFactor_mul, mul_smul]
  ring

/-- The unitary slash preserves holomorphy. -/
theorem IsHolomorphic.unitarySlash {f : UpperHalfSpace F → ℂ} (hf : IsHolomorphic f)
    (k : Weight F) (g : gl2Pos F) : IsHolomorphic (unitarySlash k g f) := by
  rw [funext (unitarySlash_apply k g f)]
  simpa only [Pi.mul_def] using (isHolomorphic_unitarySlashFactor k g).mul (hf.comp_smul g)

/-- Holomorphy can be tested after any unitary slash. -/
@[simp]
theorem isHolomorphic_unitarySlash_iff (k : Weight F) (g : gl2Pos F)
    {f : UpperHalfSpace F → ℂ} : IsHolomorphic (unitarySlash k g f) ↔ IsHolomorphic f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.unitarySlash k g⟩
  simpa [← unitarySlash_mul] using hf.unitarySlash k g⁻¹

end Unitary

section Comparison

variable [IsTotallyReal F] [NumberField F]

/-- The arithmetic multiplier differs from the unitary one by a power of the field norm.
The exponent is the same at every place, including for nonparallel weights. -/
theorem slashFactor_eq_mul_unitarySlashFactor (k : Weight F) (g : gl2Pos F)
    (z : UpperHalfSpace F) :
    slashFactor k g z =
      (((Algebra.norm ℚ (det₀ g) : ℝ) ^ (((k.top : ℝ) - 2) / 2) : ℝ) : ℂ) *
        unitarySlashFactor k g z := by
  have hp (w : InfinitePlace F) : 0 < w.realEmbedding (det₀ g) := by
    rw [← det_toGLReal]
    exact det_toGLReal_pos g w
  have hnorm : (∏ w : InfinitePlace F, w.realEmbedding (det₀ g)) =
      (Algebra.norm ℚ (det₀ g) : ℝ) := by
    rw [← TauCeti.NumberField.InfinitePlace.prod_embedding_of_isReal_eq_norm]
    -- The product in the norm theorem uses the number field's canonical enumeration.
    exact Finset.prod_congr (by congr!) fun _ _ ↦ rfl
  rw [slashFactor_def, unitarySlashFactor_def, ← hnorm,
    ← Real.finsetProd_rpow _ _ (fun w _ ↦ (hp w).le), Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hm : (k w : ℝ) + 2 * (k.m w : ℝ) = k.top := by
    exact_mod_cast k.apply_add_two_mul_m w
  have hexp : ((k.top : ℝ) - 2) / 2 + (k w : ℝ) / 2 = ((k w + k.m w - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (hp w), hexp, Real.rpow_intCast,
    Complex.ofReal_zpow]

/-- **Comparison of the slash normalizations.** The arithmetic slash is the unitary slash
times the determinant norm raised to `(k₀ - 2) / 2`. -/
theorem slash_eq_smul_unitarySlash (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    f ∣[k] g =
      (((Algebra.norm ℚ (det₀ g) : ℝ) ^ (((k.top : ℝ) - 2) / 2) : ℝ) : ℂ) •
        unitarySlash k g f := by
  funext z
  rw [slash_apply, slashFactor_eq_mul_unitarySlashFactor, Pi.smul_apply, smul_eq_mul,
    unitarySlash_apply, mul_assoc]

/-- The two slashes agree exactly for the zero function, in top weight two, or at a
matrix whose determinant has norm one. -/
theorem slash_eq_unitarySlash_iff (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    f ∣[k] g = unitarySlash k g f ↔ f = 0 ∨ k.top = 2 ∨ Algebra.norm ℚ (det₀ g) = 1 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [or_iff_right hf, slash_eq_smul_unitarySlash]
  by_cases hk : k.top = 2
  · simp [hk]
  have hne : unitarySlash k g f ≠ 0 := by
    intro h
    apply hf
    simpa [← unitarySlash_mul] using congrArg (unitarySlash k g⁻¹) h
  have he : ((k.top : ℝ) - 2) / 2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hk)) two_ne_zero
  have hn : 0 ≤ (Algebra.norm ℚ (det₀ g) : ℝ) := by
    exact_mod_cast norm_nonneg_of_isTotallyPositive (isTotallyPositive_det₀ g)
  constructor
  · intro h
    have hpow := smul_left_injective ℂ hne (h.trans (one_smul ℂ _).symm)
    right
    apply (Rat.cast_injective (α := ℝ))
    rw [Rat.cast_one, ← Real.rpow_left_inj hn zero_le_one he]
    simpa using hpow
  · rintro (h | h)
    · contradiction
    · simp [h]

/-- The arithmetic and unitary slashes agree when the determinant is a unit of the ring
of integers. Total positivity follows from membership in `gl2Pos F`. -/
theorem slash_eq_unitarySlash_of_det₀_eq_unit (k : Weight F) {g : gl2Pos F}
    {u : (𝓞 F)ˣ} (hu : det₀ g = ((u : 𝓞 F) : F)) (f : UpperHalfSpace F → ℂ) :
    f ∣[k] g = unitarySlash k g f := by
  have hp : IsTotallyPositive ((u : 𝓞 F) : F) := hu ▸ isTotallyPositive_det₀ g
  refine (slash_eq_unitarySlash_iff k g f).mpr (.inr (.inr ?_))
  rw [hu, ← Algebra.coe_norm_int, u.norm_eq_one_of_isTotallyPositive hp, Int.cast_one]

/-- On any subgroup with integral unit determinants, the arithmetic and unitary
transformation laws cut out the same invariant functions. -/
theorem forall_slash_eq_self_iff_forall_unitarySlash_eq_self (k : Weight F)
    {Γ : Subgroup (gl2Pos F)}
    (hΓ : ∀ g ∈ Γ, ∃ u : (𝓞 F)ˣ, ((u : 𝓞 F) : F) = det₀ g) (f : UpperHalfSpace F → ℂ) :
    (∀ g ∈ Γ, f ∣[k] g = f) ↔ ∀ g ∈ Γ, unitarySlash k g f = f := by
  refine forall_congr' fun g ↦ forall_congr' fun hg ↦ ?_
  obtain ⟨u, hu⟩ := hΓ g hg
  rw [slash_eq_unitarySlash_of_det₀_eq_unit k hu.symm]

end Comparison

section Height

/-- The weighted height of a function at `z`. Its square gives the density of the
squared Petersson norm with respect to hyperbolic measure. -/
noncomputable def weightedHeight (k : Weight F) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) : ℝ :=
  ‖f z‖ * ∏ w, (z w).im ^ ((k w : ℝ) / 2)

/-- The height weights each imaginary coordinate with half its own weight. -/
theorem weightedHeight_def (k : Weight F) (f : UpperHalfSpace F → ℂ) (z : UpperHalfSpace F) :
    weightedHeight k f z = ‖f z‖ * ∏ w, (z w).im ^ ((k w : ℝ) / 2) := (rfl)

/-- The weighted height is nonnegative. -/
theorem weightedHeight_nonneg (k : Weight F) (f : UpperHalfSpace F → ℂ) (z : UpperHalfSpace F) :
    0 ≤ weightedHeight k f z := by
  rw [weightedHeight_def]
  exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun w _ ↦
    Real.rpow_nonneg (z w).im_pos.le _)

/-- The weighted height vanishes exactly at the zeros of the function. -/
@[simp]
theorem weightedHeight_eq_zero_iff (k : Weight F) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) : weightedHeight k f z = 0 ↔ f z = 0 := by
  have hp : 0 < ∏ w, (z w).im ^ ((k w : ℝ) / 2) :=
    Finset.prod_pos fun w _ ↦ Real.rpow_pos_of_pos (z w).im_pos _
  simp [weightedHeight_def, hp.ne']

/-- The weighted height of the zero function vanishes identically. -/
@[simp]
theorem weightedHeight_zero (k : Weight F) : weightedHeight k 0 = 0 := by
  funext z
  simp

/-- Scaling a function scales its weighted height by the absolute value of the scalar. -/
@[simp]
theorem weightedHeight_smul (k : Weight F) (c : ℂ) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) : weightedHeight k (c • f) z = ‖c‖ * weightedHeight k f z := by
  simp [weightedHeight_def, mul_assoc]

/-- The weighted height of a continuous function is continuous. -/
theorem continuous_weightedHeight (k : Weight F) {f : UpperHalfSpace F → ℂ} (hf : Continuous f) :
    Continuous (weightedHeight k f) := by
  rw [funext (weightedHeight_def k f)]
  refine hf.norm.mul (continuous_finsetProd _ fun w _ ↦ ?_)
  exact (continuous_im.comp (continuous_apply w)).rpow_const fun z ↦ .inl (z w).im_ne_zero

variable [IsTotallyReal F]

/-- The norm of the unitary multiplier accounts exactly for the change in the product
of imaginary parts with exponents `k w / 2`. -/
theorem norm_unitarySlashFactor_mul_prod_im_rpow (k : Weight F) (g : gl2Pos F)
    (z : UpperHalfSpace F) :
    ‖unitarySlashFactor k g z‖ * (∏ w, (z w).im ^ ((k w : ℝ) / 2)) =
      ∏ w, ((g • z) w).im ^ ((k w : ℝ) / 2) := by
  rw [unitarySlashFactor_def, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hd : 0 ≤ w.realEmbedding (det₀ g) := by
    rw [← det_toGLReal]
    exact (det_toGLReal_pos g w).le
  rw [im_smul_apply, Complex.normSq_eq_norm_sq,
    Real.div_rpow (mul_nonneg hd (z w).im_pos.le) (sq_nonneg _),
    Real.mul_rpow hd (z w).im_pos.le,
    Real.sq_rpow_div_two (norm_nonneg _), Real.rpow_intCast]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hd _),
    norm_zpow, norm_inv, zpow_neg, div_eq_mul_inv]
  ring

/-- The weighted height of the unitary slash is the translate of the weighted height. -/
theorem weightedHeight_unitarySlash (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) :
    weightedHeight k (unitarySlash k g f) z = weightedHeight k f (g • z) := by
  rw [weightedHeight_def, unitarySlash_apply, norm_mul, weightedHeight_def,
    ← norm_unitarySlashFactor_mul_prod_im_rpow]
  ring

variable [NumberField F]

/-- Under arithmetic slash, the weighted height also picks up the determinant norm factor. -/
theorem weightedHeight_slash (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) :
    weightedHeight k (f ∣[k] g) z =
      (Algebra.norm ℚ (det₀ g) : ℝ) ^ (((k.top : ℝ) - 2) / 2) * weightedHeight k f (g • z) := by
  have hn : 0 ≤ (Algebra.norm ℚ (det₀ g) : ℝ) := by
    exact_mod_cast norm_nonneg_of_isTotallyPositive (isTotallyPositive_det₀ g)
  rw [slash_eq_smul_unitarySlash, weightedHeight_smul, weightedHeight_unitarySlash,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn _)]

/-- If a matrix with integral unit determinant fixes a function under the arithmetic
slash, it preserves its weighted height. -/
theorem weightedHeight_smul_of_slash_eq_self {k : Weight F} {g : gl2Pos F}
    {u : (𝓞 F)ˣ} (hu : det₀ g = ((u : 𝓞 F) : F))
    {f : UpperHalfSpace F → ℂ} (hf : f ∣[k] g = f) (z : UpperHalfSpace F) :
    weightedHeight k f (g • z) = weightedHeight k f z := by
  rw [← weightedHeight_unitarySlash, ← slash_eq_unitarySlash_of_det₀_eq_unit k hu, hf]

end Height

end TauCeti.HilbertModularForm
