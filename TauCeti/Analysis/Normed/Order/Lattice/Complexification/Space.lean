/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Basic
public import TauCeti.Analysis.Normed.Order.Lattice.Power.Norm
import TauCeti.Analysis.Normed.Order.Lattice.Basic
import TauCeti.Algebra.Order.Module.Lattice
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Complex Banach lattices

A `TauCeti.LatticeComplexification E Z` identifies a complex normed space `Z` with the
complexification of a real normed lattice `E`, with norm given by the lattice modulus
`|x + i y| = (|x|² + |y|²)^(1/2)`. The modulus is the least upper bound of the real parts
of the scalar multiples by the closed unit disc. This gives its order triangle inequality,
complex homogeneity and continuity without a representation of the lattice by functions.

The coordinate equivalence `TauCeti.LatticeComplexification.coordsCLE` compares the lattice
norm with the Taylor norm. It allows operators on the real part to be complexified using
`ContinuousLinearMap.complexify` and then transported to the given complex space.

For a real Banach lattice, `TauCeti.LatticeComplexification.Space` carries the lattice norm
on a separate copy of the coordinate space, as in `TauCeti.GaussianComplexification` for
Gaussian norms. The comparison with the Taylor norm gives completeness.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Appendix F, §§F.1–F.2 (real lattice power sums).
-/

public noncomputable section

open scoped ComplexConjugate ENNReal Real

namespace TauCeti

namespace Complexification

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E]
  {z w : Complexification E} {u v t : E}

/-- The lattice modulus is the least upper bound of the real parts of the multiples by
scalars in the closed unit disc. -/
theorem latticePower_iff_isLUB_re_smul :
    LatticePower 2 ![z.re, z.im] u ↔
      IsLUB ((fun c : ℂ ↦ (c • z).re) '' Metric.closedBall 0 1) u := by
  rw [latticePower_two_fin_two_iff]
  suffices h : (fun c : ℂ ↦ c.re • z.re + c.im • z.im) '' Metric.closedBall 0 1 =
      (fun c : ℂ ↦ (c • z).re) '' Metric.closedBall 0 1 by rw [h]
  ext x
  constructor <;> rintro ⟨c, hc, rfl⟩ <;>
    exact ⟨conj c, by simpa using hc, by simp [sub_eq_add_neg]⟩

/-- Order triangle inequality for lattice moduli of complex vectors. -/
theorem le_add_of_latticePower [IsOrderedAddMonoid E]
    (hs : LatticePower 2 ![(z + w).re, (z + w).im] t)
    (hz : LatticePower 2 ![z.re, z.im] u) (hw : LatticePower 2 ![w.re, w.im] v) :
    t ≤ u + v :=
  LatticePower.le_add (by simpa using hs) hz hw

variable [PosSMulMono ℝ E]

/-- The upper bound for homogeneity, applied also to the inverse scalar. -/
private theorem le_norm_smul_of_latticePower {c : ℂ}
    (hs : LatticePower 2 ![(c • z).re, (c • z).im] v)
    (hz : LatticePower 2 ![z.re, z.im] u) : v ≤ ‖c‖ • u := by
  apply (latticePower_iff_isLUB_re_smul.mp hs).2
  rintro _ ⟨a, ha, rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  have h : a * NormedSpace.normalize c ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [mem_closedBall_zero_iff, norm_mul, NormedSpace.norm_normalize hc] using ha
  have he : a * c = ‖c‖ • (a * NormedSpace.normalize c) := by
    rw [← mul_smul_comm, NormedSpace.norm_smul_normalize]
  dsimp only
  rw [smul_smul, he, smul_assoc, real_smul_re]
  exact smul_le_smul_of_nonneg_left
    ((latticePower_iff_isLUB_re_smul.mp hz).1 ⟨_, h, rfl⟩) (norm_nonneg _)

/-- The lattice modulus of a complex scalar multiple scales by the scalar norm. -/
theorem eq_norm_smul_of_latticePower {c : ℂ} (hs : LatticePower 2 ![(c • z).re, (c • z).im] v)
    (hz : LatticePower 2 ![z.re, z.im] u) : v = ‖c‖ • u := by
  refine le_antisymm (le_norm_smul_of_latticePower hs hz) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hs.nonneg
  have h : u ≤ ‖c⁻¹‖ • v :=
    le_norm_smul_of_latticePower (c := c⁻¹) (by rwa [inv_smul_smul₀ hc]) hs
  simpa only [norm_inv, smul_inv_smul₀ (norm_ne_zero_iff.mpr hc)] using
    smul_le_smul_of_nonneg_left h (norm_nonneg c)

end Complexification

/-- A complex normed space with real part `E` whose norm is given by the lattice square sum
of the real and imaginary coordinates. The coordinates uniquely determine the modulus. -/
structure LatticeComplexification (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Z] [NormedSpace ℂ Z] where
  /-- Algebraic coordinates in the complexification with Taylor norm. -/
  coords : Z ≃ₗ[ℂ] Complexification E
  /-- The lattice-valued modulus. -/
  modulus : Z → E
  /-- The modulus is the lattice square sum of the coordinates. -/
  modulus_spec : ∀ z, LatticePower 2 ![(coords z).re, (coords z).im] (modulus z)
  /-- The complex norm is the norm of the modulus. -/
  norm_modulus : ∀ z, ‖modulus z‖ = ‖z‖

namespace LatticeComplexification

open Complexification

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (L : LatticeComplexification E Z)

attribute [simp] norm_modulus

/-- Two lattice complexifications with the same coordinate map agree. -/
@[ext]
theorem ext {L L' : LatticeComplexification E Z} (h : L.coords = L'.coords) : L = L' := by
  have hm : L.modulus = L'.modulus := by
    funext z
    exact (L.modulus_spec z).unique (by rw [h]; exact L'.modulus_spec z)
  cases L
  cases L'
  simp_all only

/-- The modulus is the only vector that is a lattice square sum of the two coordinates. -/
theorem modulus_eq_iff {z : Z} {u : E} :
    L.modulus z = u ↔ LatticePower 2 ![(L.coords z).re, (L.coords z).im] u :=
  ⟨fun h ↦ h ▸ L.modulus_spec z, (L.modulus_spec z).unique⟩

/-- The modulus is nonnegative in the real lattice. -/
theorem modulus_nonneg (z : Z) : 0 ≤ L.modulus z :=
  (L.modulus_spec z).nonneg

@[simp]
theorem modulus_eq_zero_iff {z : Z} : L.modulus z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_modulus, norm_eq_zero]

@[simp]
theorem modulus_zero : L.modulus 0 = 0 := L.modulus_eq_zero_iff.mpr rfl

/-- The moduli of a family vanish only for the zero family. -/
@[simp]
theorem modulus_comp_eq_zero_iff {ι : Type*} {x : ι → Z} :
    (fun i ↦ L.modulus (x i)) = 0 ↔ x = 0 := by
  simp [funext_iff]

/-- The norm of the lattice `ℓᵖ` sum of the moduli vanishes only for the zero family. The
simplifier proves this in two steps, by `latticePowerENorm_eq_zero_iff` and
`modulus_comp_eq_zero_iff`. -/
theorem latticePowerENorm_modulus_eq_zero_iff [IsOrderedAddMonoid E] [HasSolidNorm E]
    [IsOrderedModule ℝ E] [CompleteSpace E] {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {x : ι → Z} :
    latticePowerENorm p (fun i ↦ L.modulus (x i)) = 0 ↔ x = 0 := by
  simp

/-- The modulus is the least upper bound of the real parts of the multiples by scalars in the
closed unit disc. -/
theorem modulus_le_iff {z : Z} {a : E} :
    L.modulus z ≤ a ↔ ∀ c : ℂ, ‖c‖ ≤ 1 → (c • L.coords z).re ≤ a := by
  simp only [isLUB_le_iff (latticePower_iff_isLUB_re_smul.mp (L.modulus_spec z)),
    mem_upperBounds, Set.forall_mem_image, mem_closedBall_zero_iff]

/-- The real part of any multiple by a scalar in the unit disc is bounded by the modulus. -/
theorem re_smul_le_modulus {c : ℂ} (hc : ‖c‖ ≤ 1) (z : Z) :
    (c • L.coords z).re ≤ L.modulus z :=
  L.modulus_le_iff.mp le_rfl c hc

/-- The modulus dominates the absolute value of the real coordinate. -/
theorem abs_re_le_modulus (z : Z) : |(L.coords z).re| ≤ L.modulus z :=
  (L.modulus_spec z).abs_le 0

/-- The modulus dominates the absolute value of the imaginary coordinate. -/
theorem abs_im_le_modulus (z : Z) : |(L.coords z).im| ≤ L.modulus z :=
  (L.modulus_spec z).abs_le 1

@[simp]
theorem modulus_neg (z : Z) : L.modulus (-z) = L.modulus z :=
  L.modulus_eq_iff.mpr (by simpa using latticePower_neg_iff.mpr (L.modulus_spec z))

/-- The Taylor norm of the coordinates is at most the lattice norm. -/
theorem norm_coords_le [HasSolidNorm E] (z : Z) : ‖L.coords z‖ ≤ ‖z‖ := by
  simpa using norm_le_norm_of_latticePower (L.modulus_spec z)

/-- The lattice modulus is homogeneous with respect to the complex absolute value. -/
@[simp]
theorem modulus_smul [PosSMulMono ℝ E] (c : ℂ) (z : Z) : L.modulus (c • z) = ‖c‖ • L.modulus z :=
  eq_norm_smul_of_latticePower (by rw [← map_smul]; exact L.modulus_spec _) (L.modulus_spec z)

variable [IsOrderedAddMonoid E]

/-- The modulus is subadditive in the lattice order. -/
theorem modulus_add_le (z w : Z) : L.modulus (z + w) ≤ L.modulus z + L.modulus w :=
  le_add_of_latticePower (by rw [← map_add]; exact L.modulus_spec _) (L.modulus_spec z)
    (L.modulus_spec w)

section Real

variable [IsOrderedModule ℝ E]

/-- The modulus on the real copy agrees with lattice absolute value. -/
@[simp]
theorem modulus_ofReal (x : E) : L.modulus (L.coords.symm (ofReal x)) = |x| := by
  refine le_antisymm (L.modulus_le_iff.mpr fun c hc ↦ ?_)
    (by simpa using L.abs_re_le_modulus (L.coords.symm (ofReal x)))
  simp only [LinearEquiv.apply_symm_apply, smul_re, ofReal_re, ofReal_im, smul_zero, sub_zero]
  refine (le_abs_self _).trans ?_
  rw [TauCeti.abs_smul]
  exact smul_le_of_le_one_left (abs_nonneg x) ((Complex.abs_re_le_norm c).trans hc)

/-- The sum of the absolute values of the coordinates dominates the lattice modulus. -/
theorem modulus_le_abs_re_add_abs_im (z : Z) :
    L.modulus z ≤ |(L.coords z).re| + |(L.coords z).im| := by
  have h := L.modulus_add_le (L.coords.symm (ofReal (L.coords z).re))
    (Complex.I • L.coords.symm (ofReal (L.coords z).im))
  rw [← map_smul, ← map_add, re_add_I_smul_im, LinearEquiv.symm_apply_apply] at h
  simpa using h

/-- The real copy of `E` is embedded isometrically. -/
@[simp]
theorem norm_coords_symm_ofReal [HasSolidNorm E] (x : E) :
    ‖L.coords.symm (ofReal x)‖ = ‖x‖ := by
  rw [← L.norm_modulus, L.modulus_ofReal, norm_abs_eq_norm]

end Real

section Contraction

/-- Reverse triangle inequality in the lattice order. -/
theorem abs_modulus_sub_modulus_le (z w : Z) :
    |L.modulus z - L.modulus w| ≤ L.modulus (z - w) := by
  have h (x y : Z) : L.modulus x - L.modulus y ≤ L.modulus (x - y) := by
    rw [sub_le_iff_le_add]
    simpa using L.modulus_add_le (x - y) y
  refine abs_le'.mpr ⟨h z w, ?_⟩
  rw [neg_sub, ← L.modulus_neg (z - w), neg_sub]
  exact h w z

variable [HasSolidNorm E]

/-- The modulus is a contraction from the complex norm to the real lattice norm. -/
theorem norm_modulus_sub_modulus_le (z w : Z) : ‖L.modulus z - L.modulus w‖ ≤ ‖z - w‖ := by
  rw [← L.norm_modulus (z - w)]
  exact norm_le_norm_of_abs_le_abs ((L.abs_modulus_sub_modulus_le z w).trans (le_abs_self _))

/-- The lattice modulus is 1-Lipschitz. -/
theorem lipschitzWith_modulus : LipschitzWith 1 L.modulus :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using L.norm_modulus_sub_modulus_le z w

end Contraction

variable [IsOrderedModule ℝ E] [HasSolidNorm E]

/-- The lattice norm is at most `π / 2` times the Taylor norm of the coordinates. -/
theorem norm_le_pi_div_two_mul_norm_coords (z : Z) : ‖z‖ ≤ π / 2 * ‖L.coords z‖ := by
  simpa using norm_le_pi_div_two_mul_norm_of_latticePower (L.modulus_spec z)

/-- The coordinates identify the lattice and Taylor complexifications topologically, with the
bounds `norm_coords_le` and `norm_le_pi_div_two_mul_norm_coords`. -/
def coordsCLE : Z ≃L[ℂ] Complexification E :=
  L.coords.toContinuousLinearEquivOfBounds 1 (π / 2)
    (fun z ↦ by simpa using L.norm_coords_le z)
    (fun w ↦ by simpa using L.norm_le_pi_div_two_mul_norm_coords (L.coords.symm w))

@[simp]
theorem coordsCLE_apply (z : Z) : L.coordsCLE z = L.coords z := (rfl)

@[simp]
theorem coordsCLE_symm_apply (w : Complexification E) :
    L.coordsCLE.symm w = L.coords.symm w := (rfl)

/-- The lattice norm is complete whenever the real part is complete. -/
theorem completeSpace [CompleteSpace E] (L : LatticeComplexification E Z) : CompleteSpace Z :=
  (L.coordsCLE.isUniformEmbedding.isUniformInducing.completeSpace_congr
    L.coordsCLE.surjective).2 inferInstance

/-- The complexification with the lattice norm. The carrier is exposed to reuse the
algebraic instances of the Taylor complexification. -/
@[expose] def Space (E : Type*) := Complexification E

namespace Space

section Algebra

variable {F : Type*} [AddCommGroup F]

instance : AddCommGroup (Space F) := Complexification.instAddCommGroup

variable [Module ℝ F]

instance : Module ℂ (Space F) := inferInstanceAs (Module ℂ (Complexification F))

/-- The algebraic identification with the Taylor complexification. -/
def equiv : Space F ≃ₗ[ℂ] Complexification F := LinearEquiv.refl ℂ _

end Algebra

variable [CompleteSpace E]

/-- The canonical lattice modulus, defined by existence of finite lattice square sums. -/
def modulus (z : Space E) : E :=
  (existsUnique_latticePower 2 ![(equiv z).re, (equiv z).im]).choose

/-- The canonical modulus is the lattice square sum of the two coordinates. -/
theorem modulus_spec (z : Space E) :
    LatticePower 2 ![(equiv z).re, (equiv z).im] (modulus z) :=
  (existsUnique_latticePower 2 ![(equiv z).re, (equiv z).im]).choose_spec.1

instance : Norm (Space E) := ⟨fun z ↦ ‖modulus z‖⟩

/-- The norm on the canonical carrier is the real norm of its modulus. -/
theorem norm_def (z : Space E) : ‖z‖ = ‖modulus z‖ := (rfl)

private theorem normedSpaceCore : NormedSpace.Core ℂ (Space E) where
  norm_nonneg z := by rw [norm_def]; exact norm_nonneg _
  norm_smul c z := by
    have h := modulus_spec (c • z)
    rw [map_smul] at h
    rw [norm_def, eq_norm_smul_of_latticePower h (modulus_spec z), norm_smul, norm_norm, norm_def z]
  norm_triangle z w := by
    have h := modulus_spec (z + w)
    rw [map_add] at h
    rw [norm_def, norm_def z, norm_def w]
    exact (norm_le_norm_of_le_of_nonneg (le_add_of_latticePower h (modulus_spec z) (modulus_spec w))
      h.nonneg).trans (norm_add_le _ _)
  norm_eq_zero_iff z := by
    rw [norm_def, ← equiv.map_eq_zero_iff, ← norm_eq_zero (a := equiv z)]
    constructor
    · intro h
      exact le_antisymm ((norm_le_norm_of_latticePower (modulus_spec z)).trans_eq h)
        (norm_nonneg _)
    · intro h
      have hle := norm_le_pi_div_two_mul_norm_of_latticePower (modulus_spec z)
      rw [h, mul_zero] at hle
      exact le_antisymm hle (norm_nonneg _)

/-- The additive group norm given by the lattice square sum. -/
instance : NormedAddCommGroup (Space E) :=
  .ofCore (𝕜 := ℂ) (by exact normedSpaceCore)

/-- The lattice norm is a complex vector space norm. -/
instance : NormedSpace ℂ (Space E) :=
  .ofCore (𝕜 := ℂ) (by exact normedSpaceCore)

variable (E) in
/-- The lattice complexification of a real Banach lattice on its canonical carrier. -/
def model : LatticeComplexification E (Space E) where
  coords := equiv
  modulus := modulus
  modulus_spec := modulus_spec
  norm_modulus z := (norm_def z).symm

/-- Use the general coordinate laws to simplify expressions on the canonical carrier. -/
@[simp]
theorem equiv_eq_model_coords : equiv (F := E) = (model E).coords := (rfl)

/-- Use the general modulus laws to simplify expressions on the canonical carrier. -/
@[simp]
theorem modulus_eq_model_modulus : modulus (E := E) = (model E).modulus := (rfl)

/-- Completeness of the canonical lattice complexification. -/
instance : CompleteSpace (Space E) := (model E).completeSpace

end Space

end LatticeComplexification

universe u

/-- Every real Banach lattice is the real part of a complex Banach lattice in the same
universe, with norm given by the lattice modulus. -/
theorem exists_latticeComplexification (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] [CompleteSpace E] :
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℂ Z) (_ : CompleteSpace Z),
      Nonempty (LatticeComplexification E Z) :=
  ⟨LatticeComplexification.Space E, inferInstance, inferInstance, inferInstance,
    ⟨LatticeComplexification.Space.model E⟩⟩

end TauCeti
