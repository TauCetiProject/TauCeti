/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import Mathlib.Algebra.Order.Ring.Abs
import TauCeti.RingTheory.Norm.Complex

/-!
# The positive norms of the archimedean Weil groups

For the complex Weil group the normalized absolute value is `z ↦ |z|²`. For the real Weil
group it is the absolute value of the reciprocity norm, so it restricts to the complex norm and
sends `j` to `1`. Both are continuous homomorphisms into the group of positive real units.

The identifications `W_ℂ = ℂˣ` and `W_ℝ^ab ≅ ℝˣ` (`WeilGroupReal.topologicalAbelianizationEquiv`,
through the reciprocity norm) send `x` to an element of Weil norm `|x|_v`, the normalized
absolute value; they belong to the geometric normalization of reciprocity. The
arithmetic normalization, the one of the nonarchimedean Artin map `weilArtinMap`, composes them
with `x ↦ x⁻¹`: `WeilGroupComplex.localWeilArtinEquiv` and `WeilGroupReal.localWeilArtinEquiv`.
For these the Weil norm of the Artin symbol of `x` is the inverse `|x|_v⁻¹` of the normalized
absolute value, `|x|²` at `ℂ` and `|x|` at `ℝ`, as at every nonarchimedean place
(`coe_weilAbsNormAbelianization_weilArtinMap`).

## References

* B. H. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2.
* T. J. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

namespace WeilGroupComplex

/-- The normalized absolute value `z ↦ |z|²` on `W_ℂ`, as a continuous group homomorphism. -/
def absNorm : WeilGroupComplex →ₜ* Units.posSubgroup ℝ where
  toMonoidHom := (Units.map (Complex.normSq : ℂ →* ℝ)).codRestrict _ fun z ↦
    (Units.mem_posSubgroup _).2 (Complex.normSq_pos.2 z.ne_zero)
  continuous_toFun :=
    (Continuous.units_map (Complex.normSq : ℂ →* ℝ) Complex.continuous_normSq).subtype_mk _

/-- The complex Weil norm is the square of the Euclidean norm. -/
@[simp]
theorem coe_absNorm (z : WeilGroupComplex) :
    ((absNorm z : ℝˣ) : ℝ) = ‖(z : ℂ)‖ ^ 2 :=
  Complex.normSq_eq_norm_sq _

/-- The kernel of the complex Weil norm is the unit circle. -/
theorem mem_ker_absNorm (z : WeilGroupComplex) :
    z ∈ absNorm.ker ↔ ‖(z : ℂ)‖ = 1 := by
  calc
    z ∈ absNorm.ker ↔ absNorm z = 1 := MonoidHom.mem_ker
    _ ↔ ‖(z : ℂ)‖ = 1 := by
      rw [← Subtype.coe_inj, ← Units.val_inj, coe_absNorm, OneMemClass.coe_one, Units.val_one,
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- Every positive real number occurs as a complex Weil norm. -/
theorem absNorm_surjective : Function.Surjective absNorm := by
  intro r
  have hr : (r : ℝˣ) ∈ normGroup ℝ ℂ := by
    rw [normGroup_real_complex]
    exact r.property
  obtain ⟨z, hz⟩ := mem_normGroup_iff.mp hr
  exact ⟨z, Subtype.ext (Units.ext ((Algebra.norm_complex_apply _).symm.trans hz))⟩

/-- **The arithmetic local Artin map of `ℂ`**, `z ↦ z⁻¹` from `ℂˣ` onto `W_ℂ = ℂˣ`. It is the
identification `W_ℂ = ℂˣ` composed with inversion, so that the Weil norm of the Artin symbol of
`z` is `|z|_ℂ⁻¹` (`coe_absNorm_localWeilArtinEquiv`), as for the arithmetic Artin map of a
nonarchimedean local field. -/
def localWeilArtinEquiv : ℂˣ ≃ₜ* WeilGroupComplex :=
  ContinuousMulEquiv.mk' (Homeomorph.inv ℂˣ) mul_inv

/-- The arithmetic Artin symbol of `z ∈ ℂˣ` is `z⁻¹ ∈ W_ℂ`. -/
@[simp]
theorem localWeilArtinEquiv_apply (z : ℂˣ) : localWeilArtinEquiv z = z⁻¹ :=
  (rfl)

/-- The Weil norm of the arithmetic Artin symbol of `z ∈ ℂˣ` is `|z|_ℂ⁻¹ = (|z|²)⁻¹`. -/
theorem coe_absNorm_localWeilArtinEquiv (z : ℂˣ) :
    ((absNorm (localWeilArtinEquiv z) : ℝˣ) : ℝ) = (‖(z : ℂ)‖ ^ 2)⁻¹ := by
  rw [localWeilArtinEquiv_apply, coe_absNorm, Units.val_inv_eq_inv_val, norm_inv, inv_pow]

end WeilGroupComplex

namespace WeilGroupReal

/-- The positive Weil norm on `W_ℝ`, obtained by taking the absolute value of `normHom`. -/
def absNorm : WeilGroupReal →ₜ* Units.posSubgroup ℝ where
  toMonoidHom := ((Units.map (absHom : ℝ →*₀ ℝ).toMonoidHom).comp norm).codRestrict _ fun w ↦
    (Units.mem_posSubgroup _).2 (abs_pos.2 (norm w).ne_zero)
  continuous_toFun :=
    ((Continuous.units_map (absHom : ℝ →*₀ ℝ).toMonoidHom continuous_abs).comp
      continuous_norm).subtype_mk _

/-- The real Weil norm is the absolute value of the reciprocity norm. -/
@[simp]
theorem coe_absNorm (w : WeilGroupReal) :
    ((absNorm w : ℝˣ) : ℝ) = |(norm w : ℝ)| :=
  (rfl)

/-- The positive real Weil norm restricts to the complex Weil norm on `W_ℂ`. -/
@[simp]
theorem absNorm_includeComplex (z : WeilGroupComplex) :
    absNorm (includeComplex z) = WeilGroupComplex.absNorm z := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_absNorm, WeilGroupComplex.coe_absNorm, coe_norm_includeComplex,
    abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]

/-- The element `j` has positive Weil norm `1`. -/
@[simp]
theorem absNorm_j : absNorm j = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp

/-- The positive real Weil norm is surjective. -/
theorem absNorm_surjective : Function.Surjective absNorm := by
  intro r
  obtain ⟨z, hz⟩ := WeilGroupComplex.absNorm_surjective r
  exact ⟨includeComplex z, (absNorm_includeComplex z).trans hz⟩

/-- The positive Weil norm on the topological abelianization of `W_ℝ`, through which `absNorm`
factors. -/
def absNormAbelianization : TopologicalAbelianization WeilGroupReal →ₜ* Units.posSubgroup ℝ :=
  TopologicalAbelianization.lift absNorm

/-- The norm on the abelianization agrees with the Weil norm on representatives. -/
@[simp]
theorem absNormAbelianization_mk (w : WeilGroupReal) :
    absNormAbelianization (w : TopologicalAbelianization WeilGroupReal) = absNorm w :=
  TopologicalAbelianization.lift_mk _ _

/-- The norm on the abelianization is the absolute value of its image in `ℝˣ`. -/
@[simp]
theorem coe_absNormAbelianization (w : TopologicalAbelianization WeilGroupReal) :
    ((absNormAbelianization w : ℝˣ) : ℝ) = |(topologicalAbelianizationEquiv w : ℝ)| := by
  induction w using QuotientGroup.induction_on with
  | H w => simp

/-- **The arithmetic local Artin map of `ℝ`**, `ℝˣ ≃ₜ* W_ℝ^ab`: it sends `x` to the class on which
the reciprocity norm takes the value `x⁻¹`. It is the identification
`topologicalAbelianizationEquiv` composed with inversion, so that the Weil norm of the Artin symbol
of `x` is `|x|⁻¹` (`coe_absNormAbelianization_localWeilArtinEquiv`), as for the arithmetic Artin map
of a nonarchimedean local field. -/
def localWeilArtinEquiv : ℝˣ ≃ₜ* TopologicalAbelianization WeilGroupReal :=
  (ContinuousMulEquiv.mk' (Homeomorph.inv ℝˣ) mul_inv).trans topologicalAbelianizationEquiv.symm

/-- The reciprocity norm takes the value `x⁻¹` on the arithmetic Artin symbol of `x ∈ ℝˣ`. -/
@[simp]
theorem topologicalAbelianizationEquiv_localWeilArtinEquiv (x : ℝˣ) :
    topologicalAbelianizationEquiv (localWeilArtinEquiv x) = x⁻¹ :=
  topologicalAbelianizationEquiv.apply_symm_apply _

/-- The Weil norm of the arithmetic Artin symbol of `x ∈ ℝˣ` is `|x|⁻¹`. -/
theorem coe_absNormAbelianization_localWeilArtinEquiv (x : ℝˣ) :
    ((absNormAbelianization (localWeilArtinEquiv x) : ℝˣ) : ℝ) = |(x : ℝ)|⁻¹ := by
  rw [coe_absNormAbelianization, topologicalAbelianizationEquiv_localWeilArtinEquiv,
    Units.val_inv_eq_inv_val, abs_inv]

end WeilGroupReal

end TauCeti.ClassFieldTheory
