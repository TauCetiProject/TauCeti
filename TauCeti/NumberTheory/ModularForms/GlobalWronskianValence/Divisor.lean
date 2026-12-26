/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.NumberTheory.ModularForms.GlobalWronskianValence.Cusp

/-!
# The orbit divisor of the actual modular Wronskian

The Wronskian itself has a determinant multiplier, so it is not silently coerced to a scalar
modular form.  Its pointwise vanishing order nevertheless descends to the level-one orbit space:
the multiplier is nonzero and hence does not alter local order.

The general family results use component growth uniform over all real parts at `atImInfty`,
not merely on a fundamental strip. For covariant linearly independent families this restricts
them to semisimple translation with unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. The scalar rank-one formula uses the native boundedness of
a bundled modular form and subtracts its actual cusp order, without a separate growth premise. -/

public noncomputable section

open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Modular ModularForm

namespace TauCeti.GlobalWronskianValence

/-- An invertible constant change of a holomorphic component family preserves the Wronskian's
vanishing order at every point of the upper half-plane. -/
theorem orderOfVanishingAt_wronskian_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (z : ℍ) :
    orderOfVanishingAt
        (modularWronskian k (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)) z =
      orderOfVanishingAt (modularWronskian k F) z := by
  have hW := modularWronskian_sum_smul hF (A : Matrix (Fin r) (Fin r) ℂ) k
  simp only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] at hW
  rw [hW]
  exact orderOfVanishingAt_const_mul _ (Matrix.GeneralLinearGroup.det_ne_zero A) _ z

/-- The local order of the actual Wronskian is constant along every `SL₂(ℤ)` orbit. -/
theorem wronskian_order_smul {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (γ : SL(2, ℤ)) (z : ℍ) :
    orderOfVanishingAt (modularWronskian k F) (γ • z) =
      orderOfVanishingAt (modularWronskian k F) z := by
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det :=
    det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  rw [MulAction.compHom_smul_def,
    ← orderOfVanishingAt_slash (k := modularWronskianWeight r k) (modularWronskian k F) hdet z]
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    modularWronskianWeight_def, modularWronskian_slash hF (fun i ↦ by
      simpa only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] using hρ γ i)]
  have hW := modularWronskian_sum_smul hF (ρ γ : Matrix (Fin r) (Fin r) ℂ) k
  simp only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] at hW
  rw [← hW]
  exact orderOfVanishingAt_wronskian_linear_change k (ρ γ) F hF z

/-- Vanishing order of the actual Wronskian on the `SL₂(ℤ)` orbit space.
An identically zero Wronskian contributes zero at every orbit by the inherited finite-part
convention; interpreting zero order as zero-free requires a nonzero Wronskian. -/
def wronskianOrderOnOrbit {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) : ℤ :=
  Quotient.liftOn' q (orderOfVanishingAt (modularWronskian k F)) fun _ b ⟨g, hg⟩ => by
    have hg' : g • b = _ := hg
    rw [← hg', wronskian_order_smul k ρ F hF hρ g b]

/-- Evaluation of the orbit divisor at the orbit represented by `z`. -/
@[simp] theorem wronskianOrderOnOrbit_mk {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (z : ℍ) :
    wronskianOrderOnOrbit k ρ F hF hρ (Quotient.mk'' z) =
      orderOfVanishingAt (modularWronskian k F) z := by
  unfold wronskianOrderOnOrbit
  rfl

/-- Elliptic-weighted contribution of an actual Wronskian orbit.
An identically zero Wronskian contributes zero everywhere; the zero-free interpretation
requires a nonzero Wronskian. -/
def weightedWronskianOrderOnOrbit {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) : ℚ :=
  (wronskianOrderOnOrbit k ρ F hF hρ q : ℚ) /
    (ModularGroup.ellipticOrder q : ℚ)

/-- The defining elliptic weight of each Wronskian orbit contribution. -/
theorem weightedWronskianOrderOnOrbit_def {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    weightedWronskianOrderOnOrbit k ρ F hF hρ q =
    (wronskianOrderOnOrbit k ρ F hF hρ q : ℚ) /
    (ModularGroup.ellipticOrder q : ℚ) :=
  weightedWronskianOrderOnOrbit.eq_def k ρ F hF hρ q

/-- The weighted contribution evaluated at an orbit representative. -/
@[simp] theorem weightedWronskianOrderOnOrbit_mk {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (z : ℍ) :
    weightedWronskianOrderOnOrbit k ρ F hF hρ (Quotient.mk'' z) =
      (orderOfVanishingAt (modularWronskian k F) z : ℚ) /
        (ModularGroup.ellipticOrder (Quotient.mk'' z) : ℚ) := by
  rw [weightedWronskianOrderOnOrbit_def, wronskianOrderOnOrbit_mk]

/-- The `finsum` of the elliptic-weighted Wronskian orbit orders. An infinitely supported
summand has `finsum` zero. `hasFiniteSupport_weightedWronskianOrderOnOrbit` supplies the
finite-support interpretation used in the actual divisor identity. -/
def wronskianInteriorMass {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) : ℚ :=
  ∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
    weightedWronskianOrderOnOrbit k ρ F hF hρ q

/-- The defining finsum of the Wronskian interior mass. -/
theorem wronskianInteriorMass_def {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    wronskianInteriorMass k ρ F hF hρ =
    ∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
    weightedWronskianOrderOnOrbit k ρ F hF hρ q :=
  wronskianInteriorMass.eq_def k ρ F hF hρ

/-- The descended divisor is independent of an invertible constant change of the ordered
component family, and hence also of the covariance presentation chosen for that new basis. -/
theorem wronskianOrderOnOrbit_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ)
    (ρ ρA : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (hρA : ∀ γ i,
      (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) ∣[k] γ =
        fun τ => ∑ j, (ρA γ : Matrix (Fin r) (Fin r) ℂ) i j *
          ∑ u, (A : Matrix (Fin r) (Fin r) ℂ) j u * F u τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    wronskianOrderOnOrbit k ρA
        (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
        (Matrix.mdifferentiable_linearCombination
          (A : Matrix (Fin r) (Fin r) ℂ) F hF)
        hρA q =
      wronskianOrderOnOrbit k ρ F hF hρ q := by
  induction q using Quotient.inductionOn with
  | _ z =>
      rw [wronskianOrderOnOrbit_mk, wronskianOrderOnOrbit_mk]
      exact orderOfVanishingAt_wronskian_linear_change k A F hF z

/-- Elliptic weighting preserves ordered-basis independence of the actual divisor. -/
theorem weightedWronskianOrderOnOrbit_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ)
    (ρ ρA : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (hρA : ∀ γ i,
      (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) ∣[k] γ =
        fun τ => ∑ j, (ρA γ : Matrix (Fin r) (Fin r) ℂ) i j *
          ∑ u, (A : Matrix (Fin r) (Fin r) ℂ) j u * F u τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    weightedWronskianOrderOnOrbit k ρA
        (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
        (Matrix.mdifferentiable_linearCombination
          (A : Matrix (Fin r) (Fin r) ℂ) F hF)
        hρA q =
      weightedWronskianOrderOnOrbit k ρ F hF hρ q := by
  unfold weightedWronskianOrderOnOrbit
  rw [wronskianOrderOnOrbit_linear_change k A ρ ρA F hF hρ hρA]

/-- The complete elliptic-weighted interior mass is independent of the ordered component
basis. -/
theorem wronskianInteriorMass_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ)
    (ρ ρA : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (hρA : ∀ γ i,
      (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) ∣[k] γ =
        fun τ => ∑ j, (ρA γ : Matrix (Fin r) (Fin r) ℂ) i j *
          ∑ u, (A : Matrix (Fin r) (Fin r) ℂ) j u * F u τ) :
    wronskianInteriorMass k ρA
        (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
        (Matrix.mdifferentiable_linearCombination
          (A : Matrix (Fin r) (Fin r) ℂ) F hF)
        hρA =
      wronskianInteriorMass k ρ F hF hρ := by
  unfold wronskianInteriorMass
  exact finsum_congr fun q =>
    weightedWronskianOrderOnOrbit_linear_change
      k A ρ ρA F hF hρ hρA q

/-- Every actual Wronskian orbit has nonnegative order. -/
theorem wronskianOrderOnOrbit_nonneg {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    0 ≤ wronskianOrderOnOrbit k ρ F hF hρ q := by
  induction q using Quotient.inductionOn with
  | _ z => simpa using orderOfVanishingAt_nonneg (mdifferentiable_modularWronskian hF k) z

/-- Each elliptic-weighted contribution of the actual divisor is nonnegative. -/
theorem weightedWronskianOrderOnOrbit_nonneg {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    0 ≤ weightedWronskianOrderOnOrbit k ρ F hF hρ q := by
  unfold weightedWronskianOrderOnOrbit
  exact div_nonneg (by exact_mod_cast wronskianOrderOnOrbit_nonneg k ρ F hF hρ q)
    (by exact_mod_cast (ModularGroup.ellipticOrder_pos q).le)

/-- Interior order of a clearing form is twelve times the actual Wronskian order; the
discriminant factor contributes no interior zeros. -/
theorem WronskianClearingData.orderOfVanishingAt {r : ℕ} {k : ℤ}
    {F : Fin r → ℍ → ℂ} {m : ℕ} (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (z : ℍ) :
    orderOfVanishingAt (⇑d.form) z =
      12 * orderOfVanishingAt (modularWronskian k F) z := by
  have hΔ : AnalyticAt ℂ (ModularForm.discriminant ∘ ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo CuspForm.discriminant) z.im_pos
  rw [d.coe_form, ← Pi.pow_def, mul_comm, orderOfVanishingAt_def]
  rw [Pi.mul_comp, Pi.pow_comp, Pi.pow_comp]
  rw [meromorphicOrderAt_mul_of_ne_zero (hΔ.pow m)
    (by simpa using pow_ne_zero m (ModularForm.discriminant_ne_zero z))]
  simpa only [orderOfVanishingAt_def, Function.comp_def, Pi.pow_def, Nat.cast_ofNat] using
    orderOfVanishingAt_pow (mdifferentiable_modularWronskian hF k) 12 z

/-- Orbit order of a clearing form is twelve times the descended actual Wronskian divisor. -/
theorem WronskianClearingData.orderOfVanishingOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    ModularForm.orderOfVanishingOnOrbit d.form q =
      12 * wronskianOrderOnOrbit k ρ F hF hρ q := by
  induction q using Quotient.inductionOn with
  | _ z => simpa using d.orderOfVanishingAt hF z

/-- Elliptic weighting commutes with transporting the cleared divisor back to the actual
Wronskian. -/
theorem WronskianClearingData.weightedOrderOfVanishingOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    ModularForm.weightedOrderOfVanishingOnOrbit d.form q =
      12 * weightedWronskianOrderOnOrbit k ρ F hF hρ q := by
  rw [ModularForm.weightedOrderOfVanishingOnOrbit_def,
    weightedWronskianOrderOnOrbit, d.orderOfVanishingOnOrbit hF hρ]
  push_cast
  ring

/-- The actual Wronskian divisor has finite support, transported from any native clearing form. -/
theorem hasFiniteSupport_wronskianOrderOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.HasFiniteSupport (wronskianOrderOnOrbit k ρ F hF hρ) := by
  simpa [d.orderOfVanishingOnOrbit hF hρ] using
    Function.HasFiniteSupport.fun_comp (g := fun n : ℤ => n / 12)
      (ModularForm.hasFiniteSupport_orderOfVanishingOnOrbit d.form) (by simp)

/-- The elliptic-weighted actual divisor also has finite support. -/
theorem hasFiniteSupport_weightedWronskianOrderOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.HasFiniteSupport (weightedWronskianOrderOnOrbit k ρ F hF hρ) := by
  simpa [d.weightedOrderOfVanishingOnOrbit hF hρ] using
    Function.HasFiniteSupport.fun_comp (g := fun n : ℚ => n / 12)
      (ModularForm.hasFiniteSupport_weightedOrderOfVanishingOnOrbit d.form) (by simp)

/-- The complete weighted global divisor identity for the actual modular Wronskian.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskian_valence_weighted {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
        weightedWronskianOrderOnOrbit k ρ F hF hρ q) +
      wronskianCuspMass k F = (modularWronskianWeight r k : ℚ) / 12 := by
  obtain ⟨m, ⟨d⟩⟩ :=
    (eventually_nonempty_wronskianClearingData k ρ F hF hρ C hgrowth).exists
  have hsum :
      (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
          ModularForm.weightedOrderOfVanishingOnOrbit d.form q) =
        12 * ∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
          weightedWronskianOrderOnOrbit k ρ F hF hρ q := by
    calc
      _ = ∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
          12 * weightedWronskianOrderOnOrbit k ρ F hF hρ q :=
        finsum_congr fun q => d.weightedOrderOfVanishingOnOrbit hF hρ q
      _ = _ := by rw [← mul_finsum]
  have hcuspZ := d.qExpansionOrderAtCusp_sub_exponent (d.form_ne_zero hF hli)
  have hcuspZ' : qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) =
      wronskianCuspOrder k F + m := by omega
  have hcuspQ : (qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) : ℚ) =
      (wronskianCuspOrder k F : ℚ) + m := by exact_mod_cast hcuspZ'
  have hval := ModularForm.valence_formula_weighted d.form (d.form_ne_zero hF hli)
  rw [hsum, hcuspQ] at hval
  rw [wronskianCuspMass_def]
  push_cast at hval ⊢
  linarith

/-- The complete orbifold divisor identity written directly with the Laurent order of the
actual Wronskian in its derived period-twelve cusp coordinate.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskian_valence_native_cusp {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
        weightedWronskianOrderOnOrbit k ρ F hF hρ q) +
      (wronskianCuspOrderTwelve k F : ℚ) / 12 =
        (modularWronskianWeight r k : ℚ) / 12 := by
  rw [← wronskianCuspMass_eq_orderTwelve_div k ρ F hF hρ C hgrowth]
  exact wronskian_valence_weighted hF hli hρ C hgrowth

/-- Textbook level-one form of the actual Wronskian divisor identity, with weights `1/2`
at `i`, `1/3` at `ρ`, and weight one on the nonelliptic orbits.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskian_valence_textbook {r : ℕ} {k : ℤ}
    {ρrep : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρrep γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    ((∑ᶠ q : ModularForm.NonEllipticOrbit,
        wronskianOrderOnOrbit k ρrep F hF hρ q.val : ℤ) : ℂ) +
        1 / 2 * ((orderOfVanishingAt (modularWronskian k F) UpperHalfPlane.I : ℤ) : ℂ) +
        1 / 3 * ((orderOfVanishingAt (modularWronskian k F) UpperHalfPlane.ρ : ℤ) : ℂ) +
        (wronskianCuspMass k F : ℂ) = (modularWronskianWeight r k : ℂ) / 12 := by
  obtain ⟨m, ⟨d⟩⟩ :=
    (eventually_nonempty_wronskianClearingData k ρrep F hF hρ C hgrowth).exists
  have hnon :
      (∑ᶠ q : ModularForm.NonEllipticOrbit,
          ModularForm.orderOfVanishingOnOrbit d.form q.val) =
        12 * ∑ᶠ q : ModularForm.NonEllipticOrbit,
          wronskianOrderOnOrbit k ρrep F hF hρ q.val := by
    calc
      _ = ∑ᶠ q : ModularForm.NonEllipticOrbit,
          12 * wronskianOrderOnOrbit k ρrep F hF hρ q.val :=
        finsum_congr fun q => d.orderOfVanishingOnOrbit hF hρ q.val
      _ = _ := by rw [← mul_finsum]
  have hcusp := d.qExpansionOrderAtCusp_sub_exponent (d.form_ne_zero hF hli)
  have hcusp' : qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) =
      wronskianCuspOrder k F + m := by omega
  have hval := ModularForm.valence_formula d.form (d.form_ne_zero hF hli)
  rw [hnon, d.orderOfVanishingAt hF UpperHalfPlane.I,
    d.orderOfVanishingAt hF UpperHalfPlane.ρ, hcusp'] at hval
  rw [wronskianCuspMass_def]
  push_cast at hval ⊢
  linear_combination (1 / 12) * hval

/-- Exact total interior zero mass of the actual Wronskian.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskianInteriorMass_eq {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    wronskianInteriorMass k ρ F hF hρ =
      (modularWronskianWeight r k : ℚ) / 12 - wronskianCuspMass k F := by
  unfold wronskianInteriorMass
  linarith [wronskian_valence_weighted hF hli hρ C hgrowth]

/-- The total interior mass of the actual Wronskian divisor is nonnegative. -/
theorem wronskianInteriorMass_nonneg {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    0 ≤ wronskianInteriorMass k ρ F hF hρ := by
  unfold wronskianInteriorMass
  exact finsum_nonneg (weightedWronskianOrderOnOrbit_nonneg k ρ F hF hρ)

/-- The actual Wronskian is zero-free on `ℍ` exactly when every descended orbit order is zero. -/
theorem wronskian_zeroFree_iff_orders_zero {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    (∀ z, modularWronskian k F z ≠ 0) ↔
      ∀ q, wronskianOrderOnOrbit k ρ F hF hρ q = 0 := by
  have hWmdiff := mdifferentiable_modularWronskian hF k
  have hWne := modularWronskian_ne_zero hF hli k
  constructor
  · intro hzero q
    induction q using Quotient.inductionOn with
    | _ z =>
        rw [wronskianOrderOnOrbit_mk]
        exact (orderOfVanishingAt_eq_zero_iff hWmdiff hWne).mpr (hzero z)
  · intro horders z
    exact (orderOfVanishingAt_eq_zero_iff hWmdiff hWne).mp
      (show orderOfVanishingAt (modularWronskian k F) z = 0 by
        simpa using horders (Quotient.mk'' z))

/-- Vanishing of the whole interior divisor is equivalent to the cusp carrying the entire
Wronskian mass.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskian_orders_zero_iff_cuspMass_eq {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    (∀ q, wronskianOrderOnOrbit k ρ F hF hρ q = 0) ↔
      wronskianCuspMass k F = (modularWronskianWeight r k : ℚ) / 12 := by
  obtain ⟨m, ⟨d⟩⟩ :=
    (eventually_nonempty_wronskianClearingData k ρ F hF hρ C hgrowth).exists
  constructor
  · intro horders
    have hmass : wronskianInteriorMass k ρ F hF hρ = 0 := by
      unfold wronskianInteriorMass weightedWronskianOrderOnOrbit
      simp_rw [horders]
      simp
    rw [wronskianInteriorMass_eq hF hli hρ C hgrowth] at hmass
    linarith
  · intro hcusp q
    have hmass : wronskianInteriorMass k ρ F hF hρ = 0 := by
      rw [wronskianInteriorMass_eq hF hli hρ C hgrowth, hcusp]
      ring
    have hsingle := single_le_finsum q
      (hasFiniteSupport_weightedWronskianOrderOnOrbit d hF hρ)
      (weightedWronskianOrderOnOrbit_nonneg k ρ F hF hρ)
    have hw : weightedWronskianOrderOnOrbit k ρ F hF hρ q = 0 := by
      apply le_antisymm
      · exact hsingle.trans_eq hmass
      · exact weightedWronskianOrderOnOrbit_nonneg k ρ F hF hρ q
    unfold weightedWronskianOrderOnOrbit at hw
    have he : (ModularGroup.ellipticOrder q : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (ModularGroup.ellipticOrder_pos q))
    have hord : (wronskianOrderOnOrbit k ρ F hF hρ q : ℚ) = 0 :=
      (div_eq_zero_iff.mp hw).resolve_right he
    exact_mod_cast hord

/-- Actual jet-determinant zero-free criterion in terms of the complete cusp mass.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskian_zeroFree_iff_cuspMass_eq {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    (∀ z, modularWronskian k F z ≠ 0) ↔
      wronskianCuspMass k F = (modularWronskianWeight r k : ℚ) / 12 := by
  rw [wronskian_zeroFree_iff_orders_zero k ρ F hF hli hρ]
  exact wronskian_orders_zero_iff_cuspMass_eq hF hli hρ C hgrowth

/-- Actual jet-determinant consumer: saturation by the native period-twelve cusp order forces
the determinant to be zero-free throughout the upper half-plane.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskian_zeroFree_of_native_cusp_order {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im))
    (hcusp : (wronskianCuspOrderTwelve k F : ℚ) / 12 =
      (modularWronskianWeight r k : ℚ) / 12) :
    ∀ z, modularWronskian k F z ≠ 0 := by
  apply (wronskian_zeroFree_iff_cuspMass_eq hF hli hρ C hgrowth).mpr
  rw [wronskianCuspMass_eq_orderTwelve_div k ρ F hF hρ C hgrowth]
  exact hcusp

/-- Every nonzero level-one modular form supplies covariance and interior mass equal to
its weight divided by twelve minus its cusp order. -/
theorem _root_.ModularForm.rankOne_wronskianInteriorMass {k : ℤ}
    (f : ModularForm
      (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range k)
    (hfne : (f : ℍ → ℂ) ≠ 0) :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (f : ℍ → ℂ)) i) ∣[k] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * f τ,
      wronskianInteriorMass k 1 (fun _ : Fin 1 => (f : ℍ → ℂ))
        (fun _ => (f).holo') hρ = (k : ℚ) / 12 - qExpansionOrderAtCusp 1 (f : ℍ → ℂ) := by
  let F : Fin 1 → ℍ → ℂ := fun _ => f
  have hF : ∀ i, MDiff (F i) := fun _ => (f).holo'
  have hli : LinearIndependent ℂ F := by
    rw [linearIndependent_unique_iff]
    exact hfne
  have hρ : ∀ γ i, F i ∣[k] γ =
      fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
        Matrix (Fin 1) (Fin 1) ℂ) i j * F j τ := by
    intro γ i
    fin_cases i
    have hs := SlashInvariantForm.slash_action_eqn (f)
      (Matrix.SpecialLinearGroup.mapGL ℝ γ) (by simp)
    simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL, F,
      one_apply, Matrix.GeneralLinearGroup.coe_one] using hs
  have hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((0 : ℝ) * z.im) := by
    intro i
    simpa only [IsBoundedAtImInfty, Filter.BoundedAtFilter, F, zero_mul, Real.exp_zero,
      Pi.one_def] using
      ModularFormClass.bdd_at_infty (f)
  have han := ModularFormClass.analyticAt_cuspFunction_zero (f)
    one_pos one_mem_strictPeriods_SL
  have hmass : wronskianCuspMass k F = (qExpansionOrderAtCusp 1 (f : ℍ → ℂ) : ℚ) :=
    rankOne_cuspMass k (f : ℍ → ℂ) han
  refine ⟨hρ, ?_⟩
  have hval := wronskianInteriorMass_eq (k := k) (ρ := 1)
    hF hli hρ (fun _ => 0) hgrowth
  rw [hmass] at hval
  simpa [modularWronskianWeight_def] using hval

end TauCeti.GlobalWronskianValence
