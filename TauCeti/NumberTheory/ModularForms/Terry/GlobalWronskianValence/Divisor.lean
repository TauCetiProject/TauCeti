/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.GlobalWronskianValence.Cusp
public import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula

/-!
# The orbit divisor of the actual modular Wronskian

The Wronskian itself has a determinant multiplier, so it is not silently coerced to a scalar
modular form.  Its pointwise vanishing order nevertheless descends to the level-one orbit space:
the multiplier is nonzero and hence does not alter local order.
-/

public noncomputable section

open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Modular ModularForm

namespace TauCeti.GlobalWronskianValence

/-- An invertible constant change of the ordered component family does not change any local
vanishing order of the actual Wronskian.  This is the pointwise basis-independence statement;
it uses the actual determinant identity rather than postulating scalar modularity of `W`. -/
theorem orderOfVanishingAt_wronskian_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) (z : ℍ) :
    orderOfVanishingAt
        (wronskian k (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)) z =
      orderOfVanishingAt (wronskian k F) z := by
  rw [wronskian_linear_change k (A : Matrix (Fin r) (Fin r) ℂ) F hF]
  have hdet : Matrix.det (A : Matrix (Fin r) (Fin r) ℂ) ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero A
  have hW : wronskian k F ≠ 0 := wronskian_ne_zero k F hF hli
  change orderOfVanishingAt
      ((fun _ : ℍ => Matrix.det (A : Matrix (Fin r) (Fin r) ℂ)) * wronskian k F) z = _
  rw [orderOfVanishingAt_mul mdifferentiable_const
      (wronskian_mdifferentiable k F hF) (fun h => hdet (congrFun h z)) hW z,
    orderOfVanishingAt_const, zero_add]

/-- The local order of the actual Wronskian is constant along every `SL₂(ℤ)` orbit. -/
theorem wronskian_order_smul {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (γ : SL(2, ℤ)) (z : ℍ) :
    orderOfVanishingAt (wronskian k F) (γ • z) =
      orderOfVanishingAt (wronskian k F) z := by
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det :=
    det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  rw [MulAction.compHom_smul_def,
    ← orderOfVanishingAt_slash (k := totalWeight r k) (wronskian k F) hdet z]
  change orderOfVanishingAt ((wronskian k F) ∣[totalWeight r k] γ) z = _
  rw [wronskian_slash k ρ F hF hρ γ]
  have hc : Matrix.det (ρ γ : Matrix (Fin r) (Fin r) ℂ) ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero (ρ γ)
  have hW : wronskian k F ≠ 0 := wronskian_ne_zero k F hF hli
  change orderOfVanishingAt
      ((fun _ : ℍ => Matrix.det (ρ γ : Matrix (Fin r) (Fin r) ℂ)) * wronskian k F) z = _
  rw [orderOfVanishingAt_mul mdifferentiable_const
      (wronskian_mdifferentiable k F hF) (fun h => hc (congrFun h z)) hW z,
    orderOfVanishingAt_const, zero_add]

/-- Vanishing order of the actual Wronskian on the `SL₂(ℤ)` orbit space. -/
def wronskianOrderOnOrbit {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) : ℤ :=
  Quotient.liftOn' q (orderOfVanishingAt (wronskian k F)) fun _ b ⟨g, hg⟩ => by
    have hg' : g • b = _ := hg
    rw [← hg', wronskian_order_smul k ρ F hF hli hρ g b]

/-- Evaluation of the orbit divisor at the orbit represented by `z`. -/
@[simp] theorem wronskianOrderOnOrbit_mk {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (z : ℍ) :
    wronskianOrderOnOrbit k ρ F hF hli hρ (Quotient.mk'' z) =
      orderOfVanishingAt (wronskian k F) z := by
  unfold wronskianOrderOnOrbit
  rfl

/-- Elliptic-weighted contribution of an actual Wronskian orbit. -/
def weightedWronskianOrderOnOrbit {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) : ℚ :=
  (wronskianOrderOnOrbit k ρ F hF hli hρ q : ℚ) /
    (ModularGroup.ellipticOrder q : ℚ)

/-- Total elliptic-weighted mass of the interior divisor of the actual Wronskian. -/
def wronskianInteriorMass {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) : ℚ :=
  ∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
    weightedWronskianOrderOnOrbit k ρ F hF hli hρ q

/-- An invertible constant linear combination of an analytic finite family is analytic. -/
theorem linearCombination_mdifferentiable {r : ℕ}
    (A : GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) (i : Fin r) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ)
      (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) := by
  rw [show (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) =
      ∑ j, fun τ => (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ by
    funext τ
    simp]
  apply MDifferentiable.sum
  intro j _
  exact mdifferentiable_const.mul (hF j)

/-- An invertible constant linear combination preserves linear independence of a finite family. -/
theorem linearIndependent_linearCombination {r : ℕ}
    (A : GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ) (hli : LinearIndependent ℂ F) :
    LinearIndependent ℂ
      (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) := by
  have hli' := hli.sum_smul_of_nondegenerate
    (Matrix.Nondegenerate.of_det_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero A))
  convert hli' using 1
  funext i τ
  simp [smul_eq_mul]

/-- The descended divisor is independent of an invertible constant change of the ordered
component family, and hence also of the covariance presentation chosen for that new basis. -/
theorem wronskianOrderOnOrbit_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ)
    (ρ ρA : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (hρA : ∀ γ i,
      (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) ∣[k] γ =
        fun τ => ∑ j, (ρA γ : Matrix (Fin r) (Fin r) ℂ) i j *
          ∑ u, (A : Matrix (Fin r) (Fin r) ℂ) j u * F u τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    wronskianOrderOnOrbit k ρA
        (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
        (linearCombination_mdifferentiable A F hF)
        (linearIndependent_linearCombination A F hli) hρA q =
      wronskianOrderOnOrbit k ρ F hF hli hρ q := by
  induction q using Quotient.inductionOn with
  | _ z =>
      rw [wronskianOrderOnOrbit_mk, wronskianOrderOnOrbit_mk]
      exact orderOfVanishingAt_wronskian_linear_change k A F hF hli z

/-- Elliptic weighting preserves ordered-basis independence of the actual divisor. -/
theorem weightedWronskianOrderOnOrbit_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ)
    (ρ ρA : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (hρA : ∀ γ i,
      (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) ∣[k] γ =
        fun τ => ∑ j, (ρA γ : Matrix (Fin r) (Fin r) ℂ) i j *
          ∑ u, (A : Matrix (Fin r) (Fin r) ℂ) j u * F u τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    weightedWronskianOrderOnOrbit k ρA
        (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
        (linearCombination_mdifferentiable A F hF)
        (linearIndependent_linearCombination A F hli) hρA q =
      weightedWronskianOrderOnOrbit k ρ F hF hli hρ q := by
  unfold weightedWronskianOrderOnOrbit
  rw [wronskianOrderOnOrbit_linear_change k A ρ ρA F hF hli hρ hρA]

/-- The complete elliptic-weighted interior mass is independent of the ordered component
basis. -/
theorem wronskianInteriorMass_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ)
    (ρ ρA : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (hρA : ∀ γ i,
      (fun τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) ∣[k] γ =
        fun τ => ∑ j, (ρA γ : Matrix (Fin r) (Fin r) ℂ) i j *
          ∑ u, (A : Matrix (Fin r) (Fin r) ℂ) j u * F u τ) :
    wronskianInteriorMass k ρA
        (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
        (linearCombination_mdifferentiable A F hF)
        (linearIndependent_linearCombination A F hli) hρA =
      wronskianInteriorMass k ρ F hF hli hρ := by
  unfold wronskianInteriorMass
  exact finsum_congr fun q =>
    weightedWronskianOrderOnOrbit_linear_change
      k A ρ ρA F hF hli hρ hρA q

/-- Every actual Wronskian orbit has nonnegative order. -/
theorem wronskianOrderOnOrbit_nonneg {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    0 ≤ wronskianOrderOnOrbit k ρ F hF hli hρ q := by
  induction q using Quotient.inductionOn with
  | _ z => simpa using orderOfVanishingAt_nonneg (wronskian_mdifferentiable k F hF) z

/-- Each elliptic-weighted contribution of the actual divisor is nonnegative. -/
theorem weightedWronskianOrderOnOrbit_nonneg {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    0 ≤ weightedWronskianOrderOnOrbit k ρ F hF hli hρ q := by
  unfold weightedWronskianOrderOnOrbit
  exact div_nonneg (by exact_mod_cast wronskianOrderOnOrbit_nonneg k ρ F hF hli hρ q)
    (by exact_mod_cast (ModularGroup.ellipticOrder_pos q).le)

/-- Interior order of a clearing form is twelve times the actual Wronskian order; the
discriminant factor contributes no interior zeros. -/
theorem WronskianClearingData.orderOfVanishingAt {r : ℕ} {k : ℤ}
    {F : Fin r → ℍ → ℂ} {m : ℕ} (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) (z : ℍ) :
    orderOfVanishingAt (⇑d.form) z =
      12 * orderOfVanishingAt (wronskian k F) z := by
  have hWmdiff := wronskian_mdifferentiable k F hF
  have hW12ne := wronskian_pow_twelve_ne_zero k F hF hli
  have hΔmdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) ModularForm.discriminant :=
    ModularFormClass.holo CuspForm.discriminant
  have hΔne : (ModularForm.discriminant : ℍ → ℂ) ≠ 0 := by
    intro h
    exact ModularForm.discriminant_ne_zero UpperHalfPlane.I (congrFun h UpperHalfPlane.I)
  have hΔpowne : (ModularForm.discriminant ^ m : ℍ → ℂ) ≠ 0 := by
    intro h
    exact pow_ne_zero m (ModularForm.discriminant_ne_zero z) (congrFun h z)
  have heq : (wronskian k F) ^ 12 = fun z => wronskian k F z ^ 12 := by
    funext w
    exact Pi.pow_apply _ _ _
  rw [d.coe_form, ← heq,
    orderOfVanishingAt_mul (hWmdiff.pow 12) (hΔmdiff.pow m)
      hW12ne hΔpowne z,
    orderOfVanishingAt_pow hWmdiff 12 z,
    orderOfVanishingAt_pow hΔmdiff m z]
  have hΔzero : TauCeti.orderOfVanishingAt (ModularForm.discriminant : ℍ → ℂ) z = 0 :=
    (orderOfVanishingAt_eq_zero_iff hΔmdiff hΔne).mpr
      (ModularForm.discriminant_ne_zero z)
  rw [hΔzero]
  simp

/-- Orbit order of a clearing form is twelve times the descended actual Wronskian divisor. -/
theorem WronskianClearingData.orderOfVanishingOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    ModularForm.orderOfVanishingOnOrbit d.form q =
      12 * wronskianOrderOnOrbit k ρ F hF hli hρ q := by
  induction q using Quotient.inductionOn with
  | _ z => simpa using d.orderOfVanishingAt hF hli z

/-- Elliptic weighting commutes with transporting the cleared divisor back to the actual
Wronskian. -/
theorem WronskianClearingData.weightedOrderOfVanishingOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    ModularForm.weightedOrderOfVanishingOnOrbit d.form q =
      12 * weightedWronskianOrderOnOrbit k ρ F hF hli hρ q := by
  rw [ModularForm.weightedOrderOfVanishingOnOrbit_def,
    weightedWronskianOrderOnOrbit, d.orderOfVanishingOnOrbit hF hli hρ]
  push_cast
  ring

/-- The actual Wronskian divisor has finite support, transported from any native clearing form. -/
theorem hasFiniteSupport_wronskianOrderOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.HasFiniteSupport (wronskianOrderOnOrbit k ρ F hF hli hρ) := by
  refine (ModularForm.hasFiniteSupport_orderOfVanishingOnOrbit d.form).subset ?_
  intro q hq
  simp only [Function.mem_support] at hq ⊢
  rw [d.orderOfVanishingOnOrbit hF hli hρ]
  omega

/-- The elliptic-weighted actual divisor also has finite support. -/
theorem hasFiniteSupport_weightedWronskianOrderOnOrbit {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.HasFiniteSupport (weightedWronskianOrderOnOrbit k ρ F hF hli hρ) := by
  refine (hasFiniteSupport_wronskianOrderOnOrbit d hF hli hρ).subset ?_
  intro q hq
  simp only [Function.mem_support] at hq ⊢
  intro hord
  apply hq
  unfold weightedWronskianOrderOnOrbit
  rw [hord]
  simp

/-- The complete weighted global divisor identity for the actual modular Wronskian. -/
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
        weightedWronskianOrderOnOrbit k ρ F hF hli hρ q) +
      wronskianCuspMass k F = (totalWeight r k : ℚ) / 12 := by
  obtain ⟨m, ⟨d⟩⟩ :=
    (eventually_nonempty_wronskianClearingData k ρ F hF hρ C hgrowth).exists
  have hsum :
      (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
          ModularForm.weightedOrderOfVanishingOnOrbit d.form q) =
        12 * ∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
          weightedWronskianOrderOnOrbit k ρ F hF hli hρ q := by
    calc
      _ = ∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
          12 * weightedWronskianOrderOnOrbit k ρ F hF hli hρ q :=
        finsum_congr fun q => d.weightedOrderOfVanishingOnOrbit hF hli hρ q
      _ = _ := by rw [← mul_finsum]
  have hcuspZ := d.qExpansionOrderAtCusp_sub_exponent hF hli hρ C hgrowth
  have hcuspZ' : qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) =
      wronskianCuspOrder k F + m := by omega
  have hcuspQ : (qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) : ℚ) =
      (wronskianCuspOrder k F : ℚ) + m := by exact_mod_cast hcuspZ'
  have hval := ModularForm.valence_formula_weighted d.form (d.form_ne_zero hF hli)
  rw [hsum, hcuspQ] at hval
  rw [wronskianCuspMass_eq_orderTwelve_div k ρ F hF hρ C hgrowth,
    wronskianCuspOrderTwelve_eq k ρ F hF hρ C hgrowth]
  push_cast at hval ⊢
  linarith

/-- The complete orbifold divisor identity written directly with the Laurent order of the
actual Wronskian in its derived period-twelve cusp coordinate. -/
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
        weightedWronskianOrderOnOrbit k ρ F hF hli hρ q) +
      (wronskianCuspOrderTwelve k F : ℚ) / 12 =
        (totalWeight r k : ℚ) / 12 := by
  rw [← wronskianCuspMass_eq_orderTwelve_div k ρ F hF hρ C hgrowth]
  exact wronskian_valence_weighted hF hli hρ C hgrowth

/-- Textbook level-one form of the actual Wronskian divisor identity, with weights `1/2`
at `i`, `1/3` at `ρ`, and weight one on the nonelliptic orbits. -/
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
        wronskianOrderOnOrbit k ρrep F hF hli hρ q.val : ℤ) : ℂ) +
        1 / 2 * ((orderOfVanishingAt (wronskian k F) UpperHalfPlane.I : ℤ) : ℂ) +
        1 / 3 * ((orderOfVanishingAt (wronskian k F) UpperHalfPlane.ρ : ℤ) : ℂ) +
        (wronskianCuspMass k F : ℂ) = (totalWeight r k : ℂ) / 12 := by
  obtain ⟨m, ⟨d⟩⟩ :=
    (eventually_nonempty_wronskianClearingData k ρrep F hF hρ C hgrowth).exists
  have hnon :
      (∑ᶠ q : ModularForm.NonEllipticOrbit,
          ModularForm.orderOfVanishingOnOrbit d.form q.val) =
        12 * ∑ᶠ q : ModularForm.NonEllipticOrbit,
          wronskianOrderOnOrbit k ρrep F hF hli hρ q.val := by
    calc
      _ = ∑ᶠ q : ModularForm.NonEllipticOrbit,
          12 * wronskianOrderOnOrbit k ρrep F hF hli hρ q.val :=
        finsum_congr fun q => d.orderOfVanishingOnOrbit hF hli hρ q.val
      _ = _ := by rw [← mul_finsum]
  have hcusp := d.qExpansionOrderAtCusp_sub_exponent hF hli hρ C hgrowth
  have hcusp' : qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) =
      wronskianCuspOrder k F + m := by omega
  have hval := ModularForm.valence_formula d.form (d.form_ne_zero hF hli)
  rw [hnon, d.orderOfVanishingAt hF hli UpperHalfPlane.I,
    d.orderOfVanishingAt hF hli UpperHalfPlane.ρ, hcusp'] at hval
  rw [wronskianCuspMass_eq_orderTwelve_div k ρrep F hF hρ C hgrowth,
    wronskianCuspOrderTwelve_eq k ρrep F hF hρ C hgrowth]
  push_cast at hval ⊢
  linear_combination (1 / 12) * hval

/-- Exact total interior zero mass of the actual Wronskian. -/
theorem wronskianInteriorMass_eq {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    wronskianInteriorMass k ρ F hF hli hρ =
      (totalWeight r k : ℚ) / 12 - wronskianCuspMass k F := by
  unfold wronskianInteriorMass
  linarith [wronskian_valence_weighted hF hli hρ C hgrowth]

/-- The total interior mass of the actual Wronskian divisor is nonnegative. -/
theorem wronskianInteriorMass_nonneg {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    0 ≤ wronskianInteriorMass k ρ F hF hli hρ := by
  unfold wronskianInteriorMass
  exact finsum_nonneg (weightedWronskianOrderOnOrbit_nonneg k ρ F hF hli hρ)

/-- The actual Wronskian is zero-free on `ℍ` exactly when every descended orbit order is zero. -/
theorem wronskian_zeroFree_iff_orders_zero {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    (∀ z, wronskian k F z ≠ 0) ↔
      ∀ q, wronskianOrderOnOrbit k ρ F hF hli hρ q = 0 := by
  have hWmdiff := wronskian_mdifferentiable k F hF
  have hWne := wronskian_ne_zero k F hF hli
  constructor
  · intro hzero q
    induction q using Quotient.inductionOn with
    | _ z =>
        rw [wronskianOrderOnOrbit_mk]
        exact (orderOfVanishingAt_eq_zero_iff hWmdiff hWne).mpr (hzero z)
  · intro horders z
    exact (orderOfVanishingAt_eq_zero_iff hWmdiff hWne).mp
      (show orderOfVanishingAt (wronskian k F) z = 0 by
        simpa using horders (Quotient.mk'' z))

/-- Vanishing of the whole interior divisor is equivalent to the cusp carrying the entire
Wronskian mass. -/
theorem wronskian_orders_zero_iff_cuspMass_eq {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    (∀ q, wronskianOrderOnOrbit k ρ F hF hli hρ q = 0) ↔
      wronskianCuspMass k F = (totalWeight r k : ℚ) / 12 := by
  obtain ⟨m, ⟨d⟩⟩ :=
    (eventually_nonempty_wronskianClearingData k ρ F hF hρ C hgrowth).exists
  constructor
  · intro horders
    have hmass : wronskianInteriorMass k ρ F hF hli hρ = 0 := by
      unfold wronskianInteriorMass weightedWronskianOrderOnOrbit
      simp_rw [horders]
      simp
    rw [wronskianInteriorMass_eq hF hli hρ C hgrowth] at hmass
    linarith
  · intro hcusp q
    have hmass : wronskianInteriorMass k ρ F hF hli hρ = 0 := by
      rw [wronskianInteriorMass_eq hF hli hρ C hgrowth, hcusp]
      ring
    have hsingle := single_le_finsum q
      (hasFiniteSupport_weightedWronskianOrderOnOrbit d hF hli hρ)
      (weightedWronskianOrderOnOrbit_nonneg k ρ F hF hli hρ)
    have hw : weightedWronskianOrderOnOrbit k ρ F hF hli hρ q = 0 := by
      apply le_antisymm
      · exact hsingle.trans_eq hmass
      · exact weightedWronskianOrderOnOrbit_nonneg k ρ F hF hli hρ q
    unfold weightedWronskianOrderOnOrbit at hw
    have he : (ModularGroup.ellipticOrder q : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (ModularGroup.ellipticOrder_pos q))
    have hord : (wronskianOrderOnOrbit k ρ F hF hli hρ q : ℚ) = 0 :=
      (div_eq_zero_iff.mp hw).resolve_right he
    exact_mod_cast hord

/-- Actual jet-determinant zero-free criterion in terms of the complete cusp mass. -/
theorem wronskian_zeroFree_iff_cuspMass_eq {r : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* GL (Fin r) ℂ} {F : Fin r → ℍ → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F)
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    (∀ z, wronskian k F z ≠ 0) ↔
      wronskianCuspMass k F = (totalWeight r k : ℚ) / 12 := by
  rw [wronskian_zeroFree_iff_orders_zero k ρ F hF hli hρ]
  exact wronskian_orders_zero_iff_cuspMass_eq hF hli hρ C hgrowth

/-- Actual jet-determinant consumer: saturation by the native period-twelve cusp order forces
the determinant to be zero-free throughout the upper half-plane. -/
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
      (totalWeight r k : ℚ) / 12) :
    ∀ z, wronskian k F z ≠ 0 := by
  apply (wronskian_zeroFree_iff_cuspMass_eq hF hli hρ C hgrowth).mpr
  rw [wronskianCuspMass_eq_orderTwelve_div k ρ F hF hρ C hgrowth]
  exact hcusp

end TauCeti.GlobalWronskianValence
