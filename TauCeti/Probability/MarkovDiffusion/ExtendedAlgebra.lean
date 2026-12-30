/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup
import Mathlib.Order.Filter.Ring
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod

/-!
# Extended algebras for diffusion triples

An extended algebra is an algebra of measurable functions on which the Bakry--Émery calculus is used
after the test algebra `A₀`. It satisfies the hypotheses F1--F9 of Bakry, Gentil and
Ledoux, including the ideal property, order detection, the extended operators, their chain
rules, integration by parts, semigroup stability and connexity.

The extended operators agree almost everywhere with the test-algebra operators by integration by
parts and the fundamental identity. The structure stores the operators on the carrier, and the
function-level maps `ExtendedAlgebra.L` and `ExtendedAlgebra.Γ` extend them by zero.
The operators respect almost-everywhere equality on the carrier, as needed to define `Γ₂` and
the curvature-dimension condition. The fundamental identity and the second-order chain rule
give the diffusion property, which in turn gives the Leibniz rule for the extended carré du champ.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, Definition 3.3.1 and hypotheses F1–F9.
* The interface is adapted from Tau Ceti PR #68455 by Vilin97.
* The extended calculus follows the test-algebra results in
  `TauCeti.Probability.MarkovDiffusion.DiffusionTriple`, in particular `DiffusionTriple.L_congr_ae`,
  `DiffusionTriple.Γ_congr_ae_right`, `DiffusionTriple.Γ_congr_ae_left`,
  `DiffusionTriple.Γ_comp_left`, `DiffusionTriple.Γ_comp_self` and the algebra-operation
  lemmas for the test-algebra operators.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-- An algebra of measurable functions extending a diffusion triple, satisfying hypotheses
F1–F9 of Bakry–Gentil–Ledoux §3.3. The extended operators agree a.e. with those on `A₀`. -/
structure ExtendedAlgebra (T : DiffusionTriple E) where
  /-- The algebra containing the test algebra and the constants. -/
  A : Subalgebra ℝ (E → ℝ)
  /-- Every extended-algebra element is measurable. -/
  measurable_of_mem : ∀ f ∈ A, Measurable f
  /-- The test algebra embeds in the extended algebra. -/
  A₀_le : ∀ f, f ∈ T.A₀ → f ∈ A
  /-- F1: multiplication by an extended-algebra element preserves the test algebra. -/
  mul_mem_A₀ : ∀ f ∈ A, ∀ h ∈ T.A₀, f * h ∈ T.A₀
  /-- F2: nonnegative pairings against test functions detect nonnegativity a.e. -/
  ae_nonneg_of_forall_integral_mul_nonneg : ∀ f ∈ A,
    (∀ h ∈ T.A₀, 0 ≤ h → 0 ≤ ∫ x, h x * f x ∂T.μ) → 0 ≤ᵐ[T.μ] f
  /-- F3: the extended algebra is stable under smooth finite-dimensional composition. -/
  comp_mem : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A) →
      (fun x ↦ ψ (fun i ↦ f i x)) ∈ A
  /-- The extension of the generator on `A`. -/
  generator : A → A
  /-- The extension of the carré du champ on `A × A`. -/
  carreDuChamp : A → A → A
  /-- F4: the extended carré du champ satisfies the fundamental identity a.e. -/
  carreDuChamp_ae_eq_half_sub : ∀ f g : A,
    (carreDuChamp f g : E → ℝ) =ᵐ[T.μ] fun x ↦
      ((generator ⟨f.val * g.val, mul_mem f.property g.property⟩ : E → ℝ) x -
        f.val x * (generator g : E → ℝ) x - g.val x * (generator f : E → ℝ) x) / 2
  /-- F4: the extended carré du champ is nonnegative on the diagonal. -/
  carreDuChamp_self_nonneg : ∀ f : A, 0 ≤ᵐ[T.μ] (carreDuChamp f f : E → ℝ)
  /-- F6: the extended generator satisfies the second-order chain rule. -/
  generator_comp : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (f : Fin k → A),
      (generator ⟨_, comp_mem ψ hψ (fun i ↦ (f i).val) fun i ↦ (f i).property⟩ : E → ℝ)
        =ᵐ[T.μ] fun x ↦
          ∑ i, fderiv ℝ ψ (fun l ↦ (f l).val x) (Pi.single i 1) * (generator (f i) : E → ℝ) x +
            ∑ i, ∑ j, fderiv ℝ (fderiv ℝ ψ) (fun l ↦ (f l).val x) (Pi.single i 1)
              (Pi.single j 1) * (carreDuChamp (f i) (f j) : E → ℝ) x
  /-- F7: integration by parts against a test function. -/
  integral_mul_generator : ∀ (f : A) (g : E → ℝ) (hg : g ∈ T.A₀),
    ∫ x, g x * (generator f : E → ℝ) x ∂T.μ =
      -∫ x, (carreDuChamp f ⟨g, A₀_le g hg⟩ : E → ℝ) x ∂T.μ
  /-- F7: integration by parts with the test generator. -/
  integral_carreDuChamp_eq_neg_integral_mul_L : ∀ (f : A) (g : E → ℝ) (hg : g ∈ T.A₀),
    ∫ x, (carreDuChamp f ⟨g, A₀_le g hg⟩ : E → ℝ) x ∂T.μ = -∫ x, f.val x * T.L g x ∂T.μ
  /-- F8: the semigroup sends test functions into the extended algebra a.e. -/
  exists_mem_semigroup_ae_eq : ∀ (f : E → ℝ) (hf : f ∈ T.A₀) (t : ℝ≥0), ∃ g ∈ A,
    (T.semigroup t (T.toL2 ⟨f, hf⟩) : E → ℝ) =ᵐ[T.μ] g
  /-- F9: connexity, in its a.e. form. -/
  connexity : ∀ f : A, (carreDuChamp f f : E → ℝ) =ᵐ[T.μ] 0 →
    ∃ c : ℝ, (f : E → ℝ) =ᵐ[T.μ] fun _ ↦ c

namespace ExtendedAlgebra

variable {𝓐 : T.ExtendedAlgebra} {f g h : E → ℝ}

/-- The extended generator as a function on ambient functions, with value zero outside `A`. -/
def L (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) : E → ℝ := by
  classical
  exact if hf : f ∈ 𝓐.A then 𝓐.generator ⟨f, hf⟩ else 0

/-- The extended carré du champ on ambient functions, with value zero outside `A × A`. -/
def Γ (𝓐 : T.ExtendedAlgebra) (f g : E → ℝ) : E → ℝ := by
  classical
  exact if hfg : f ∈ 𝓐.A ∧ g ∈ 𝓐.A then 𝓐.carreDuChamp ⟨f, hfg.1⟩ ⟨g, hfg.2⟩ else 0

/-- On its domain, `L` is the generator stored on the carrier. -/
theorem L_eq_generator (hf : f ∈ 𝓐.A) : 𝓐.L f = 𝓐.generator ⟨f, hf⟩ := by
  simp [L, hf]

/-- On its domain, `Γ` is the carré du champ stored on the carrier. -/
theorem Γ_eq_carreDuChamp (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.Γ f g = 𝓐.carreDuChamp ⟨f, hf⟩ ⟨g, hg⟩ := by
  simp [Γ, hf, hg]

/-- The carrier and the values of the extended operators on it determine an extended algebra. -/
@[ext]
theorem ext {𝓐₁ 𝓐₂ : T.ExtendedAlgebra} (hA : 𝓐₁.A = 𝓐₂.A)
    (hL : ∀ f ∈ 𝓐₁.A, 𝓐₁.L f = 𝓐₂.L f)
    (hΓ : ∀ f ∈ 𝓐₁.A, ∀ g ∈ 𝓐₁.A, 𝓐₁.Γ f g = 𝓐₂.Γ f g) : 𝓐₁ = 𝓐₂ := by
  cases 𝓐₁
  cases 𝓐₂
  dsimp only at hA
  subst hA
  congr
  · funext f
    exact Subtype.ext (by simpa only [L, f.property, dite_true] using hL f f.property)
  · funext f g
    exact Subtype.ext (by
      simpa only [Γ, f.property, g.property, and_self, dite_true] using
        hΓ f f.property g g.property)

/-- The extended generator preserves `A`. -/
theorem L_mem (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A) : 𝓐.L f ∈ 𝓐.A := by
  rw [L_eq_generator hf]
  exact (𝓐.generator ⟨f, hf⟩).property

/-- The extended carré du champ takes values in `A`. -/
theorem Γ_mem (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ 𝓐.A) : 𝓐.Γ f g ∈ 𝓐.A := by
  rw [Γ_eq_carreDuChamp hf hg]
  exact (𝓐.carreDuChamp ⟨f, hf⟩ ⟨g, hg⟩).property

/-- The fundamental identity expressing the extended carré du champ via the generator. -/
theorem Γ_ae_eq_half_sub (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ 𝓐.A) :
    𝓐.Γ f g =ᵐ[T.μ] fun x ↦ (𝓐.L (f * g) x - f x * 𝓐.L g x - g x * 𝓐.L f x) / 2 := by
  simpa only [Γ_eq_carreDuChamp hf hg, L_eq_generator hf, L_eq_generator hg,
    L_eq_generator (mul_mem hf hg)] using 𝓐.carreDuChamp_ae_eq_half_sub ⟨f, hf⟩ ⟨g, hg⟩

/-- The extended carré du champ is nonnegative on the diagonal. -/
theorem Γ_self_nonneg (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A) :
    0 ≤ᵐ[T.μ] 𝓐.Γ f f := by
  simpa only [Γ_eq_carreDuChamp hf hf] using 𝓐.carreDuChamp_self_nonneg ⟨f, hf⟩

/-- The second-order chain rule on the extended algebra. -/
theorem L_comp (𝓐 : T.ExtendedAlgebra) {k : ℕ} (ψ : (Fin k → ℝ) → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (f : Fin k → E → ℝ) (hf : ∀ i, f i ∈ 𝓐.A) :
    𝓐.L (fun x ↦ ψ (fun i ↦ f i x)) =ᵐ[T.μ] fun x ↦
      ∑ i, fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * 𝓐.L (f i) x +
        ∑ i, ∑ j, fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1)
          (Pi.single j 1) * 𝓐.Γ (f i) (f j) x := by
  simpa only [L_eq_generator (𝓐.comp_mem ψ hψ f hf), fun i ↦ L_eq_generator (hf i),
    fun i j ↦ Γ_eq_carreDuChamp (hf i) (hf j)] using
    𝓐.generator_comp ψ hψ (fun i ↦ ⟨f i, hf i⟩)

/-- Integration by parts with the extended generator and one test function. -/
theorem integral_mul_L (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ T.A₀) :
    ∫ x, g x * 𝓐.L f x ∂T.μ = -∫ x, 𝓐.Γ f g x ∂T.μ := by
  simpa only [L_eq_generator hf, Γ_eq_carreDuChamp hf (𝓐.A₀_le g hg)] using
    𝓐.integral_mul_generator ⟨f, hf⟩ g hg

/-- Integration by parts with the test generator and one extended-algebra element. -/
theorem integral_Γ_eq_neg_integral_mul_L (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ T.A₀) :
    ∫ x, 𝓐.Γ f g x ∂T.μ = -∫ x, f x * T.L g x ∂T.μ := by
  simpa only [Γ_eq_carreDuChamp hf (𝓐.A₀_le g hg)] using
    𝓐.integral_carreDuChamp_eq_neg_integral_mul_L ⟨f, hf⟩ g hg

/-- Pairings against nonnegative test functions determine extended-algebra elements a.e. -/
theorem ae_eq_of_forall_integral_mul_eq (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A)
    (heq : ∀ h ∈ T.A₀, 0 ≤ h →
      ∫ x, h x * f x ∂T.μ = ∫ x, h x * g x ∂T.μ) : f =ᵐ[T.μ] g := by
  have hnonneg {u v : E → ℝ} (hu : u ∈ 𝓐.A) (hv : v ∈ 𝓐.A)
      (huv : ∀ h ∈ T.A₀, 0 ≤ h →
        ∫ x, h x * u x ∂T.μ = ∫ x, h x * v x ∂T.μ) : v ≤ᵐ[T.μ] u := by
    have hp := 𝓐.ae_nonneg_of_forall_integral_mul_nonneg (u - v) (sub_mem hu hv) (fun h hh hn ↦ by
      have hiu := integrable_of_mem (T := T) (𝓐.mul_mem_A₀ u hu h hh)
      have hiv := integrable_of_mem (T := T) (𝓐.mul_mem_A₀ v hv h hh)
      simp only [Pi.sub_apply, mul_sub]
      rw [integral_sub (by simpa only [Pi.mul_def, mul_comm] using hiu)
          (by simpa only [Pi.mul_def, mul_comm] using hiv),
        huv h hh hn, sub_self])
    exact Filter.eventually_sub_nonneg.mp hp
  exact (hnonneg hg hf (fun h hh hn ↦ (heq h hh hn).symm)).antisymm
    (hnonneg hf hg heq)

/-- The extended generator agrees a.e. with the test generator on `A₀`. -/
theorem L_ae_eq (hf : f ∈ T.A₀) : 𝓐.L f =ᵐ[T.μ] T.L f := by
  have hfA := 𝓐.A₀_le f hf
  refine ae_eq_of_forall_integral_mul_eq (𝓐.L_mem f hfA) (𝓐.A₀_le _ (T.L_mem f hf))
    fun h hh _ ↦ ?_
  rw [𝓐.integral_mul_L f hfA h hh, 𝓐.integral_Γ_eq_neg_integral_mul_L f hfA h hh,
    neg_neg, integral_mul_L_comm hh hf]

/-- The extended generator depends only on the a.e. class of its argument in `A`. -/
theorem L_congr_ae (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (hfg : f =ᵐ[T.μ] g) :
    𝓐.L f =ᵐ[T.μ] 𝓐.L g := by
  refine ae_eq_of_forall_integral_mul_eq (𝓐.L_mem f hf) (𝓐.L_mem g hg) fun h hh _ ↦ ?_
  rw [𝓐.integral_mul_L f hf h hh, 𝓐.integral_mul_L g hg h hh,
    𝓐.integral_Γ_eq_neg_integral_mul_L f hf h hh, 𝓐.integral_Γ_eq_neg_integral_mul_L g hg h hh]
  simp only [neg_neg]
  exact integral_congr_ae (hfg.mul_right (f₃ := T.L h))

/-- The fundamental identity on the extended algebra. -/
theorem L_mul (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.L (f * g) =ᵐ[T.μ] f * 𝓐.L g + g * 𝓐.L f + (2 : ℝ) • 𝓐.Γ f g := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg] with x hx
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- The extended carré du champ agrees a.e. with the test carré du champ on `A₀`. -/
theorem Γ_ae_eq (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : 𝓐.Γ f g =ᵐ[T.μ] T.Γ f g := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f (𝓐.A₀_le f hf) g (𝓐.A₀_le g hg),
    T.L_mul hf hg, 𝓐.L_ae_eq (mul_mem hf hg), 𝓐.L_ae_eq hf, 𝓐.L_ae_eq hg]
    with x hΓ hmul hfg hLf hLg
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hmul
  rw [hΓ, hfg, hLf, hLg, hmul]
  ring

/-- The extended carré du champ is symmetric. -/
theorem Γ_comm (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) : 𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ g f := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg, 𝓐.Γ_ae_eq_half_sub g hg f hf] with x h₁ h₂
  rw [mul_comm g f] at h₂
  linarith

/-- The extended carré du champ respects a.e. equality in both arguments. -/
theorem Γ_congr_ae {f' g' : E → ℝ} (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A)
    (hf' : f' ∈ 𝓐.A) (hg' : g' ∈ 𝓐.A) (hff' : f =ᵐ[T.μ] f') (hgg' : g =ᵐ[T.μ] g') :
    𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ f' g' := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg, 𝓐.Γ_ae_eq_half_sub f' hf' g' hg',
    L_congr_ae (mul_mem hf hg) (mul_mem hf' hg') (hff'.mul hgg'),
    L_congr_ae hf hf' hff', L_congr_ae hg hg' hgg', hff', hgg']
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

/-- Lift a derivative along the projection discarding the first coordinate. -/
private theorem hasFDerivAt_comp_finTail {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}
    {ψ' : (Fin k → ℝ) →L[ℝ] ℝ} {z : Fin (k + 1) → ℝ}
    (hψ : HasFDerivAt ψ ψ' (Fin.tail z)) :
    HasFDerivAt (fun w : Fin (k + 1) → ℝ ↦ ψ (Fin.tail w))
      (ψ'.comp (Pi.compRightL ℝ (fun _ ↦ ℝ) Fin.succ)) z := by
  let τ := Pi.compRightL ℝ (fun _ : Fin (k + 1) ↦ ℝ) Fin.succ
  have hτ := τ.hasFDerivAt (x := z)
  rw [show ⇑τ = Fin.tail from Fin.coe_compRightL_succ] at hτ
  exact hψ.comp z hτ

/-- Partial derivatives of a smooth function of the tail multiplied by the head coordinate. -/
private theorem partial_mul_head {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}
    (hψ : Differentiable ℝ ψ) (z : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    fderiv ℝ (fun w : Fin (k + 1) → ℝ ↦ w 0 * ψ (Fin.tail w)) z (Pi.single i 1) =
      Fin.cases (ψ (Fin.tail z))
        (fun j ↦ z 0 * fderiv ℝ ψ (Fin.tail z) (Pi.single j 1)) i := by
  have hd : HasFDerivAt (fun w : Fin (k + 1) → ℝ ↦ w 0 * ψ (Fin.tail w)) _ z :=
    (hasFDerivAt_apply 0 z).mul (hasFDerivAt_comp_finTail (hψ (Fin.tail z)).hasFDerivAt)
  rw [hd.fderiv]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Fin.coe_compRightL_succ]
  · simp [Fin.coe_compRightL_succ]

/-- Second partial derivatives for the same product, indexed by the head and tail coordinates. -/
private theorem second_partial_mul_head {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (z : Fin (k + 1) → ℝ) (i j : Fin (k + 1)) :
    fderiv ℝ (fderiv ℝ (fun w : Fin (k + 1) → ℝ ↦ w 0 * ψ (Fin.tail w)))
        z (Pi.single i 1) (Pi.single j 1) =
      Fin.cases
        (Fin.cases 0 (fun t ↦ fderiv ℝ ψ (Fin.tail z) (Pi.single t 1)) j)
        (fun s ↦ Fin.cases (fderiv ℝ ψ (Fin.tail z) (Pi.single s 1))
          (fun t ↦ z 0 * fderiv ℝ (fderiv ℝ ψ) (Fin.tail z) (Pi.single s 1) (Pi.single t 1)) j)
        i := by
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right le_rfl
  have htail : ContDiff ℝ (⊤ : ℕ∞) (Fin.tail : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) := by
    rw [← Fin.coe_compRightL_succ (R := ℝ)]
    exact ContinuousLinearMap.contDiff _
  have hp : ContDiff ℝ (⊤ : ℕ∞)
      (fderiv ℝ (fun w : Fin (k + 1) → ℝ ↦ w 0 * ψ (Fin.tail w))) :=
    ((contDiff_apply ℝ _ 0).mul (hψ.comp htail)).fderiv_right le_rfl
  have heval {n : ℕ} {φ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
      (hφ : Differentiable ℝ φ) (w v u : Fin n → ℝ) :
      fderiv ℝ (fun y ↦ φ y v) w u = fderiv ℝ φ w u v := by
    rw [fderiv_clm_apply (hφ w) (differentiableAt_const v)]
    simp
  rw [← heval (hp.differentiable (by simp))]
  simp_rw [partial_mul_head (hψ.differentiable (by simp))]
  refine Fin.cases ?_ (fun t ↦ ?_) j
  · simp only [Fin.cases_zero]
    rw [(hasFDerivAt_comp_finTail (hψ.differentiable (by simp) _).hasFDerivAt).fderiv]
    refine Fin.cases ?_ (fun s ↦ ?_) i <;> simp [Fin.coe_compRightL_succ]
  · simp only [Fin.cases_succ]
    have hd : Differentiable ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single t 1)) :=
      (hψ'.clm_apply contDiff_const).differentiable (by simp)
    have hm : HasFDerivAt
        (fun w : Fin (k + 1) → ℝ ↦ w 0 * fderiv ℝ ψ (Fin.tail w) (Pi.single t 1)) _ z :=
      (hasFDerivAt_apply 0 z).mul (hasFDerivAt_comp_finTail (hd (Fin.tail z)).hasFDerivAt)
    rw [hm.fderiv]
    refine Fin.cases ?_ (fun s ↦ ?_) i
    · simp [Fin.coe_compRightL_succ]
    · simp [Fin.coe_compRightL_succ, heval (hψ'.differentiable (by simp))]

/-- F5: the extended carré du champ satisfies the diffusion property. -/
theorem Γ_comp (𝓐 : T.ExtendedAlgebra) {k : ℕ} (ψ : (Fin k → ℝ) → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (f : Fin k → E → ℝ) (hf : ∀ i, f i ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ 𝓐.A) :
    𝓐.Γ (fun x ↦ ψ (fun i ↦ f i x)) g =ᵐ[T.μ] fun x ↦
      ∑ i, fderiv ℝ ψ (fun j ↦ f j x) (Pi.single i 1) * 𝓐.Γ (f i) g x := by
  let u := fun x ↦ ψ (fun i ↦ f i x)
  let F : Fin (k + 1) → E → ℝ := Fin.cons g f
  have hF : ∀ i, F i ∈ 𝓐.A := Fin.forall_fin_succ.2 ⟨hg, hf⟩
  have htail : ContDiff ℝ (⊤ : ℕ∞) (Fin.tail : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) := by
    rw [← Fin.coe_compRightL_succ (R := ℝ)]
    exact ContinuousLinearMap.contDiff _
  let θ := fun z : Fin (k + 1) → ℝ ↦ z 0 * ψ (Fin.tail z)
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := (contDiff_apply ℝ _ 0).mul (hψ.comp htail)
  have hprod : (fun x ↦ θ fun i ↦ F i x) = u * g := by
    ext x
    simp [θ, F, u, Fin.tail_def, mul_comm]
  have hL := 𝓐.L_comp θ hθ F hF
  rw [hprod] at hL
  -- Subtract the generator terms from the fundamental identity and combine the mixed sums.
  filter_upwards [hL, 𝓐.L_comp ψ hψ f hf, L_mul (𝓐.comp_mem ψ hψ f hf) hg,
    eventually_all.2 (fun i ↦ Γ_comm hg (hf i))] with x hL hx hmul hcomm
  dsimp only [θ] at hL
  simp only [partial_mul_head (hψ.differentiable (by simp)), second_partial_mul_head hψ,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add] at hL
  simp only [u, F, Fin.tail_def, Fin.cons_zero, Fin.cons_succ] at hL
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hmul
  simp only [hcomm, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hL
  rw [hx, mul_add] at hmul
  linarith only [hL, hmul]

/-- A smooth function of one extended-algebra element is in the extended algebra. -/
theorem comp_mem_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hf : f ∈ 𝓐.A) : ψ ∘ f ∈ 𝓐.A :=
  𝓐.comp_mem (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0))
    (fun _ ↦ f) (fun _ ↦ hf)

/-- The unary chain rule on the extended algebra, with no restriction on `ψ 0`. -/
theorem Γ_comp_left {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hf : f ∈ 𝓐.A)
    (hg : g ∈ 𝓐.A) : 𝓐.Γ (ψ ∘ f) g =ᵐ[T.μ] fun x ↦ deriv ψ (f x) * 𝓐.Γ f g x := by
  have hd (z : Fin 1 → ℝ) :
      fderiv ℝ (fun z : Fin 1 → ℝ ↦ ψ (z 0)) z (Pi.single 0 1) = deriv ψ (z 0) := by
    simpa only [Fin.prod_univ_one, Function.update_self] using
      fderiv_prod_comp_eval_apply_single (φ := fun _ ↦ ψ) (y := z)
        (fun i ↦ hψ.differentiable (by simp) (z i)) 0
  simpa only [Fin.sum_univ_one, hd, Function.comp_def] using
    𝓐.Γ_comp (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0))
      (fun _ ↦ f) (fun _ ↦ hf) g hg

/-- The generator chain rule for a continuous linear outer function. -/
private theorem L_comp_clm {k : ℕ} (ℓ : (Fin k → ℝ) →L[ℝ] ℝ) {v : Fin k → E → ℝ}
    (hv : ∀ i, v i ∈ 𝓐.A) :
    𝓐.L (fun x ↦ ℓ (fun i ↦ v i x)) =ᵐ[T.μ] fun x ↦
      ∑ i, ℓ (Pi.single i 1) * 𝓐.L (v i) x := by
  have hd : fderiv ℝ (ℓ : (Fin k → ℝ) → ℝ) = Function.const _ ℓ :=
    funext fun _ ↦ ℓ.fderiv
  simpa [hd, fderiv_const] using 𝓐.L_comp ℓ ℓ.contDiff v hv

/-- The extended generator is additive on `A`. -/
theorem L_add (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) : 𝓐.L (f + g) =ᵐ[T.μ] 𝓐.L f + 𝓐.L g := by
  have hs := L_comp_clm (𝓐 := 𝓐)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 + ContinuousLinearMap.proj 1)
    (v := ![f, g]) (fun i ↦ by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, Pi.add_def] using hs

/-- The extended generator is homogeneous on `A`. -/
theorem L_smul (c : ℝ) (hf : f ∈ 𝓐.A) : 𝓐.L (c • f) =ᵐ[T.μ] c • 𝓐.L f := by
  have hs := L_comp_clm (𝓐 := 𝓐) (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    (v := ![f]) (fun i ↦ by fin_cases i; simpa)
  simpa [Pi.smul_def] using hs

/-- The extended carré du champ is additive in its first argument. -/
theorem Γ_add_left (hf : f ∈ 𝓐.A) (hh : h ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.Γ (f + h) g =ᵐ[T.μ] 𝓐.Γ f g + 𝓐.Γ h g := by
  have hs := 𝓐.Γ_comp (fun z : Fin 2 → ℝ ↦ ∑ i, z i) (by fun_prop)
    ![f, h] (fun i ↦ by fin_cases i <;> simpa) g hg
  simp only [fderiv_sum_apply_single, one_mul] at hs
  simpa [Fin.sum_univ_two, Pi.add_def] using hs

/-- The extended carré du champ is homogeneous in its first argument. -/
theorem Γ_smul_left (c : ℝ) (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.Γ (c • f) g =ᵐ[T.μ] c • 𝓐.Γ f g := by
  simpa [Function.comp_def, Pi.smul_def, smul_eq_mul, deriv_const_mul] using
    Γ_comp_left (ψ := fun y : ℝ ↦ c * y) (by fun_prop) hf hg

/-- The Leibniz rule for the extended carré du champ in its first argument. -/
theorem Γ_mul_left (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (hh : h ∈ 𝓐.A) :
    𝓐.Γ (f * g) h =ᵐ[T.μ] f * 𝓐.Γ g h + g * 𝓐.Γ f h := by
  have he := 𝓐.Γ_comp (fun z : Fin 2 → ℝ ↦ ∏ i, z i) (by fun_prop)
    ![f, g] (fun i ↦ by fin_cases i <;> simpa) h hh
  simp only [fderiv_prod_apply_single, Fin.sum_univ_two] at he
  have h₀ : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h₁ : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simpa [h₀, h₁, Fin.prod_univ_two, Pi.mul_def, Pi.add_def, add_comm] using he

/-- The extended carré du champ is additive in its second argument. -/
theorem Γ_add_right (hg : g ∈ 𝓐.A) (hf : f ∈ 𝓐.A) (hh : h ∈ 𝓐.A) :
    𝓐.Γ g (f + h) =ᵐ[T.μ] 𝓐.Γ g f + 𝓐.Γ g h :=
  (Γ_comm hg (add_mem hf hh)).trans <|
    (Γ_add_left hf hh hg).trans ((Γ_comm hf hg).add (Γ_comm hh hg))

/-- The extended carré du champ is homogeneous in its second argument. -/
theorem Γ_smul_right (c : ℝ) (hg : g ∈ 𝓐.A) (hf : f ∈ 𝓐.A) :
    𝓐.Γ g (c • f) =ᵐ[T.μ] c • 𝓐.Γ g f :=
  (Γ_comm hg (SMulMemClass.smul_mem c hf)).trans <|
    (Γ_smul_left c hf hg).trans ((Γ_comm hf hg).const_smul c)

/-- The Leibniz rule for the extended carré du champ in its second argument. -/
theorem Γ_mul_right (hh : h ∈ 𝓐.A) (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.Γ h (f * g) =ᵐ[T.μ] f * 𝓐.Γ h g + g * 𝓐.Γ h f :=
  (Γ_comm hh (mul_mem hf hg)).trans <|
    (Γ_mul_left hf hg hh).trans
      ((EventuallyEq.rfl.mul (Γ_comm hg hh)).add (EventuallyEq.rfl.mul (Γ_comm hf hh)))

/-- The extended generator vanishes on constants. -/
theorem L_const (c : ℝ) : 𝓐.L (fun _ ↦ c) =ᵐ[T.μ] 0 := by
  simpa [Pi.zero_def] using
    𝓐.L_comp (k := 0) (fun _ ↦ c) contDiff_const (fun i ↦ i.elim0) (fun i ↦ i.elim0)

/-- The extended carré du champ vanishes when its first argument is constant. -/
theorem Γ_const_left (c : ℝ) (hg : g ∈ 𝓐.A) : 𝓐.Γ (fun _ ↦ c) g =ᵐ[T.μ] 0 := by
  simpa [Pi.zero_def] using
    𝓐.Γ_comp (k := 0) (fun _ ↦ c) contDiff_const (fun i ↦ i.elim0) (fun i ↦ i.elim0) g hg

/-- The energy density vanishes exactly for functions that are constant almost everywhere. -/
theorem Γ_self_ae_eq_zero_iff (hf : f ∈ 𝓐.A) :
    𝓐.Γ f f =ᵐ[T.μ] 0 ↔ ∃ c : ℝ, f =ᵐ[T.μ] fun _ ↦ c := by
  constructor
  · rw [Γ_eq_carreDuChamp hf hf]
    exact 𝓐.connexity ⟨f, hf⟩
  · rintro ⟨c, hc⟩
    have hcA : (fun _ : E ↦ c) ∈ 𝓐.A := 𝓐.A.algebraMap_mem c
    exact (Γ_congr_ae hf hf hcA hcA hc hc).trans (Γ_const_left c hcA)

/-- The chain rule in both slots on the diagonal of the extended carré du champ. -/
theorem Γ_comp_self {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hf : f ∈ 𝓐.A) :
    𝓐.Γ (ψ ∘ f) (ψ ∘ f) =ᵐ[T.μ] fun x ↦ deriv ψ (f x) ^ 2 * 𝓐.Γ f f x := by
  have hc := comp_mem_of_contDiff hψ hf
  filter_upwards [Γ_comp_left hψ hf hc, Γ_comm hf hc, Γ_comp_left hψ hf hf]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  ring

/-- The energy density of a square is `Γ(f²) = 4 f² Γ(f)`. -/
theorem Γ_sq_self (hf : f ∈ 𝓐.A) :
    𝓐.Γ (f ^ 2) (f ^ 2) =ᵐ[T.μ] fun x ↦ 4 * f x ^ 2 * 𝓐.Γ f f x := by
  filter_upwards [Γ_comp_self (𝓐 := 𝓐) (ψ := fun y : ℝ ↦ y ^ 2) (by fun_prop) hf]
    with x hx
  simp only [Pi.pow_def, Function.comp_def] at hx ⊢
  rw [hx]
  simp only [deriv_pow_field]
  ring

end ExtendedAlgebra

end TauCeti.DiffusionTriple
