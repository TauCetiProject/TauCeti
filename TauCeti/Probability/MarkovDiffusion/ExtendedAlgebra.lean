/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Filter.Ring
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.Pi.FinTail
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.Algebra.Order.QuadraticDiscriminant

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
* The carrier-indexed operators and their zero extensions follow
  `TauCeti.MarkovDiffusionOperators.Basic`.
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
  /-- F7 in adjointness form, pairing the extended generator with the test generator. -/
  integral_mul_generator_eq_integral_mul_L : ∀ (f : A) (g : E → ℝ), g ∈ T.A₀ →
    ∫ x, g x * (generator f : E → ℝ) x ∂T.μ = ∫ x, f.val x * T.L g x ∂T.μ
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

/-- The extended generator is zero outside its carrier. -/
@[simp]
theorem L_eq_zero_of_notMem (hf : f ∉ 𝓐.A) : 𝓐.L f = 0 := by
  simp [L, hf]

/-- The extended carré du champ is zero if its first argument is outside the carrier. -/
@[simp]
theorem Γ_eq_zero_of_notMem_left (hf : f ∉ 𝓐.A) : 𝓐.Γ f g = 0 := by
  simp [Γ, hf]

/-- The extended carré du champ is zero if its second argument is outside the carrier. -/
@[simp]
theorem Γ_eq_zero_of_notMem_right (hg : g ∉ 𝓐.A) : 𝓐.Γ f g = 0 := by
  simp [Γ, hg]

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

/-- The extended generator takes values in `A`. -/
theorem L_mem (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) : 𝓐.L f ∈ 𝓐.A := by
  by_cases hf : f ∈ 𝓐.A
  · rw [L_eq_generator hf]
    exact (𝓐.generator ⟨f, hf⟩).property
  · simp [hf]

/-- The extended carré du champ takes values in `A`. -/
theorem Γ_mem (𝓐 : T.ExtendedAlgebra) (f g : E → ℝ) : 𝓐.Γ f g ∈ 𝓐.A := by
  by_cases hf : f ∈ 𝓐.A
  · by_cases hg : g ∈ 𝓐.A
    · rw [Γ_eq_carreDuChamp hf hg]
      exact (𝓐.carreDuChamp ⟨f, hf⟩ ⟨g, hg⟩).property
    · simp [hg]
  · simp [hf]

/-- The fundamental identity expressing the extended carré du champ via the generator. -/
theorem Γ_ae_eq_half_sub (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ 𝓐.A) :
    𝓐.Γ f g =ᵐ[T.μ] fun x ↦ (𝓐.L (f * g) x - f x * 𝓐.L g x - g x * 𝓐.L f x) / 2 := by
  simpa only [Γ_eq_carreDuChamp hf hg, L_eq_generator hf, L_eq_generator hg,
    L_eq_generator (mul_mem hf hg)] using 𝓐.carreDuChamp_ae_eq_half_sub ⟨f, hf⟩ ⟨g, hg⟩

/-- The extended carré du champ is nonnegative on the diagonal. -/
theorem Γ_self_nonneg (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) : 0 ≤ᵐ[T.μ] 𝓐.Γ f f := by
  by_cases hf : f ∈ 𝓐.A
  · simpa only [Γ_eq_carreDuChamp hf hf] using 𝓐.carreDuChamp_self_nonneg ⟨f, hf⟩
  · exact Eventually.of_forall fun x ↦ by simp [hf]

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

/-- The extended generator pairs with a test function by adjointness. -/
theorem integral_mul_L_eq_integral_mul_L (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ T.A₀) :
    ∫ x, g x * 𝓐.L f x ∂T.μ = ∫ x, f x * T.L g x ∂T.μ := by
  rw [L_eq_generator hf]
  exact 𝓐.integral_mul_generator_eq_integral_mul_L ⟨f, hf⟩ g hg

/-- F2: nonnegative pairings against test functions detect nonnegativity almost everywhere. -/
theorem ae_nonneg_of_forall_integral_mul_nonneg (𝓐 : T.ExtendedAlgebra) (f : E → ℝ)
    (hf : f ∈ 𝓐.A) (hpair : ∀ h ∈ T.A₀, 0 ≤ h → 0 ≤ ∫ x, h x * f x ∂T.μ) :
    0 ≤ᵐ[T.μ] f := by
  obtain ⟨u, hu, _, hu_lim⟩ := T.exists_exhaustion
  let b := fun x ↦ expNegInvGlue (-f x)
  have hb : b ∈ 𝓐.A :=
    𝓐.comp_mem (fun z : Fin 1 → ℝ ↦ expNegInvGlue (-(z 0)))
      (expNegInvGlue.contDiff.comp (contDiff_apply ℝ _ 0).neg) (fun _ ↦ f) (fun _ ↦ hf)
  -- Localize the smooth detector of negative values with squared exhaustion functions.
  let v := fun n ↦ b * (u n ^ 2)
  have hv n : v n ∈ T.A₀ :=
    𝓐.mul_mem_A₀ b hb _ (by simpa only [pow_two] using mul_mem (hu n) (hu n))
  have hzero (n : ℕ) : (fun x ↦ v n x * f x) =ᵐ[T.μ] 0 := by
    have hv_nonneg : 0 ≤ v n := fun x ↦ mul_nonneg (expNegInvGlue.nonneg _) (sq_nonneg _)
    have hnonpos (x : E) : v n x * f x ≤ 0 := by
      rcases le_or_gt (f x) 0 with hx | hx
      · exact mul_nonpos_of_nonneg_of_nonpos (hv_nonneg x) hx
      · simp [v, b, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hx.le)]
    have hint : Integrable (fun x ↦ v n x * f x) T.μ :=
      (integrable_of_mem (𝓐.mul_mem_A₀ f hf _ (hv n))).congr
        (Eventually.of_forall fun x ↦ mul_comm (f x) (v n x))
    have hz := le_antisymm (integral_nonpos hnonpos) (hpair _ (hv n) hv_nonneg)
    have hneg : (fun x ↦ -(v n x * f x)) =ᵐ[T.μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ neg_nonneg.mpr (hnonpos x)) hint.neg).mp
        (by rw [integral_neg, hz, neg_zero])
    filter_upwards [hneg] with x hx using neg_eq_zero.mp hx
  filter_upwards [ae_all_iff.2 hzero, hu_lim] with x hx hlim
  by_contra! hneg
  obtain ⟨n, hn⟩ := (hlim.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)).exists
  exact (mul_ne_zero
    (mul_ne_zero (expNegInvGlue.pos_of_pos (neg_pos.mpr hneg)).ne' (pow_ne_zero 2 hn))
    hneg.ne) (hx n)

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
  refine ae_eq_of_forall_integral_mul_eq (𝓐.L_mem f) (𝓐.A₀_le _ (T.L_mem f hf))
    fun h hh _ ↦ ?_
  rw [𝓐.integral_mul_L_eq_integral_mul_L f hfA h hh, integral_mul_L_comm hh hf]

/-- Integration by parts with the test generator and one extended-algebra element. -/
theorem integral_Γ_eq_neg_integral_mul_L (𝓐 : T.ExtendedAlgebra) (f : E → ℝ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) (hg : g ∈ T.A₀) :
    ∫ x, 𝓐.Γ f g x ∂T.μ = -∫ x, f x * T.L g x ∂T.μ := by
  have hfg := 𝓐.mul_mem_A₀ f hf g hg
  have hLfg := 𝓐.L_ae_eq hfg
  have hLg : (fun x ↦ f x * 𝓐.L g x) =ᵐ[T.μ] fun x ↦ f x * T.L g x :=
    EventuallyEq.rfl.mul (𝓐.L_ae_eq hg)
  have hi₀ := (integrable_of_mem (T.L_mem _ hfg)).congr hLfg.symm
  have hi₁ := (integrable_of_mem (𝓐.mul_mem_A₀ f hf _ (T.L_mem g hg))).congr hLg.symm
  have hi₂ : Integrable (fun x ↦ g x * 𝓐.L f x) T.μ :=
    (integrable_of_mem (𝓐.mul_mem_A₀ _ (𝓐.L_mem f) g hg)).congr
      (Eventually.of_forall fun x ↦ mul_comm (𝓐.L f x) (g x))
  have hi₀₁ : Integrable (fun x ↦ 𝓐.L (f * g) x - f x * 𝓐.L g x) T.μ := hi₀.sub hi₁
  rw [integral_congr_ae (𝓐.Γ_ae_eq_half_sub f hf g (𝓐.A₀_le g hg)), integral_div,
    integral_sub hi₀₁ hi₂, integral_sub hi₀ hi₁, integral_congr_ae hLfg,
    T.integral_L _ hfg, integral_congr_ae hLg, 𝓐.integral_mul_L_eq_integral_mul_L f hf g hg]
  ring

/-- Integration by parts with the extended generator and one test function. -/
theorem integral_mul_L (𝓐 : T.ExtendedAlgebra) (f g : E → ℝ) (hg : g ∈ T.A₀) :
    ∫ x, g x * 𝓐.L f x ∂T.μ = -∫ x, 𝓐.Γ f g x ∂T.μ := by
  by_cases hf : f ∈ 𝓐.A
  · rw [𝓐.integral_Γ_eq_neg_integral_mul_L f hf g hg, neg_neg,
      𝓐.integral_mul_L_eq_integral_mul_L f hf g hg]
  · simp [hf]

/-- The extended generator depends only on the a.e. class of its argument in `A`. -/
theorem L_congr_ae (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (hfg : f =ᵐ[T.μ] g) :
    𝓐.L f =ᵐ[T.μ] 𝓐.L g := by
  refine ae_eq_of_forall_integral_mul_eq (𝓐.L_mem f) (𝓐.L_mem g) fun h hh _ ↦ ?_
  rw [𝓐.integral_mul_L_eq_integral_mul_L f hf h hh, 𝓐.integral_mul_L_eq_integral_mul_L g hg h hh]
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
theorem Γ_comm (𝓐 : T.ExtendedAlgebra) (f g : E → ℝ) : 𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ g f := by
  by_cases hf : f ∈ 𝓐.A
  · by_cases hg : g ∈ 𝓐.A
    · filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg, 𝓐.Γ_ae_eq_half_sub g hg f hf] with x h₁ h₂
      rw [mul_comm g f] at h₂
      linarith
    · simp [hg]
  · simp [hf]

/-- The extended carré du champ respects a.e. equality in both arguments. -/
theorem Γ_congr_ae {f' g' : E → ℝ} (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A)
    (hf' : f' ∈ 𝓐.A) (hg' : g' ∈ 𝓐.A) (hff' : f =ᵐ[T.μ] f') (hgg' : g =ᵐ[T.μ] g') :
    𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ f' g' := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg, 𝓐.Γ_ae_eq_half_sub f' hf' g' hg',
    L_congr_ae (mul_mem hf hg) (mul_mem hf' hg') (hff'.mul hgg'),
    L_congr_ae hf hf' hff', L_congr_ae hg hg' hgg', hff', hgg']
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

/-- F5: the extended carré du champ satisfies the diffusion property. -/
theorem Γ_comp (𝓐 : T.ExtendedAlgebra) {k : ℕ} (ψ : (Fin k → ℝ) → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (f : Fin k → E → ℝ) (hf : ∀ i, f i ∈ 𝓐.A)
    (g : E → ℝ) :
    𝓐.Γ (fun x ↦ ψ (fun i ↦ f i x)) g =ᵐ[T.μ] fun x ↦
      ∑ i, fderiv ℝ ψ (fun j ↦ f j x) (Pi.single i 1) * 𝓐.Γ (f i) g x := by
  rcases em' (g ∈ 𝓐.A) with hg | hg
  · exact Eventually.of_forall fun x ↦ by simp [hg]
  let u := fun x ↦ ψ (fun i ↦ f i x)
  let F : Fin (k + 1) → E → ℝ := Fin.cons g f
  have hF : ∀ i, F i ∈ 𝓐.A := Fin.forall_fin_succ.2 ⟨hg, hf⟩
  have hprod : (fun x ↦ ψ (Fin.tail fun i ↦ F i x) * F 0 x) = u * g := by
    ext x
    simp [F, u, Fin.tail_def]
  have hL := 𝓐.L_comp _ hψ.comp_finTail_mul F hF
  rw [hprod] at hL
  -- Subtract the generator terms from the fundamental identity and combine the mixed sums.
  filter_upwards [hL, 𝓐.L_comp ψ hψ f hf, L_mul (𝓐.comp_mem ψ hψ f hf) hg,
    eventually_all.2 (fun i ↦ 𝓐.Γ_comm g (f i))] with x hL hx hmul hcomm
  simp only [fderiv_comp_finTail_mul_apply (hψ.differentiable (by simp) _),
    fderiv_fderiv_comp_finTail_mul_apply (hψ.contDiffAt.of_le (by simp)), Fin.sum_univ_succ,
    Fin.tail_single_zero, Fin.tail_single_succ, map_zero, zero_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne' (Fin.succ_ne_zero _), mul_one, one_mul, mul_zero, zero_mul, add_zero,
    zero_add] at hL
  simp only [F, Fin.tail_def, Fin.cons_zero, Fin.cons_succ] at hL
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hmul
  simp only [hcomm, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hL
  rw [hx, mul_add] at hmul
  linarith only [hL, hmul]

/-- A smooth function of one extended-algebra element is in the extended algebra. -/
theorem comp_mem_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hf : f ∈ 𝓐.A) : ψ ∘ f ∈ 𝓐.A :=
  𝓐.comp_mem (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0))
    (fun _ ↦ f) (fun _ ↦ hf)

/-- The unary generator chain rule on the extended algebra,
`L (ψ ∘ f) = ψ'(f) Lf + ψ''(f) Γ(f, f)`. -/
theorem L_comp_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hf : f ∈ 𝓐.A) :
    𝓐.L (ψ ∘ f) =ᵐ[T.μ] fun x ↦ deriv ψ (f x) * 𝓐.L f x +
      deriv (deriv ψ) (f x) * 𝓐.Γ f f x := by
  have hL := 𝓐.L_comp (fun z : Fin 1 → ℝ ↦ ∏ i, ψ (z i))
    (by simpa only [Fin.prod_univ_one, Function.comp_def] using
      hψ.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
    (fun _ ↦ f) (fun _ ↦ hf)
  simp only [Fin.sum_univ_one,
    fderiv_prod_comp_eval_apply_single (fun _ ↦ hψ.differentiable (by simp) _),
    fderiv_fderiv_prod_comp_eval_apply_single_single_self
      (fun _ ↦ hψ.contDiffAt.of_le (by simp))] at hL
  simpa only [Fin.prod_univ_one, Function.update_self, Function.comp_def] using hL

/-- The unary chain rule on the extended algebra, with no restriction on `ψ 0`. -/
theorem Γ_comp_left {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hf : f ∈ 𝓐.A)
    (g : E → ℝ) : 𝓐.Γ (ψ ∘ f) g =ᵐ[T.μ] fun x ↦ deriv ψ (f x) * 𝓐.Γ f g x := by
  have hd (z : Fin 1 → ℝ) :
      fderiv ℝ (fun z : Fin 1 → ℝ ↦ ψ (z 0)) z (Pi.single 0 1) = deriv ψ (z 0) := by
    simpa only [Fin.prod_univ_one, Function.update_self] using
      fderiv_prod_comp_eval_apply_single (φ := fun _ ↦ ψ) (y := z)
        (fun i ↦ hψ.differentiable (by simp) (z i)) 0
  simpa only [Fin.sum_univ_one, hd, Function.comp_def] using
    𝓐.Γ_comp (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0))
      (fun _ ↦ f) (fun _ ↦ hf) g

/-- The unary chain rule in the second argument of the extended carré du champ. -/
theorem Γ_comp_right {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (g : E → ℝ)
    (hf : f ∈ 𝓐.A) : 𝓐.Γ g (ψ ∘ f) =ᵐ[T.μ] fun x ↦ deriv ψ (f x) * 𝓐.Γ g f x :=
  (𝓐.Γ_comm g (ψ ∘ f)).trans <|
    (Γ_comp_left hψ hf g).trans (EventuallyEq.rfl.mul (𝓐.Γ_comm f g))

/-- The generator chain rule for a continuous linear outer function. -/
private theorem L_comp_clm {k : ℕ} (ℓ : (Fin k → ℝ) →L[ℝ] ℝ) {v : Fin k → E → ℝ}
    (hv : ∀ i, v i ∈ 𝓐.A) :
    𝓐.L (fun x ↦ ℓ (fun i ↦ v i x)) =ᵐ[T.μ] fun x ↦
      ∑ i, ℓ (Pi.single i 1) * 𝓐.L (v i) x := by
  simpa using 𝓐.L_comp ℓ ℓ.contDiff v hv

/-- The extended generator is additive on `A`. -/
theorem L_add (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) : 𝓐.L (f + g) =ᵐ[T.μ] 𝓐.L f + 𝓐.L g := by
  have hs := L_comp_clm (𝓐 := 𝓐)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 + ContinuousLinearMap.proj 1)
    (v := ![f, g]) (fun i ↦ by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, Pi.add_def] using hs

/-- The extended generator vanishes on constants. -/
theorem L_const (𝓐 : T.ExtendedAlgebra) (c : ℝ) : 𝓐.L (fun _ ↦ c) =ᵐ[T.μ] 0 := by
  simpa [Pi.zero_def] using
    𝓐.L_comp (k := 0) (fun _ ↦ c) contDiff_const (fun i ↦ i.elim0) (fun i ↦ i.elim0)

/-- The extended carré du champ vanishes when its first argument is constant. -/
theorem Γ_const_left (𝓐 : T.ExtendedAlgebra) (c : ℝ) (g : E → ℝ) :
    𝓐.Γ (fun _ ↦ c) g =ᵐ[T.μ] 0 := by
  simpa [Pi.zero_def] using
    𝓐.Γ_comp (k := 0) (fun _ ↦ c) contDiff_const (fun i ↦ i.elim0) (fun i ↦ i.elim0) g

/-- The extended carré du champ vanishes when its second argument is constant. -/
theorem Γ_const_right (𝓐 : T.ExtendedAlgebra) (c : ℝ) (g : E → ℝ) :
    𝓐.Γ g (fun _ ↦ c) =ᵐ[T.μ] 0 :=
  (𝓐.Γ_comm g fun _ ↦ c).trans (𝓐.Γ_const_left c g)

/-- The extended generator is homogeneous. -/
theorem L_smul (𝓐 : T.ExtendedAlgebra) (c : ℝ) (f : E → ℝ) :
    𝓐.L (c • f) =ᵐ[T.μ] c • 𝓐.L f := by
  by_cases hf : f ∈ 𝓐.A
  · have hs := L_comp_clm (𝓐 := 𝓐)
      (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
      (v := ![f]) (fun i ↦ by fin_cases i; simpa)
    simpa [Pi.smul_def] using hs
  · rcases eq_or_ne c 0 with rfl | hc
    · simpa [Pi.zero_def] using 𝓐.L_const 0
    · have hcf : c • f ∉ 𝓐.A := (𝓐.A.toSubmodule.smul_mem_iff hc).not.2 hf
      simp [hf, hcf]

/-- The extended carré du champ is additive in its first argument. -/
theorem Γ_add_left (hf : f ∈ 𝓐.A) (hh : h ∈ 𝓐.A) (g : E → ℝ) :
    𝓐.Γ (f + h) g =ᵐ[T.μ] 𝓐.Γ f g + 𝓐.Γ h g := by
  have hs := 𝓐.Γ_comp (fun z : Fin 2 → ℝ ↦ ∑ i, z i) (by fun_prop)
    ![f, h] (fun i ↦ by fin_cases i <;> simpa) g
  simp only [fderiv_sum_apply_single, one_mul] at hs
  simpa [Fin.sum_univ_two, Pi.add_def] using hs

/-- The extended carré du champ is homogeneous in its first argument. -/
theorem Γ_smul_left (𝓐 : T.ExtendedAlgebra) (c : ℝ) (f g : E → ℝ) :
    𝓐.Γ (c • f) g =ᵐ[T.μ] c • 𝓐.Γ f g := by
  by_cases hf : f ∈ 𝓐.A
  · simpa [Function.comp_def, Pi.smul_def, smul_eq_mul, deriv_const_mul] using
      Γ_comp_left (ψ := fun y : ℝ ↦ c * y) (by fun_prop) hf g
  · rcases eq_or_ne c 0 with rfl | hc
    · simpa [Pi.zero_def] using 𝓐.Γ_const_left 0 g
    · have hcf : c • f ∉ 𝓐.A := (𝓐.A.toSubmodule.smul_mem_iff hc).not.2 hf
      simp [hf, hcf]

/-- The Leibniz rule for the extended carré du champ in its first argument. -/
theorem Γ_mul_left (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (h : E → ℝ) :
    𝓐.Γ (f * g) h =ᵐ[T.μ] f * 𝓐.Γ g h + g * 𝓐.Γ f h := by
  have he := 𝓐.Γ_comp (fun z : Fin 2 → ℝ ↦ ∏ i, z i) (by fun_prop)
    ![f, g] (fun i ↦ by fin_cases i <;> simpa) h
  simp only [fderiv_prod_apply_single, Fin.sum_univ_two] at he
  have h₀ : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h₁ : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simpa [h₀, h₁, Fin.prod_univ_two, Pi.mul_def, Pi.add_def, add_comm] using he

/-- The extended carré du champ is additive in its second argument. -/
theorem Γ_add_right (g : E → ℝ) (hf : f ∈ 𝓐.A) (hh : h ∈ 𝓐.A) :
    𝓐.Γ g (f + h) =ᵐ[T.μ] 𝓐.Γ g f + 𝓐.Γ g h :=
  (𝓐.Γ_comm g (f + h)).trans <|
    (Γ_add_left hf hh g).trans ((𝓐.Γ_comm f g).add (𝓐.Γ_comm h g))

/-- The extended carré du champ is homogeneous in its second argument. -/
theorem Γ_smul_right (𝓐 : T.ExtendedAlgebra) (c : ℝ) (g f : E → ℝ) :
    𝓐.Γ g (c • f) =ᵐ[T.μ] c • 𝓐.Γ g f :=
  (𝓐.Γ_comm g (c • f)).trans <|
    (𝓐.Γ_smul_left c f g).trans ((𝓐.Γ_comm f g).const_smul c)

/-- The Leibniz rule for the extended carré du champ in its second argument. -/
theorem Γ_mul_right (h : E → ℝ) (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.Γ h (f * g) =ᵐ[T.μ] f * 𝓐.Γ h g + g * 𝓐.Γ h f :=
  (𝓐.Γ_comm h (f * g)).trans <|
    (Γ_mul_left hf hg h).trans
      ((EventuallyEq.rfl.mul (𝓐.Γ_comm g h)).add (EventuallyEq.rfl.mul (𝓐.Γ_comm f h)))

/-- The Cauchy–Schwarz inequality for the extended carré du champ. -/
theorem Γ_sq_le (𝓐 : T.ExtendedAlgebra) (f g : E → ℝ) :
    𝓐.Γ f g ^ 2 ≤ᵐ[T.μ] 𝓐.Γ f f * 𝓐.Γ g g := by
  rcases em' (f ∈ 𝓐.A) with hf | hf
  · exact Eventually.of_forall fun x ↦ by simp [hf]
  rcases em' (g ∈ 𝓐.A) with hg | hg
  · exact Eventually.of_forall fun x ↦ by simp [hg]
  -- Use rational coefficients so all the nonnegative quadratic inequalities hold simultaneously.
  have hq : ∀ᵐ x ∂T.μ, ∀ q : ℚ,
      0 ≤ 𝓐.Γ f f x + 2 * q * 𝓐.Γ f g x + (q : ℝ) ^ 2 * 𝓐.Γ g g x := by
    rw [ae_all_iff]
    intro q
    have hqg := 𝓐.A.smul_mem hg (q : ℝ)
    filter_upwards [𝓐.Γ_self_nonneg (f + (q : ℝ) • g),
      Γ_add_left hf hqg (f + (q : ℝ) • g), 𝓐.Γ_smul_left (q : ℝ) g (f + (q : ℝ) • g),
      Γ_add_right f hf hqg, Γ_add_right g hf hqg, 𝓐.Γ_smul_right (q : ℝ) f g,
      𝓐.Γ_smul_right (q : ℝ) g g, 𝓐.Γ_comm g f] with x hn h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇] at hn
    convert hn using 1
    ring
  filter_upwards [hq] with x hx using sq_le_mul_of_forall_rat_nonneg hx

/-- The energy density vanishes exactly for functions that are constant almost everywhere. -/
theorem Γ_self_ae_eq_zero_iff (hf : f ∈ 𝓐.A) :
    𝓐.Γ f f =ᵐ[T.μ] 0 ↔ ∃ c : ℝ, f =ᵐ[T.μ] fun _ ↦ c := by
  constructor
  · rw [Γ_eq_carreDuChamp hf hf]
    exact 𝓐.connexity ⟨f, hf⟩
  · rintro ⟨c, hc⟩
    have hcA : (fun _ : E ↦ c) ∈ 𝓐.A := 𝓐.A.algebraMap_mem c
    exact (Γ_congr_ae hf hf hcA hcA hc hc).trans (𝓐.Γ_const_left c _)

/-- The chain rule in both slots on the diagonal of the extended carré du champ. -/
theorem Γ_comp_self {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hf : f ∈ 𝓐.A) :
    𝓐.Γ (ψ ∘ f) (ψ ∘ f) =ᵐ[T.μ] fun x ↦ deriv ψ (f x) ^ 2 * 𝓐.Γ f f x := by
  filter_upwards [Γ_comp_left hψ hf (ψ ∘ f), Γ_comp_right hψ f hf] with x h₁ h₂
  rw [h₁, h₂]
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
