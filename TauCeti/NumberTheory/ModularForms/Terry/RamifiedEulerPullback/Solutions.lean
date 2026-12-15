/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Guujincheng
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.NumberTheory.ModularForms.Terry.RamifiedEulerPullback.Operator
public import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Local solutions under a ramified coordinate

The local inverse below is deliberately supplied on an explicit compatible
slit domain.  Thus the resulting local surjectivity does not assert a false
global inverse on the punctured disc.
-/

@[expose] public section

open scoped LaurentSeries

namespace TauCeti
namespace RamifiedEulerPullback

/-- A finite logarithmic Frobenius expression on a supplied logarithm branch.
The coefficient functions may themselves be convergent power series; this
definition does not assert a new resonant existence theorem. -/
noncomputable def frobeniusLogValue (d : ℕ) (exponent : ℂ)
    (a : Fin (d + 1) → ℂ → ℂ) (logBranch : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (exponent * logBranch z) *
    ∑ k : Fin (d + 1), a k z * logBranch z ^ (k : ℕ)

/-- Pullback sends `λ` to `eλ`, sends `log q` to `e log z`, and hence
multiplies the coefficient of the `k`-th logarithmic power by `e^k`.  The
identity is pointwise on the supplied compatible slit branch. -/
theorem frobeniusLogValue_powerMap (d e : ℕ) (exponent : ℂ)
    (a : Fin (d + 1) → ℂ → ℂ) (logBranch : ℂ → ℂ) (z : ℂ)
    (hlog : logBranch (powerMap e z) = (e : ℂ) * logBranch z) :
    frobeniusLogValue d exponent a logBranch (powerMap e z) =
      frobeniusLogValue d ((e : ℂ) * exponent)
        (fun k w ↦ (e : ℂ) ^ (k : ℕ) * a k (powerMap e w)) logBranch z := by
  unfold frobeniusLogValue
  rw [hlog]
  congr 1
  · congr 1
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

/-- A supplied convergent coefficient series remains convergent after the
actual ramified substitution on the exact preimage of its convergence disc.
This transports convergence; it does not assert a new Frobenius existence
theorem. -/
theorem hasSum_powerMap_of_norm_pow_lt {ι : Type*} (e : ℕ) {R : ℝ}
    (a : ι → ℂ → ℂ) (f : ℂ → ℂ)
    (h : ∀ q : ℂ, ‖q‖ < R → HasSum (fun i ↦ a i q) (f q))
    {z : ℂ} (hz : ‖z‖ ^ e < R) :
    HasSum (fun i ↦ a i (powerMap e z)) (f (powerMap e z)) := by
  apply h
  simpa [powerMap, norm_pow] using hz

/-- Ramified pullback of an actual Laurent expansion, using the native
exponent embedding `n ↦ e n` on every integer index. -/
noncomputable def pullbackLaurent (e : ℕ+) : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ :=
  LaurentSeries.expand ℂ e

/-- No Laurent coefficient is lost: the coefficient at the reindexed exponent
`e n` is exactly the original coefficient at `n`. -/
@[simp]
theorem pullbackLaurent_coeff_mul (e : ℕ+) (f : LaurentSeries ℂ) (n : ℤ) :
    (pullbackLaurent e f).coeff ((e : ℤ) * n) = f.coeff n :=
  LaurentSeries.coeff_expand_mul e f n

/-- Exponents not belonging to the ramified integer image have zero
coefficient. -/
theorem pullbackLaurent_coeff_of_not_dvd (e : ℕ+) (f : LaurentSeries ℂ)
    {n : ℤ} (hn : ¬ (e : ℤ) ∣ n) :
    (pullbackLaurent e f).coeff n = 0 :=
  LaurentSeries.coeff_expand_of_not_dvd e f hn

/-- A finite Laurent principal bound is multiplied by `e`, with the exact
integer-index inequality and no discarded boundary coefficient. -/
theorem pullbackLaurent_coeff_of_lt_mul_order (e : ℕ+) {f : LaurentSeries ℂ}
    {n : ℤ} (hn : n < e * f.order) :
    (pullbackLaurent e f).coeff n = 0 :=
  LaurentSeries.coeff_expand_of_lt_mul_order e hn

/-- The full Laurent order, including the zero-series case, scales by the
ramification index. -/
@[simp]
theorem pullbackLaurent_order (e : ℕ+) (f : LaurentSeries ℂ) :
    (pullbackLaurent e f).order = e * f.order :=
  LaurentSeries.order_expand e f

/-- Repeated ramified Laurent pullbacks compose multiplicatively. -/
theorem pullbackLaurent_comp (d e : ℕ+) (f : LaurentSeries ℂ) :
    pullbackLaurent d (pullbackLaurent e f) = pullbackLaurent (d * e) f :=
  LaurentSeries.expand_expand d e f

/-- Ramification index one leaves every Laurent expansion unchanged. -/
@[simp]
theorem pullbackLaurent_one (f : LaurentSeries ℂ) : pullbackLaurent 1 f = f := by
  change LaurentSeries.expand ℂ 1 f = f
  rw [LaurentSeries.expand_one]
  rfl

/-- A chosen local branch of the inverse of `z ↦ z ^ e`. -/
structure PowerBranch (e : ℕ) where
  /-- Domain in the `z` coordinate. -/
  source : Set ℂ
  /-- Domain in the `q` coordinate. -/
  target : Set ℂ
  /-- The chosen inverse branch. -/
  inverse : ℂ → ℂ
  map_source : ∀ z : source, powerMap e z ∈ target
  inverse_mem : ∀ q : target, inverse q ∈ source
  left_inv : ∀ z : source, inverse (powerMap e z) = z
  right_inv : ∀ q : target, powerMap e (inverse q) = q

/-- A compatible analytic inverse branch on a punctured/slit domain.  The
Euler chain rule records the exact local inverse-branch identity needed for
descending actual differential-equation solutions. -/
structure AnalyticPowerBranch (e : ℕ) extends PowerBranch e where
  inverse_differentiable : ∀ q : toPowerBranch.target,
    DifferentiableAt ℂ toPowerBranch.inverse q
  theta_comp_inverse : ∀ (f : ℂ → ℂ) (q : toPowerBranch.target),
    DifferentiableAt ℂ f (toPowerBranch.inverse q) →
      theta (f ∘ toPowerBranch.inverse) q =
        (e : ℂ)⁻¹ * theta f (toPowerBranch.inverse q)

/-- Pull a function in the `q` coordinate back to the `z` coordinate. -/
def pullFunction (e : ℕ) (y : ℂ → ℂ) : ℂ → ℂ :=
  y ∘ powerMap e

/-- Descend a function along a chosen local inverse branch. -/
def descendFunction {e : ℕ} (B : PowerBranch e) (Y : ℂ → ℂ) : ℂ → ℂ :=
  Y ∘ B.inverse

theorem descend_pullFunction {e : ℕ} (B : PowerBranch e) (y : ℂ → ℂ)
    (q : B.target) :
    descendFunction B (pullFunction e y) q = y q := by
  simp [descendFunction, pullFunction, B.right_inv q]

theorem pull_descendFunction {e : ℕ} (B : PowerBranch e) (Y : ℂ → ℂ)
    (z : B.source) :
    pullFunction e (descendFunction B Y) z = Y z := by
  simp [descendFunction, pullFunction, B.left_inv z]

/-- Pullback is injective on functions over a local branch domain. -/
theorem pullFunction_injectiveOn {e : ℕ} (B : PowerBranch e) {y₁ y₂ : ℂ → ℂ}
    (h : ∀ z : B.source, pullFunction e y₁ z = pullFunction e y₂ z) :
    ∀ q : B.target, y₁ q = y₂ q := by
  intro q
  simpa [pullFunction, B.right_inv q] using h ⟨B.inverse q, B.inverse_mem q⟩

/-- The solution predicate depends only on the values of the represented
function on its actual equation domain. -/
theorem Equation.IsSolution.congrOn {s : ℕ} (E : Equation s) {U : Set ℂ}
    {y y' : ℂ → ℂ} (hy : E.IsSolution U y)
    (h : Set.EqOn y y' U) : E.IsSolution U y' := by
  rcases hy with ⟨J, hdiff, hsol⟩
  let J' : EulerJet U y' :=
    { value := J.value
      value_zero := fun z hz ↦ (J.value_zero z hz).trans (h hz)
      value_succ := J.value_succ }
  exact ⟨J', hdiff, hsol⟩

/-- Restrict an actual Euler solution to a smaller domain. -/
theorem Equation.IsSolution.mono {s : ℕ} {E : Equation s} {U V : Set ℂ}
    {y : ℂ → ℂ} (hy : E.IsSolution U y) (hVU : V ⊆ U) :
    E.IsSolution V y := by
  rcases hy with ⟨J, hdiff, hsol⟩
  let K : EulerJet V y :=
    { value := J.value
      value_zero := fun z hz ↦ J.value_zero z (hVU hz)
      value_succ := fun n z hz ↦ J.value_succ n z (hVU hz) }
  exact ⟨K, fun n z hz ↦ hdiff n z (hVU hz), fun z hz ↦ hsol z (hVU hz)⟩

/-- The zero function is an actual solution of every homogeneous Euler
equation. -/
theorem Equation.isSolution_zero {s : ℕ} (E : Equation s) (U : Set ℂ) :
    E.IsSolution U 0 := by
  let J : EulerJet U (0 : ℂ → ℂ) :=
    { value := 0
      value_zero := by simp
      value_succ := by simp [theta] }
  refine ⟨J, ?_, ?_⟩
  · intro n z _hz
    change DifferentiableAt ℂ (fun _ ↦ (0 : ℂ)) z
    fun_prop
  · intro z _hz
    simp [Equation.apply, J]

/-- Actual solutions are closed under addition. -/
theorem Equation.IsSolution.add {s : ℕ} (E : Equation s) {U : Set ℂ}
    {y₁ y₂ : ℂ → ℂ} (h₁ : E.IsSolution U y₁) (h₂ : E.IsSolution U y₂) :
    E.IsSolution U (y₁ + y₂) := by
  rcases h₁ with ⟨J₁, hd₁, hs₁⟩
  rcases h₂ with ⟨J₂, hd₂, hs₂⟩
  let J : EulerJet U (y₁ + y₂) :=
    { value := J₁.value + J₂.value
      value_zero := by
        intro z hz
        simp only [Pi.add_apply]
        rw [J₁.value_zero z hz, J₂.value_zero z hz]
      value_succ := by
        intro n z hz
        simp only [Pi.add_apply]
        rw [J₁.value_succ n z hz, J₂.value_succ n z hz]
        unfold theta
        rw [fderiv_add (hd₁ n z hz) (hd₂ n z hz)]
        change z * fderiv ℂ (J₁.value n) z 1 +
            z * fderiv ℂ (J₂.value n) z 1 =
          z * (fderiv ℂ (J₁.value n) z 1 +
            fderiv ℂ (J₂.value n) z 1)
        ring }
  refine ⟨J, ?_, ?_⟩
  · intro n z hz
    exact (hd₁ n z hz).add (hd₂ n z hz)
  · intro z hz
    unfold Equation.apply
    simp only [J, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have h₁ := hs₁ z hz
    have h₂ := hs₂ z hz
    unfold Equation.apply at h₁ h₂
    calc
      J₁.value s z + J₂.value s z +
          ((∑ x, E.coefficient x z * J₁.value x z) +
          ∑ x, E.coefficient x z * J₂.value x z) =
        (J₁.value s z + ∑ x, E.coefficient x z * J₁.value x z) +
          (J₂.value s z + ∑ x, E.coefficient x z * J₂.value x z) := by ring
      _ = 0 := by rw [h₁, h₂, zero_add]

/-- Actual solutions are closed under complex scalar multiplication. -/
theorem Equation.IsSolution.smul {s : ℕ} (E : Equation s) {U : Set ℂ}
    (c : ℂ) {y : ℂ → ℂ} (hy : E.IsSolution U y) :
    E.IsSolution U (c • y) := by
  rcases hy with ⟨J, hdiff, hsol⟩
  let K : EulerJet U (c • y) :=
    { value n z := c * J.value n z
      value_zero := by
        intro z hz
        rw [J.value_zero z hz]
        rfl
      value_succ := by
        intro n z hz
        rw [J.value_succ n z hz, theta_const_mul]
        exact hdiff n z hz }
  refine ⟨K, ?_, ?_⟩
  · intro n z hz
    exact (hdiff n z hz).const_mul c
  · intro z hz
    unfold Equation.apply
    simp only [K]
    have hs := hsol z hz
    unfold Equation.apply at hs
    calc
      c * J.value s z + ∑ x, E.coefficient x z * (c * J.value x z) =
          c * (J.value s z + ∑ x, E.coefficient x z * J.value x z) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hs, mul_zero]

/-- A local solution is a function on the domain admitting an actual global
representative which solves the equation there. -/
def Equation.LocalIsSolution {s : ℕ} (E : Equation s) (U : Set ℂ)
    (f : U → ℂ) : Prop :=
  ∃ y : ℂ → ℂ, E.IsSolution U y ∧ ∀ z : U, y z = f z

/-- Actual local solutions form a complex vector space on their domain. -/
def Equation.localSolutionSpace {s : ℕ} (E : Equation s) (U : Set ℂ) :
    Submodule ℂ (U → ℂ) where
  carrier := {f | E.LocalIsSolution U f}
  zero_mem' := ⟨0, E.isSolution_zero U, by simp⟩
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨y₁, hy₁, hfy₁⟩
    rcases hg with ⟨y₂, hy₂, hfy₂⟩
    refine ⟨y₁ + y₂, Equation.IsSolution.add E hy₁ hy₂, ?_⟩
    intro z
    simp only [Pi.add_apply]
    rw [hfy₁ z, hfy₂ z]
  smul_mem' := by
    intro c f hf
    rcases hf with ⟨y, hy, hfy⟩
    refine ⟨c • y, Equation.IsSolution.smul E c hy, ?_⟩
    intro z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hfy z]

/-- An order-zero homogeneous Euler equation has only the zero solution.
This is the separate degenerate-order endpoint of the solution theory. -/
theorem Equation.localSolutionSpace_eq_bot_order_zero (E : Equation 0)
    (U : Set ℂ) : E.localSolutionSpace U = ⊥ := by
  apply le_antisymm
  · intro f hf
    change E.LocalIsSolution U f at hf
    rcases hf with ⟨y, ⟨J, _hdiff, hsol⟩, hyf⟩
    have hfzero : f = 0 := by
      funext z
      have hEz := hsol z z.property
      have hJ : J.value 0 z = 0 := by
        simpa [Equation.apply] using hEz
      rw [← hyf z, ← J.value_zero z z.property]
      exact hJ
    rw [hfzero]
    exact Submodule.zero_mem _
  · exact bot_le

/-- Pullback and descent form a linear equivalence of function spaces on a
chosen branch domain. -/
def PowerBranch.functionLinearEquiv {e : ℕ} (B : PowerBranch e) :
    (B.target → ℂ) ≃ₗ[ℂ] (B.source → ℂ) where
  toFun f z := f ⟨powerMap e z, B.map_source z⟩
  invFun F q := F ⟨B.inverse q, B.inverse_mem q⟩
  left_inv f := by
    funext q
    apply congrArg f
    apply Subtype.ext
    exact B.right_inv q
  right_inv F := by
    funext z
    apply congrArg F
    apply Subtype.ext
    exact B.left_inv z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace AnalyticPowerBranch

/-- Descend an actual Euler jet along a compatible analytic inverse branch.
The factor `e⁻ⁿ` is forced by the inverse Euler chain rule. -/
noncomputable def descendJet {e : ℕ} (B : AnalyticPowerBranch e)
    {Y : ℂ → ℂ} (K : EulerJet B.source Y)
    (hdiff : ∀ n z, z ∈ B.source → DifferentiableAt ℂ (K.value n) z) :
    EulerJet B.target (descendFunction B.toPowerBranch Y) where
  value n q := (e : ℂ)⁻¹ ^ n * K.value n (B.inverse q)
  value_zero q hq := by
    simp only [pow_zero, one_mul, descendFunction, Function.comp_apply]
    exact K.value_zero _ (B.inverse_mem ⟨q, hq⟩)
  value_succ n q hq := by
    change (e : ℂ)⁻¹ ^ (n + 1) * K.value (n + 1) (B.inverse q) =
      theta (fun w ↦ (e : ℂ)⁻¹ ^ n * K.value n (B.inverse w)) q
    rw [K.value_succ n (B.inverse q) (B.inverse_mem ⟨q, hq⟩)]
    rw [theta_const_mul]
    · change (e : ℂ)⁻¹ ^ (n + 1) * theta (K.value n) (B.inverse q) =
        (e : ℂ)⁻¹ ^ n * theta (K.value n ∘ B.inverse) q
      have htheta := B.theta_comp_inverse (K.value n) ⟨q, hq⟩
        (hdiff n (B.inverse q) (B.inverse_mem ⟨q, hq⟩))
      change theta (K.value n ∘ B.inverse) q =
        (e : ℂ)⁻¹ * theta (K.value n) (B.inverse q) at htheta
      rw [htheta]
      simp only [pow_succ]
      ring
    · exact (hdiff n (B.inverse q) (B.inverse_mem ⟨q, hq⟩)).comp q
        (B.inverse_differentiable ⟨q, hq⟩)

private theorem scale_descendJet_value {e : ℕ} (B : AnalyticPowerBranch e)
    {Y : ℂ → ℂ} (K : EulerJet B.source Y)
    (hdiff : ∀ n z, z ∈ B.source → DifferentiableAt ℂ (K.value n) z)
    (he : e ≠ 0) (n : ℕ) (q : ℂ) :
    (e : ℂ) ^ n * (B.descendJet K hdiff).value n q =
      K.value n (B.inverse q) := by
  have hec : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he
  simp [descendJet, hec]

/-- A solution of the ramified equation descends locally along a compatible
analytic inverse branch.  This is local surjectivity only; it makes no global
single-valued assertion on the punctured disc. -/
theorem Equation.IsSolution.descend {s e : ℕ} (he : e ≠ 0)
    (E : Equation s) (B : AnalyticPowerBranch e) {Y : ℂ → ℂ}
    (hY : (E.pullback e).IsSolution B.source Y) :
    E.IsSolution B.target (descendFunction B.toPowerBranch Y) := by
  rcases hY with ⟨K, hdiff, hsol⟩
  let J := B.descendJet K hdiff
  refine ⟨J, ?_, ?_⟩
  · intro n q hq
    change DifferentiableAt ℂ
      (fun w ↦ (e : ℂ)⁻¹ ^ n * K.value n (B.inverse w)) q
    exact ((hdiff n (B.inverse q) (B.inverse_mem ⟨q, hq⟩)).comp q
      (B.inverse_differentiable ⟨q, hq⟩)).const_mul ((e : ℂ)⁻¹ ^ n)
  · intro q hq
    let z := B.inverse q
    have hz : z ∈ B.source := B.inverse_mem ⟨q, hq⟩
    have hright : powerMap e z = q := B.right_inv ⟨q, hq⟩
    have hscaled (n : ℕ) :
        (e : ℂ) ^ n * J.value n (powerMap e z) = K.value n z := by
      rw [hright]
      exact scale_descendJet_value B K hdiff he n q
    have heq :
        (E.pullback e).apply
            (fun n w ↦ (e : ℂ) ^ n * J.value n (powerMap e w)) z =
          (E.pullback e).apply K.value z := by
      unfold Equation.apply
      change (e : ℂ) ^ s * J.value s (powerMap e z) +
          ∑ j : Fin s, (E.pullback e).coefficient j z *
            ((e : ℂ) ^ (j : ℕ) * J.value j (powerMap e z)) =
        K.value s z +
          ∑ j : Fin s, (E.pullback e).coefficient j z * K.value j z
      rw [hscaled s]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hscaled (j : ℕ)]
    have htransport := Equation.apply_pullback e E J.value z
    rw [hright] at htransport
    have hprod : (e : ℂ) ^ s * E.apply J.value q = 0 := by
      rw [← htransport, heq, hsol z hz]
    exact (mul_eq_zero.mp hprod).resolve_left
      (pow_ne_zero s (Nat.cast_ne_zero.mpr he))

/-- Local pullback on actual solution functions is surjective along a
compatible analytic inverse branch.  The equality is intentionally restricted
to the branch source. -/
theorem Equation.IsSolution.local_pullback_surjective {s e : ℕ} (he : e ≠ 0)
    (E : Equation s) (B : AnalyticPowerBranch e) {Y : ℂ → ℂ}
    (hY : (E.pullback e).IsSolution B.source Y) :
    ∃ y : ℂ → ℂ, E.IsSolution B.target y ∧
      ∀ z : B.source, pullFunction e y z = Y z := by
  refine ⟨descendFunction B.toPowerBranch Y,
    Equation.IsSolution.descend he E B hY, ?_⟩
  exact fun z ↦ pull_descendFunction B.toPowerBranch Y z

/-- On a compatible branch, the linear equivalence of local function spaces
restricts exactly to the actual solution predicates. -/
theorem localIsSolution_functionLinearEquiv_iff {s e : ℕ} (he : e ≠ 0)
    (E : Equation s) (B : AnalyticPowerBranch e) (f : B.target → ℂ) :
    E.LocalIsSolution B.target f ↔
      (E.pullback e).LocalIsSolution B.source
        (B.toPowerBranch.functionLinearEquiv f) := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    refine ⟨pullFunction e y,
      Equation.IsSolution.pullback e E hy
        (fun z hz ↦ B.map_source ⟨z, hz⟩), ?_⟩
    intro z
    exact hfy ⟨powerMap e z, B.map_source z⟩
  · rintro ⟨Y, hY, hfY⟩
    refine ⟨descendFunction B.toPowerBranch Y,
      Equation.IsSolution.descend he E B hY, ?_⟩
    intro q
    calc
      descendFunction B.toPowerBranch Y q = Y (B.inverse q) := rfl
      _ = B.toPowerBranch.functionLinearEquiv f
          ⟨B.inverse q, B.inverse_mem q⟩ := hfY ⟨B.inverse q, B.inverse_mem q⟩
      _ = f q := by
        apply congrArg f
        apply Subtype.ext
        exact B.right_inv q

/-- The native local solution carriers are in bijection on every compatible
analytic branch. -/
def localSolutionEquiv {s e : ℕ} (he : e ≠ 0) (E : Equation s)
    (B : AnalyticPowerBranch e) :
    {f : B.target → ℂ // E.LocalIsSolution B.target f} ≃
      {F : B.source → ℂ //
        (E.pullback e).LocalIsSolution B.source F} where
  toFun f := ⟨B.toPowerBranch.functionLinearEquiv f,
    (localIsSolution_functionLinearEquiv_iff he E B f).mp f.property⟩
  invFun F := ⟨B.toPowerBranch.functionLinearEquiv.symm F,
    (localIsSolution_functionLinearEquiv_iff he E B
      (B.toPowerBranch.functionLinearEquiv.symm F)).mpr (by
        have hF := F.property
        change (E.pullback e).LocalIsSolution B.source (F : B.source → ℂ) at hF
        rw [B.toPowerBranch.functionLinearEquiv.apply_symm_apply]
        exact hF)⟩
  left_inv f := by
    apply Subtype.ext
    exact B.toPowerBranch.functionLinearEquiv.left_inv f
  right_inv F := by
    apply Subtype.ext
    exact B.toPowerBranch.functionLinearEquiv.right_inv F

/-- Pullback is a linear equivalence of the native local solution spaces. -/
def localSolutionLinearEquiv {s e : ℕ} (he : e ≠ 0) (E : Equation s)
    (B : AnalyticPowerBranch e) :
    E.localSolutionSpace B.target ≃ₗ[ℂ]
      (E.pullback e).localSolutionSpace B.source where
  toFun f := ⟨B.toPowerBranch.functionLinearEquiv f,
    (localIsSolution_functionLinearEquiv_iff he E B f).mp f.property⟩
  invFun F := ⟨B.toPowerBranch.functionLinearEquiv.symm F,
    (localIsSolution_functionLinearEquiv_iff he E B
      (B.toPowerBranch.functionLinearEquiv.symm F)).mpr (by
        have hF := F.property
        change (E.pullback e).LocalIsSolution B.source (F : B.source → ℂ) at hF
        rw [B.toPowerBranch.functionLinearEquiv.apply_symm_apply]
        exact hF)⟩
  left_inv f := by
    apply Subtype.ext
    exact B.toPowerBranch.functionLinearEquiv.left_inv f
  right_inv F := by
    apply Subtype.ext
    exact B.toPowerBranch.functionLinearEquiv.right_inv F
  map_add' f g := by
    apply Subtype.ext
    exact B.toPowerBranch.functionLinearEquiv.map_add f g
  map_smul' c f := by
    apply Subtype.ext
    exact B.toPowerBranch.functionLinearEquiv.map_smul c f

/-- Consequently the two native local solution spaces have exactly the same
linear dimension. -/
theorem localSolution_rank_eq {s e : ℕ} (he : e ≠ 0) (E : Equation s)
    (B : AnalyticPowerBranch e) :
    Module.rank ℂ (E.localSolutionSpace B.target) =
      Module.rank ℂ ((E.pullback e).localSolutionSpace B.source) :=
  (localSolutionLinearEquiv he E B).rank_eq

end AnalyticPowerBranch

end RamifiedEulerPullback
end TauCeti
