/-
Copyright (c) 2026 Guojincheng Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guojincheng Yu
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import TauCeti.NumberTheory.ModularForms.Terry.MeromorphicScalarGauge.Cusps

/-!
# Meromorphic scalar conjugation of changing-weight operators

This is the public entry point for scalar gauge conjugation.  The coefficient recurrence and the
operator identity are formulated over a field of meromorphic germs; the local analytic and cusp
realizations are supplied by the imported companion files.  In particular, the gauge is only
required to be nonzero as a germ, not pointwise nonvanishing on the compactified modular curve.
-/

namespace ModularForm
namespace MeromorphicScalarGauge

@[expose] public noncomputable section

open ModularGroup UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

variable {R : Type*} [Field R]

/-- An actual holomorphic scalar gauge of weight `l`, allowed to have interior zeros.  Its
meromorphic cusp germs are carried separately by `ConvergentLaurentGauge`. -/
structure HolomorphicGauge (Γ : Subgroup SL(2, ℤ)) (l : ℤ) where
  /-- The scalar function on the upper half-plane. -/
  toFun : ℍ → ℂ
  /-- Holomorphy on the upper half-plane. -/
  mdifferentiable : MDiff toFun
  /-- The scalar weight law on the supplied subgroup. -/
  slash_eq : ∀ γ ∈ Γ, toFun ∣[l] γ = toFun
  /-- The gauge is not the zero function; pointwise nonvanishing is deliberately not required. -/
  not_identically_zero : toFun ≠ 0

instance {Γ : Subgroup SL(2, ℤ)} {l : ℤ} :
    CoeFun (HolomorphicGauge Γ l) (fun _ ↦ ℍ → ℂ) :=
  ⟨HolomorphicGauge.toFun⟩

/-- Multiplication by an actual gauge preserves holomorphy. -/
theorem HolomorphicGauge.mdifferentiable_mul
    {Γ : Subgroup SL(2, ℤ)} {l : ℤ}
    (g : HolomorphicGauge Γ l) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (g * f) :=
  g.mdifferentiable.mul hf

/-- The actual covariance law of a scalar-gauged weak form. -/
theorem HolomorphicGauge.mul_slash_eq
    {Γ : Subgroup SL(2, ℤ)} {k l : ℤ}
    (g : HolomorphicGauge Γ l) {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, f ∣[k] γ = f)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) :
    (g * f) ∣[l + k] γ = g * f :=
  by rw [ModularForm.mul_slash_SL2, g.slash_eq γ hγ, hf γ hγ]

/-- Conjugation of an arbitrary scalar-valued operator by a nonzero meromorphic scalar. -/
def conjugateMap (g : R) (L : R → R) (y : R) : R :=
  g * L (g⁻¹ * y)

/-- Successive scalar conjugations compose by multiplication of their gauges. -/
theorem conjugateMap_mul (g h : R) (L : R → R) (y : R) :
    conjugateMap (g * h) L y = conjugateMap g (conjugateMap h L) y := by
  simp only [conjugateMap, mul_inv_rev]
  rw [mul_assoc]
  congr 1
  ring

/-- Conjugation by the inverse scalar reverses scalar conjugation. -/
@[simp]
theorem conjugateMap_inv (g : R) (L : R → R) (y : R) (hg : g ≠ 0) :
    conjugateMap g⁻¹ (conjugateMap g L) y = L y := by
  simp [conjugateMap, hg]

/-- The solution set transported by a nonzero scalar gauge. -/
def gaugeSolutionSet (g : R) (S : Set R) : Set R :=
  {y | g⁻¹ * y ∈ S}

/-- The transported solution set is exactly the scalar multiple of the original solution set. -/
theorem mem_gaugeSolutionSet_iff_exists (g : R) (S : Set R) (hg : g ≠ 0) (y : R) :
    y ∈ gaugeSolutionSet g S ↔ ∃ f ∈ S, y = g * f := by
  constructor
  · intro hy
    refine ⟨g⁻¹ * y, hy, ?_⟩
    field_simp
  · rintro ⟨f, hf, rfl⟩
    simpa [gaugeSolutionSet, hg] using hf

/-- Multiplication and division give mutually inverse equivalences of the full solution sets. -/
def gaugeSolutionEquiv (g : R) (S : Set R) (hg : g ≠ 0) :
    S ≃ gaugeSolutionSet g S where
  toFun f := ⟨g * f, (mem_gaugeSolutionSet_iff_exists g S hg _).2 ⟨f, f.2, rfl⟩⟩
  invFun y := ⟨g⁻¹ * y, y.2⟩
  left_inv f := by
    ext
    simp [hg]
  right_inv y := by
    ext
    field_simp

/-- Logarithmic weighted derivatives add under composition of nonzero scalar gauges. -/
theorem logDerivative_mul (D : WeightedDerivation R) (l m : ℤ) (g h : R)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    logDerivative D (l + m) (g * h) = logDerivative D l g + logDerivative D m h := by
  rw [logDerivative, D.leibniz l m, logDerivative, logDerivative]
  field_simp

/-- The inverse gauge has the negative logarithmic weighted derivative. -/
theorem logDerivative_inv (D : WeightedDerivation R) (l : ℤ) (g : R) (hg : g ≠ 0) :
    logDerivative D (-l) g⁻¹ = -logDerivative D l g := by
  rw [logDerivative, D.deriv_inv l g hg, logDerivative]
  field_simp

/-- Scalar gauge transport commutes with every finite change of solution basis. -/
theorem mul_sum_basisChange {ι : Type*} (s : Finset ι) (g : R) (c y : ι → R) :
    g * ∑ i ∈ s, c i * y i = ∑ i ∈ s, c i * (g * y i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A scalar multiplier and a supplied vector covariance law transport componentwise. -/
theorem scalar_covariance {X ι : Type*} (σ : X → X) (g χ : X → R)
    (Y : X → ι → R) (T : (ι → R) → ι → R)
    (hT : ∀ c v i, T (c • v) i = c * T v i)
    (hg : ∀ x, g (σ x) = χ x * g x)
    (hY : ∀ x, Y (σ x) = T (Y x)) (x : X) (i : ι) :
    g (σ x) * Y (σ x) i = χ x * T (g x • Y x) i := by
  rw [hg, hY, hT]
  ring

/-! ### Abstract pole-bound interface -/

/-- The elementary pole-bound rules for a meromorphic germ field.  The native complex-function
realization and its derived bounds are in `MeromorphicScalarGauge.LocalZeros`. -/
structure PoleBoundCalculus (D : WeightedDerivation R) where
  /-- `bound m x` asserts that `x` has pole order at most `m`. -/
  bound : ℕ → R → Prop
  bound_zero : ∀ m, bound m 0
  bound_one : bound 0 1
  bound_add : ∀ {m x y}, bound m x → bound m y → bound m (x + y)
  bound_sub : ∀ {m x y}, bound m x → bound m y → bound m (x - y)
  bound_mul : ∀ {m n x y}, bound m x → bound n y → bound (m + n) (x * y)
  bound_deriv : ∀ {m w x}, bound m x → bound (m + 1) (D.deriv w x)
  bound_mono : ∀ {m n x}, m ≤ n → bound m x → bound n x

theorem PoleBoundCalculus.bound_sum {D : WeightedDerivation R}
    (C : PoleBoundCalculus D) {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → R)
    (hf : ∀ i ∈ s, C.bound m (f i)) : C.bound m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.bound_zero m
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact C.bound_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem PoleBoundCalculus.gaugeCoeff {D : WeightedDerivation R}
    (C : PoleBoundCalculus D) {q : R} (hq : C.bound 1 q) {n j : ℕ} (hj : j ≤ n) :
    C.bound (n - j) (MeromorphicScalarGauge.gaugeCoeff D q n j) := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by omega
      subst j
      simpa [MeromorphicScalarGauge.gaugeCoeff] using C.bound_one
  | succ n ih =>
      by_cases htop : j = n + 1
      · subst j
        rw [MeromorphicScalarGauge.gaugeCoeff_self]
        simpa using C.bound_one
      · have hjn : j ≤ n := by omega
        have hc := ih hjn
        have hd := C.bound_deriv (w := 2 * ((n : ℤ) - j)) hc
        have hqmul := C.bound_mul hq hc
        have hmain : C.bound (n + 1 - j)
            (D.deriv (2 * ((n : ℤ) - j))
                (MeromorphicScalarGauge.gaugeCoeff D q n j) -
              q * MeromorphicScalarGauge.gaugeCoeff D q n j) := by
          apply C.bound_sub
          · rw [show n + 1 - j = (n - j) + 1 by omega]
            exact hd
          · rw [show n + 1 - j = 1 + (n - j) by omega]
            exact hqmul
        by_cases hzero : j = 0
        · subst j
          simpa [MeromorphicScalarGauge.gaugeCoeff] using
            C.bound_add hmain (C.bound_zero (n + 1))
        · have hpred : j - 1 ≤ n := by omega
          have hp := ih hpred
          have hp' : C.bound (n + 1 - j)
              (MeromorphicScalarGauge.gaugeCoeff D q n (j - 1)) := by
            rw [show n + 1 - j = n - (j - 1) by omega]
            exact hp
          simpa [MeromorphicScalarGauge.gaugeCoeff, hzero] using C.bound_add hmain hp'

theorem PoleBoundCalculus.monicOperator_gaugeCoeff {D : WeightedDerivation R}
    (C : PoleBoundCalculus D) (L : MonicOperator R)
    (hL : ∀ i, C.bound 0 (L.coeff i)) {q : R} (hq : C.bound 1 q)
    {j : ℕ} (hj : j ≤ L.order) :
    C.bound (L.order - j) (L.gaugeCoeff D q j) := by
  rw [MonicOperator.gaugeCoeff]
  apply C.bound_sum
  intro i hi
  have hiord : i ≤ L.order := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases hji : j ≤ i
  · have hc := C.gaugeCoeff hq hji
    have hmul := C.bound_mul (hL i) hc
    apply C.bound_mono (x := L.coeff i * MeromorphicScalarGauge.gaugeCoeff D q i j)
      (m := 0 + (i - j)) (n := L.order - j)
    · omega
    · exact hmul
  · rw [MeromorphicScalarGauge.gaugeCoeff_eq_zero_of_lt D q (by omega), mul_zero]
    exact C.bound_zero (L.order - j)

end

end MeromorphicScalarGauge
end ModularForm
