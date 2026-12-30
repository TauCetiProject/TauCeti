/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter
public import TauCeti.NumberTheory.NumberField.Global.Adeles.UpperUnitriangular
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# Whittaker coefficients of functions on `GLₙ(𝔸)`

Let `K` be a number field with adeles `𝔸`, let `N` be the group of upper-unitriangular matrices in
`GLₙ`, and let `ψ` be an additive character of `𝔸` trivial on `K`. It defines the character
`ψ_N(u) = ψ(u₁₂ + u₂₃ + ⋯ + uₙ₋₁,ₙ)` of `N(𝔸)`, trivial on `N(K)`. The **Whittaker coefficient** of
a function `φ` on `GLₙ(𝔸)` invariant under left multiplication by `N(K)` is the mean

`W_φ(g) = ∫_{N(K) \ N(𝔸)} ψ_N(u)⁻¹ φ(u g) du`

for the invariant measure of total mass one. It is defined here as an average over the fundamental
domain of matrices with entries above the diagonal in `F × Ô`, and
`TauCeti.GlobalNumberFields.whittakerCoefficient_eq_setAverage` shows that every other fundamental
domain and every Haar measure give the same value.

Integrating first over the last column gives the function
`c_φ(g) = ∫_{𝔸ⁿ⁻¹ / Kⁿ⁻¹} ψ(xₙ₋₁)⁻¹ φ([[1, x], [0, 1]] g) dx`, the last column coefficient, and
expresses `W_φ` on `GLₙ₋₁` as a Whittaker coefficient of `c_φ`.

## Main definitions

* `TauCeti.GlobalNumberFields.whittakerCoefficient`: the Whittaker coefficient `W_φ`.
* `TauCeti.GlobalNumberFields.lastColumnCoefficient`: the last column coefficient `c_φ`.

## Main results

* `TauCeti.GlobalNumberFields.whittakerCoefficient_eq_setAverage`: independence of the choices.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_unipotent_mul`: `W_φ(v g) = ψ_N(v) W_φ(g)`.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_comp_mul_right`: `φ ↦ W_φ` commutes with right
  translation.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_add`,
  `TauCeti.GlobalNumberFields.whittakerCoefficient_smul`: `φ ↦ W_φ` is linear on continuous
  functions.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_leftCornerGL_zero_mul`: `W_φ` on `GLₙ₋₁` in terms
  of the last column coefficient.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
-/

public section

noncomputable section

open Matrix NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The **Whittaker coefficient** `W_φ(g)`: the mean of `u ↦ ψ_N(u)⁻¹ φ(u g)` over
`N(K) \ N(𝔸)`, where `N` is the group of upper-unitriangular matrices and `ψ_N(u)` is the value of
`ψ` at the sum of the entries of `u` next to the diagonal. The mean is the average over the
fundamental domain of matrices with entries above the diagonal in `F × Ô`; it is meaningful when
`ψ` is trivial on `K` and `φ` is invariant under left multiplication by `N(K)`. -/
def whittakerCoefficient (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ)
    (g : GL (Fin (n + 1)) 𝔸[K]) : ℂ :=
  ⨍ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)),
    (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g) ∂haar

/-- The Whittaker coefficient as an average over the fundamental domain. -/
theorem whittakerCoefficient_def (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ g = ⨍ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)),
      (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g) ∂haar :=
  (rfl)

variable {ψ : AddChar 𝔸[K] Circle} {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ}

/-- The character of `N(𝔸)` attached to `ψ` is trivial on `N(K)`. -/
private theorem adjacentChar_one_map (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (γ : upperUnitriangularGroup (Fin (n + 1)) K) :
    UpperUnitriangularGroup.adjacentChar ψ 1
      (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ) = 1 := by
  have h := UpperUnitriangularGroup.adjacentChar_map (algebraMap K 𝔸[K]) ψ 1 γ
  rw [show algebraMap K 𝔸[K] ∘ (1 : Fin n → K) = 1 from funext fun _ ↦ map_one _] at h
  rw [h, UpperUnitriangularGroup.adjacentChar_apply, AddChar.compAddMonoidHom_apply,
    AddMonoidHom.coe_ofClass, hK]

/-- **The Whittaker coefficient does not depend on the choices**: it is the average over any
fundamental domain for `N(K)` in `N(𝔸)`, for any Haar measure. -/
theorem whittakerCoefficient_eq_setAverage (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (μ : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])) [μ.IsHaarMeasure]
    {s : Set (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])}
    (hs : IsFundamentalDomain (principalUpperUnitriangularSubgroup K (Fin (n + 1))) s μ)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ g =
      ⨍ u in s, (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g) ∂μ :=
  .symm <| hs.setAverage_eq_upperUnitriangularFundamentalDomain μ haar fun γ u ↦ by
    rw [map_mul, adjacentChar_one_map hK, one_mul, Subgroup.coe_mul, mul_assoc, hφ]

/-- **The Whittaker transformation law** `W_φ(v g) = ψ_N(v) W_φ(g)` for `v ∈ N(𝔸)`. -/
theorem whittakerCoefficient_unipotent_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (v : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ (v * g) =
      UpperUnitriangularGroup.adjacentChar ψ 1 v * whittakerCoefficient ψ φ g := by
  set 𝓕 := upperUnitriangularFundamentalDomain K (Fin (n + 1))
  have hs : IsFundamentalDomain (principalUpperUnitriangularSubgroup K (Fin (n + 1)))
      ((· * v⁻¹) ⁻¹' 𝓕) haar :=
    (isFundamentalDomain_upperUnitriangularFundamentalDomain K haar).preimage_of_equiv
      (measurePreserving_mul_right haar v⁻¹).quasiMeasurePreserving Function.bijective_id
      fun γ x ↦ smul_mul_assoc γ x v⁻¹
  have hmap : (haar : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])).map
      (MeasurableEquiv.mulRight v) = (1 : ENNReal) • haar := by
    rw [one_smul, MeasurableEquiv.coe_mulRight, map_mul_right_eq_self]
  rw [whittakerCoefficient_eq_setAverage hK hφ haar hs g,
    ← setAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top,
    ← average_const_mul, whittakerCoefficient]
  have : MeasurableEquiv.mulRight v ⁻¹' ((· * v⁻¹) ⁻¹' 𝓕) = 𝓕 := by ext; simp
  rw [this]
  congr with u
  rw [MeasurableEquiv.coe_mulRight, map_mul, Circle.coe_mul, Subgroup.coe_mul, mul_assoc]
  field_simp [Circle.coe_ne_zero]

/-- **Right translation**: the Whittaker coefficient of `x ↦ φ(x h)` at `g` is `W_φ(g h)`. -/
theorem whittakerCoefficient_comp_mul_right (ψ : AddChar 𝔸[K] Circle)
    (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) (h g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ (fun x ↦ φ (x * h)) g = whittakerCoefficient ψ φ (g * h) := by
  simp only [whittakerCoefficient, mul_assoc]

/-- The Whittaker coefficient is homogeneous in `φ`. -/
theorem whittakerCoefficient_smul (ψ : AddChar 𝔸[K] Circle) (c : ℂ)
    (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) :
    whittakerCoefficient ψ (c • φ) = c • whittakerCoefficient ψ φ := by
  ext g
  rw [Pi.smul_apply, smul_eq_mul, whittakerCoefficient, whittakerCoefficient, ← average_const_mul]
  congr with u
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem continuous_integrand (hψ : Continuous ψ) (hφ : Continuous φ)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    Continuous fun u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K] ↦
      (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g) := by
  refine .mul ?_ (hφ.comp (continuous_subtypeVal.mul continuous_const))
  exact (continuous_subtypeVal.comp (UpperUnitriangularGroup.continuous_adjacentChar hψ 1)).inv₀
    fun u ↦ Circle.coe_ne_zero _

/-- The Whittaker coefficient of the zero function is zero. -/
@[simp]
theorem whittakerCoefficient_zero (ψ : AddChar 𝔸[K] Circle) :
    whittakerCoefficient ψ (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ) = 0 := by
  simpa using whittakerCoefficient_smul ψ 0 (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ)

/-- The Whittaker coefficient of a sum of continuous functions. -/
theorem whittakerCoefficient_add (hψ : Continuous ψ) {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) :
    whittakerCoefficient ψ (φ₁ + φ₂) = whittakerCoefficient ψ φ₁ + whittakerCoefficient ψ φ₂ := by
  obtain ⟨C, hC, hsub⟩ := exists_isCompact_upperUnitriangularFundamentalDomain_subset K (n + 1)
  ext g
  have hint {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} (h : Continuous φ) :=
    ((continuous_integrand hψ h g).continuousOn.integrableOn_compact (μ := haar) hC).mono_set hsub
  simp only [whittakerCoefficient, Pi.add_apply, mul_add, setAverage_eq,
    integral_add (hint h₁) (hint h₂), smul_add]

/-- The Whittaker coefficient of a difference of continuous functions. -/
theorem whittakerCoefficient_sub (hψ : Continuous ψ) {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) :
    whittakerCoefficient ψ (φ₁ - φ₂) = whittakerCoefficient ψ φ₁ - whittakerCoefficient ψ φ₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ₂, whittakerCoefficient_add hψ h₁ (h₂.const_smul _),
    whittakerCoefficient_smul, neg_one_smul, sub_eq_add_neg]

/-- On `GL₁` the group `N` is trivial, and the Whittaker coefficient of `φ` is `φ`. -/
@[simp]
theorem whittakerCoefficient_fin_one (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (0 + 1)) 𝔸[K] → ℂ) :
    whittakerCoefficient ψ φ = φ := by
  ext g
  have h𝓕 := isFundamentalDomain_upperUnitriangularFundamentalDomain (n := 0 + 1) K haar
  have hu (u : upperUnitriangularGroup (Fin (0 + 1)) 𝔸[K]) : u = 1 :=
    UpperUnitriangularGroup.ext fun i j hij ↦ absurd hij (by omega)
  simp only [whittakerCoefficient, hu, map_one, Circle.coe_one, inv_one, one_mul,
    OneMemClass.coe_one]
  exact setAverage_const (h𝓕.measure_ne_zero (NeZero.ne haar))
    (measure_upperUnitriangularFundamentalDomain_ne_top K haar) _

/-! ### Integrating over the last column first -/

/-- The **last column coefficient** `c_φ(g)` of a function on `GL (n + 2)` over the adeles: the mean
of `x ↦ ψ(xₙ)⁻¹ φ([[1, x], [0, 1]] g)` over `𝔸ⁿ⁺¹ / Kⁿ⁺¹`, where `xₙ` is the last entry of `x`. -/
def lastColumnCoefficient (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ)
    (g : GL (Fin (n + 2)) 𝔸[K]) : ℂ :=
  (principalVectorSubgroup K (Fin (n + 1))).quotientMean fun x ↦
    (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g)

/-- The definition of the last column coefficient. -/
theorem lastColumnCoefficient_def (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ)
    (g : GL (Fin (n + 2)) 𝔸[K]) :
    lastColumnCoefficient ψ φ g = (principalVectorSubgroup K (Fin (n + 1))).quotientMean fun x ↦
      (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g) :=
  (rfl)

/-- **Whittaker coefficients by induction on the size.** For `h ∈ GL (n + 1)`, the Whittaker
coefficient of `φ` at `[[h, 0], [0, 1]] g` is the Whittaker coefficient at `h` of the function
`h ↦ c_φ([[h, 0], [0, 1]] g)`, where `c_φ` is the last column coefficient. -/
theorem whittakerCoefficient_leftCornerGL_zero_mul (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (n + 2)) 𝔸[K] → ℂ}
    (hc : Continuous φ)
    (hφ : ∀ (ξ : Fin (n + 1) → K) g, φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g)
    (h : GL (Fin (n + 1)) 𝔸[K]) (g : GL (Fin (n + 2)) 𝔸[K]) :
    whittakerCoefficient ψ φ (leftCornerGL h 0 * g) =
      whittakerCoefficient ψ (fun h ↦ lastColumnCoefficient ψ φ (leftCornerGL h 0 * g)) h := by
  have hsplit (v : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) (x : Fin (n + 1) → 𝔸[K]) :
      (UpperUnitriangularGroup.adjacentChar ψ 1
          (UpperUnitriangularGroup.lastColumnEquiv (v, x)) : ℂ)⁻¹ *
          φ ((UpperUnitriangularGroup.lastColumnEquiv (v, x) : GL (Fin (n + 2)) 𝔸[K]) *
            (leftCornerGL h 0 * g)) =
        (UpperUnitriangularGroup.adjacentChar ψ 1 v : ℂ)⁻¹ * ((ψ (x (Fin.last n)) : ℂ)⁻¹ *
          φ (leftCornerGL 1 x * (leftCornerGL ((v : GL (Fin (n + 1)) 𝔸[K]) * h) 0 * g))) := by
    rw [UpperUnitriangularGroup.adjacentChar_lastColumnEquiv,
      UpperUnitriangularGroup.coe_lastColumnEquiv, ← mul_assoc (leftCornerGL _ _),
      ← mul_assoc (leftCornerGL _ _), Pi.one_comp]
    simp only [Pi.one_apply, one_mul, Circle.coe_mul, mul_inv, leftCornerGL_mul_leftCornerGL,
      mulVec_zero, zero_add, ← mul_assoc]
  rw [whittakerCoefficient, setAverage_upperUnitriangularFundamentalDomain_succ haar haar
    (continuous_integrand hψ hc _), whittakerCoefficient]
  · simp only [hsplit, lastColumnCoefficient]
    congr with v
    rw [← smul_eq_mul (a := (UpperUnitriangularGroup.adjacentChar ψ 1 v : ℂ)⁻¹),
      ← AddSubgroup.quotientMean_smul]
    simp only [Pi.smul_def, smul_eq_mul]
  · intro v x y hy
    obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hy
    have hL : leftCornerGL (1 : GL (Fin (n + 1)) 𝔸[K]) (x + algebraMap K 𝔸[K] ∘ ξ) =
        leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * leftCornerGL 1 x := by simp
    rw [hsplit, hsplit, hL, mul_assoc, hφ, Pi.add_apply, AddChar.map_add_eq_mul,
      Function.comp_apply, hK, mul_one]

end TauCeti.GlobalNumberFields
