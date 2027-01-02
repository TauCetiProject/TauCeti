/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter
public import TauCeti.NumberTheory.NumberField.Global.Adeles.UpperUnitriangular
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Whittaker.Function
import TauCeti.MeasureTheory.Group.FundamentalDomain.Translation
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner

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
* `TauCeti.GlobalNumberFields.whittakerCoefficient_upperUnitriangularGroup_mul`:
  `W_φ(v g) = ψ_N(v) W_φ(g)`, and
  `TauCeti.GlobalNumberFields.isWhittakerFunction_whittakerCoefficient`: `W_φ` is a Whittaker
  function in the sense of `TauCeti.IsWhittakerFunction`.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_comp_mul_right`,
  `TauCeti.GlobalNumberFields.whittakerCoefficient_rightRegular_apply`: `φ ↦ W_φ` commutes with
  right translation.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_upperUnitriangularGroupMap_mul`: `W_φ` is left
  invariant under `N(K)`. So `W_φ([[γ, 0], [0, 1]] g)` depends only on the coset of `γ` in
  `Nₙ(K) \ GLₙ(K)`, by
  `TauCeti.UpperUnitriangularQuotient.apply_leftCornerGL_map_zero_mul_eq_of_mk_eq`.
* `TauCeti.GlobalNumberFields.continuous_whittakerCoefficient`: `W_φ` is continuous when `ψ` and `φ`
  are.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_add`,
  `TauCeti.GlobalNumberFields.whittakerCoefficient_smul`: for continuous `ψ`, `φ ↦ W_φ` is linear on
  continuous functions.
* `TauCeti.GlobalNumberFields.norm_sum_mul_whittakerCoefficient_le`: for continuous `ψ` and `φ`, a
  bound for a linear combination of values of `φ`, uniform under left translation by a fundamental
  domain, holds for the same linear combination of values of `W_φ`.
* `TauCeti.GlobalNumberFields.lastColumnCoefficient_leftCornerGL_one_mul`:
  `c_φ([[1, y], [0, 1]] g) = ψ(yₙ₋₁) c_φ(g)`. Right translation, linearity and continuity are stated
  for `c_φ` as for `W_φ`.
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

/-- The function `u ↦ ψ_N(u)⁻¹ φ(u g)` averaged in the Whittaker coefficient is invariant under left
multiplication by `N(K)`. -/
private theorem integrand_map_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (γ : upperUnitriangularGroup (Fin (n + 1)) K) (u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    (UpperUnitriangularGroup.adjacentChar ψ 1
        (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * u) : ℂ)⁻¹ *
          φ ((UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * u :
            upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) * g) =
      (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g) := by
  rw [map_mul, UpperUnitriangularGroup.adjacentChar_map_eq_one (a := 1) hK fun _ ↦ one_mem _,
    one_mul, Subgroup.coe_mul, mul_assoc, hφ]

/-- **The Whittaker coefficient does not depend on the choices**: for `φ` left invariant
under `N(K)`, it is the average over any fundamental domain for `N(K)` in `N(𝔸)`, for any Haar
measure. -/
theorem whittakerCoefficient_eq_setAverage (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (μ : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])) [μ.IsHaarMeasure]
    {s : Set (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])}
    (hs : IsFundamentalDomain (principalUpperUnitriangularSubgroup K (Fin (n + 1))) s μ)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ g =
      ⨍ u in s, (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g) ∂μ :=
  .symm <| hs.setAverage_eq_upperUnitriangularFundamentalDomain μ haar fun γ u ↦
    integrand_map_mul hK hφ γ u g

/-- **The Whittaker transformation law** `W_φ(v g) = ψ_N(v) W_φ(g)` for `v ∈ N(𝔸)`, when `φ` is left
invariant under `N(K)`. -/
theorem whittakerCoefficient_upperUnitriangularGroup_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (v : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ (v * g) =
      UpperUnitriangularGroup.adjacentChar ψ 1 v * whittakerCoefficient ψ φ g := by
  let f (u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) : ℂ :=
    (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g)
  have hf (γ : principalUpperUnitriangularSubgroup K (Fin (n + 1))) (u) : f (γ • u) = f u := by
    obtain ⟨v, hv⟩ := γ
    obtain ⟨γ, rfl⟩ := (mem_principalUpperUnitriangularSubgroup K).1 hv
    rw [principalUpperUnitriangularSubgroup_smul_def]
    exact integrand_map_mul hK hφ γ u g
  have hv (u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) :
      (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * (v * g)) =
        UpperUnitriangularGroup.adjacentChar ψ 1 v * f (MulOpposite.op v • u) := by
    simp only [f, op_smul_eq_mul, map_mul, Circle.coe_mul, Subgroup.coe_mul, mul_assoc]
    field_simp [Circle.coe_ne_zero]
  simp only [whittakerCoefficient_def, hv, average_const_mul]
  rw [setAverage_eq, setAverage_eq,
    (isFundamentalDomain_upperUnitriangularFundamentalDomain K haar).setIntegral_comp_smul_of_comm
      (fun γ ↦ .of_forall (hf γ)) (MulOpposite.op v)]

/-- For `φ` left invariant under `N(K)`, the Whittaker coefficient `W_φ` is a Whittaker function for
`ψ`. -/
theorem isWhittakerFunction_whittakerCoefficient (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) :
    IsWhittakerFunction (Circle.coeHom.compAddChar ψ) (whittakerCoefficient ψ φ) :=
  isWhittakerFunction_iff.2 fun u g ↦ by
    rw [whittakerCoefficient_upperUnitriangularGroup_mul hK hφ,
      UpperUnitriangularGroup.adjacentChar_apply, UpperUnitriangularGroup.adjacentChar_apply,
      MonoidHom.coe_compAddChar, Function.comp_apply]
    exact congrArg (· * _) (Circle.coeHom_apply _).symm

/-- If `φ` is left invariant under `N(K)`, then so is its Whittaker coefficient. -/
theorem whittakerCoefficient_upperUnitriangularGroupMap_mul
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (γ : upperUnitriangularGroup (Fin (n + 1)) K) (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) =
      whittakerCoefficient ψ φ g := by
  rw [whittakerCoefficient_upperUnitriangularGroup_mul hK hφ,
    UpperUnitriangularGroup.adjacentChar_map_eq_one (a := 1) hK fun _ ↦ one_mem _,
    Circle.coe_one, one_mul]

/-- **Right translation**: the Whittaker coefficient of `x ↦ φ(x h)` at `g` is `W_φ(g h)`. -/
@[simp]
theorem whittakerCoefficient_comp_mul_right (ψ : AddChar 𝔸[K] Circle)
    (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) (h g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ (fun x ↦ φ (x * h)) g = whittakerCoefficient ψ φ (g * h) := by
  simp only [whittakerCoefficient, mul_assoc]

/-- The Whittaker coefficient of the right translate of `φ` by `h` is the right translate of `W_φ`,
for the right regular representation. -/
@[simp]
theorem whittakerCoefficient_rightRegular_apply (ψ : AddChar 𝔸[K] Circle)
    (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) (h g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ (Representation.rightRegular ℂ _ ℂ h φ) g =
      whittakerCoefficient ψ φ (g * h) := by
  rw [funext (Representation.rightRegular_apply h φ), whittakerCoefficient_comp_mul_right]

/-- The Whittaker coefficient is homogeneous in `φ`. -/
@[simp]
theorem whittakerCoefficient_smul (ψ : AddChar 𝔸[K] Circle) (c : ℂ)
    (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) :
    whittakerCoefficient ψ (c • φ) = c • whittakerCoefficient ψ φ := by
  ext g
  rw [Pi.smul_apply, smul_eq_mul, whittakerCoefficient, whittakerCoefficient, ← average_const_mul]
  congr with u
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The function `(g, u) ↦ ψ_N(u)⁻¹ φ(u g)` averaged in the Whittaker coefficient is continuous. -/
private theorem continuous_uncurry_integrand (hψ : Continuous ψ) (hφ : Continuous φ) :
    Continuous fun p : GL (Fin (n + 1)) 𝔸[K] × upperUnitriangularGroup (Fin (n + 1)) 𝔸[K] ↦
      (UpperUnitriangularGroup.adjacentChar ψ 1 p.2 : ℂ)⁻¹ * φ (p.2 * p.1) := by
  refine .mul ?_ (hφ.comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst))
  fun_prop (disch := simp)

private theorem continuous_integrand (hψ : Continuous ψ) (hφ : Continuous φ)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    Continuous fun u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K] ↦
      (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g) :=
  (continuous_uncurry_integrand hψ hφ).comp (.prodMk_right g)

/-- For continuous `ψ`, the Whittaker coefficient of a continuous function is continuous. -/
theorem continuous_whittakerCoefficient (hψ : Continuous ψ) (hφ : Continuous φ) :
    Continuous (whittakerCoefficient ψ φ) := by
  obtain ⟨C, hC, hsub⟩ :=
    exists_isCompact_upperUnitriangularFundamentalDomain_subset K (Fin (n + 1))
  -- The fundamental domain `𝓕` lies in the compact set `C`, so the average is an integral over `C`
  -- for the restriction of the Haar measure to `𝓕`.
  have h := continuous_parametric_integral_of_continuous
    (μ := haar.restrict (upperUnitriangularFundamentalDomain K (Fin (n + 1))))
    (f := fun g u ↦ (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * g))
    (continuous_uncurry_integrand hψ hφ) hC
  rw [restrict_restrict' (measurableSet_upperUnitriangularFundamentalDomain K _),
    Set.inter_eq_right.2 hsub] at h
  refine (h.const_smul (haar.real (upperUnitriangularFundamentalDomain K (Fin (n + 1))))⁻¹).congr
    fun g ↦ ?_
  rw [whittakerCoefficient_def, setAverage_eq, Pi.smul_apply]

/-- The Whittaker coefficient commutes with negation. -/
@[simp]
theorem whittakerCoefficient_neg (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) :
    whittakerCoefficient ψ (-φ) = -whittakerCoefficient ψ φ := by
  simpa only [neg_one_smul] using whittakerCoefficient_smul ψ (-1) φ

/-- The Whittaker coefficient of the zero function is zero. -/
@[simp]
theorem whittakerCoefficient_zero (ψ : AddChar 𝔸[K] Circle) :
    whittakerCoefficient ψ (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ) = 0 := by
  simpa using whittakerCoefficient_smul ψ 0 (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ)

/-- For continuous `ψ`, the Whittaker coefficient is additive on continuous functions. -/
theorem whittakerCoefficient_add (hψ : Continuous ψ) {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) :
    whittakerCoefficient ψ (φ₁ + φ₂) = whittakerCoefficient ψ φ₁ + whittakerCoefficient ψ φ₂ := by
  obtain ⟨C, hC, hsub⟩ :=
    exists_isCompact_upperUnitriangularFundamentalDomain_subset K (Fin (n + 1))
  ext g
  have hint {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} (h : Continuous φ) :=
    ((continuous_integrand hψ h g).continuousOn.integrableOn_compact (μ := haar) hC).mono_set hsub
  simp only [whittakerCoefficient, Pi.add_apply, mul_add, setAverage_eq,
    integral_add (hint h₁) (hint h₂), smul_add]

/-- For continuous `ψ`, the Whittaker coefficient of a difference of continuous functions is the
difference of their Whittaker coefficients. -/
theorem whittakerCoefficient_sub (hψ : Continuous ψ) {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) :
    whittakerCoefficient ψ (φ₁ - φ₂) = whittakerCoefficient ψ φ₁ - whittakerCoefficient ψ φ₂ := by
  rw [sub_eq_add_neg, whittakerCoefficient_add hψ h₁ h₂.neg, whittakerCoefficient_neg,
    ← sub_eq_add_neg]

/-- **The Whittaker coefficient preserves bounds of linear combinations.** Let `ψ` and `φ` be
continuous. If a linear combination of values `φ (u xⱼ)` is bounded by `B` for all `u` in the
fundamental domain of `N(K)` in `N(𝔸)`, then the same linear combination of the values `W_φ(xⱼ)` is
bounded by `B`. -/
theorem norm_sum_mul_whittakerCoefficient_le (hψ : Continuous ψ) (hφ : Continuous φ) {κ : Type*}
    (s : Finset κ) (c : κ → ℂ) (x : κ → GL (Fin (n + 1)) 𝔸[K]) {B : ℝ}
    (hB : ∀ u ∈ upperUnitriangularFundamentalDomain K (Fin (n + 1)),
      ‖∑ j ∈ s, c j * φ (u * x j)‖ ≤ B) :
    ‖∑ j ∈ s, c j * whittakerCoefficient ψ φ (x j)‖ ≤ B := by
  obtain ⟨C, hC, hsub⟩ :=
    exists_isCompact_upperUnitriangularFundamentalDomain_subset K (Fin (n + 1))
  set 𝓕 := upperUnitriangularFundamentalDomain K (Fin (n + 1))
  have hint (g) := ((continuous_integrand hψ hφ g).continuousOn.integrableOn_compact
    (μ := haar) hC).mono_set hsub
  have h𝓕 := isFundamentalDomain_upperUnitriangularFundamentalDomain (m := Fin (n + 1)) K haar
  have hsum : ∑ j ∈ s, c j * whittakerCoefficient ψ φ (x j) = ⨍ u in 𝓕, ∑ j ∈ s,
      c j * ((UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * x j)) ∂haar := by
    rw [setAverage_eq, integral_finsetSum _ fun j _ ↦ (hint (x j)).const_mul (c j), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [whittakerCoefficient_def, setAverage_eq, integral_const_mul, mul_smul_comm]
  obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero (h𝓕.measure_ne_zero (NeZero.ne haar))
  rw [hsum]
  refine norm_setAverage_le_of_norm_le_const ((norm_nonneg _).trans (hB v hv)) fun u hu ↦ ?_
  have : ∑ j ∈ s, c j * ((UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * φ (u * x j)) =
      (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ)⁻¹ * ∑ j ∈ s, c j * φ (u * x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [this, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
  exact hB u hu

/-- On `GL₁` the group `N` is trivial, and the Whittaker coefficient of `φ` is `φ`. -/
@[simp]
theorem whittakerCoefficient_fin_one (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (0 + 1)) 𝔸[K] → ℂ) :
    whittakerCoefficient ψ φ = φ := by
  ext g
  have h𝓕 := isFundamentalDomain_upperUnitriangularFundamentalDomain (m := Fin (0 + 1)) K haar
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
  (AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦
    AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun x ↦
    (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g)

/-- The definition of the last column coefficient. -/
theorem lastColumnCoefficient_def (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ)
    (g : GL (Fin (n + 2)) 𝔸[K]) :
    lastColumnCoefficient ψ φ g =
      (AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦
        AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun x ↦
        (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g) :=
  (rfl)

/-- A function on `GL (n + 1)` over the adeles invariant under `N(K)` is invariant under rational
translations of the last column. -/
theorem apply_leftCornerGL_one_map_mul {X : Type*} {φ : GL (Fin (n + 1)) 𝔸[K] → X}
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (ξ : Fin n → K) (g : GL (Fin (n + 1)) 𝔸[K]) :
    φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g := by
  simpa using hφ (UpperUnitriangularGroup.lastColumnEquiv (1, ξ)) g

/-- A function on `GL (n + 1)` over the adeles invariant under rational translations of the last
column, evaluated at `[[a, x], [0, 1]] g`, is invariant under translation of `x` by `Kⁿ`. -/
theorem apply_leftCornerGL_add_mul_of_mem {X : Type*} {φ : GL (Fin (n + 1)) 𝔸[K] → X}
    (hφ : ∀ (ξ : Fin n → K) g, φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g)
    (a : GL (Fin n) 𝔸[K]) (x : Fin n → 𝔸[K]) {y : Fin n → 𝔸[K]}
    (hy : y ∈ AddSubgroup.pi Set.univ fun _ : Fin n ↦ AdeleRing.principalSubgroup (𝓞 K) K)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    φ (leftCornerGL a (x + y) * g) = φ (leftCornerGL a x * g) := by
  obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hy
  rw [← hφ ξ (leftCornerGL a x * g), ← mul_assoc]
  simp

section LastColumn

variable {φ φ₁ φ₂ : GL (Fin (n + 2)) 𝔸[K] → ℂ}

private theorem lastColumnIntegrand_periodic (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (ξ : Fin (n + 1) → K) g, φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g)
    (g : GL (Fin (n + 2)) 𝔸[K]) (x y : Fin (n + 1) → 𝔸[K])
    (hy : y ∈ AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
    (ψ ((x + y) (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 (x + y) * g) =
      (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g) := by
  rw [addChar_add_apply_of_mem_pi_principalSubgroup hK _ _ hy,
    apply_leftCornerGL_add_mul_of_mem hφ _ _ hy]

private theorem continuous_uncurry_lastColumnIntegrand (hψ : Continuous ψ) (hc : Continuous φ) :
    Continuous fun p : GL (Fin (n + 2)) 𝔸[K] × (Fin (n + 1) → 𝔸[K]) ↦
      (ψ (p.2 (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 p.2 * p.1) := by
  refine .mul ?_ (hc.comp ((continuous_const.leftCornerGL continuous_snd).mul continuous_fst))
  fun_prop (disch := simp)

private theorem continuous_lastColumnIntegrand (hψ : Continuous ψ) (hc : Continuous φ)
    (g : GL (Fin (n + 2)) 𝔸[K]) : Continuous fun x : Fin (n + 1) → 𝔸[K] ↦
      (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g) :=
  (continuous_uncurry_lastColumnIntegrand hψ hc).comp (.prodMk_right g)

/-- **Right translation**: the last column coefficient of `x ↦ φ(x h)` at `g` is `c_φ(g h)`. -/
@[simp]
theorem lastColumnCoefficient_comp_mul_right (ψ : AddChar 𝔸[K] Circle)
    (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ) (h g : GL (Fin (n + 2)) 𝔸[K]) :
    lastColumnCoefficient ψ (fun x ↦ φ (x * h)) g = lastColumnCoefficient ψ φ (g * h) := by
  simp only [lastColumnCoefficient, mul_assoc]

/-- **The transformation law along the last column**: `c_φ([[1, y], [0, 1]] g) = ψ(yₙ) c_φ(g)`, for
the last entry `yₙ` of `y`, when `φ` is invariant under rational translations of the last column. -/
theorem lastColumnCoefficient_leftCornerGL_one_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (ξ : Fin (n + 1) → K) g, φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g)
    (y : Fin (n + 1) → 𝔸[K]) (g : GL (Fin (n + 2)) 𝔸[K]) :
    lastColumnCoefficient ψ φ (leftCornerGL 1 y * g) =
      ψ (y (Fin.last n)) * lastColumnCoefficient ψ φ g := by
  rw [lastColumnCoefficient_def ψ φ g, ← AddSubgroup.quotientMean_comp_add_right _
    (lastColumnIntegrand_periodic hK hφ g) y,
    ← AddSubgroup.quotientMean_const_mul, lastColumnCoefficient_def]
  congr with x
  have hL : leftCornerGL (1 : GL (Fin (n + 1)) 𝔸[K]) x * (leftCornerGL 1 y * g) =
      leftCornerGL 1 (x + y) * g := by simp [← mul_assoc, add_comm x]
  rw [hL, Pi.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul]
  field_simp [Circle.coe_ne_zero]

/-- The last column coefficient is homogeneous in `φ`. -/
@[simp]
theorem lastColumnCoefficient_smul (ψ : AddChar 𝔸[K] Circle) (c : ℂ)
    (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ) :
    lastColumnCoefficient ψ (c • φ) = c • lastColumnCoefficient ψ φ := by
  ext g
  rw [Pi.smul_apply, smul_eq_mul, lastColumnCoefficient, lastColumnCoefficient,
    ← AddSubgroup.quotientMean_const_mul]
  congr with x
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The last column coefficient commutes with negation. -/
@[simp]
theorem lastColumnCoefficient_neg (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ) :
    lastColumnCoefficient ψ (-φ) = -lastColumnCoefficient ψ φ := by
  simpa only [neg_one_smul] using lastColumnCoefficient_smul ψ (-1) φ

/-- The last column coefficient of the zero function is zero. -/
@[simp]
theorem lastColumnCoefficient_zero (ψ : AddChar 𝔸[K] Circle) :
    lastColumnCoefficient ψ (0 : GL (Fin (n + 2)) 𝔸[K] → ℂ) = 0 := by
  simpa using lastColumnCoefficient_smul ψ 0 (0 : GL (Fin (n + 2)) 𝔸[K] → ℂ)

/-- For continuous `ψ` trivial on `K`, the last column coefficient is additive on continuous
functions invariant under rational translations of the last column. -/
theorem lastColumnCoefficient_add (hψ : Continuous ψ) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hφ₁ : ∀ (ξ : Fin (n + 1) → K) g, φ₁ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ₁ g)
    (hφ₂ : ∀ (ξ : Fin (n + 1) → K) g, φ₂ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ₂ g) :
    lastColumnCoefficient ψ (φ₁ + φ₂) =
      lastColumnCoefficient ψ φ₁ + lastColumnCoefficient ψ φ₂ := by
  ext g
  rw [Pi.add_apply, lastColumnCoefficient, lastColumnCoefficient, lastColumnCoefficient,
    ← AddSubgroup.quotientMean_add_of_continuous _ (lastColumnIntegrand_periodic hK hφ₁ g)
      (lastColumnIntegrand_periodic hK hφ₂ g)
      (continuous_lastColumnIntegrand hψ h₁ g)
      (continuous_lastColumnIntegrand hψ h₂ g)]
  simp only [Pi.add_def, mul_add]

/-- For continuous `ψ` trivial on `K`, the last column coefficient of a difference of continuous
functions invariant under rational translations of the last column is the difference of their last
column coefficients. -/
theorem lastColumnCoefficient_sub (hψ : Continuous ψ) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hφ₁ : ∀ (ξ : Fin (n + 1) → K) g, φ₁ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ₁ g)
    (hφ₂ : ∀ (ξ : Fin (n + 1) → K) g, φ₂ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ₂ g) :
    lastColumnCoefficient ψ (φ₁ - φ₂) =
      lastColumnCoefficient ψ φ₁ - lastColumnCoefficient ψ φ₂ := by
  rw [sub_eq_add_neg, lastColumnCoefficient_add hψ hK h₁ h₂.neg hφ₁
    fun ξ g ↦ by rw [Pi.neg_apply, Pi.neg_apply, hφ₂], lastColumnCoefficient_neg, ← sub_eq_add_neg]

/-- For continuous `ψ` trivial on `K`, the last column coefficient of a continuous function
invariant under rational translations of the last column is continuous. -/
theorem continuous_lastColumnCoefficient (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (ξ : Fin (n + 1) → K) g, φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g) :
    Continuous (lastColumnCoefficient ψ φ) :=
  (AddSubgroup.continuous_quotientMean _ (lastColumnIntegrand_periodic hK hφ)
    (continuous_uncurry_lastColumnIntegrand hψ hc)).congr
      fun g ↦ (lastColumnCoefficient_def ψ φ g).symm

end LastColumn

/-- **Whittaker coefficients by induction on the size.** Let `ψ` be continuous and trivial on `K`,
and let `φ` be continuous and invariant under rational translations of the last column. For
`h ∈ GL (n + 1)`, the Whittaker coefficient of `φ` at `[[h, 0], [0, 1]] g` is the Whittaker
coefficient at `h` of the function `h ↦ c_φ([[h, 0], [0, 1]] g)`, where `c_φ` is the last column
coefficient. -/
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
    rw [AddSubgroup.quotientMean_const_mul]
  · intro v x y hy
    rw [hsplit, hsplit, addChar_add_apply_of_mem_pi_principalSubgroup hK _ _ hy,
      apply_leftCornerGL_add_mul_of_mem hφ _ _ hy]

end TauCeti.GlobalNumberFields
