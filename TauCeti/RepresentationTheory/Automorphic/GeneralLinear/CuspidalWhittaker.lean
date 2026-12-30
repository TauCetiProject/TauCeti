/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.WhittakerCoefficient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.VectorQuotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner

/-!
# Cuspidal functions on `GLₙ(𝔸)` are determined by their Whittaker coefficients

Let `K` be a number field with adeles `𝔸`, let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`, and let `φ : GLₙ(𝔸) → ℂ` be a continuous function, invariant under left
multiplication by the mirabolic subgroup `{[[γ, ξ], [0, 1]]}` of `GLₙ(K)`, whose constant terms
along all the standard maximal parabolic subgroups vanish. The main result is that `φ = 0` as soon
as its Whittaker coefficient `W_φ` (`TauCeti.GlobalNumberFields.whittakerCoefficient`) is zero. So
`φ` is determined by `W_φ`, and a nonzero `φ` has a nonzero Whittaker coefficient: cusp forms on
`GLₙ` are globally generic.

This is the uniqueness contained in the Fourier expansion
`φ(g) = ∑_γ W_φ([[γ, 0], [0, 1]] g)`, with `γ` in `Nₙ₋₁(K) \ GLₙ₋₁(K)`, of Piatetski-Shapiro and
Shalika. The expansion itself, with its convergence, is not proved here; the uniqueness needs only
that `φ` is continuous, not that it is smooth or of moderate growth.

The proof is by induction on `n`. The function `x ↦ φ([[1, x], [0, 1]] g)` on `𝔸ⁿ⁻¹ / Kⁿ⁻¹` has a
Fourier coefficient for each `ξ ∈ Kⁿ⁻¹`. The coefficient for `ξ = 0` is a constant term, hence zero.
For `ξ ≠ 0` there is `γ ∈ GLₙ₋₁(K)` with last row `ξ`, and the coefficient is the value at
`[[γ, 0], [0, 1]] g` of the last column coefficient `c_φ`
(`TauCeti.GlobalNumberFields.lastColumnCoefficient`). The functions `h ↦ c_φ([[h, 0], [0, 1]] g)` on
`GLₙ₋₁(𝔸)` satisfy the same hypotheses as `φ`, and their Whittaker coefficients are values of `W_φ`.
If `W_φ = 0` then `c_φ = 0` by induction, all the Fourier coefficients vanish, and `φ = 0`.
Only the invariance under the mirabolic subgroup passes to `GLₙ₋₁`, not the invariance under
`GLₙ(K)`, which is why it is the hypothesis here.

## Main definitions

* `TauCeti.GlobalNumberFields.HasVanishingConstantTerms`: the constant terms of a function on
  `GLₙ(𝔸)` along the standard maximal parabolic subgroups vanish.
* `TauCeti.GlobalNumberFields.IsLeftMirabolicInvariant`: invariance under left multiplication by the
  mirabolic subgroup of `GLₙ(K)`.

## Main results

* `TauCeti.GlobalNumberFields.eq_zero_of_whittakerCoefficient_eq_zero`: `W_φ = 0` implies `φ = 0`.
* `TauCeti.GlobalNumberFields.eq_of_whittakerCoefficient_eq`: `W_φ₁ = W_φ₂` implies `φ₁ = φ₂`.
* `TauCeti.GlobalNumberFields.exists_whittakerCoefficient_ne_zero`: genericity.
* `TauCeti.GlobalNumberFields.HasVanishingConstantTerms.add`,
  `TauCeti.GlobalNumberFields.IsLeftMirabolicInvariant.add` and the lemmas for `0`, differences and
  scalar multiples: the hypotheses on `φ` are linear.
* `TauCeti.GlobalNumberFields.hasVanishingConstantTerms_lastColumnCoefficient`: the last column
  coefficient of a cuspidal function on `GLₙ` is cuspidal on `GLₙ₋₁`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-! ### The hypotheses: vanishing constant terms and mirabolic invariance -/

/-- **Vanishing constant terms.** For each `k` with `0 ≤ k < n` consider the standard maximal
parabolic subgroup of `GL (n + 1)` with blocks of sizes `k + 1` and `n - k`. Its unipotent radical
consists of the matrices `[[1, X], [0, 1]]`. A function `φ` on `GL (n + 1)` over the adeles has
vanishing constant terms if for each `k` and `g` the mean of `X ↦ φ ([[1, X], [0, 1]] g)` over the
adelic matrices modulo the rational matrices is zero. -/
def HasVanishingConstantTerms (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) : Prop :=
  ∀ (k : Fin n) (g : GL (Fin (n + 1)) 𝔸[K]),
    (principalMatrixSubgroup K {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc}).quotientMean
      (fun X ↦ φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g)) = 0

/-- The definition of `HasVanishingConstantTerms`. -/
theorem hasVanishingConstantTerms_iff {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} :
    HasVanishingConstantTerms φ ↔ ∀ (k : Fin n) (g : GL (Fin (n + 1)) 𝔸[K]),
      (principalMatrixSubgroup K {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc}).quotientMean
        (fun X ↦ φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g)) = 0 :=
  Iff.rfl

/-- **Mirabolic invariance**: `φ (m g) = φ g` for the rational matrices `m = [[γ, ξ], [0, 1]]`. -/
def IsLeftMirabolicInvariant (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) : Prop :=
  ∀ (γ : GL (Fin n) K) (ξ : Fin n → K) (g : GL (Fin (n + 1)) 𝔸[K]),
    φ (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (leftCornerGL γ ξ) * g) = φ g

/-- The definition of `IsLeftMirabolicInvariant`. -/
theorem isLeftMirabolicInvariant_iff {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} :
    IsLeftMirabolicInvariant φ ↔ ∀ (γ : GL (Fin n) K) (ξ : Fin n → K) (g : GL (Fin (n + 1)) 𝔸[K]),
      φ (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (leftCornerGL γ ξ) * g) = φ g :=
  Iff.rfl

/-- A function invariant under left multiplication by all rational matrices, such as an automorphic
form, is invariant under the mirabolic subgroup. -/
theorem IsLeftMirabolicInvariant.of_forall {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h : ∀ (γ : GL (Fin (n + 1)) K) g,
      φ (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) :
    IsLeftMirabolicInvariant φ :=
  fun _ _ ↦ h _

section Hypotheses

variable {φ φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}

/-- Right translates of functions with vanishing constant terms have vanishing constant terms. -/
theorem HasVanishingConstantTerms.comp_mul_right (h : HasVanishingConstantTerms φ)
    (a : GL (Fin (n + 1)) 𝔸[K]) : HasVanishingConstantTerms fun g ↦ φ (g * a) := fun k g ↦ by
  simpa only [mul_assoc] using h k (g * a)

/-- Right translates of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.comp_mul_right (h : IsLeftMirabolicInvariant φ)
    (a : GL (Fin (n + 1)) 𝔸[K]) : IsLeftMirabolicInvariant fun g ↦ φ (g * a) := fun γ ξ g ↦ by
  simpa only [mul_assoc] using h γ ξ (g * a)

/-- The zero function has vanishing constant terms. -/
@[simp]
theorem hasVanishingConstantTerms_zero :
    HasVanishingConstantTerms (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ) := fun _ _ ↦ by
  simp only [Pi.zero_apply, AddSubgroup.quotientMean_const]

/-- Scalar multiples of functions with vanishing constant terms have vanishing constant terms. -/
theorem HasVanishingConstantTerms.smul (h : HasVanishingConstantTerms φ) (c : ℂ) :
    HasVanishingConstantTerms (c • φ) := fun k g ↦ by
  rw [← smul_zero c, ← h k g, ← AddSubgroup.quotientMean_smul]
  simp only [Pi.smul_def]

/-- The zero function is mirabolic invariant. -/
@[simp]
theorem isLeftMirabolicInvariant_zero :
    IsLeftMirabolicInvariant (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ) := fun _ _ _ ↦ by
  simp only [Pi.zero_apply]

/-- Scalar multiples of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.smul (h : IsLeftMirabolicInvariant φ) (c : ℂ) :
    IsLeftMirabolicInvariant (c • φ) := fun γ ξ g ↦ by
  rw [Pi.smul_apply, Pi.smul_apply, h]

/-- Sums of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.add (h₁ : IsLeftMirabolicInvariant φ₁)
    (h₂ : IsLeftMirabolicInvariant φ₂) : IsLeftMirabolicInvariant (φ₁ + φ₂) := fun γ ξ g ↦ by
  rw [Pi.add_apply, Pi.add_apply, h₁, h₂]

/-- Differences of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.sub (h₁ : IsLeftMirabolicInvariant φ₁)
    (h₂ : IsLeftMirabolicInvariant φ₂) : IsLeftMirabolicInvariant (φ₁ - φ₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ₂]
  exact h₁.add (h₂.smul _)

/-- A mirabolic invariant function is invariant under the upper-unitriangular matrices over `K`. -/
theorem IsLeftMirabolicInvariant.map_upperUnitriangularGroup_mul (h : IsLeftMirabolicInvariant φ)
    (γ : upperUnitriangularGroup (Fin (n + 1)) K) (g : GL (Fin (n + 1)) 𝔸[K]) :
    φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g := by
  obtain ⟨⟨v, ξ⟩, rfl⟩ := UpperUnitriangularGroup.lastColumnEquiv.surjective γ
  rw [UpperUnitriangularGroup.coe_map, UpperUnitriangularGroup.coe_lastColumnEquiv]
  exact h v ξ g

end Hypotheses

section Step

variable {ψ : AddChar 𝔸[K] Circle} {φ : GL (Fin (n + 2)) 𝔸[K] → ℂ}

/-! ### Fourier coefficients along the last column -/

/-- A mirabolic invariant function is invariant under rational translations of the last column. -/
theorem IsLeftMirabolicInvariant.leftCornerGL_one_mul (hφ : IsLeftMirabolicInvariant φ)
    (ξ : Fin (n + 1) → K) (g : GL (Fin (n + 2)) 𝔸[K]) :
    φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g := by
  simpa using hφ 1 ξ g

private theorem lastColumn_periodic (hφ : IsLeftMirabolicInvariant φ) (g : GL (Fin (n + 2)) 𝔸[K])
    (x : Fin (n + 1) → 𝔸[K]) {y : Fin (n + 1) → 𝔸[K]}
    (hy : y ∈ principalVectorSubgroup K (Fin (n + 1))) :
    φ (leftCornerGL 1 (x + y) * g) = φ (leftCornerGL 1 x * g) := by
  obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hy
  rw [← hφ.leftCornerGL_one_mul ξ (leftCornerGL 1 x * g), ← mul_assoc]
  simp

private theorem char_periodic (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (i : Fin (n + 1))
    (x : Fin (n + 1) → 𝔸[K]) {y : Fin (n + 1) → 𝔸[K]}
    (hy : y ∈ principalVectorSubgroup K (Fin (n + 1))) : ψ ((x + y) i) = ψ (x i) := by
  obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hy
  rw [Pi.add_apply, AddChar.map_add_eq_mul, Function.comp_apply, hK, mul_one]

private theorem continuous_char_inv (hψ : Continuous ψ) {X : Type*} [TopologicalSpace X]
    {f : X → 𝔸[K]} (hf : Continuous f) : Continuous fun x ↦ (ψ (f x) : ℂ)⁻¹ :=
  (continuous_subtypeVal.comp (hψ.comp hf)).inv₀ fun _ ↦ Circle.coe_ne_zero _

private theorem continuous_leftCornerGL_one_mul (hc : Continuous φ) (g : GL (Fin (n + 2)) 𝔸[K]) :
    Continuous fun x : Fin (n + 1) → 𝔸[K] ↦ φ (leftCornerGL 1 x * g) :=
  hc.comp ((continuous_const.leftCornerGL continuous_id).mul continuous_const)

/-- **Fourier coefficients along the last column.** For `γ ∈ GL (n + 1)` over `K` with last row
`ξ`, the last column coefficient of `φ` at `[[γ, 0], [0, 1]] g` is the Fourier coefficient of
`x ↦ φ ([[1, x], [0, 1]] g)` for the character `x ↦ ψ (ξ ⬝ᵥ x)`. -/
theorem lastColumnCoefficient_leftCornerGL_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : IsLeftMirabolicInvariant φ) (γ : GL (Fin (n + 1)) K) (g : GL (Fin (n + 2)) 𝔸[K]) :
    lastColumnCoefficient ψ φ
        (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ) 0 * g) =
      (principalVectorSubgroup K (Fin (n + 1))).quotientMean fun x ↦
        (ψ ((algebraMap K 𝔸[K] ∘
          (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).row (Fin.last n)) ⬝ᵥ x) : ℂ)⁻¹ *
            φ (leftCornerGL 1 x * g) := by
  rw [lastColumnCoefficient_def, ← quotientMean_comp_map_mulVec γ
    (F := fun x ↦ (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x *
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ) 0 * g)))
    (fun x y hy ↦ by rw [char_periodic hK _ _ hy, lastColumn_periodic hφ _ _ hy])]
  congr with x
  have h0 : algebraMap K 𝔸[K] ∘ (0 : Fin (n + 1) → K) = 0 := funext fun _ ↦ map_zero _
  have hlast : ((γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map (algebraMap K 𝔸[K]) *ᵥ x)
      (Fin.last n) = (algebraMap K 𝔸[K] ∘
        (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).row (Fin.last n)) ⬝ᵥ x := by
    simp [mulVec, Function.comp_def]
  rw [hlast, ← hφ γ 0 (leftCornerGL 1 x * g), ← mul_assoc, ← mul_assoc]
  simp [h0]

/-- The mean of a function with vanishing constant terms over the last column vanishes: it is the
constant term for the blocks `n + 1 | 1`. -/
theorem quotientMean_leftCornerGL_one_mul_eq_zero (hcusp : HasVanishingConstantTerms φ)
    (hφ : IsLeftMirabolicInvariant φ) (g : GL (Fin (n + 2)) 𝔸[K]) :
    (principalVectorSubgroup K (Fin (n + 1))).quotientMean
      (fun x ↦ φ (leftCornerGL 1 x * g)) = 0 := by
  have hle (i : Fin (n + 1)) : i.castSucc ≤ (Fin.last n).castSucc :=
    Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)
  have hlast : ¬ Fin.last (n + 1) ≤ (Fin.last n).castSucc := (Fin.castSucc_lt_last _).not_ge
  have hne (i : {i // i ≤ (Fin.last n).castSucc}) : i.val ≠ Fin.last (n + 1) :=
    fun h ↦ hlast (h ▸ i.property)
  -- a matrix with the single column index `n + 1` is the same as its column
  let e : Matrix {i // i ≤ (Fin.last n).castSucc} {i // ¬ i ≤ (Fin.last n).castSucc} 𝔸[K] ≃ₜ+
      (Fin (n + 1) → 𝔸[K]) :=
    { toFun X i := X ⟨i.castSucc, hle i⟩ ⟨Fin.last (n + 1), hlast⟩
      invFun x := .of fun i _ ↦ x (i.val.castPred (hne i))
      left_inv X := by
        ext i j
        have hj : j = ⟨Fin.last (n + 1), hlast⟩ := Subtype.ext <| by
          obtain ⟨j, hj⟩ := j
          induction j using Fin.lastCases with
          | last => rfl
          | cast j => exact absurd (hle j) hj
        simp [hj]
      right_inv x := by ext; simp
      map_add' _ _ := rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_id.matrix_elem _ _
      continuous_invFun := continuous_matrix fun _ _ ↦ continuous_apply _ }
  have he (X i) : e X i = X ⟨i.castSucc, hle i⟩ ⟨Fin.last (n + 1), hlast⟩ := rfl
  have hE (X) : (Equiv.sumCompl (· ≤ (Fin.last n).castSucc)).reindexGL 𝔸[K] (upperBlockGL X) =
      leftCornerGL 1 (e X) := by
    ext i j
    rw [coe_reindexGL_sumCompl_upperBlockGL_apply]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [hle, hlast, he, Matrix.one_apply, (Fin.castSucc_ne_last _).symm]
  rw [← hcusp (Fin.last n) g]
  simp only [hE]
  refine (AddSubgroup.quotientMean_comp_continuousAddEquiv _ _ e
    (le_antisymm ?_ fun x hx ↦ ?_) (F := fun x ↦ φ (leftCornerGL 1 x * g))
    (fun x y hy ↦ lastColumn_periodic hφ g x hy)).symm
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hX
    exact (mem_pi_principalSubgroup_iff K).2
      ⟨fun i ↦ T ⟨i.castSucc, hle i⟩ ⟨Fin.last (n + 1), hlast⟩, rfl⟩
  · obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
    exact ⟨e.symm _, (mem_principalMatrixSubgroup K).2
      ⟨.of fun i _ ↦ ξ (i.val.castPred (hne i)), rfl⟩, e.apply_symm_apply _⟩

/-- A continuous, mirabolic invariant function on `GL (n + 2)` with vanishing constant terms is zero
if its last column coefficient is zero. -/
theorem eq_zero_of_lastColumnCoefficient_eq_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    (h0 : lastColumnCoefficient ψ φ = 0) : φ = 0 := by
  funext g
  have h := eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero hψ h1 hK
    (continuous_leftCornerGL_one_mul hc g) (fun x y hy ↦ lastColumn_periodic hφ g x hy) fun ξ ↦ by
      obtain rfl | hξ := eq_or_ne ξ 0
      · simpa [Function.comp_def] using quotientMean_leftCornerGL_one_mul_eq_zero hcusp hφ g
      · obtain ⟨γ, rfl⟩ := exists_row_eq_of_ne_zero (i := Fin.last n) hξ
        have := lastColumnCoefficient_leftCornerGL_mul hK hφ γ g
        rw [h0, Pi.zero_apply] at this
        exact this.symm
  simpa using congrFun h 0

/-! ### Descent of cuspidality to the last column coefficient -/

section Block

variable {A : Type*} [CommRing A] (p : Fin (n + 1) → Prop) [DecidablePred p]

/-- Extension of a vector by zero, from the coordinates with `p i` to all coordinates. -/
private def zeroExtend : ({i // p i} → A) →+ (Fin (n + 1) → A) :=
  Function.ExtendByZero.hom A Subtype.val

private theorem zeroExtend_apply (z : {i // p i} → A) (i : Fin (n + 1)) :
    zeroExtend p z i = if h : p i then z ⟨i, h⟩ else 0 := by
  rw [zeroExtend, Function.ExtendByZero.hom_apply]
  split_ifs with h
  · exact Function.extend_val_apply h
  · exact Function.extend_val_apply' h

omit [DecidablePred p] in
private theorem zeroExtend_mem {z : {i // p i} → 𝔸[K]}
    (hz : z ∈ principalVectorSubgroup K {i // p i}) :
    zeroExtend p z ∈ principalVectorSubgroup K (Fin (n + 1)) := by
  classical
  obtain ⟨ζ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hz
  refine (mem_pi_principalSubgroup_iff K).2 ⟨zeroExtend p ζ, funext fun i ↦ ?_⟩
  by_cases h : p i <;> simp [zeroExtend_apply, h]

omit [DecidablePred p] in
private theorem continuous_zeroExtend [TopologicalSpace A] :
    Continuous (zeroExtend p : ({i // p i} → A) →+ _) := by
  classical
  refine continuous_pi fun i ↦ ?_
  simp only [zeroExtend_apply]
  split_ifs <;> fun_prop

/-- The block unipotent matrix `[[1, X], [0, 1]]` for the blocks `p` and `¬ p` of coordinates. -/
private abbrev blockGL (X : Matrix {i // p i} {i // ¬ p i} A) : GL (Fin (n + 1)) A :=
  (Equiv.sumCompl p).reindexGL A (upperBlockGL X)

private theorem blockGL_add (X Y : Matrix {i // p i} {i // ¬ p i} A) :
    blockGL p (X + Y) = blockGL p X * blockGL p Y := by
  simp [blockGL]

private theorem continuous_blockGL [TopologicalSpace A] [ContinuousNeg A] :
    Continuous (blockGL p : Matrix {i // p i} {i // ¬ p i} A → _) :=
  ((Equiv.sumCompl p).continuous_reindexGL (R := A)).comp
    (continuous_upperBlockGL (m := {i // p i}) (n := {i // ¬ p i}))

/-- `[[1, X], [0, 1]]` adds `X v₂` to the first block of a vector `v = (v₁, v₂)`. -/
private theorem blockGL_mulVec (X : Matrix {i // p i} {i // ¬ p i} A) (v : Fin (n + 1) → A) :
    (blockGL p X : Matrix (Fin (n + 1)) (Fin (n + 1)) A) *ᵥ v =
      v + zeroExtend p (X *ᵥ fun j ↦ v j) := by
  ext i
  rw [reindexGL_sumCompl_upperBlockGL_mulVec, Pi.add_apply, Pi.add_apply, zeroExtend,
    Function.ExtendByZero.hom_apply]

private theorem blockGL_mulVec_zeroExtend (X : Matrix {i // p i} {i // ¬ p i} A)
    (z : {i // p i} → A) :
    (blockGL p X : Matrix (Fin (n + 1)) (Fin (n + 1)) A) *ᵥ zeroExtend p z = zeroExtend p z := by
  have h : (fun j : {i // ¬ p i} ↦ zeroExtend p z j) = 0 :=
    funext fun j ↦ by simp [zeroExtend_apply, j.property]
  rw [blockGL_mulVec, h, mulVec_zero, map_zero, add_zero]

/-- The mean of `z ↦ φ ([[E, x + (z, 0)], [0, 1]] g)`, with `E = [[1, X], [0, 1]]`: the mean over
the part of the last column in the first block. -/
private def columnMean (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ) (g : GL (Fin (n + 2)) 𝔸[K])
    (X : Matrix {i // p i} {i // ¬ p i} 𝔸[K]) (x : Fin (n + 1) → 𝔸[K]) : ℂ :=
  (principalVectorSubgroup K {i // p i}).quotientMean fun z ↦
    φ (leftCornerGL (blockGL p X) (x + zeroExtend p z) * g)

end Block

section ColumnMean

variable (p : Fin (n + 1) → Prop) [DecidablePred p] (g : GL (Fin (n + 2)) 𝔸[K])
  (X : Matrix {i // p i} {i // ¬ p i} 𝔸[K]) (x : Fin (n + 1) → 𝔸[K])

private theorem periodic_leftCornerGL (hφ : IsLeftMirabolicInvariant φ) (a : GL (Fin (n + 1)) 𝔸[K])
    {y : Fin (n + 1) → 𝔸[K]} (hy : y ∈ principalVectorSubgroup K (Fin (n + 1))) :
    φ (leftCornerGL a (x + y) * g) = φ (leftCornerGL a x * g) := by
  rw [leftCornerGL_eq_leftCornerGL_one_mul, leftCornerGL_eq_leftCornerGL_one_mul a x, mul_assoc,
    mul_assoc, lastColumn_periodic hφ _ _ hy]

omit [DecidablePred p] in
private theorem periodic_zeroExtend (hφ : IsLeftMirabolicInvariant φ) (a : GL (Fin (n + 1)) 𝔸[K])
    (z : {i // p i} → 𝔸[K]) {y : {i // p i} → 𝔸[K]}
    (hy : y ∈ principalVectorSubgroup K {i // p i}) :
    φ (leftCornerGL a (x + zeroExtend p (z + y)) * g) =
      φ (leftCornerGL a (x + zeroExtend p z) * g) := by
  rw [map_add, ← add_assoc, periodic_leftCornerGL g _ hφ a (zeroExtend_mem p hy)]

private theorem continuous_columnMean (hc : Continuous φ) (hφ : IsLeftMirabolicInvariant φ) :
    Continuous (Function.uncurry (columnMean p φ g)) := by
  refine AddSubgroup.continuous_quotientMean _ (F := fun (q : Matrix {i // p i} {i // ¬ p i} 𝔸[K] ×
    (Fin (n + 1) → 𝔸[K])) z ↦ φ (leftCornerGL (blockGL p q.1) (q.2 + zeroExtend p z) * g))
    (fun q z y hy ↦ periodic_zeroExtend p g q.2 hφ _ z hy) ?_
  exact hc.comp ((((continuous_blockGL p).comp (continuous_fst.comp continuous_fst)).leftCornerGL
    ((continuous_snd.comp continuous_fst).add
      ((continuous_zeroExtend p).comp continuous_snd))).mul continuous_const)

private theorem columnMean_add_right (hφ : IsLeftMirabolicInvariant φ) {y : Fin (n + 1) → 𝔸[K]}
    (hy : y ∈ principalVectorSubgroup K (Fin (n + 1))) :
    columnMean p φ g X (x + y) = columnMean p φ g X x := by
  rw [columnMean, columnMean]
  congr with z
  rw [add_right_comm x y, periodic_leftCornerGL g _ hφ _ hy]

/-- Translating the variable `z` moves the column `x` to the right of the block. -/
private theorem columnMean_eq (hφ : IsLeftMirabolicInvariant φ) :
    columnMean p φ g X x = (principalVectorSubgroup K {i // p i}).quotientMean fun z ↦
      φ (leftCornerGL (blockGL p X) (zeroExtend p z) * (leftCornerGL 1 x * g)) := by
  refine (AddSubgroup.quotientMean_comp_add_right _
    (fun z y ↦ periodic_zeroExtend p g x hφ (blockGL p X) z) (X *ᵥ fun j ↦ x j)).symm.trans ?_
  congr with z
  rw [← mul_assoc, leftCornerGL_mul_leftCornerGL, mul_one, blockGL_mulVec, map_add]
  exact congrArg (fun v ↦ φ (leftCornerGL (blockGL p X) v * g)) (by abel)

/-- Invariance under rational translations of the block. -/
private theorem blockGL_add_left (hφ : IsLeftMirabolicInvariant φ)
    {R : Matrix {i // p i} {i // ¬ p i} 𝔸[K]} (hR : R ∈ principalMatrixSubgroup K _ _)
    (z : {i // p i} → 𝔸[K]) :
    φ (leftCornerGL (blockGL p (X + R)) (zeroExtend p z) * g) =
      φ (leftCornerGL (blockGL p X) (zeroExtend p z) * g) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hR
  have h0 : algebraMap K 𝔸[K] ∘ (0 : Fin (n + 1) → K) = 0 := funext fun _ ↦ map_zero _
  rw [← hφ (blockGL p T) 0 (leftCornerGL (blockGL p X) _ * _), ← mul_assoc,
    generalLinearGroupMap_leftCornerGL, GeneralLinearGroup.map_reindexGL_upperBlockGL,
    leftCornerGL_mul_leftCornerGL, blockGL_mulVec_zeroExtend, ← blockGL_add, h0, add_zero,
    add_comm X]

private theorem columnMean_add_left (hφ : IsLeftMirabolicInvariant φ)
    {R : Matrix {i // p i} {i // ¬ p i} 𝔸[K]} (hR : R ∈ principalMatrixSubgroup K _ _) :
    columnMean p φ g (X + R) x = columnMean p φ g X x := by
  rw [columnMean_eq p g _ x hφ, columnMean_eq p g _ x hφ]
  simp only [blockGL_add_left p _ X hφ hR]

/-- The last column coefficient at `L([[1, X], [0, 1]], 0) g`, by averaging first over the part of
the last column in the first block. -/
private theorem lastColumnCoefficient_blockGL (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hlast : ¬ p (Fin.last n)) :
    lastColumnCoefficient ψ φ (leftCornerGL (blockGL p X) 0 * g) =
      (principalVectorSubgroup K (Fin (n + 1))).quotientMean fun x ↦
        (ψ (x (Fin.last n)) : ℂ)⁻¹ * columnMean p φ g X x := by
  set H := principalVectorSubgroup K {i // p i}
  let F (x : Fin (n + 1) → 𝔸[K]) : ℂ :=
    (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL (blockGL p X) x * g)
  have hF (x y) (hy : y ∈ principalVectorSubgroup K (Fin (n + 1))) : F (x + y) = F x := by
    simp only [F, char_periodic hK _ x hy, periodic_leftCornerGL g x hφ _ hy]
  have hFc : Continuous F := (continuous_char_inv hψ (continuous_apply _)).mul
    (hc.comp ((continuous_const.leftCornerGL continuous_id).mul continuous_const))
  calc lastColumnCoefficient ψ φ (leftCornerGL (blockGL p X) 0 * g)
      = (principalVectorSubgroup K (Fin (n + 1))).quotientMean F := by
        rw [lastColumnCoefficient_def]
        congr with x
        rw [← mul_assoc, ← leftCornerGL_eq_leftCornerGL_one_mul]
    _ = H.quotientMean fun z ↦ (principalVectorSubgroup K (Fin (n + 1))).quotientMean fun x ↦
          F (x + zeroExtend p z) := by
        simp only [AddSubgroup.quotientMean_comp_add_right _ hF, AddSubgroup.quotientMean_const]
    _ = (principalVectorSubgroup K (Fin (n + 1))).quotientMean fun x ↦ H.quotientMean fun z ↦
          F (x + zeroExtend p z) :=
        AddSubgroup.quotientMean_quotientMean_swap _ _
          (fun z x y hy ↦ by rw [map_add, ← add_assoc, hF _ _ (zeroExtend_mem p hy)])
          (fun z x y hy ↦ by rw [add_right_comm, hF _ _ hy])
          (hFc.comp (continuous_snd.add ((continuous_zeroExtend p).comp continuous_fst)))
    _ = _ := by
        congr with x
        rw [← smul_eq_mul, columnMean, ← AddSubgroup.quotientMean_smul]
        congr with z
        simp [F, zeroExtend_apply, hlast]

end ColumnMean

section Split

variable {A : Type*} [CommRing A] (k : Fin n)

/-- The block `X` of a unipotent matrix `[[1, X], [0, 1]]` in `GL (n + 2)`, for the block sizes
`k + 1` and `n + 1 - k`, consists of a block for `GL (n + 1)` and a part of the last column. -/
private def blockSplit :
    Matrix {i // i ≤ k.castSucc.castSucc} {i // ¬ i ≤ k.castSucc.castSucc} A →+
      Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} A × ({i // i ≤ k.castSucc} → A) where
  toFun Y := (.of fun i j ↦ Y ⟨i.val.castSucc, i.property⟩ ⟨j.val.castSucc, j.property⟩,
    fun i ↦ Y ⟨i.val.castSucc, i.property⟩ ⟨Fin.last (n + 1), (Fin.castSucc_lt_last _).not_ge⟩)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem blockSplit_apply
    (Y : Matrix {i // i ≤ k.castSucc.castSucc} {i // ¬ i ≤ k.castSucc.castSucc} A) :
    blockSplit k Y = (.of fun i j ↦ Y ⟨i.val.castSucc, i.property⟩ ⟨j.val.castSucc, j.property⟩,
      fun i ↦ Y ⟨i.val.castSucc, i.property⟩
        ⟨Fin.last (n + 1), (Fin.castSucc_lt_last _).not_ge⟩) := rfl

private theorem blockSplit_mem
    {Y : Matrix {i // i ≤ k.castSucc.castSucc} {i // ¬ i ≤ k.castSucc.castSucc} 𝔸[K]}
    (hY : Y ∈ principalMatrixSubgroup K _ _) :
    blockSplit k Y ∈ (principalMatrixSubgroup K {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc}).prod
      (principalVectorSubgroup K {i // i ≤ k.castSucc}) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hY
  rw [blockSplit_apply]
  -- `blockSplit` only relabels entries, so it commutes with `algebraMap K 𝔸[K]` by definition
  exact ⟨(mem_principalMatrixSubgroup K).2 ⟨(blockSplit k T).1, rfl⟩,
    (mem_pi_principalSubgroup_iff K).2 ⟨(blockSplit k T).2, rfl⟩⟩

private theorem continuous_blockSplit [TopologicalSpace A] :
    Continuous (blockSplit (A := A) k) := by
  refine Continuous.congr ?_ fun Y ↦ (blockSplit_apply k Y).symm
  fun_prop

private theorem reindexGL_upperBlockGL_eq_leftCornerGL
    (Y : Matrix {i // i ≤ k.castSucc.castSucc} {i // ¬ i ≤ k.castSucc.castSucc} A) :
    (Equiv.sumCompl (· ≤ k.castSucc.castSucc)).reindexGL A (upperBlockGL Y) =
      leftCornerGL (blockGL (· ≤ k.castSucc) (blockSplit k Y).1)
        (zeroExtend (· ≤ k.castSucc) (blockSplit k Y).2) := by
  ext i j
  rw [coe_reindexGL_sumCompl_upperBlockGL_apply]
  have hlast : ¬ Fin.last (n + 1) ≤ k.castSucc.castSucc := (Fin.castSucc_lt_last _).not_ge
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [blockGL, coe_reindexGL_sumCompl_upperBlockGL_apply, hlast, blockSplit_apply,
      Matrix.one_apply, zeroExtend_apply, (Fin.castSucc_ne_last _).symm]

private theorem blockSplit_surjective : Function.Surjective (blockSplit (A := A) k) := fun q ↦ by
  refine ⟨.of fun i j ↦ leftCornerGL (blockGL (· ≤ k.castSucc) q.1)
    (zeroExtend (· ≤ k.castSucc) q.2) i.val j.val, ?_⟩
  rw [blockSplit_apply]
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ ?_)
  · simp [blockGL, coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property]
  · simp [zeroExtend_apply, i.property]

end Split

/-- The constant term of `φ` along the blocks `k + 1 | n + 1 - k` of `GL (n + 2)`, computed first
over the last column and then over the blocks `k + 1 | n - k` of `GL (n + 1)`. -/
private theorem quotientMean_columnMean (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ) (k : Fin n)
    (g : GL (Fin (n + 2)) 𝔸[K]) (x : Fin (n + 1) → 𝔸[K]) :
    (principalMatrixSubgroup K {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc}).quotientMean (fun X ↦
      columnMean (· ≤ k.castSucc) φ g X x) = 0 := by
  simp only [columnMean_eq _ _ _ _ hφ]
  generalize leftCornerGL 1 x * g = g'
  let G (q : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K] ×
      ({i // i ≤ k.castSucc} → 𝔸[K])) : ℂ :=
    φ (leftCornerGL (blockGL (· ≤ k.castSucc) q.1) (zeroExtend (· ≤ k.castSucc) q.2) * g')
  have hG : Continuous G := hc.comp
    ((((continuous_blockGL (· ≤ k.castSucc)).comp continuous_fst).leftCornerGL
      ((continuous_zeroExtend (· ≤ k.castSucc)).comp continuous_snd)).mul continuous_const)
  have hGper (q r) (hr : r ∈ (principalMatrixSubgroup K {i // i ≤ k.castSucc}
      {i // ¬ i ≤ k.castSucc}).prod (principalVectorSubgroup K {i // i ≤ k.castSucc})) :
      G (q + r) = G q := by
    simp only [G, Prod.fst_add, Prod.snd_add]
    rw [blockGL_add_left _ g' q.1 hφ hr.1, map_add,
      periodic_leftCornerGL g' _ hφ _ (zeroExtend_mem _ hr.2)]
  refine (AddSubgroup.quotientMean_prod _ _ hGper hG).symm.trans ?_
  rw [← hcusp k.castSucc g']
  simp only [reindexGL_upperBlockGL_eq_leftCornerGL]
  have h := AddSubgroup.quotientMean_comp_addMonoidHom _ _ (φ := blockSplit k) (F := G)
    (continuous_blockSplit k) (QuotientAddGroup.mk_surjective.comp (blockSplit_surjective k))
    (fun _ ↦ blockSplit_mem k) hGper hG
  exact h.symm

/-- **Descent of cuspidality.** If `φ` on `GL (n + 2)` has vanishing constant terms, then so do the
functions `h ↦ c_φ ([[h, 0], [0, 1]] g)` on `GL (n + 1)`, for the last column coefficient `c_φ`. -/
theorem hasVanishingConstantTerms_lastColumnCoefficient (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    (g : GL (Fin (n + 2)) 𝔸[K]) :
    HasVanishingConstantTerms fun h : GL (Fin (n + 1)) 𝔸[K] ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0 * g) := by
  intro k h
  have hstep (X) : lastColumnCoefficient ψ φ (leftCornerGL
      ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * h) 0 * g) =
      (principalVectorSubgroup K (Fin (n + 1))).quotientMean fun x ↦ (ψ (x (Fin.last n)) : ℂ)⁻¹ *
        columnMean (· ≤ k.castSucc) φ (leftCornerGL h 0 * g) X x := by
    rw [← lastColumnCoefficient_blockGL (· ≤ k.castSucc) _ X hψ hK hc hφ
      (Fin.castSucc_lt_last k).not_ge, ← mul_assoc, leftCornerGL_mul_leftCornerGL, mulVec_zero,
      add_zero, blockGL]
  simp only [hstep]
  rw [AddSubgroup.quotientMean_quotientMean_swap _ _
    (fun X x R hR ↦ by rw [columnMean_add_left _ _ X x hφ hR])
    (fun X x y hy ↦ by rw [char_periodic hK _ _ hy, columnMean_add_right _ _ X x hφ hy])
    ((continuous_char_inv hψ ((continuous_apply _).comp continuous_snd)).mul
      (continuous_columnMean _ _ hc hφ))]
  refine Eq.trans (congrArg _ (funext fun x ↦ ?_)) (AddSubgroup.quotientMean_const _ 0)
  rw [← smul_zero (A := ℂ) (ψ (x (Fin.last n)) : ℂ)⁻¹, ← quotientMean_columnMean hc hφ hcusp k
    (leftCornerGL h 0 * g) x, ← AddSubgroup.quotientMean_smul]
  simp only [Pi.smul_def, smul_eq_mul]

/-- The functions `h ↦ c_φ ([[h, 0], [0, 1]] g)` on `GL (n + 1)`, for the last column coefficient
`c_φ` of a mirabolic invariant function `φ` on `GL (n + 2)`, are mirabolic invariant. -/
theorem isLeftMirabolicInvariant_lastColumnCoefficient
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : IsLeftMirabolicInvariant φ) (g : GL (Fin (n + 2)) 𝔸[K]) :
    IsLeftMirabolicInvariant fun h : GL (Fin (n + 1)) 𝔸[K] ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0 * g) := by
  intro γ ξ h
  have hsplit : leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (leftCornerGL γ ξ) * h) 0 *
      g = leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (leftCornerGL γ ξ)) 0 *
        (leftCornerGL h 0 * g) := by simp [← mul_assoc]
  beta_reduce
  rw [hsplit, lastColumnCoefficient_leftCornerGL_mul hK hφ, lastColumnCoefficient_def]
  congr with x
  have : algebraMap K 𝔸[K] ∘ (leftCornerGL γ ξ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).row
      (Fin.last n) = Pi.single (Fin.last n) 1 := by
    ext j
    induction j using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  rw [this, single_one_dotProduct]

/-- The last column coefficient of a continuous function is continuous. -/
theorem continuous_lastColumnCoefficient (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) : Continuous (lastColumnCoefficient ψ φ) := by
  refine (AddSubgroup.continuous_quotientMean _ (F := fun (g : GL (Fin (n + 2)) 𝔸[K]) x ↦
      (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g))
    (fun g x y hy ↦ by rw [char_periodic hK _ _ hy, lastColumn_periodic hφ _ _ hy]) ?_).congr
      fun g ↦ (lastColumnCoefficient_def ψ φ g).symm
  exact (continuous_char_inv hψ ((continuous_apply _).comp continuous_snd)).mul
    (hc.comp ((continuous_const.leftCornerGL continuous_snd).mul continuous_fst))

end Step

/-! ### The main theorem -/

/-- A mirabolic invariant function is invariant under rational translations of the blocks of the
standard maximal parabolic subgroups, as their unipotent radicals lie in the mirabolic subgroup. -/
private theorem periodic_reindexGL_upperBlockGL {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (hφ : IsLeftMirabolicInvariant φ) (k : Fin n) (g : GL (Fin (n + 1)) 𝔸[K])
    (X : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K])
    {R : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K]}
    (hR : R ∈ principalMatrixSubgroup K _ _) :
    φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL (X + R)) * g) =
      φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hR
  obtain ⟨⟨a, y⟩, h⟩ := (mem_range_uncurry_leftCornerGL_iff (g := blockGL (· ≤ k.castSucc) T)).2
    fun j ↦ by
      rw [blockGL, coe_reindexGL_sumCompl_upperBlockGL_apply,
        dite_eq_right fun h ↦ (Fin.castSucc_lt_last k).not_ge h.1]
  rw [Function.uncurry_apply_pair, blockGL] at h
  rw [add_comm X, upperBlockGL_add, map_mul, ← GeneralLinearGroup.map_reindexGL_upperBlockGL, ← h,
    mul_assoc, hφ]

/-- Sums of continuous, mirabolic invariant functions with vanishing constant terms have vanishing
constant terms. -/
theorem HasVanishingConstantTerms.add {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : HasVanishingConstantTerms φ₁) (h₂ : HasVanishingConstantTerms φ₂)
    (hφ₁ : IsLeftMirabolicInvariant φ₁) (hφ₂ : IsLeftMirabolicInvariant φ₂)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) :
    HasVanishingConstantTerms (φ₁ + φ₂) := fun k g ↦ by
  have hE : Continuous fun X : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K] ↦
      (Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g :=
    (continuous_blockGL (· ≤ k.castSucc)).mul continuous_const
  have h := AddSubgroup.quotientMean_add_of_continuous _
    (fun X _ ↦ periodic_reindexGL_upperBlockGL hφ₁ k g X)
    (fun X _ ↦ periodic_reindexGL_upperBlockGL hφ₂ k g X) (hc₁.comp hE) (hc₂.comp hE)
  simpa only [Pi.add_def, Function.comp_def, h₁ k g, h₂ k g, add_zero] using h

/-- Differences of continuous, mirabolic invariant functions with vanishing constant terms have
vanishing constant terms. -/
theorem HasVanishingConstantTerms.sub {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : HasVanishingConstantTerms φ₁) (h₂ : HasVanishingConstantTerms φ₂)
    (hφ₁ : IsLeftMirabolicInvariant φ₁) (hφ₂ : IsLeftMirabolicInvariant φ₂)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) :
    HasVanishingConstantTerms (φ₁ - φ₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ₂]
  exact h₁.add (h₂.smul _) hφ₁ (hφ₂.smul _) hc₁ (hc₂.const_smul _)

variable {ψ : AddChar 𝔸[K] Circle}

/-- **A cuspidal function on `GLₙ(𝔸)` with zero Whittaker coefficient is zero.** Let `ψ` be a
nontrivial continuous character of `𝔸` trivial on `K`, and let `φ` be a continuous function on
`GL (n + 1)` over the adeles, invariant under the rational mirabolic subgroup and with vanishing
constant terms along the standard maximal parabolic subgroups. If `W_φ = 0`, then `φ = 0`. -/
theorem eq_zero_of_whittakerCoefficient_eq_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    (hW : whittakerCoefficient ψ φ = 0) : φ = 0 := by
  induction n with
  | zero =>
    rwa [whittakerCoefficient_fin_one] at hW
  | succ n ih =>
    refine eq_zero_of_lastColumnCoefficient_eq_zero hψ h1 hK hc hφ hcusp (funext fun g ↦ ?_)
    have h := ih (φ := fun h ↦ lastColumnCoefficient ψ φ (leftCornerGL h 0 * g))
      ((continuous_lastColumnCoefficient hψ hK hc hφ).comp
        ((continuous_id.leftCornerGL continuous_const).mul continuous_const))
      (isLeftMirabolicInvariant_lastColumnCoefficient hK hφ g)
      (hasVanishingConstantTerms_lastColumnCoefficient hψ hK hc hφ hcusp g) (funext fun h ↦ by
        rw [← whittakerCoefficient_leftCornerGL_zero_mul hψ hK hc hφ.leftCornerGL_one_mul, hW,
          Pi.zero_apply, Pi.zero_apply])
    simpa using congrFun h 1

/-- **Genericity.** A nonzero continuous, mirabolic invariant function on `GLₙ(𝔸)` with vanishing
constant terms has a nonzero Whittaker coefficient. -/
theorem exists_whittakerCoefficient_ne_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ) (h0 : φ ≠ 0) :
    ∃ g, whittakerCoefficient ψ φ g ≠ 0 :=
  Function.ne_iff.1 fun h ↦ h0 (eq_zero_of_whittakerCoefficient_eq_zero hψ h1 hK hc hφ hcusp h)

/-- **Cuspidal functions on `GLₙ(𝔸)` are determined by their Whittaker coefficients**: two
continuous, mirabolic invariant functions with vanishing constant terms and `W_φ₁ = W_φ₂` are
equal. -/
theorem eq_of_whittakerCoefficient_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) (hφ₁ : IsLeftMirabolicInvariant φ₁)
    (hφ₂ : IsLeftMirabolicInvariant φ₂) (hcusp₁ : HasVanishingConstantTerms φ₁)
    (hcusp₂ : HasVanishingConstantTerms φ₂)
    (hW : whittakerCoefficient ψ φ₁ = whittakerCoefficient ψ φ₂) : φ₁ = φ₂ :=
  sub_eq_zero.1 <| eq_zero_of_whittakerCoefficient_eq_zero hψ h1 hK (hc₁.sub hc₂) (hφ₁.sub hφ₂)
    (hcusp₁.sub hcusp₂ hφ₁ hφ₂ hc₁ hc₂) (by rw [whittakerCoefficient_sub hψ hc₁ hc₂, hW, sub_self])

end TauCeti.GlobalNumberFields
