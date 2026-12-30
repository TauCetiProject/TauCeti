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
import TauCeti.Topology.Algebra.Module.ExtendByZero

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
The hypothesis on the constant terms is stated with means over matrices, because the induction
computes with them. `TauCeti.RepresentationTheory.Automorphic.GeneralLinear.ConstantTerm` shows
that, for continuous `φ`, it says that the constant terms `Subgroup.constantTerm` along the standard
maximal parabolic subgroups vanish. Only the invariance under the mirabolic subgroup passes to
`GLₙ₋₁`, not the invariance under `GLₙ(K)`, which is why it is the hypothesis here.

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
  `TauCeti.GlobalNumberFields.IsLeftMirabolicInvariant.add` and the lemmas for `0`, negatives,
  differences and scalar multiples: the hypotheses on `φ` are linear.
* `TauCeti.GlobalNumberFields.apply_reindexGL_upperBlockGL_add_mul_of_mem`: the integrands of the
  constant terms of a function invariant under `N(K)` are invariant under rational translations.
* `TauCeti.GlobalNumberFields.hasVanishingConstantTerms_lastColumnCoefficient_leftCornerGL_zero_mul`:
  the last column coefficient of a cuspidal function on `GLₙ` is cuspidal on `GLₙ₋₁`.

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
  simp only [Pi.smul_apply, smul_eq_mul, AddSubgroup.quotientMean_const_mul, h k g, mul_zero]

/-- Negatives of functions with vanishing constant terms have vanishing constant terms. -/
theorem HasVanishingConstantTerms.neg (h : HasVanishingConstantTerms φ) :
    HasVanishingConstantTerms (-φ) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- The zero function is mirabolic invariant. -/
@[simp]
theorem isLeftMirabolicInvariant_zero :
    IsLeftMirabolicInvariant (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ) := fun _ _ _ ↦ by
  simp only [Pi.zero_apply]

/-- Scalar multiples of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.smul (h : IsLeftMirabolicInvariant φ) (c : ℂ) :
    IsLeftMirabolicInvariant (c • φ) := fun γ ξ g ↦ by
  rw [Pi.smul_apply, Pi.smul_apply, h]

/-- Negatives of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.neg (h : IsLeftMirabolicInvariant φ) :
    IsLeftMirabolicInvariant (-φ) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- Sums of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.add (h₁ : IsLeftMirabolicInvariant φ₁)
    (h₂ : IsLeftMirabolicInvariant φ₂) : IsLeftMirabolicInvariant (φ₁ + φ₂) := fun γ ξ g ↦ by
  rw [Pi.add_apply, Pi.add_apply, h₁, h₂]

/-- Differences of mirabolic invariant functions are mirabolic invariant. -/
theorem IsLeftMirabolicInvariant.sub (h₁ : IsLeftMirabolicInvariant φ₁)
    (h₂ : IsLeftMirabolicInvariant φ₂) : IsLeftMirabolicInvariant (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- A mirabolic invariant function is invariant under the upper-unitriangular matrices over `K`. -/
theorem IsLeftMirabolicInvariant.upperUnitriangularGroupMap_mul (h : IsLeftMirabolicInvariant φ)
    (γ : upperUnitriangularGroup (Fin (n + 1)) K) (g : GL (Fin (n + 1)) 𝔸[K]) :
    φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g := by
  obtain ⟨⟨v, ξ⟩, rfl⟩ := UpperUnitriangularGroup.lastColumnEquiv.surjective γ
  rw [UpperUnitriangularGroup.coe_map, UpperUnitriangularGroup.coe_lastColumnEquiv]
  exact h v ξ g

/-- Translating the block by a rational matrix is left multiplication by a rational matrix. -/
private theorem reindexGL_upperBlockGL_add_map (p : Fin (n + 1) → Prop) [DecidablePred p]
    (X : Matrix {i // p i} {i // ¬ p i} 𝔸[K]) (T : Matrix {i // p i} {i // ¬ p i} K) :
    (Equiv.sumCompl p).reindexGL 𝔸[K] (upperBlockGL (X + T.map (algebraMap K 𝔸[K]))) =
      GeneralLinearGroup.map (algebraMap K 𝔸[K]) ((Equiv.sumCompl p).reindexGL K (upperBlockGL T)) *
        (Equiv.sumCompl p).reindexGL 𝔸[K] (upperBlockGL X) := by
  simp [add_comm X]

/-- **Periodicity of the constant term integrands.** For a function `φ` invariant under the
upper-unitriangular matrices over `K`, the function `X ↦ φ ([[1, X], [0, 1]] g)` on the unipotent
radical of a standard maximal parabolic subgroup is invariant under translation by rational
matrices. -/
theorem apply_reindexGL_upperBlockGL_add_mul_of_mem
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (k : Fin n) (X : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K])
    {R : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K]}
    (hR : R ∈ principalMatrixSubgroup K _ _) (g : GL (Fin (n + 1)) 𝔸[K]) :
    φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL (X + R)) * g) =
      φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hR
  rw [reindexGL_upperBlockGL_add_map, mul_assoc]
  simpa only [UpperUnitriangularGroup.coe_map] using
    hφ ⟨_, reindexGL_sumCompl_upperBlockGL_mem_upperUnitriangularGroup (fun _ _ ↦ le_trans) T⟩ _

end Hypotheses

section Step

variable {ψ : AddChar 𝔸[K] Circle} {φ : GL (Fin (n + 2)) 𝔸[K] → ℂ}

/-! ### Fourier coefficients along the last column -/

private theorem continuous_leftCornerGL_one_mul (hc : Continuous φ) (g : GL (Fin (n + 2)) 𝔸[K]) :
    Continuous fun x : Fin (n + 1) → 𝔸[K] ↦ φ (leftCornerGL 1 x * g) :=
  hc.comp ((continuous_const.leftCornerGL continuous_id).mul continuous_const)

/-- **Fourier coefficients along the last column.** Let `φ` be mirabolic invariant. For
`γ ∈ GL (n + 1)` over `K` with last row `ξ`, the last column coefficient of `φ` at
`[[γ, 0], [0, 1]] g` is the Fourier coefficient of `x ↦ φ ([[1, x], [0, 1]] g)` for the character
`x ↦ ψ (ξ ⬝ᵥ x)`. -/
theorem lastColumnCoefficient_leftCornerGL_map_zero_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : IsLeftMirabolicInvariant φ) (γ : GL (Fin (n + 1)) K) (g : GL (Fin (n + 2)) 𝔸[K]) :
    lastColumnCoefficient ψ φ
        (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ) 0 * g) =
      (AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦
        AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun x ↦
        (ψ ((algebraMap K 𝔸[K] ∘
          (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).row (Fin.last n)) ⬝ᵥ x) : ℂ)⁻¹ *
            φ (leftCornerGL 1 x * g) := by
  have hcol := apply_leftCornerGL_one_map_mul hφ.upperUnitriangularGroupMap_mul
  rw [lastColumnCoefficient_def, ← quotientMean_comp_map_mulVec γ
    (F := fun x ↦ (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL 1 x *
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ) 0 * g)))
    (fun x y hy ↦ by rw [addChar_add_apply_of_mem_pi_principalSubgroup hK _ _ hy,
      apply_leftCornerGL_add_mul_of_mem hcol _ _ hy])]
  congr with x
  have h0 : algebraMap K 𝔸[K] ∘ (0 : Fin (n + 1) → K) = 0 := funext fun _ ↦ map_zero _
  have hlast : ((γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map (algebraMap K 𝔸[K]) *ᵥ x)
      (Fin.last n) = (algebraMap K 𝔸[K] ∘
        (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).row (Fin.last n)) ⬝ᵥ x := by
    simp [mulVec, Function.comp_def]
  rw [hlast, ← hφ γ 0 (leftCornerGL 1 x * g), ← mul_assoc, ← mul_assoc]
  simp [h0]

section LastBlock

variable {A : Type*} [CommRing A]

private theorem castSucc_le_last (i : Fin (n + 1)) : i.castSucc ≤ (Fin.last n).castSucc :=
  Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)

private theorem not_last_le (k : Fin (n + 1)) : ¬ Fin.last (n + 1) ≤ k.castSucc :=
  (Fin.castSucc_lt_last k).not_ge

private theorem val_ne_last (i : {i // i ≤ (Fin.last n).castSucc}) : i.val ≠ Fin.last (n + 1) :=
  fun h ↦ not_last_le _ (h ▸ i.property)

/-- For the blocks `n + 1 | 1`, the block `X` of `[[1, X], [0, 1]]` has the single column index
`n + 1`, and is the same as its column. -/
private def lastBlockEquiv [TopologicalSpace A] :
    Matrix {i // i ≤ (Fin.last n).castSucc} {i // ¬ i ≤ (Fin.last n).castSucc} A ≃ₜ+
      (Fin (n + 1) → A) where
  toFun X i := X ⟨i.castSucc, castSucc_le_last i⟩ ⟨Fin.last (n + 1), not_last_le _⟩
  invFun x := .of fun i _ ↦ x (i.val.castPred (val_ne_last i))
  left_inv X := by
    ext i ⟨j, hj⟩
    obtain rfl : j = Fin.last (n + 1) := by
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => exact absurd (castSucc_le_last j) hj
    simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_id.matrix_elem _ _
  continuous_invFun := continuous_matrix fun _ _ ↦ continuous_apply _

variable [TopologicalSpace A]

private theorem lastBlockEquiv_apply
    (X : Matrix {i // i ≤ (Fin.last n).castSucc} {i // ¬ i ≤ (Fin.last n).castSucc} A)
    (i : Fin (n + 1)) :
    lastBlockEquiv X i = X ⟨i.castSucc, castSucc_le_last i⟩ ⟨Fin.last (n + 1), not_last_le _⟩ :=
  rfl

private theorem reindexGL_upperBlockGL_eq_leftCornerGL_one
    (X : Matrix {i // i ≤ (Fin.last n).castSucc} {i // ¬ i ≤ (Fin.last n).castSucc} A) :
    (Equiv.sumCompl (· ≤ (Fin.last n).castSucc)).reindexGL A (upperBlockGL X) =
      leftCornerGL 1 (lastBlockEquiv X) :=
  reindexGL_sumCompl_upperBlockGL_eq_leftCornerGL (not_last_le _) X
    (fun i j ↦ by simp [(Fin.le_last _).not_gt])
    fun i ↦ by simp [lastBlockEquiv_apply, (Fin.le_last _).not_gt]

private theorem map_lastBlockEquiv_principalMatrixSubgroup :
    (principalMatrixSubgroup K {i // i ≤ (Fin.last n).castSucc}
      {i // ¬ i ≤ (Fin.last n).castSucc}).map (lastBlockEquiv (n := n) (A := 𝔸[K]) :
        Matrix _ _ 𝔸[K] →+ (Fin (n + 1) → 𝔸[K])) =
        AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦ AdeleRing.principalSubgroup (𝓞 K) K := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hX
    exact (mem_pi_principalSubgroup_iff K).2 ⟨fun i ↦ T ⟨i.castSucc, castSucc_le_last i⟩
      ⟨Fin.last (n + 1), not_last_le _⟩, funext fun i ↦ by simp [lastBlockEquiv_apply]⟩
  · obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
    refine ⟨_, (mem_principalMatrixSubgroup K).2
      ⟨.of fun i _ ↦ ξ (i.val.castPred (val_ne_last i)), rfl⟩, funext fun i ↦ ?_⟩
    simp [lastBlockEquiv_apply]

end LastBlock

/-- The mean over the last column of a function with vanishing constant terms, invariant under
rational translations of the last column, vanishes: it is the constant term for the blocks
`n + 1 | 1`. -/
theorem quotientMean_leftCornerGL_one_mul_eq_zero (hcusp : HasVanishingConstantTerms φ)
    (hφ : ∀ (ξ : Fin (n + 1) → K) g, φ (leftCornerGL 1 (algebraMap K 𝔸[K] ∘ ξ) * g) = φ g)
    (g : GL (Fin (n + 2)) 𝔸[K]) :
    (AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean
      (fun x ↦ φ (leftCornerGL 1 x * g)) = 0 := by
  rw [← hcusp (Fin.last n) g]
  simp only [reindexGL_upperBlockGL_eq_leftCornerGL_one]
  have h := AddSubgroup.quotientMean_comp_continuousAddEquiv
    (principalMatrixSubgroup K {i // i ≤ (Fin.last n).castSucc} {i // ¬ i ≤ (Fin.last n).castSucc})
    (AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦ AdeleRing.principalSubgroup (𝓞 K) K)
    (lastBlockEquiv (n := n) (A := 𝔸[K]))
    map_lastBlockEquiv_principalMatrixSubgroup (F := fun x ↦ φ (leftCornerGL 1 x * g))
    fun x y hy ↦ apply_leftCornerGL_add_mul_of_mem hφ 1 x hy g
  exact h.symm

/-- A continuous, mirabolic invariant function on `GL (n + 2)` with vanishing constant terms is zero
if its last column coefficient is zero. -/
theorem eq_zero_of_lastColumnCoefficient_eq_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    (h0 : lastColumnCoefficient ψ φ = 0) : φ = 0 := by
  have hcol := apply_leftCornerGL_one_map_mul hφ.upperUnitriangularGroupMap_mul
  funext g
  have h := eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero hψ h1 hK
    (continuous_leftCornerGL_one_mul hc g) (fun x y hy ↦
      apply_leftCornerGL_add_mul_of_mem hcol 1 x hy g) fun ξ ↦ by
      obtain rfl | hξ := eq_or_ne ξ 0
      · simpa [Function.comp_def] using quotientMean_leftCornerGL_one_mul_eq_zero hcusp hcol g
      · obtain ⟨γ, rfl⟩ := exists_row_eq_of_ne_zero (i := Fin.last n) hξ
        have := lastColumnCoefficient_leftCornerGL_map_zero_mul hK hφ γ g
        rw [h0, Pi.zero_apply] at this
        simpa only [smul_eq_mul] using this.symm
  simpa using congrFun h 0

/-! ### Descent of cuspidality to the last column coefficient -/

section Block

variable {A : Type*} [CommRing A] (p : Fin (n + 1) → Prop) [DecidablePred p]

/-- Extension of a vector by zero, from the coordinates with `p i` to all coordinates. -/
private abbrev zeroExtend : ({i // p i} → A) →ₗ[A] (Fin (n + 1) → A) :=
  Function.ExtendByZero.linearMap A A Subtype.val

/-- The block unipotent matrix `[[1, X], [0, 1]]` for the blocks `p` and `¬ p` of coordinates. -/
private abbrev blockGL (X : Matrix {i // p i} {i // ¬ p i} A) : GL (Fin (n + 1)) A :=
  (Equiv.sumCompl p).reindexGL A (upperBlockGL X)

/-- The mean of `z ↦ φ ([[E, x + (z, 0)], [0, 1]] g)`, with `E = [[1, X], [0, 1]]`: the mean over
the part of the last column in the first block. -/
private def columnMean (φ : GL (Fin (n + 2)) 𝔸[K] → ℂ) (g : GL (Fin (n + 2)) 𝔸[K])
    (X : Matrix {i // p i} {i // ¬ p i} 𝔸[K]) (x : Fin (n + 1) → 𝔸[K]) : ℂ :=
  (AddSubgroup.pi Set.univ fun _ : {i // p i} ↦
    AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun z ↦
    φ (leftCornerGL (blockGL p X) (x + zeroExtend p z) * g)

end Block

section ColumnMean

variable (p : Fin (n + 1) → Prop) [DecidablePred p] (g : GL (Fin (n + 2)) 𝔸[K])
  (X : Matrix {i // p i} {i // ¬ p i} 𝔸[K]) (x : Fin (n + 1) → 𝔸[K])

omit [DecidablePred p] in
private theorem periodic_zeroExtend (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) (a : GL (Fin (n + 1)) 𝔸[K])
    (z : {i // p i} → 𝔸[K]) {y : {i // p i} → 𝔸[K]}
    (hy : y ∈ AddSubgroup.pi Set.univ fun _ : {i // p i} ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
    φ (leftCornerGL a (x + zeroExtend p (z + y)) * g) =
      φ (leftCornerGL a (x + zeroExtend p z) * g) := by
  rw [map_add, ← add_assoc,
    apply_leftCornerGL_add_mul_of_mem (apply_leftCornerGL_one_map_mul hφ) a _
      (extendByZero_mem_pi_principalSubgroup _ hy)]

private theorem continuous_columnMean (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) :
    Continuous (Function.uncurry (columnMean p φ g)) := by
  refine AddSubgroup.continuous_quotientMean _ (F := fun (q : Matrix {i // p i} {i // ¬ p i} 𝔸[K] ×
    (Fin (n + 1) → 𝔸[K])) z ↦ φ (leftCornerGL (blockGL p q.1) (q.2 + zeroExtend p z) * g))
    (fun q z y hy ↦ periodic_zeroExtend p g q.2 hφ _ z hy) ?_
  exact hc.comp ((((Equiv.sumCompl p).continuous_reindexGL.comp
    (continuous_upperBlockGL.comp (continuous_fst.comp continuous_fst))).leftCornerGL
    ((continuous_snd.comp continuous_fst).add
      ((Function.ExtendByZero.continuous_linearMap 𝔸[K] _).comp continuous_snd))).mul
        continuous_const)

private theorem columnMean_add_right (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) {y : Fin (n + 1) → 𝔸[K]}
    (hy : y ∈ AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
    columnMean p φ g X (x + y) = columnMean p φ g X x := by
  rw [columnMean, columnMean]
  congr with z
  rw [add_right_comm x y,
    apply_leftCornerGL_add_mul_of_mem (apply_leftCornerGL_one_map_mul hφ) _ _ hy]

/-- Translating the variable `z` moves the column `x` to the right of the block. -/
private theorem columnMean_eq (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) :
    columnMean p φ g X x =
      (AddSubgroup.pi Set.univ fun _ : {i // p i} ↦
        AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun z ↦
        φ (leftCornerGL (blockGL p X) (zeroExtend p z) * (leftCornerGL 1 x * g)) := by
  refine (AddSubgroup.quotientMean_comp_add_right _
    (fun z y ↦ periodic_zeroExtend p g x hφ (blockGL p X) z) (X *ᵥ fun j ↦ x j)).symm.trans ?_
  congr with z
  rw [← mul_assoc, leftCornerGL_mul_leftCornerGL, mul_one,
    reindexGL_sumCompl_upperBlockGL_mulVec, map_add]
  exact congrArg (fun v ↦ φ (leftCornerGL (blockGL p X) v * g)) (by abel)

/-- Invariance under rational translations of the block, when the first block is an initial
segment. -/
private theorem blockGL_add_left (hp : ∀ i j, i ≤ j → p j → p i)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    {R : Matrix {i // p i} {i // ¬ p i} 𝔸[K]} (hR : R ∈ principalMatrixSubgroup K _ _)
    (z : {i // p i} → 𝔸[K]) :
    φ (leftCornerGL (blockGL p (X + R)) (zeroExtend p z) * g) =
      φ (leftCornerGL (blockGL p X) (zeroExtend p z) * g) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hR
  -- the block unipotent matrix of `T` fixes the column `(z, 0)`
  have hfix : (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (blockGL p T) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔸[K]) *ᵥ zeroExtend p z = zeroExtend p z := by
    rw [GeneralLinearGroup.map_reindexGL, GeneralLinearGroup.map_upperBlockGL,
      funext (Function.ExtendByZero.linearMap_apply _ _ _ z)]
    exact reindexGL_sumCompl_upperBlockGL_mulVec_extend p _ z
  have h : leftCornerGL (blockGL p (X + T.map (algebraMap K 𝔸[K]))) (zeroExtend p z) =
      GeneralLinearGroup.map (algebraMap K 𝔸[K]) (leftCornerGL (blockGL p T) 0) *
        leftCornerGL (blockGL p X) (zeroExtend p z) := by
    rw [blockGL, reindexGL_upperBlockGL_add_map, generalLinearGroupMap_leftCornerGL,
      leftCornerGL_mul_leftCornerGL, hfix]
    simp [Function.comp_def, ← Pi.zero_def]
  rw [h, mul_assoc]
  simpa using hφ (UpperUnitriangularGroup.lastColumnEquiv
    (⟨_, reindexGL_sumCompl_upperBlockGL_mem_upperUnitriangularGroup hp T⟩, 0)) _

private theorem columnMean_add_left (hp : ∀ i j, i ≤ j → p j → p i)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    {R : Matrix {i // p i} {i // ¬ p i} 𝔸[K]} (hR : R ∈ principalMatrixSubgroup K _ _) :
    columnMean p φ g (X + R) x = columnMean p φ g X x := by
  rw [columnMean_eq p g _ x hφ, columnMean_eq p g _ x hφ]
  simp only [blockGL_add_left p _ X hp hφ hR]

/-- The last column coefficient at `L([[1, X], [0, 1]], 0) g`, by averaging first over the part of
the last column in the first block. -/
private theorem lastColumnCoefficient_blockGL (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) (hlast : ¬ p (Fin.last n)) :
    lastColumnCoefficient ψ φ (leftCornerGL (blockGL p X) 0 * g) =
      (AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦
        AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun x ↦
        (ψ (x (Fin.last n)) : ℂ)⁻¹ * columnMean p φ g X x := by
  set H := AddSubgroup.pi Set.univ fun _ : {i // p i} ↦ AdeleRing.principalSubgroup (𝓞 K) K
  set Λ := AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦ AdeleRing.principalSubgroup (𝓞 K) K
  let F (x : Fin (n + 1) → 𝔸[K]) : ℂ :=
    (ψ (x (Fin.last n)) : ℂ)⁻¹ * φ (leftCornerGL (blockGL p X) x * g)
  have hF (x y) (hy : y ∈ Λ) : F (x + y) = F x := by
    simp only [F, addChar_add_apply_of_mem_pi_principalSubgroup hK _ x hy,
      apply_leftCornerGL_add_mul_of_mem (apply_leftCornerGL_one_map_mul hφ) _ x hy]
  have hFc : Continuous F := .mul (by fun_prop (disch := simp))
    (hc.comp ((continuous_const.leftCornerGL continuous_id).mul continuous_const))
  calc lastColumnCoefficient ψ φ (leftCornerGL (blockGL p X) 0 * g)
      = Λ.quotientMean F := by
        rw [lastColumnCoefficient_def]
        congr with x
        simp [F, ← mul_assoc]
    _ = H.quotientMean fun z ↦ Λ.quotientMean fun x ↦
          F (x + zeroExtend p z) := by
        simp only [AddSubgroup.quotientMean_comp_add_right _ hF, AddSubgroup.quotientMean_const]
    _ = Λ.quotientMean fun x ↦ H.quotientMean fun z ↦
          F (x + zeroExtend p z) :=
        AddSubgroup.quotientMean_quotientMean_swap _ _
          (fun z x y hy ↦ by
            rw [map_add, ← add_assoc, hF _ _ (extendByZero_mem_pi_principalSubgroup _ hy)])
          (fun z x y hy ↦ by rw [add_right_comm, hF _ _ hy])
          (hFc.comp (continuous_snd.add
            ((Function.ExtendByZero.continuous_linearMap 𝔸[K] _).comp continuous_fst)))
    _ = _ := by
        congr with x
        rw [columnMean, ← AddSubgroup.quotientMean_const_mul]
        congr with z
        simp [F, Function.extend_val_apply' hlast]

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
      (AddSubgroup.pi Set.univ fun _ ↦ AdeleRing.principalSubgroup (𝓞 K) K) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hY
  exact ⟨(mem_principalMatrixSubgroup K).2 ⟨(blockSplit k T).1, by ext; simp [blockSplit_apply]⟩,
    (mem_pi_principalSubgroup_iff K).2 ⟨(blockSplit k T).2, by ext; simp [blockSplit_apply]⟩⟩

private theorem continuous_blockSplit [TopologicalSpace A] :
    Continuous (blockSplit (A := A) k) := by
  refine Continuous.congr ?_ fun Y ↦ (blockSplit_apply k Y).symm
  fun_prop

private theorem reindexGL_upperBlockGL_eq_leftCornerGL
    (Y : Matrix {i // i ≤ k.castSucc.castSucc} {i // ¬ i ≤ k.castSucc.castSucc} A) :
    (Equiv.sumCompl (· ≤ k.castSucc.castSucc)).reindexGL A (upperBlockGL Y) =
      leftCornerGL (blockGL (· ≤ k.castSucc) (blockSplit k Y).1)
        (zeroExtend (· ≤ k.castSucc) (blockSplit k Y).2) :=
  reindexGL_sumCompl_upperBlockGL_eq_leftCornerGL (not_last_le _) Y
    (fun i j ↦ by simp [blockGL, coe_reindexGL_sumCompl_upperBlockGL_apply, blockSplit_apply])
    fun i ↦ by
      by_cases h : i ≤ k.castSucc
      · simp [h, Function.extend_val_apply, blockSplit_apply]
      · simp [h]

private theorem blockSplit_surjective : Function.Surjective (blockSplit (A := A) k) := fun q ↦ by
  refine ⟨.of fun i j ↦ leftCornerGL (blockGL (· ≤ k.castSucc) q.1)
    (zeroExtend (· ≤ k.castSucc) q.2) i.val j.val, ?_⟩
  rw [blockSplit_apply]
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ ?_)
  · simp [blockGL, coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property]
  · simp

end Split

/-- The constant term of `φ` along the blocks `k + 1 | n + 1 - k` of `GL (n + 2)`, computed first
over the last column and then over the blocks `k + 1 | n - k` of `GL (n + 1)`. -/
private theorem quotientMean_columnMean (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (hcusp : HasVanishingConstantTerms φ) (k : Fin n)
    (g : GL (Fin (n + 2)) 𝔸[K]) (x : Fin (n + 1) → 𝔸[K]) :
    (principalMatrixSubgroup K {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc}).quotientMean (fun X ↦
      columnMean (· ≤ k.castSucc) φ g X x) = 0 := by
  simp only [columnMean_eq _ _ _ _ hφ]
  generalize leftCornerGL 1 x * g = g'
  let G (q : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K] ×
      ({i // i ≤ k.castSucc} → 𝔸[K])) : ℂ :=
    φ (leftCornerGL (blockGL (· ≤ k.castSucc) q.1) (zeroExtend (· ≤ k.castSucc) q.2) * g')
  have hG : Continuous G := hc.comp
    ((((Equiv.sumCompl (· ≤ k.castSucc)).continuous_reindexGL.comp
      (continuous_upperBlockGL.comp continuous_fst)).leftCornerGL
      ((Function.ExtendByZero.continuous_linearMap 𝔸[K] _).comp continuous_snd)).mul
        continuous_const)
  have hGper (q r) (hr : r ∈ (principalMatrixSubgroup K {i // i ≤ k.castSucc}
      {i // ¬ i ≤ k.castSucc}).prod
        (AddSubgroup.pi Set.univ fun _ ↦ AdeleRing.principalSubgroup (𝓞 K) K)) :
      G (q + r) = G q := by
    simp only [G, Prod.fst_add, Prod.snd_add]
    rw [blockGL_add_left _ g' q.1 (fun _ _ ↦ le_trans) hφ hr.1, map_add,
      apply_leftCornerGL_add_mul_of_mem (apply_leftCornerGL_one_map_mul hφ) _ _
        (extendByZero_mem_pi_principalSubgroup _ hr.2)]
  refine (AddSubgroup.quotientMean_prod _ _ hGper hG).symm.trans ?_
  rw [← hcusp k.castSucc g']
  simp only [reindexGL_upperBlockGL_eq_leftCornerGL]
  have h := AddSubgroup.quotientMean_comp_addMonoidHom _ _ (φ := blockSplit k) (F := G)
    (continuous_blockSplit k) (QuotientAddGroup.mk_surjective.comp (blockSplit_surjective k))
    (fun _ ↦ blockSplit_mem k) hGper hG
  exact h.symm

/-- **Descent of cuspidality.** Let `ψ` be continuous and trivial on `K`. If a continuous
function `φ` on `GL (n + 2)`, invariant under the upper-unitriangular matrices over `K`, has
vanishing constant terms, then so do the functions `h ↦ c_φ ([[h, 0], [0, 1]] g)` on
`GL (n + 1)`, for the last column coefficient `c_φ`. -/
theorem hasVanishingConstantTerms_lastColumnCoefficient_leftCornerGL_zero_mul (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (hcusp : HasVanishingConstantTerms φ)
    (g : GL (Fin (n + 2)) 𝔸[K]) :
    HasVanishingConstantTerms fun h : GL (Fin (n + 1)) 𝔸[K] ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0 * g) := by
  intro k h
  have hstep (X) : lastColumnCoefficient ψ φ (leftCornerGL
      ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * h) 0 * g) =
      (AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦
        AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun x ↦
        (ψ (x (Fin.last n)) : ℂ)⁻¹ * columnMean (· ≤ k.castSucc) φ (leftCornerGL h 0 * g) X x := by
    rw [← lastColumnCoefficient_blockGL (· ≤ k.castSucc) _ X hψ hK hc hφ
      (Fin.castSucc_lt_last k).not_ge, ← mul_assoc, leftCornerGL_mul_leftCornerGL, mulVec_zero,
      add_zero, blockGL]
  simp only [hstep]
  have hψc : Continuous fun q : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K] ×
      (Fin (n + 1) → 𝔸[K]) ↦ (ψ (q.2 (Fin.last n)) : ℂ)⁻¹ := by fun_prop (disch := simp)
  rw [AddSubgroup.quotientMean_quotientMean_swap _ _
    (fun X x R hR ↦ by rw [columnMean_add_left _ _ X x (fun _ _ ↦ le_trans) hφ hR])
    (fun X x y hy ↦ by rw [addChar_add_apply_of_mem_pi_principalSubgroup hK _ _ hy,
      columnMean_add_right _ _ X x hφ hy])
    (hψc.mul (continuous_columnMean _ _ hc hφ))]
  refine Eq.trans (congrArg _ (funext fun x ↦ ?_)) (AddSubgroup.quotientMean_const _ 0)
  rw [AddSubgroup.quotientMean_const_mul, quotientMean_columnMean hc hφ hcusp k, mul_zero]

/-- The functions `h ↦ c_φ ([[h, 0], [0, 1]] g)` on `GL (n + 1)`, for the last column coefficient
`c_φ` of a mirabolic invariant function `φ` on `GL (n + 2)`, are mirabolic invariant. -/
theorem isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero_mul
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : IsLeftMirabolicInvariant φ) (g : GL (Fin (n + 2)) 𝔸[K]) :
    IsLeftMirabolicInvariant fun h : GL (Fin (n + 1)) 𝔸[K] ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0 * g) := by
  intro γ ξ h
  have hsplit : leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (leftCornerGL γ ξ) * h) 0 *
      g = leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (leftCornerGL γ ξ)) 0 *
        (leftCornerGL h 0 * g) := by simp [← mul_assoc]
  beta_reduce
  rw [hsplit, lastColumnCoefficient_leftCornerGL_map_zero_mul hK hφ, lastColumnCoefficient_def]
  congr with x
  have : algebraMap K 𝔸[K] ∘ (leftCornerGL γ ξ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).row
      (Fin.last n) = Pi.single (Fin.last n) 1 := by
    ext j
    induction j using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  rw [this, single_one_dotProduct]

end Step

/-! ### The main theorem -/

/-- Sums of continuous functions with vanishing constant terms, invariant under the
upper-unitriangular matrices over `K`, have vanishing constant terms. -/
theorem HasVanishingConstantTerms.add {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : HasVanishingConstantTerms φ₁) (h₂ : HasVanishingConstantTerms φ₂)
    (hφ₁ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₁ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₁ g)
    (hφ₂ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₂ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₂ g)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) :
    HasVanishingConstantTerms (φ₁ + φ₂) := fun k g ↦ by
  have hE : Continuous fun X : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K] ↦
      (Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g :=
    ((Equiv.sumCompl (· ≤ k.castSucc)).continuous_reindexGL.comp continuous_upperBlockGL).mul
      continuous_const
  have h := AddSubgroup.quotientMean_add_of_continuous _
    (fun X _ hR ↦ apply_reindexGL_upperBlockGL_add_mul_of_mem hφ₁ k X hR g)
    (fun X _ hR ↦ apply_reindexGL_upperBlockGL_add_mul_of_mem hφ₂ k X hR g)
    (hc₁.comp hE) (hc₂.comp hE)
  simpa only [Pi.add_def, Function.comp_def, h₁ k g, h₂ k g, add_zero] using h

/-- Differences of continuous functions with vanishing constant terms, invariant under the
upper-unitriangular matrices over `K`, have vanishing constant terms. -/
theorem HasVanishingConstantTerms.sub {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : HasVanishingConstantTerms φ₁) (h₂ : HasVanishingConstantTerms φ₂)
    (hφ₁ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₁ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₁ g)
    (hφ₂ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₂ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₂ g)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) :
    HasVanishingConstantTerms (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg hφ₁ (fun γ g ↦ by rw [Pi.neg_apply, Pi.neg_apply, hφ₂]) hc₁ hc₂.neg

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
    have hcol := apply_leftCornerGL_one_map_mul hφ.upperUnitriangularGroupMap_mul
    refine eq_zero_of_lastColumnCoefficient_eq_zero hψ h1 hK hc hφ hcusp (funext fun g ↦ ?_)
    have h := ih (φ := fun h ↦ lastColumnCoefficient ψ φ (leftCornerGL h 0 * g))
      ((continuous_lastColumnCoefficient hψ hK hc hcol).comp
        ((continuous_id.leftCornerGL continuous_const).mul continuous_const))
      (isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero_mul hK hφ g)
      (hasVanishingConstantTerms_lastColumnCoefficient_leftCornerGL_zero_mul hψ hK hc
        hφ.upperUnitriangularGroupMap_mul hcusp g)
      (funext fun h ↦ by
        rw [← whittakerCoefficient_leftCornerGL_zero_mul hψ hK hc hcol, hW,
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
    (hcusp₁.sub hcusp₂ hφ₁.upperUnitriangularGroupMap_mul
      hφ₂.upperUnitriangularGroupMap_mul hc₁ hc₂)
    (by rw [whittakerCoefficient_sub hψ hc₁ hc₂, hW, sub_self])

end TauCeti.GlobalNumberFields
