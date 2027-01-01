/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.FourierExpansion
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner

/-!
# The projection of a cuspidal function to the mirabolic subgroup of a smaller `GLₘ(𝔸)`

Let `K` be a number field with adeles `𝔸`, let `ψ` be a character of `𝔸` trivial on `K`, and let
`m ≤ n`. For a function `φ` on `GLₙ(𝔸)` with last column coefficient `c_φ`
(`TauCeti.GlobalNumberFields.lastColumnCoefficient`), the function `h ↦ c_φ([[h, 0], [0, 1]])` is a
function on `GLₙ₋₁(𝔸)`. The projection `ℙ φ` of `φ` is the function on `GLₘ(𝔸)` obtained by
repeating this step `n - m` times. So it is an iterated integral over the columns `n`, `n - 1`, …,
`m + 1`, each against the inverse of `ψ` at the entry just above the diagonal.

The projection is used in the Rankin–Selberg integrals of `GLₙ × GLₘ₋₁` in place of the restriction
of `φ`. For continuous `ψ` and `φ` it is mirabolic invariant and cuspidal if `φ` is, and then its
Whittaker coefficient is the restriction of that of `φ`.

In Cogdell's lectures the projection is a single integral, over the adelic quotient of the unipotent
radical of the standard parabolic subgroup of type `(m, 1, …, 1)`, and it has the further factor
`|det h| ^ (-(n - m) / 2)`. That factor is not part of the definition here, and the comparison of
the iterated integral with the single one is not carried out in this file.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicProjection ψ k φ`: the projection to `GLₘ₊₁(𝔸)` of a function
  `φ` on `GLₘ₊ₖ₊₁(𝔸)`.

## Main results

* `TauCeti.GlobalNumberFields.continuous_mirabolicProjection`,
  `TauCeti.GlobalNumberFields.isLeftMirabolicInvariant_mirabolicProjection`,
  `TauCeti.GlobalNumberFields.hasVanishingConstantTerms_mirabolicProjection`: the projection
  preserves mirabolic invariance and, for continuous `ψ` and continuous `φ` invariant under the
  upper-unitriangular matrices `N(K)` over `K`, continuity and the vanishing of constant terms.
* `TauCeti.GlobalNumberFields.mirabolicProjection_upperUnitriangularGroupMap_mul`: the projection
  preserves invariance under `N(K)`.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_mirabolicProjection`:
  `W_{ℙ φ}(h) = W_φ(diag(h, I))`, for continuous `ψ` and continuous `φ` invariant under `N(K)`.
* `TauCeti.GlobalNumberFields.hasSum_mirabolicProjection`: the Fourier expansion of `ℙ φ` at
  `diag(g, 1)`, for cuspidal `φ`, as a sum of values of `W_φ`.
* `TauCeti.GlobalNumberFields.mirabolicProjection_smul`,
  `TauCeti.GlobalNumberFields.mirabolicProjection_add`, and the lemmas for zero, negatives and
  differences: linearity of the projection. Additivity is for continuous `ψ` and continuous
  functions invariant under `N(K)`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 5.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {m : ℕ}

/-- **The projection to the mirabolic subgroup** of a function `φ` on `GLₘ₊ₖ₊₁(𝔸)`. One step takes
the last column coefficient `c_φ` of `φ` for `ψ` and then restricts it to the function
`h ↦ c_φ(diag(h, 1))` on the general linear group of size one less. The projection is the function
on `GLₘ₊₁(𝔸)` obtained after `k` such steps. For `k = 0` it is `φ`. -/
def mirabolicProjection (ψ : AddChar 𝔸[K] Circle) :
    (k : ℕ) → (GL (Fin (m + k + 1)) 𝔸[K] → ℂ) → GL (Fin (m + 1)) 𝔸[K] → ℂ
  | 0, φ => φ
  | k + 1, φ => mirabolicProjection ψ k fun h : GL (Fin (m + k + 1)) 𝔸[K] ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0)

@[simp]
theorem mirabolicProjection_zero (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (m + 1)) 𝔸[K] → ℂ) :
    mirabolicProjection ψ 0 φ = φ :=
  (rfl)

theorem mirabolicProjection_succ (ψ : AddChar 𝔸[K] Circle) (k : ℕ)
    (φ : GL (Fin (m + k + 2)) 𝔸[K] → ℂ) :
    mirabolicProjection ψ (k + 1) φ = mirabolicProjection ψ k fun h ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0) :=
  (rfl)

/-- The projection is homogeneous. -/
@[simp]
theorem mirabolicProjection_smul (ψ : AddChar 𝔸[K] Circle) (c : ℂ) {k : ℕ}
    (φ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ) :
    mirabolicProjection ψ k (c • φ) = c • mirabolicProjection ψ k φ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mirabolicProjection_succ, mirabolicProjection_succ, ← ih]
    exact congrArg _ (funext fun h ↦ by simp [lastColumnCoefficient_smul])

/-- The projection commutes with negation. -/
@[simp]
theorem mirabolicProjection_neg (ψ : AddChar 𝔸[K] Circle) {k : ℕ}
    (φ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ) :
    mirabolicProjection (m := m) ψ k (-φ) = -mirabolicProjection ψ k φ := by
  simpa only [neg_one_smul] using mirabolicProjection_smul ψ (-1) φ

/-- The projection of the zero function is zero. -/
@[simp]
theorem mirabolicProjection_zero_fun (ψ : AddChar 𝔸[K] Circle) (k : ℕ) :
    mirabolicProjection (m := m) ψ k 0 = 0 := by
  simpa using mirabolicProjection_smul (m := m) ψ 0 (0 : GL (Fin (m + k + 1)) 𝔸[K] → ℂ)

/-- **Right translation**: projecting `x ↦ φ(x diag(a, I))` gives the right translate of the
projection of `φ` by `a`. -/
@[simp]
theorem mirabolicProjection_comp_mul_stabilizeGL (ψ : AddChar 𝔸[K] Circle) {k : ℕ}
    (φ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ) (a h : GL (Fin (m + 1)) 𝔸[K]) :
    mirabolicProjection ψ k (fun x ↦ φ (x * stabilizeGL 𝔸[K] (by omega) a)) h =
      mirabolicProjection ψ k φ (h * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mirabolicProjection_succ, mirabolicProjection_succ, ← ih]
    refine congrFun (congrArg _ (funext fun h ↦ ?_)) h
    have hmul : leftCornerGL (h * stabilizeGL 𝔸[K] (by omega) a) 0 =
        leftCornerGL h 0 * stabilizeGL 𝔸[K] (by omega : m + 1 ≤ m + k + 2) a := by
      rw [leftCornerGL_zero, leftCornerGL_zero, map_mul, stabilizeGL_stabilizeGL]
    rw [hmul]
    exact lastColumnCoefficient_comp_mul_right ψ φ _ _

variable {ψ : AddChar 𝔸[K] Circle} {k : ℕ} {φ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ}

/-- The projection of a mirabolic invariant function is mirabolic invariant. -/
theorem isLeftMirabolicInvariant_mirabolicProjection (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : IsLeftMirabolicInvariant φ) :
    IsLeftMirabolicInvariant (mirabolicProjection (m := m) ψ k φ) := by
  induction k with
  | zero => simpa using hφ
  | succ k ih =>
    rw [mirabolicProjection_succ]
    exact ih (by simpa using
      isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero_mul hK hφ 1)

/-- One step of the projection preserves invariance under `N(K)`. -/
private theorem lastColumnCoefficient_leftCornerGL_zero_upperUnitriangularGroupMap_mul
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (k + 2)) 𝔸[K] → ℂ}
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (k + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (γ : upperUnitriangularGroup (Fin (k + 1)) K) (h : GL (Fin (k + 1)) 𝔸[K]) :
    lastColumnCoefficient ψ φ
        (leftCornerGL
          ((UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ : GL (Fin (k + 1)) 𝔸[K]) * h) 0) =
      lastColumnCoefficient ψ φ (leftCornerGL h 0) := by
  simpa only [mul_one] using
    lastColumnCoefficient_leftCornerGL_upperUnitriangularGroupMap_mul_zero_mul hK hφ γ h 1

/-- For `ψ` trivial on `K`, the projection of a function invariant under `N(K)` is invariant under
`N(K)`. -/
theorem mirabolicProjection_upperUnitriangularGroupMap_mul
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (γ : upperUnitriangularGroup (Fin (m + 1)) K) (h : GL (Fin (m + 1)) 𝔸[K]) :
    mirabolicProjection ψ k φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * h) =
      mirabolicProjection ψ k φ h := by
  induction k with
  | zero => simpa using hφ γ h
  | succ k ih =>
    rw [mirabolicProjection_succ]
    exact ih (lastColumnCoefficient_leftCornerGL_zero_upperUnitriangularGroupMap_mul hK hφ)

/-- One step of the projection preserves continuity. -/
private theorem continuous_lastColumnCoefficient_leftCornerGL_zero (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (k + 2)) 𝔸[K] → ℂ}
    (hc : Continuous φ) (hφ : ∀ (γ : upperUnitriangularGroup (Fin (k + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) :
    Continuous fun h : GL (Fin (k + 1)) 𝔸[K] ↦ lastColumnCoefficient ψ φ (leftCornerGL h 0) :=
  (continuous_lastColumnCoefficient hψ hK hc
    (apply_leftCornerGL_one_map_mul hφ)).comp
      (continuous_id.leftCornerGL continuous_const)

/-- For `ψ` continuous and trivial on `K`, the projection of a continuous function invariant under
`N(K)` is continuous. -/
theorem continuous_mirabolicProjection (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) :
    Continuous (mirabolicProjection (m := m) ψ k φ) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [mirabolicProjection_succ]
    exact ih (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK hc hφ)
      (lastColumnCoefficient_leftCornerGL_zero_upperUnitriangularGroupMap_mul hK hφ)

/-- For `ψ` continuous and trivial on `K`, the projection is additive on continuous functions
invariant under `N(K)`. -/
theorem mirabolicProjection_add (hψ : Continuous ψ) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {φ₁ φ₂ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ} (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hφ₁ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ₁ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₁ g)
    (hφ₂ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ₂ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₂ g) :
    mirabolicProjection (m := m) ψ k (φ₁ + φ₂) =
      mirabolicProjection ψ k φ₁ + mirabolicProjection ψ k φ₂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [mirabolicProjection_succ]
    rw [← ih (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK h₁ hφ₁)
      (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK h₂ hφ₂)
      (lastColumnCoefficient_leftCornerGL_zero_upperUnitriangularGroupMap_mul hK hφ₁)
      (lastColumnCoefficient_leftCornerGL_zero_upperUnitriangularGroupMap_mul hK hφ₂),
      lastColumnCoefficient_add hψ hK h₁ h₂ (apply_leftCornerGL_one_map_mul hφ₁)
        (apply_leftCornerGL_one_map_mul hφ₂)]
    simp only [Pi.add_def]

/-- For `ψ` continuous and trivial on `K`, the projection of a difference of continuous functions
invariant under `N(K)` is the difference of their projections. -/
theorem mirabolicProjection_sub (hψ : Continuous ψ) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {φ₁ φ₂ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ} (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hφ₁ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ₁ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₁ g)
    (hφ₂ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ₂ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₂ g) :
    mirabolicProjection (m := m) ψ k (φ₁ - φ₂) =
      mirabolicProjection ψ k φ₁ - mirabolicProjection ψ k φ₂ := by
  rw [sub_eq_add_neg, mirabolicProjection_add hψ hK h₁ h₂.neg hφ₁
    fun γ g ↦ by rw [Pi.neg_apply, Pi.neg_apply, hφ₂], mirabolicProjection_neg, ← sub_eq_add_neg]

/-- **The projection preserves cuspidality**: let `ψ` be continuous and trivial on `K`, and let `φ`
be continuous and invariant under `N(K)`. If the constant terms of `φ` along the standard maximal
parabolic subgroups vanish, then so do those of its projection. -/
theorem hasVanishingConstantTerms_mirabolicProjection (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (hcusp : HasVanishingConstantTerms φ) :
    HasVanishingConstantTerms (mirabolicProjection (m := m) ψ k φ) := by
  induction k with
  | zero => simpa using hcusp
  | succ k ih =>
    have hstep := hasVanishingConstantTerms_lastColumnCoefficient_leftCornerGL_zero_mul hψ hK hc
      hφ hcusp 1
    simp only [mul_one] at hstep
    rw [mirabolicProjection_succ]
    exact ih (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK hc hφ)
      (lastColumnCoefficient_leftCornerGL_zero_upperUnitriangularGroupMap_mul hK hφ) hstep

/-- **The Whittaker coefficient of the projection.** Let `ψ` be continuous and trivial on `K`, and
let `φ` be continuous and invariant under `N(K)`. The Whittaker coefficient of the projection of `φ`
at `h` is that of `φ` at `diag(h, I)`. -/
theorem whittakerCoefficient_mirabolicProjection (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (m + k + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (h : GL (Fin (m + 1)) 𝔸[K]) :
    whittakerCoefficient ψ (mirabolicProjection ψ k φ) h =
      whittakerCoefficient ψ φ (stabilizeGL 𝔸[K] (by omega) h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mirabolicProjection_succ]
    have hstep := whittakerCoefficient_leftCornerGL_zero_mul hψ hK hc
      (apply_leftCornerGL_one_map_mul hφ)
      (stabilizeGL 𝔸[K] (by omega : m + 1 ≤ m + k + 1) h) 1
    simp only [mul_one] at hstep
    rw [leftCornerGL_zero, stabilizeGL_stabilizeGL] at hstep
    exact (ih (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK hc hφ)
      (lastColumnCoefficient_leftCornerGL_zero_upperUnitriangularGroupMap_mul hK hφ)).trans
        hstep.symm

/-- **The Fourier expansion of the projection.** Let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`, and let `φ` be continuous and mirabolic invariant, with vanishing constant terms
along the standard maximal parabolic subgroups. Let `σ` choose a representative in `GLₘ(K)` of every
coset in `Nₘ(K) \ GLₘ(K)`. For `g ∈ GLₘ(𝔸)`, if the series `∑_q W_φ(diag(σ q g, I))` converges
absolutely, then its sum is the value of the projection of `φ` at `diag(g, 1)`. -/
theorem hasSum_mirabolicProjection (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    {σ : UpperUnitriangularQuotient (Fin m) K → GL (Fin m) K} (hσ : ∀ q, Quotient.mk _ (σ q) = q)
    (g : GL (Fin m) 𝔸[K]) (hsum : Summable fun q ↦ whittakerCoefficient ψ φ
      (stabilizeGL 𝔸[K] (by omega) (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ q) * g))) :
    HasSum (fun q ↦ whittakerCoefficient ψ φ
      (stabilizeGL 𝔸[K] (by omega) (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ q) * g)))
      (mirabolicProjection ψ k φ (leftCornerGL g 0)) := by
  have hN := hφ.upperUnitriangularGroupMap_mul
  have hW (q : UpperUnitriangularQuotient (Fin m) K) :
      whittakerCoefficient ψ (mirabolicProjection (m := m) ψ k φ)
        (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ q)) 0 * leftCornerGL g 0) =
      whittakerCoefficient ψ φ
        (stabilizeGL 𝔸[K] (by omega) (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ q) * g)) := by
    rw [whittakerCoefficient_mirabolicProjection hψ hK hc hN, leftCornerGL_zero, leftCornerGL_zero,
      ← map_mul, stabilizeGL_stabilizeGL]
  simp only [← hW] at hsum ⊢
  exact hasSum_whittakerCoefficient hψ h1 hK (continuous_mirabolicProjection hψ hK hc hN)
    (isLeftMirabolicInvariant_mirabolicProjection hK hφ)
    (hasVanishingConstantTerms_mirabolicProjection hψ hK hc hN hcusp) hσ _ hsum

end TauCeti.GlobalNumberFields
