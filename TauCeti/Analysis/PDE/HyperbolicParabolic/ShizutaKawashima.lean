/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.PDE.EllipticSystem.Legendre
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Symbol
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.PDE.HyperbolicParabolic.Compensator
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# The Shizuta–Kawashima condition

Consider the constant-coefficient hyperbolic–parabolic system
`A₀ ∂ₜw + ∑ⱼ Aʲ ∂ⱼw = ∑ⱼₗ Bʲˡ ∂ⱼ∂ₗw` with `A₀` symmetric positive definite, `Aʲ` symmetric and
`B(σ) = ∑ⱼₗ σⱼ σₗ Bʲˡ` symmetric positive semidefinite, and put `A(σ) = ∑ⱼ σⱼ Aʲ`. The parabolic
part dissipates only the components of `w` outside the kernel of `B(σ)`. The *Shizuta–Kawashima
condition* `TauCeti.ShizutaKawashimaCondition` asks that no eigenvector of `A₀⁻¹ A(σ)`, for `σ ≠ 0`,
lie in the kernel of `B(σ)`, so that no plane wave escapes the dissipation.

The matrices `Bʲˡ` are given as one coefficient tensor `B : Matrix (m × ι) (m × ι) ℝ` with entries
`B (a, j) (b, l) = (Bʲˡ)ₐᵦ`, and `B(σ)` is its symbol `Matrix.systemSymbol`.

The main result `TauCeti.shizutaKawashimaCondition_tfae` states that the following are equivalent:

* the Shizuta–Kawashima condition;
* the existence of a compensating symbol (`TauCeti.IsCompensatingSymbol`): a map `K` on the unit
  sphere, smooth and odd, with `K(σ) A₀` skew-symmetric and `½ (K(σ) A(σ) + (K(σ) A(σ))ᵀ) + B(σ)`
  positive definite;
* the existence of `c > 0` such that every eigenvalue `ν` of the Fourier symbol
  `-A₀⁻¹ (i A(ξ) + B(ξ))` of the system satisfies `Re ν ≤ -c ‖ξ‖² / (1 + ‖ξ‖²)`.

The last statement is the spectral form of the decay of solutions: small frequencies decay like
those of the heat equation, and large ones at a uniform exponential rate.

## References

* Y. Shizuta, S. Kawashima, *Systems of equations of hyperbolic–parabolic type with applications to
  the discrete Boltzmann equation*, Hokkaido Math. J. 14 (1985), 249–275.
-/

public section

open Matrix Module.End Set
open scoped ContDiff Topology

namespace TauCeti

variable {ι m : Type*} [Fintype ι]

section Symbols

/-- The symbol `A(σ) = ∑ⱼ σⱼ Aʲ` of the first-order part `∑ⱼ Aʲ ∂ⱼ` of a system. -/
noncomputable def advectionSymbol (A : ι → Matrix m m ℝ) (σ : EuclideanSpace ℝ ι) :
    Matrix m m ℝ :=
  ∑ j, σ j • A j

/-- The defining formula of the advection symbol. -/
theorem advectionSymbol_def (A : ι → Matrix m m ℝ) (σ : EuclideanSpace ℝ ι) :
    advectionSymbol A σ = ∑ j, σ j • A j := by
  rw [advectionSymbol]

/-- The spacetime symbol `ζ₀ A₀ + ∑ⱼ ζⱼ Aʲ` of the first-order operator `A₀ ∂ₜ + ∑ⱼ Aʲ ∂ⱼ` is
`ζ₀ A₀` plus the advection symbol at the spatial part of the covector. -/
theorem firstOrderSymbol_eq_add_advectionSymbol [DecidableEq ι] (A₀ : Matrix m m ℝ)
    (A : ι → Matrix m m ℝ) (ζ : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    firstOrderSymbol A₀ A ζ = ζ (1, 0) • A₀ +
      advectionSymbol A (WithLp.toLp 2 fun j ↦ ζ (0, EuclideanSpace.single j 1)) := by
  rw [firstOrderSymbol_def, advectionSymbol_def]

/-- The advection symbol is homogeneous of degree one. -/
@[simp]
theorem advectionSymbol_smul (A : ι → Matrix m m ℝ) (r : ℝ) (σ : EuclideanSpace ℝ ι) :
    advectionSymbol A (r • σ) = r • advectionSymbol A σ := by
  simp [advectionSymbol, Finset.smul_sum, smul_smul]

/-- The advection symbol is odd. -/
@[simp]
theorem advectionSymbol_neg (A : ι → Matrix m m ℝ) (σ : EuclideanSpace ℝ ι) :
    advectionSymbol A (-σ) = -advectionSymbol A σ := by
  simpa using advectionSymbol_smul A (-1) σ

/-- The advection symbol is continuous in the covector. -/
@[fun_prop]
theorem continuous_advectionSymbol (A : ι → Matrix m m ℝ) : Continuous (advectionSymbol A) := by
  unfold advectionSymbol
  fun_prop

/-- The advection symbol of symmetric matrices is symmetric. -/
theorem isSymm_advectionSymbol {A : ι → Matrix m m ℝ} (hA : ∀ j, (A j).IsSymm)
    (σ : EuclideanSpace ℝ ι) : (advectionSymbol A σ).IsSymm := by
  simp only [Matrix.IsSymm, advectionSymbol, transpose_sum, transpose_smul, (hA _).eq]

variable [Fintype m] [DecidableEq m]

/-- The Fourier symbol `-A₀⁻¹ (i A(ξ) + B(ξ))` of the system
`A₀ ∂ₜw + ∑ⱼ Aʲ ∂ⱼw = ∑ⱼₗ Bʲˡ ∂ⱼ∂ₗw`: a plane wave `exp (i ξ · x + ν t) z` solves the system when
`z` is an eigenvector of this matrix for `ν`. -/
noncomputable def hyperbolicParabolicSymbol (A₀ : Matrix m m ℝ) (A : ι → Matrix m m ℝ)
    (B : Matrix (m × ι) (m × ι) ℝ) (ξ : EuclideanSpace ℝ ι) : Matrix m m ℂ :=
  -((A₀.map (↑))⁻¹ * (Complex.I • (advectionSymbol A ξ).map (↑) + (systemSymbol B ξ.ofLp).map (↑)))

/-- The defining formula of the Fourier symbol of a hyperbolic–parabolic system. -/
theorem hyperbolicParabolicSymbol_def (A₀ : Matrix m m ℝ) (A : ι → Matrix m m ℝ)
    (B : Matrix (m × ι) (m × ι) ℝ) (ξ : EuclideanSpace ℝ ι) :
    hyperbolicParabolicSymbol A₀ A B ξ = -((A₀.map (↑))⁻¹ *
      (Complex.I • (advectionSymbol A ξ).map (↑) + (systemSymbol B ξ.ofLp).map (↑))) := by
  rw [hyperbolicParabolicSymbol]

/-- The eigenvalues `ν` of the Fourier symbol of a hyperbolic–parabolic system with invertible `A₀`
are those for which `ν A₀ z + i A(ξ) z + B(ξ) z = 0` has a solution `z ≠ 0`. -/
theorem hasEigenvalue_hyperbolicParabolicSymbol_iff {A₀ : Matrix m m ℝ} (hA₀ : IsUnit A₀)
    (A : ι → Matrix m m ℝ) (B : Matrix (m × ι) (m × ι) ℝ) (ξ : EuclideanSpace ℝ ι) {ν : ℂ} :
    HasEigenvalue (hyperbolicParabolicSymbol A₀ A B ξ).mulVecLin ν ↔
      ∃ z : m → ℂ, z ≠ 0 ∧ ν • A₀.map (↑) *ᵥ z + Complex.I • (advectionSymbol A ξ).map (↑) *ᵥ z +
        (systemSymbol B ξ.ofLp).map (↑) *ᵥ z = 0 := by
  have hdet : IsUnit (A₀.map ((↑) : ℝ → ℂ)).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_map_ofReal_iff.2 hA₀)
  have hinj : Function.Injective (A₀.map ((↑) : ℝ → ℂ) *ᵥ ·) :=
    mulVec_injective_of_isUnit (isUnit_map_ofReal_iff.2 hA₀)
  have key (z : m → ℂ) : (hyperbolicParabolicSymbol A₀ A B ξ).mulVecLin z = ν • z ↔
      ν • A₀.map (↑) *ᵥ z + Complex.I • (advectionSymbol A ξ).map (↑) *ᵥ z +
        (systemSymbol B ξ.ofLp).map (↑) *ᵥ z = 0 := by
    rw [← hinj.eq_iff, mulVecLin_apply, hyperbolicParabolicSymbol]
    simp only [neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet,
      Matrix.one_mul, mulVec_smul, add_mulVec, smul_mulVec]
    rw [add_assoc, neg_eq_iff_add_eq_zero, add_comm]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h.exists_hasEigenvector
    exact ⟨z, hz.2, (key z).1 hz.apply_eq_smul⟩
  · rintro ⟨z, hz, h⟩
    exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 ((key z).2 h), hz⟩

end Symbols

variable [Fintype m]

/-- The **Shizuta–Kawashima condition** for the system `A₀ ∂ₜw + ∑ⱼ Aʲ ∂ⱼw = ∑ⱼₗ Bʲˡ ∂ⱼ∂ₗw`: for
`σ ≠ 0`, no nonzero vector `φ` in the kernel of `B(σ)` satisfies `A(σ) φ = μ A₀ φ` for a real `μ`.
For positive definite `A₀` this says that no eigenvector of `A₀⁻¹ A(σ)` lies in the kernel of `B(σ)`
(`TauCeti.shizutaKawashimaCondition_iff_hasEigenvector`). -/
def ShizutaKawashimaCondition (A₀ : Matrix m m ℝ) (A : ι → Matrix m m ℝ)
    (B : Matrix (m × ι) (m × ι) ℝ) : Prop :=
  ∀ σ : EuclideanSpace ℝ ι, σ ≠ 0 → ∀ φ : m → ℝ, φ ≠ 0 → systemSymbol B σ.ofLp *ᵥ φ = 0 →
    ∀ μ : ℝ, advectionSymbol A σ *ᵥ φ ≠ μ • A₀ *ᵥ φ

/-- A **compensating symbol** for the system `A₀ ∂ₜw + ∑ⱼ Aʲ ∂ⱼw = ∑ⱼₗ Bʲˡ ∂ⱼ∂ₗw`: a smooth odd map
`K` from the unit sphere to the matrices such that `K(σ) A₀` is skew-symmetric and
`½ (K(σ) A(σ) + (K(σ) A(σ))ᵀ) + B(σ)` is positive definite. The map is given by its extension to
all frequencies that is homogeneous of degree zero, which is smooth away from the origin exactly
when the map on the sphere is smooth. -/
structure IsCompensatingSymbol (A₀ : Matrix m m ℝ) (A : ι → Matrix m m ℝ)
    (B : Matrix (m × ι) (m × ι) ℝ) (K : EuclideanSpace ℝ ι → Matrix m m ℝ) : Prop where
  /-- The entries of `K` are smooth away from the origin. -/
  contDiffOn (i j : m) : ContDiffOn ℝ ∞ (fun σ ↦ K σ i j) {0}ᶜ
  /-- `K` is homogeneous of degree zero. -/
  map_smul {r : ℝ} (hr : 0 < r) (σ : EuclideanSpace ℝ ι) : K (r • σ) = K σ
  /-- `K` is odd. -/
  map_neg (σ : EuclideanSpace ℝ ι) : K (-σ) = -K σ
  /-- `K(σ) A₀` is skew-symmetric. -/
  transpose_mul (σ : EuclideanSpace ℝ ι) : (K σ * A₀)ᵀ = -(K σ * A₀)
  /-- On the unit sphere, the symmetric part of `K(σ) A(σ)` compensates the kernel of `B(σ)`. -/
  posDef {σ : EuclideanSpace ℝ ι} (hσ : ‖σ‖ = 1) :
    ((1 / 2 : ℝ) • (K σ * advectionSymbol A σ + (K σ * advectionSymbol A σ)ᵀ) +
      systemSymbol B σ.ofLp).PosDef

variable {A₀ : Matrix m m ℝ} {A : ι → Matrix m m ℝ} {B : Matrix (m × ι) (m × ι) ℝ}

/-- The defining property of the Shizuta–Kawashima condition. -/
theorem shizutaKawashimaCondition_iff : ShizutaKawashimaCondition A₀ A B ↔
    ∀ σ : EuclideanSpace ℝ ι, σ ≠ 0 → ∀ φ : m → ℝ, φ ≠ 0 → systemSymbol B σ.ofLp *ᵥ φ = 0 →
      ∀ μ : ℝ, advectionSymbol A σ *ᵥ φ ≠ μ • A₀ *ᵥ φ :=
  Iff.rfl

/-- The Shizuta–Kawashima condition need only be checked on the unit sphere. -/
theorem shizutaKawashimaCondition_iff_forall_norm_eq_one : ShizutaKawashimaCondition A₀ A B ↔
    ∀ σ : EuclideanSpace ℝ ι, ‖σ‖ = 1 → ∀ φ : m → ℝ, φ ≠ 0 → systemSymbol B σ.ofLp *ᵥ φ = 0 →
      ∀ μ : ℝ, advectionSymbol A σ *ᵥ φ ≠ μ • A₀ *ᵥ φ := by
  refine ⟨fun h σ hσ ↦ h σ (norm_ne_zero_iff.1 (hσ ▸ one_ne_zero)), fun h σ hσ φ hφ hB μ hA ↦ ?_⟩
  refine h (‖σ‖⁻¹ • σ) (norm_smul_inv_norm (𝕜 := ℝ) hσ) φ hφ ?_ (‖σ‖⁻¹ * μ) ?_
  · rw [WithLp.ofLp_smul, systemSymbol_smul_right, smul_mulVec, hB, smul_zero]
  · rw [advectionSymbol_smul, smul_mulVec, hA, smul_smul]

/-- For invertible `A₀`, the Shizuta–Kawashima condition says that no eigenvector of `A₀⁻¹ A(σ)`,
`σ ≠ 0`, lies in the kernel of `B(σ)`. -/
theorem shizutaKawashimaCondition_iff_hasEigenvector [DecidableEq m] (hA₀ : IsUnit A₀) :
    ShizutaKawashimaCondition A₀ A B ↔ ∀ σ : EuclideanSpace ℝ ι, σ ≠ 0 → ∀ (μ : ℝ) (φ : m → ℝ),
      HasEigenvector (A₀⁻¹ * advectionSymbol A σ).mulVecLin μ φ →
        systemSymbol B σ.ofLp *ᵥ φ ≠ 0 := by
  have hdet : IsUnit A₀.det := (isUnit_iff_isUnit_det _).1 hA₀
  have key (σ : EuclideanSpace ℝ ι) (μ : ℝ) (φ : m → ℝ) :
      (A₀⁻¹ * advectionSymbol A σ).mulVecLin φ = μ • φ ↔
        advectionSymbol A σ *ᵥ φ = μ • A₀ *ᵥ φ := by
    rw [← (mulVec_injective_of_isUnit hA₀).eq_iff, mulVecLin_apply, mulVec_mulVec,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul, mulVec_smul]
  refine ⟨fun h σ hσ μ φ hφ hB ↦ h σ hσ φ hφ.2 hB μ ((key σ μ φ).1 hφ.apply_eq_smul),
    fun h σ hσ φ hφ hB μ hA ↦ h σ hσ μ φ ⟨mem_eigenspace_iff.2 ((key σ μ φ).2 hA), hφ⟩ hB⟩

section Existence

open scoped Matrix.Norms.Elementwise

/-- The compensating matrices at a covector `σ` of the unit sphere, and all matrices at other
covectors. -/
private def compensatingSet (A₀ : Matrix m m ℝ) (A : ι → Matrix m m ℝ)
    (B : Matrix (m × ι) (m × ι) ℝ) (σ : EuclideanSpace ℝ ι) : Set (Matrix m m ℝ) :=
  {K | ‖σ‖ = 1 → (K * A₀)ᵀ = -(K * A₀) ∧
    ((1 / 2 : ℝ) • (K * advectionSymbol A σ + (K * advectionSymbol A σ)ᵀ) +
      systemSymbol B σ.ofLp).PosDef}

private theorem convex_compensatingSet (σ : EuclideanSpace ℝ ι) :
    Convex ℝ (compensatingSet A₀ A B σ) := by
  intro K hK L hL a b ha hb hab hσ
  refine ⟨?_, ?_⟩
  · simp only [Matrix.add_mul, Matrix.smul_mul, transpose_add, transpose_smul, (hK hσ).1,
      (hL hσ).1, smul_neg, neg_add]
  · have h : PosDef _ := convex_setOfPred_posDef (𝕜 := ℝ) (hK hσ).2 (hL hσ).2 ha hb hab
    convert h using 1
    have hB : systemSymbol B σ.ofLp = a • systemSymbol B σ.ofLp + b • systemSymbol B σ.ofLp := by
      rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hB]
    simp only [Matrix.add_mul, Matrix.smul_mul, transpose_add, transpose_smul]
    module

/-- Near every covector there is a matrix that is compensating for all nearby covectors. -/
private theorem ShizutaKawashimaCondition.exists_eventually_mem_compensatingSet
    (h : ShizutaKawashimaCondition A₀ A B) (hA₀ : A₀.PosDef) (hA : ∀ j, (A j).IsSymm)
    (hB : ∀ σ, (systemSymbol B σ).PosSemidef) (σ : EuclideanSpace ℝ ι) :
    ∃ K, ∀ᶠ τ in 𝓝 σ, K ∈ compensatingSet A₀ A B τ := by
  by_cases hσ : ‖σ‖ = 1
  · obtain ⟨K, hK₀, hK⟩ := hA₀.exists_compensatingMatrix (isSymm_advectionSymbol hA σ) (hB σ.ofLp)
      (h σ (norm_ne_zero_iff.1 (hσ ▸ one_ne_zero)))
    have hsa (τ : EuclideanSpace ℝ ι) : (1 / 2 : ℝ) • (K * advectionSymbol A τ +
        (K * advectionSymbol A τ)ᵀ) + systemSymbol B τ.ofLp ∈ selfAdjoint (Matrix m m ℝ) := by
      rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        transpose_add, transpose_smul, transpose_add, transpose_transpose,
        (hB τ.ofLp).isHermitian.isSymm.eq, add_comm (K * advectionSymbol A τ)ᵀ]
    have hcont : Continuous fun τ ↦ (⟨_, hsa τ⟩ : selfAdjoint (Matrix m m ℝ)) := by
      refine Continuous.subtype_mk ?_ hsa
      fun_prop
    refine ⟨K, ?_⟩
    filter_upwards [(isOpen_setOfPred_posDef_selfAdjoint.preimage hcont).mem_nhds hK]
      with τ hτ _ using ⟨hK₀, hτ⟩
  · exact ⟨0, (continuous_norm.continuousAt.eventually_ne hσ).mono fun τ hτ hτ' ↦ absurd hτ' hτ⟩

/-- **Existence of a compensating symbol** under the Shizuta–Kawashima condition. -/
theorem ShizutaKawashimaCondition.exists_isCompensatingSymbol
    (h : ShizutaKawashimaCondition A₀ A B) (hA₀ : A₀.PosDef) (hA : ∀ j, (A j).IsSymm)
    (hB : ∀ σ, (systemSymbol B σ).PosSemidef) : ∃ K, IsCompensatingSymbol A₀ A B K := by
  obtain ⟨L, hL⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ ι)) (t := compensatingSet A₀ A B)
    convex_compensatingSet (h.exists_eventually_mem_compensatingSet hA₀ hA hB)
  have hLs : ContDiff ℝ ∞ L := L.contMDiff.contDiff
  have hnorm {σ : EuclideanSpace ℝ ι} (hσ : σ ≠ 0) : ‖‖σ‖⁻¹ • σ‖ = 1 :=
    norm_smul_inv_norm (𝕜 := ℝ) hσ
  -- Make the smooth selection odd and homogeneous of degree zero.
  refine ⟨fun σ ↦ (1 / 2 : ℝ) • (L (‖σ‖⁻¹ • σ) - L (-(‖σ‖⁻¹ • σ))), fun i j ↦ ?_, fun hr σ ↦ ?_,
    fun σ ↦ ?_, fun σ ↦ ?_, fun {σ} hσ ↦ ?_⟩
  · have hdir : ContDiffOn ℝ ∞ (fun σ : EuclideanSpace ℝ ι ↦ ‖σ‖⁻¹ • σ) {0}ᶜ := fun σ hσ ↦
      (((contDiffAt_norm ℝ hσ).inv (norm_ne_zero_iff.2 hσ)).smul contDiffAt_id).contDiffWithinAt
    have hK : ContDiffOn ℝ ∞ (fun σ : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) • (L (‖σ‖⁻¹ • σ) - L (-(‖σ‖⁻¹ • σ)))) {0}ᶜ :=
      ((hLs.comp_contDiffOn hdir).sub (hLs.comp_contDiffOn hdir.neg)).const_smul _
    exact contDiffOn_pi.1 (contDiffOn_pi.1 hK i) j
  · simp only [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv]
    rw [mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
  · simp only [norm_neg, neg_neg, ← smul_neg, neg_sub]
  · rcases eq_or_ne σ 0 with rfl | hσ
    · simp
    · have h₁ := (hL (‖σ‖⁻¹ • σ) (hnorm hσ)).1
      have h₂ := (hL (-(‖σ‖⁻¹ • σ)) (by rw [norm_neg, hnorm hσ])).1
      simp only [Matrix.smul_mul, Matrix.sub_mul, transpose_smul, transpose_sub, h₁, h₂]
      module
  · have h : PosDef _ := convex_setOfPred_posDef (𝕜 := ℝ) (hL σ hσ).2
      (hL (-σ) (by rwa [norm_neg])).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert h using 1
    simp only [hσ, inv_one, one_smul, advectionSymbol_neg, WithLp.ofLp_neg,
      systemSymbol_neg_right, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_neg, transpose_smul,
      transpose_sub, transpose_neg]
    module

end Existence

section Decay

/-- The energy identity of an eigenvector `x + i y` for the eigenvalue `p + i q`: the real part of
the eigenvalue comes from the dissipation. -/
private theorem mul_dotProduct_eq_neg {A₀ A B : Matrix m m ℝ} (hA₀ : A₀.IsSymm) (hA : A.IsSymm)
    {x y : m → ℝ} {p q r : ℝ}
    (hx : A₀ *ᵥ (p • x - q • y) - r • A *ᵥ y + r ^ 2 • B *ᵥ x = 0)
    (hy : A₀ *ᵥ (p • y + q • x) + r • A *ᵥ x + r ^ 2 • B *ᵥ y = 0) :
    p * (x ⬝ᵥ A₀ *ᵥ x + y ⬝ᵥ A₀ *ᵥ y) = -(r ^ 2 * (x ⬝ᵥ B *ᵥ x + y ⬝ᵥ B *ᵥ y)) := by
  have h₁ := congrArg (x ⬝ᵥ ·) hx
  have h₂ := congrArg (y ⬝ᵥ ·) hy
  have h₃ : y ⬝ᵥ A₀ *ᵥ x = x ⬝ᵥ A₀ *ᵥ y := by
    rw [← dotProduct_transpose_mulVec, hA₀.eq, dotProduct_comm]
  have h₄ : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    rw [← dotProduct_transpose_mulVec, hA.eq, dotProduct_comm]
  simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_zero] at h₁ h₂
  linear_combination h₁ + h₂ - q * h₃ - r * h₄

/-- The compensated identity of an eigenvector `x + i y` for the eigenvalue `p + i q`. -/
private theorem mul_dotProduct_add_eq_zero {A₀ A B K : Matrix m m ℝ}
    (hK : (K * A₀)ᵀ = -(K * A₀)) {x y : m → ℝ} {p q r : ℝ}
    (hx : A₀ *ᵥ (p • x - q • y) - r • A *ᵥ y + r ^ 2 • B *ᵥ x = 0)
    (hy : A₀ *ᵥ (p • y + q • x) + r • A *ᵥ x + r ^ 2 • B *ᵥ y = 0) :
    p * (x ⬝ᵥ (K * A₀) *ᵥ y - y ⬝ᵥ (K * A₀) *ᵥ x) +
      r * (x ⬝ᵥ (K * A) *ᵥ x + y ⬝ᵥ (K * A) *ᵥ y) +
      r ^ 2 * (Kᵀ *ᵥ x ⬝ᵥ B *ᵥ y - Kᵀ *ᵥ y ⬝ᵥ B *ᵥ x) = 0 := by
  have hskew (u : m → ℝ) : u ⬝ᵥ (K * A₀) *ᵥ u = 0 := by
    have h := dotProduct_transpose_mulVec (K * A₀) u u
    rw [hK, neg_mulVec, dotProduct_neg] at h
    linarith
  have hKB (u v : m → ℝ) : Kᵀ *ᵥ u ⬝ᵥ B *ᵥ v = u ⬝ᵥ (K * B) *ᵥ v := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  have h₁ := congrArg (fun v ↦ y ⬝ᵥ K *ᵥ v) hx
  have h₂ := congrArg (fun v ↦ x ⬝ᵥ K *ᵥ v) hy
  simp only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, mulVec_zero, dotProduct_zero] at h₁ h₂
  rw [hKB, hKB]
  linear_combination h₂ - h₁ - q * hskew x - q * hskew y

/-- Young's inequality for the form of a positive semidefinite matrix. -/
private theorem two_mul_dotProduct_le {B : Matrix m m ℝ} (hB : B.PosSemidef) (u v : m → ℝ)
    (t r : ℝ) :
    -(2 * t * r * (u ⬝ᵥ B *ᵥ v)) ≤ t ^ 2 * (u ⬝ᵥ B *ᵥ u) + r ^ 2 * (v ⬝ᵥ B *ᵥ v) := by
  have h := hB.dotProduct_mulVec_nonneg (t • u + r • v)
  have hs : v ⬝ᵥ B *ᵥ u = u ⬝ᵥ B *ᵥ v := by
    rw [← dotProduct_transpose_mulVec, hB.isHermitian.isSymm.eq, dotProduct_comm]
  simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at h
  linarith

/-- The bilinear form of a matrix is bounded by the squared lengths. -/
private theorem dotProduct_mulVec_sub_le {T : Matrix m m ℝ} {κ : ℝ}
    (hT : ∀ v : m → ℝ, v ⬝ᵥ (Tᵀ * T) *ᵥ v ≤ κ * (v ⬝ᵥ v)) (x y : m → ℝ) :
    x ⬝ᵥ T *ᵥ y - y ⬝ᵥ T *ᵥ x ≤ (1 + κ) / 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have hsq (v : m → ℝ) : T *ᵥ v ⬝ᵥ T *ᵥ v ≤ κ * (v ⬝ᵥ v) := by
    refine (hT v).trans_eq' ?_
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  have h₁ := dotProduct_self_star_nonneg (x - T *ᵥ y)
  have h₂ := dotProduct_self_star_nonneg (y + T *ᵥ x)
  simp only [star_trivial, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm (T *ᵥ y) x, dotProduct_comm (T *ᵥ x) y] at h₁ h₂
  linarith [hsq x, hsq y]

/-- The real and imaginary parts of the eigenvector equation of the Fourier symbol. -/
private theorem mulVec_re_im_eq_zero {A₀ A B : Matrix m m ℝ} {z : m → ℂ} {ν : ℂ}
    (h : ν • A₀.map (↑) *ᵥ z + Complex.I • A.map (↑) *ᵥ z + B.map (↑) *ᵥ z = 0) :
    A₀ *ᵥ (ν.re • (fun i ↦ (z i).re) - ν.im • fun i ↦ (z i).im) - A *ᵥ (fun i ↦ (z i).im) +
        B *ᵥ (fun i ↦ (z i).re) = 0 ∧
      A₀ *ᵥ (ν.re • (fun i ↦ (z i).im) + ν.im • fun i ↦ (z i).re) + A *ᵥ (fun i ↦ (z i).re) +
        B *ᵥ (fun i ↦ (z i).im) = 0 := by
  constructor
  · ext i
    have := congrArg Complex.re (congrFun h i)
    simp only [mulVec_sub, mulVec_smul, mulVec_re, mulVec_im]
    simpa [sub_eq_add_neg] using this
  · ext i
    simpa [mulVec_add, mulVec_smul, mulVec_re, mulVec_im] using congrArg Complex.im (congrFun h i)

/-- The eigenvalues of the Fourier symbol have nonpositive real part. -/
private theorem re_nonpos_of_mulVec_eq_zero {A₀ A B : Matrix m m ℝ} (hA₀ : A₀.PosDef)
    (hA : A.IsSymm) (hB : B.PosSemidef) {x y : m → ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) {p q : ℝ}
    (hx : A₀ *ᵥ (p • x - q • y) - A *ᵥ y + B *ᵥ x = 0)
    (hy : A₀ *ᵥ (p • y + q • x) + A *ᵥ x + B *ᵥ y = 0) : p ≤ 0 := by
  have h := mul_dotProduct_eq_neg hA₀.isHermitian.isSymm hA (r := 1) (by simpa using hx)
    (by simpa using hy)
  have hx0 := hA₀.posSemidef.dotProduct_mulVec_nonneg x
  have hy0 := hA₀.posSemidef.dotProduct_mulVec_nonneg y
  have hBx := hB.dotProduct_mulVec_nonneg x
  have hBy := hB.dotProduct_mulVec_nonneg y
  rw [star_trivial] at hx0 hy0 hBx hBy
  have ha : 0 < x ⬝ᵥ A₀ *ᵥ x + y ⬝ᵥ A₀ *ᵥ y := by
    rcases hxy with h | h
    · exact add_pos_of_pos_of_nonneg (by simpa using hA₀.dotProduct_mulVec_pos h) hy0
    · exact add_pos_of_nonneg_of_pos hx0 (by simpa using hA₀.dotProduct_mulVec_pos h)
  exact nonpos_of_mul_nonpos_left (by linarith) ha

/-- The estimate of the decay rate `P = -Re ν` by the frequency `r`, from the energy identity `h₁`
and the compensated identity `h₂`. -/
private theorem mul_sq_le_mul_of_energy {P a b s κ χ n r c₀ a₁ k k₂ τ : ℝ} (hP : 0 ≤ P)
    (hn : 0 < n) (hr : 0 ≤ r) (hτ : 0 < τ) (ha : a ≤ a₁ * n) (h₁ : P * a = r ^ 2 * b)
    (h₂ : r * κ = P * s - r ^ 2 * χ) (hs : s ≤ k * n) (hκ : c₀ * n ≤ κ + b)
    (hχ : -(2 * τ * r * χ) ≤ τ ^ 2 * (k₂ * n) + r ^ 2 * b) (hτk : τ * k₂ ≤ c₀) :
    c₀ * τ * r ^ 2 ≤ P * (2 * τ * r * k + r ^ 2 * a₁ + 2 * τ * a₁) := by
  refine le_of_mul_le_mul_right ?_ hn
  have e₁ := mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ 2 * τ * r ^ 2)
  have e₂ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * τ * r * P)
  have e₃ := mul_le_mul_of_nonneg_left hχ (sq_nonneg r)
  have e₄ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ P * (r ^ 2 + 2 * τ))
  have e₅ := mul_le_mul_of_nonneg_left hτk (by positivity : 0 ≤ τ * r ^ 2 * n)
  linear_combination e₁ + e₂ + e₃ + e₄ + e₅ + 2 * τ * r * h₂ - (r ^ 2 + 2 * τ) * h₁

/-- The decay rate of an eigenvector `x + i y` in the direction of a compensated symbol, from the
constants `a₁`, `κ`, `k₂`, `c₀` that control the forms involved. -/
private theorem mul_sq_le_neg_mul_of_mulVec_eq_zero {A₀ A B K : Matrix m m ℝ} (hA₀ : A₀.PosDef)
    (hA : A.IsSymm) (hB : B.PosSemidef) (hK : (K * A₀)ᵀ = -(K * A₀)) {a₁ κ k₂ c₀ τ : ℝ}
    (hA₁ : ∀ v : m → ℝ, v ⬝ᵥ A₀ *ᵥ v ≤ a₁ * (v ⬝ᵥ v))
    (hT : ∀ v : m → ℝ, v ⬝ᵥ ((K * A₀)ᵀ * (K * A₀)) *ᵥ v ≤ κ * (v ⬝ᵥ v))
    (hKB : ∀ v : m → ℝ, v ⬝ᵥ (K * B * Kᵀ) *ᵥ v ≤ k₂ * (v ⬝ᵥ v))
    (hc : ∀ v : m → ℝ,
      c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((1 / 2 : ℝ) • (K * A + (K * A)ᵀ) + B) *ᵥ v)
    (hτ : 0 < τ) (hτk : τ * k₂ ≤ c₀) {x y : m → ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) {p q r : ℝ}
    (hp : p ≤ 0) (hr : 0 ≤ r) (hx : A₀ *ᵥ (p • x - q • y) - r • A *ᵥ y + r ^ 2 • B *ᵥ x = 0)
    (hy : A₀ *ᵥ (p • y + q • x) + r • A *ᵥ x + r ^ 2 • B *ᵥ y = 0) :
    c₀ * τ * r ^ 2 ≤ -p * (2 * τ * r * ((1 + κ) / 2) + r ^ 2 * a₁ + 2 * τ * a₁) := by
  have hn : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    have hx0 : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
    have hy0 : 0 ≤ y ⬝ᵥ y := by simpa using dotProduct_self_star_nonneg y
    rcases hxy with h | h
    · exact add_pos_of_pos_of_nonneg (hx0.lt_of_ne' (by simpa using h)) hy0
    · exact add_pos_of_nonneg_of_pos hx0 (hy0.lt_of_ne' (by simpa using h))
  have hKB' (v : m → ℝ) : Kᵀ *ᵥ v ⬝ᵥ B *ᵥ (Kᵀ *ᵥ v) ≤ k₂ * (v ⬝ᵥ v) := by
    refine (hKB v).trans_eq' ?_
    rw [mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hc' (v : m → ℝ) : c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K * A) *ᵥ v + v ⬝ᵥ B *ᵥ v := by
    have h := hc v
    rw [add_mulVec, smul_mulVec, add_mulVec, dotProduct_add, dotProduct_smul, dotProduct_add,
      dotProduct_transpose_mulVec, smul_eq_mul] at h
    linarith
  refine mul_sq_le_mul_of_energy (neg_nonneg.2 hp) hn hr hτ
    (a := x ⬝ᵥ A₀ *ᵥ x + y ⬝ᵥ A₀ *ᵥ y) (b := x ⬝ᵥ B *ᵥ x + y ⬝ᵥ B *ᵥ y) (k₂ := k₂)
    (s := x ⬝ᵥ (K * A₀) *ᵥ y - y ⬝ᵥ (K * A₀) *ᵥ x)
    (κ := x ⬝ᵥ (K * A) *ᵥ x + y ⬝ᵥ (K * A) *ᵥ y)
    (χ := Kᵀ *ᵥ x ⬝ᵥ B *ᵥ y - Kᵀ *ᵥ y ⬝ᵥ B *ᵥ x) ?_ ?_ ?_
    (dotProduct_mulVec_sub_le hT x y) ?_ ?_ hτk
  · linarith [hA₁ x, hA₁ y]
  · linarith [mul_dotProduct_eq_neg hA₀.isHermitian.isSymm hA hx hy]
  · linarith [mul_dotProduct_add_eq_zero hK hx hy]
  · linarith [hc' x, hc' y]
  · have h₁ := two_mul_dotProduct_le hB (Kᵀ *ᵥ x) y τ r
    have h₂ := two_mul_dotProduct_le hB (Kᵀ *ᵥ y) x (-τ) r
    have h₃ := mul_le_mul_of_nonneg_left (hKB' x) (sq_nonneg τ)
    have h₄ := mul_le_mul_of_nonneg_left (hKB' y) (sq_nonneg τ)
    linarith

variable [DecidableEq m]

/-- **Decay from a compensating symbol.** If the system has a compensating symbol, then every
eigenvalue `ν` of its Fourier symbol satisfies `Re ν ≤ -c ‖ξ‖² / (1 + ‖ξ‖²)` with a constant
`c > 0` independent of the frequency `ξ`. -/
theorem IsCompensatingSymbol.exists_re_le {K : EuclideanSpace ℝ ι → Matrix m m ℝ}
    (hK : IsCompensatingSymbol A₀ A B K) (hA₀ : A₀.PosDef) (hA : ∀ j, (A j).IsSymm)
    (hB : ∀ σ, (systemSymbol B σ).PosSemidef) :
    ∃ c > 0, ∀ (ξ : EuclideanSpace ℝ ι) (ν : ℂ),
      HasEigenvalue (hyperbolicParabolicSymbol A₀ A B ξ).mulVecLin ν →
        ν.re ≤ -c * ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) := by
  have hS : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := isCompact_sphere _ _
  have hKc : ContinuousOn K (Metric.sphere 0 1) := continuousOn_pi.2 fun i ↦ continuousOn_pi.2
    fun j ↦ (hK.contDiffOn i j).continuousOn.mono fun σ hσ ↦
      ne_zero_of_mem_unit_sphere ⟨σ, hσ⟩
  -- Constants that are uniform on the unit sphere.
  obtain ⟨a₁, ha₁, hA₁⟩ := hS.exists_forall_dotProduct_mulVec_le (continuousOn_const (c := A₀))
  obtain ⟨κ, hκ, hT⟩ := hS.exists_forall_dotProduct_mulVec_le
    (A := fun σ ↦ (K σ * A₀)ᵀ * (K σ * A₀)) (by fun_prop)
  obtain ⟨k₂, hk₂, hKB⟩ := hS.exists_forall_dotProduct_mulVec_le
    (A := fun σ ↦ K σ * systemSymbol B σ.ofLp * (K σ)ᵀ) (by fun_prop)
  obtain ⟨c₀, hc₀, hc⟩ := hS.exists_forall_mul_dotProduct_self_le
    (A := fun σ ↦ (1 / 2 : ℝ) • (K σ * advectionSymbol A σ + (K σ * advectionSymbol A σ)ᵀ) +
      systemSymbol B σ.ofLp) (by fun_prop) fun σ hσ ↦ hK.posDef (mem_sphere_zero_iff_norm.1 hσ)
  set τ : ℝ := c₀ / (k₂ + 1) with hτ_def
  have hτ : 0 < τ := by positivity
  have hτk : τ * k₂ ≤ c₀ := by
    rw [hτ_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set Λ : ℝ := 2 * τ * ((1 + κ) / 2) + a₁ + 2 * τ * a₁
  have hΛ : 0 < Λ := by positivity
  refine ⟨c₀ * τ / Λ, by positivity, fun ξ ν hν ↦ ?_⟩
  obtain ⟨z, hz, h⟩ := (hasEigenvalue_hyperbolicParabolicSymbol_iff hA₀.isUnit A B ξ).1 hν
  obtain ⟨hx, hy⟩ := mulVec_re_im_eq_zero h
  have hxy : (fun i ↦ (z i).re) ≠ 0 ∨ (fun i ↦ (z i).im) ≠ 0 := by
    by_contra! hc
    exact hz (funext fun i ↦ Complex.ext (congrFun hc.1 i) (congrFun hc.2 i))
  have hp := re_nonpos_of_mulVec_eq_zero hA₀ (isSymm_advectionSymbol hA ξ) (hB ξ.ofLp) hxy hx hy
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa using hp
  obtain ⟨σ, hσ, r, hr, rfl⟩ : ∃ σ ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1, ∃ r > 0, ξ = r • σ :=
    ⟨‖ξ‖⁻¹ • ξ, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hξ, ‖ξ‖, norm_pos_iff.2 hξ,
      by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hξ)]⟩
  have hrσ : ‖r • σ‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hσ, mul_one, Real.norm_of_nonneg hr.le]
  rw [advectionSymbol_smul, WithLp.ofLp_smul, systemSymbol_smul_right, smul_mulVec,
    smul_mulVec] at hx hy
  have key := mul_sq_le_neg_mul_of_mulVec_eq_zero hA₀ (isSymm_advectionSymbol hA σ) (hB σ.ofLp)
    (hK.transpose_mul σ) (hA₁ σ hσ) (hT σ hσ) (hKB σ hσ) (hc σ hσ) hτ hτk hxy hp hr.le hx hy
  rw [hrσ, le_div_iff₀ (by positivity), neg_mul, le_neg, div_mul_eq_mul_div, div_le_iff₀ hΛ,
    ← neg_mul]
  refine key.trans ?_
  rw [mul_assoc (-ν.re)]
  refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.2 hp)
  have h₁ : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * τ * ((1 + κ) / 2))
  have h₃ : 0 ≤ 2 * τ * a₁ * r ^ 2 := by positivity
  linear_combination h₂ + h₃ + ha₁

/-- A uniform decay estimate for the eigenvalues of the Fourier symbol implies the
Shizuta–Kawashima condition: an eigenvector of `A₀⁻¹ A(σ)` in the kernel of `B(σ)` gives an
eigenvalue on the imaginary axis. -/
theorem shizutaKawashimaCondition_of_re_neg (hA₀ : IsUnit A₀)
    (h : ∀ (ξ : EuclideanSpace ℝ ι) (ν : ℂ), ξ ≠ 0 →
      HasEigenvalue (hyperbolicParabolicSymbol A₀ A B ξ).mulVecLin ν → ν.re < 0) :
    ShizutaKawashimaCondition A₀ A B := by
  intro σ hσ φ hφ hB μ hA
  refine lt_irrefl (0 : ℝ) ?_
  have hν : HasEigenvalue (hyperbolicParabolicSymbol A₀ A B σ).mulVecLin (-(μ * Complex.I)) := by
    refine (hasEigenvalue_hyperbolicParabolicSymbol_iff hA₀ A B σ).2 ⟨fun i ↦ (φ i : ℂ), ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hφ
      exact Function.ne_iff.2 ⟨i, by simpa using hi⟩
    · rw [map_ofReal_mulVec, map_ofReal_mulVec, map_ofReal_mulVec, hA, hB]
      ext i
      simp
      ring
  simpa using h σ _ hσ hν

/-- **The Shizuta–Kawashima theorem.** Let `A₀` be positive definite, the `Aʲ` symmetric and `B(σ)`
positive semidefinite for every `σ`. The following are equivalent: the Shizuta–Kawashima condition;
the existence of a compensating symbol; and a bound `Re ν ≤ -c ‖ξ‖² / (1 + ‖ξ‖²)`, with `c > 0`
independent of `ξ`, for the eigenvalues `ν` of the Fourier symbol `-A₀⁻¹ (i A(ξ) + B(ξ))`. -/
theorem shizutaKawashimaCondition_tfae (hA₀ : A₀.PosDef) (hA : ∀ j, (A j).IsSymm)
    (hB : ∀ σ, (systemSymbol B σ).PosSemidef) :
    [ShizutaKawashimaCondition A₀ A B,
      ∃ K, IsCompensatingSymbol A₀ A B K,
      ∃ c > 0, ∀ (ξ : EuclideanSpace ℝ ι) (ν : ℂ),
        HasEigenvalue (hyperbolicParabolicSymbol A₀ A B ξ).mulVecLin ν →
          ν.re ≤ -c * ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.exists_isCompensatingSymbol hA₀ hA hB
  tfae_have 2 → 3 := fun ⟨_, hK⟩ ↦ hK.exists_re_le hA₀ hA hB
  tfae_have 3 → 1 := fun ⟨c, hc, h⟩ ↦ shizutaKawashimaCondition_of_re_neg hA₀.isUnit
    fun ξ ν hξ hν ↦ (h ξ ν hν).trans_lt <| by
      have := norm_pos_iff.2 hξ
      exact div_neg_of_neg_of_pos (by nlinarith [pow_pos this 2]) (by positivity)
  tfae_finish

end Decay

end TauCeti
