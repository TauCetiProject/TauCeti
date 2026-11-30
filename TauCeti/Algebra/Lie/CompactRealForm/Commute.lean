/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CompactRealForm.CartanInvolution
public import TauCeti.Algebra.Lie.CompactRealForm.Existence
public import TauCeti.Algebra.Lie.EigenbasisScale
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Algebra.Lie.Killing.BaseChange

/-!
# A compact real form commuting with a given real form

Let `L` be a complex Lie algebra, `σ` a conjugation of `L` (`TauCeti.IsLieConjugation`) and `τ` a
compact conjugation (`TauCeti.IsCompactConjugation`). Then some automorphism `φ` of `L` conjugates
`τ` to a compact conjugation `φ τ φ⁻¹` commuting with `σ`. With the existence of compact
conjugations (`TauCeti.exists_isCompactConjugation`), every conjugation of a complex Lie algebra
with nondegenerate Killing form commutes with a compact conjugation, so its real form `Fix σ` has
a Cartan involution, the restriction of that compact conjugation
(`TauCeti.IsCompactConjugation.isCartanInvolution_restrictRealForm`). Applied to the conjugation
`tmulConj` of the complexification `ℂ ⊗[ℝ] L₀`, whose real form is `L₀`
(`TauCeti.complexificationRealFormEquiv`), this gives a Cartan involution of every real Lie algebra
`L₀` with nondegenerate Killing form.

The proof follows the classical argument. The complex-linear automorphism `N = στ` is self-adjoint
for the positive definite Hermitian Killing form `H_τ(x, y) = -B(x, τ y)`
(`TauCeti.IsLieConjugation.killingHermitianForm_comp_apply_left`). By the spectral theorem `L` has
a basis of eigenvectors of `N` with real eigenvalues, all nonzero since `N` is invertible. Scaling
each eigenvector of eigenvalue `ν` by `√|ν|` is then an automorphism `φ` of `L`
(`Module.Basis.sqrtAbsLieEquiv`; it is `P^{1/4}` for the positive automorphism `P = N²`), and this
is the automorphism of `TauCeti.IsCompactConjugation.apply_conjSemilinear_sqrtAbsLieEquiv`.
Both `σ` and `τ` map eigenvectors of eigenvalue `ν` to eigenvectors of eigenvalue `ν⁻¹`, from
`τ N τ = N⁻¹ = σ N σ`. On an eigenvector `v` of eigenvalue `ν` this gives
`φ τ φ⁻¹ v = |ν|⁻¹ τ v`, so `σ φ τ φ⁻¹ v = |ν|⁻¹ ν v` and
`φ τ φ⁻¹ σ v = |ν| τ σ v = |ν| ν⁻¹ v`, which agree. The compact conjugation commuting with `σ` is
`φ τ φ⁻¹`, and the Cartan involution of `Fix σ` is its restriction.

## Main results

* `TauCeti.IsCompactConjugation.exists_eigenbasis_comp`: `στ` has an eigenbasis with nonzero real
  eigenvalues.
* `TauCeti.IsCompactConjugation.apply_conjSemilinear_sqrtAbsLieEquiv`: the explicit automorphism
  `Module.Basis.sqrtAbsLieEquiv` (`P^{1/4}`) conjugates `τ` to commute with `σ`.
* `TauCeti.IsCompactConjugation.exists_lieEquiv_commute` and
  `TauCeti.IsCompactConjugation.exists_isCompactConjugation_commute`: a compact conjugation can be
  conjugated by an automorphism to commute with a given conjugation.
* `TauCeti.IsLieConjugation.exists_isCompactConjugation_commute`: every conjugation of a complex
  Lie algebra with nondegenerate Killing form commutes with some compact conjugation.
* `TauCeti.IsLieConjugation.exists_isCartanInvolution`: the real form of such a conjugation has a
  Cartan involution.
* `TauCeti.exists_isCartanInvolution`: every real Lie algebra with nondegenerate Killing form has a
  Cartan involution.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter VI, §2.
-/

public section

open scoped ComplexOrder

namespace TauCeti

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {σ τ : L →ₛₗ[starRingEnd ℂ] L}

/-! ### The spectral theorem for `στ` -/

/-- **Spectral theorem for `στ`.** For a conjugation `σ` and a compact conjugation `τ`, the
complex-linear automorphism `στ` has a basis of eigenvectors with nonzero real eigenvalues. -/
theorem IsCompactConjugation.exists_eigenbasis_comp (hτ : IsCompactConjugation τ)
    (hσ : IsLieConjugation σ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ L) (ν : Fin n → ℝ),
      (∀ i, ν i ≠ 0) ∧ ∀ i, σ (τ (b i)) = (ν i : ℂ) • b i := by
  have := hτ.finiteDimensional
  let cd : InnerProductSpace.Core ℂ L :=
    { inner x y := τ.killingHermitianForm y x
      conj_inner_symm x y := by
        rw [hτ.killingHermitianForm_conj_symm, starRingEnd_apply, star_star]
      re_inner_nonneg x := Complex.nonneg_iff.mp (hτ.killingHermitianForm_self_nonneg x) |>.1
      add_left x y z := map_add _ _ _
      smul_left x y r := LinearMap.map_smulₛₗ _ _ _
      definite x hx := hτ.killingHermitianForm_self_eq_zero.mp hx }
  let _ : NormedAddCommGroup L := @InnerProductSpace.Core.toNormedAddCommGroup ℂ L _ _ _ cd
  let _ : InnerProductSpace ℂ L := InnerProductSpace.ofCore cd.toCore
  -- the inner product is `⟪x, y⟫ = H_τ(y, x)`
  have hsymm : (σ ∘ₛₗ τ : L →ₗ[ℂ] L).IsSymmetric := fun x y ↦
    (hσ.killingHermitianForm_comp_apply_left hτ.toIsLieConjugation y x).symm
  refine ⟨_, (hsymm.eigenvectorBasis rfl).toBasis, hsymm.eigenvalues rfl, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · have h := hsymm.apply_eigenvectorBasis rfl i
    simp only [hi, map_zero, zero_smul, LinearMap.comp_apply] at h
    have h0 := (hsymm.eigenvectorBasis rfl).toBasis.ne_zero i
    rw [OrthonormalBasis.coe_toBasis] at h0
    exact h0 (by simpa [hσ.apply_apply, hτ.apply_apply] using congrArg τ (congrArg σ h))
  · rw [OrthonormalBasis.coe_toBasis, ← LinearMap.comp_apply]
    exact hsymm.apply_eigenvectorBasis rfl i

/-! ### Conjugating a compact conjugation to commute with a conjugation -/

/-- If `σ τ v = μ v` with `μ ≠ 0` real, then `σ v = μ⁻¹ τ v`. -/
private theorem apply_eq_of_apply_apply_eq (hσ : IsLieConjugation σ) {v : L} {μ : ℝ}
    (hμ : μ ≠ 0) (hv : σ (τ v) = (μ : ℂ) • v) : σ v = ((μ⁻¹ : ℝ) : ℂ) • τ v := by
  have h := congrArg σ hv
  rw [hσ.apply_apply, LinearMap.map_ofReal_smul] at h
  rw [h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ, Complex.ofReal_one, one_smul]

/-- `τ` maps an eigenvector of `στ` of real eigenvalue `μ ≠ 0` to one of eigenvalue `μ⁻¹`. -/
private theorem apply_apply_right_eq_of_apply_apply_eq (hσ : IsLieConjugation σ)
    (hτ : IsLieConjugation τ) {v : L} {μ : ℝ} (hμ : μ ≠ 0) (hv : σ (τ v) = (μ : ℂ) • v) :
    σ (τ (τ v)) = ((μ⁻¹ : ℝ) : ℂ) • τ v := by
  rw [hτ.apply_apply, apply_eq_of_apply_apply_eq hσ hμ hv]

/-- `σ` maps an eigenvector of `στ` of real eigenvalue `μ ≠ 0` to one of eigenvalue `μ⁻¹`. -/
private theorem apply_apply_left_eq_of_apply_apply_eq (hσ : IsLieConjugation σ)
    (hτ : IsLieConjugation τ) {v : L} {μ : ℝ} (hμ : μ ≠ 0) (hv : σ (τ v) = (μ : ℂ) • v) :
    σ (τ (σ v)) = ((μ⁻¹ : ℝ) : ℂ) • σ v := by
  rw [apply_eq_of_apply_apply_eq hσ hμ hv, LinearMap.map_ofReal_smul, hτ.apply_apply,
    LinearMap.map_ofReal_smul, apply_eq_of_apply_apply_eq hσ hμ hv]

/-- The composite `στ` of two conjugations preserves brackets. -/
theorem IsLieConjugation.comp_map_lie (hσ : IsLieConjugation σ) (hτ : IsLieConjugation τ)
    (x y : L) :
    (σ ∘ₛₗ τ : L →ₗ[ℂ] L) ⁅x, y⁆ = ⁅(σ ∘ₛₗ τ : L →ₗ[ℂ] L) x, (σ ∘ₛₗ τ : L →ₗ[ℂ] L) y⁆ := by
  simp only [LinearMap.comp_apply, hσ.map_lie, hτ.map_lie]

/-- **The automorphism `P^{1/4}` conjugates a compact conjugation to commute with a conjugation.**
For an eigenbasis `b` of `στ` with nonzero real eigenvalues `ν`, the Lie automorphism
`b.sqrtAbsLieEquiv ν` scaling each eigenvector of eigenvalue `ν` by `√|ν|` conjugates `τ` to a
conjugation commuting with `σ`. -/
theorem IsCompactConjugation.apply_conjSemilinear_sqrtAbsLieEquiv (hτ : IsCompactConjugation τ)
    (hσ : IsLieConjugation σ) {ι : Type*} (b : Module.Basis ι ℂ L) (ν : ι → ℝ)
    (hb : ∀ i, (σ ∘ₛₗ τ : L →ₗ[ℂ] L) (b i) = (ν i : ℂ) • b i) (hν : ∀ i, ν i ≠ 0) (x : L) :
    σ ((b.sqrtAbsLieEquiv ν hb (hσ.comp_map_lie hτ.toIsLieConjugation) hν).conjSemilinear τ x) =
      (b.sqrtAbsLieEquiv ν hb (hσ.comp_map_lie hτ.toIsLieConjugation) hν).conjSemilinear τ
        (σ x) := by
  let φ := b.sqrtAbsLieEquiv ν hb (hσ.comp_map_lie hτ.toIsLieConjugation) hν
  have hb' (i : ι) : σ (τ (b i)) = (ν i : ℂ) • b i := hb i
  have hφ {v : L} {μ : ℝ} (hv : σ (τ v) = (μ : ℂ) • v) : φ v = ((√|μ| : ℝ) : ℂ) • v :=
    b.sqrtAbsLieEquiv_apply_of_eigenvector ν hb _ hν hv
  have hφs {v : L} {μ : ℝ} (hv : σ (τ v) = (μ : ℂ) • v) :
      φ.symm v = (((√|μ|)⁻¹ : ℝ) : ℂ) • v :=
    b.sqrtAbsLieEquiv_symm_apply_of_eigenvector ν hb _ hν hv
  have hσv {v : L} {μ : ℝ} := apply_eq_of_apply_apply_eq (τ := τ) hσ (v := v) (μ := μ)
  have hτeig {v : L} {μ : ℝ} :=
    apply_apply_right_eq_of_apply_apply_eq hσ hτ.toIsLieConjugation (v := v) (μ := μ)
  have hσeig {v : L} {μ : ℝ} :=
    apply_apply_left_eq_of_apply_apply_eq hσ hτ.toIsLieConjugation (v := v) (μ := μ)
  -- `φ τ φ⁻¹` on an eigenvector of eigenvalue `μ` is `|μ|⁻¹ τ`
  have hconj {v : L} {μ : ℝ} (hμ : μ ≠ 0) (hv : σ (τ v) = (μ : ℂ) • v) :
      φ.conjSemilinear τ v = ((|μ|⁻¹ : ℝ) : ℂ) • τ v := by
    rw [LieEquiv.conjSemilinear_apply, hφs hv, LinearMap.map_ofReal_smul, map_smul,
      hφ (hτeig hμ hv)]
    simp [smul_smul, ← Complex.ofReal_mul, ← mul_inv]
  -- the commutation on the eigenbasis: both sides are `|μ|⁻¹ μ • b i = |μ⁻¹|⁻¹ μ⁻¹ • b i`
  have heig (i : ι) :
      (σ ∘ₛₗ φ.conjSemilinear τ : L →ₗ[ℂ] L) (b i) = (φ.conjSemilinear τ ∘ₛₗ σ) (b i) := by
    have hμ := hν i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hconj hμ (hb' i), LinearMap.map_ofReal_smul,
      hb' i, hconj (inv_ne_zero hμ) (hσeig hμ (hb' i)), hσv hμ (hb' i),
      LinearMap.map_ofReal_smul, hτ.apply_apply]
    simp only [smul_smul, ← Complex.ofReal_mul, abs_inv, inv_inv]
    -- both coefficients are the sign of `ν i`: `|μ|⁻¹ μ = |μ| μ⁻¹`
    congr 2
    field_simp
    exact (sq_abs _).symm
  exact LinearMap.congr_fun (b.ext heig) x

/-- **A compact conjugation can be conjugated by a Lie automorphism to commute with a given
conjugation.** The automorphism is `b.sqrtAbsLieEquiv ν` for an eigenbasis `b` of `στ`
(`TauCeti.IsCompactConjugation.apply_conjSemilinear_sqrtAbsLieEquiv`). -/
theorem IsCompactConjugation.exists_lieEquiv_commute (hτ : IsCompactConjugation τ)
    (hσ : IsLieConjugation σ) :
    ∃ φ : L ≃ₗ⁅ℂ⁆ L, ∀ x, σ (φ.conjSemilinear τ x) = φ.conjSemilinear τ (σ x) := by
  obtain ⟨n, b, ν, hν, hb⟩ := hτ.exists_eigenbasis_comp hσ
  exact ⟨_, hτ.apply_conjSemilinear_sqrtAbsLieEquiv hσ b ν hb hν⟩

/-- **Every compact conjugation can be conjugated to commute with a given conjugation**: there is
a compact conjugation `τ'`, conjugate to `τ` by a Lie automorphism, with `στ' = τ'σ`. -/
theorem IsCompactConjugation.exists_isCompactConjugation_commute (hτ : IsCompactConjugation τ)
    (hσ : IsLieConjugation σ) :
    ∃ τ' : L →ₛₗ[starRingEnd ℂ] L, IsCompactConjugation τ' ∧ ∀ x, σ (τ' x) = τ' (σ x) :=
  let ⟨φ, hφ⟩ := hτ.exists_lieEquiv_commute hσ
  ⟨_, hτ.conjSemilinear φ, hφ⟩

/-- **Every conjugation of a complex Lie algebra with nondegenerate Killing form commutes with a
compact conjugation.** -/
theorem IsLieConjugation.exists_isCompactConjugation_commute [LieAlgebra.IsKilling ℂ L]
    (hσ : IsLieConjugation σ) :
    ∃ τ : L →ₛₗ[starRingEnd ℂ] L, IsCompactConjugation τ ∧ ∀ x, σ (τ x) = τ (σ x) :=
  let ⟨_, hτ⟩ := exists_isCompactConjugation L
  hτ.exists_isCompactConjugation_commute hσ

/-- **Existence of Cartan involutions of real forms.** The real form `Fix σ` of a conjugation `σ`
of a complex Lie algebra with nondegenerate Killing form has a Cartan involution. -/
theorem IsLieConjugation.exists_isCartanInvolution [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
    [LieAlgebra.IsKilling ℂ L] (hσ : IsLieConjugation σ) :
    ∃ θ : hσ.realForm ≃ₗ⁅ℝ⁆ hσ.realForm, θ.IsCartanInvolution :=
  let ⟨_, hτ, hcomm⟩ := hσ.exists_isCompactConjugation_commute
  ⟨_, hτ.isCartanInvolution_restrictRealForm hσ hcomm⟩

/-! ### Cartan involutions of real Lie algebras with nondegenerate Killing form -/

section Complexification

open scoped TensorProduct

variable (L₀ : Type*) [LieRing L₀] [LieAlgebra ℝ L₀]

/-- **Existence of Cartan involutions.** Every real Lie algebra with nondegenerate Killing form
has a Cartan involution. -/
theorem exists_isCartanInvolution [LieAlgebra.IsKilling ℝ L₀] :
    ∃ θ : L₀ ≃ₗ⁅ℝ⁆ L₀, θ.IsCartanInvolution := by
  have := finite_of_isKilling (R := ℝ) (L := L₀)
  have : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L₀) := (isKilling_baseChange_iff ℝ ℂ L₀).mpr ‹_›
  obtain ⟨θ, hθ⟩ := (isLieConjugation_tmulConj L₀).exists_isCartanInvolution
  exact ⟨_, hθ.conj (complexificationRealFormEquiv L₀).symm⟩

end Complexification

end TauCeti
