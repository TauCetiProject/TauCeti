/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Inverse
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger.Spectrum
public import TauCeti.LinearAlgebra.BilinearForm.NegativeIndex
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Core
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
import TauCeti.Analysis.InnerProductSpace.Variational.Form.Index
import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.GroundState
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger.Rayleigh
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Spectrum and Morse index of a Schrödinger operator on a closed manifold

Let `M` be a closed smooth Riemannian manifold and `V` a smooth real potential. This file describes
the eigenvalues of the Schrödinger operator `L = -Δ + V` on smooth functions
(`TauCeti.Manifold.smoothSchrodinger`) and its Morse index, the largest dimension of a space of
smooth functions on which `⟨u, L u⟩ = ∫ ‖∇u‖² + V u²` is negative.

## Main definitions

* `TauCeti.Manifold.smoothSchrodingerForm`: the symmetric bilinear form
  `(u, v) ↦ ∫ ⟪∇u, ∇v⟫ + V u v` on `C^∞(M)`, which is `∫ (L u) v`
  (`TauCeti.Manifold.smoothSchrodingerForm_eq_integral_mul`).

## Main results

* `TauCeti.Manifold.exists_ordered_eigenbasis_smoothSchrodinger`: if `M` is nonempty of positive
  dimension, `L²(M)` has a Hilbert basis of smooth eigenfunctions `L u k = μ k u k`, `k : ℕ`, with
  `μ` nondecreasing and tending to `+∞`.
* `TauCeti.Manifold.isLeast_isGreatest_rayleigh_smoothSchrodinger`: the **min–max formula**. In such
  a basis `μ n` is the least of the maxima of the Rayleigh quotient `∫ ‖∇v‖² + V v² / ∫ v²` over the
  nonzero elements of an `(n + 1)`-dimensional space of smooth functions. The version for subspaces
  of `H¹(M)` is
  `TauCeti.Manifold.isLeast_isGreatest_rayleigh_dirichletForm_add_potentialForm`.
* `TauCeti.Manifold.negativeIndex_smoothSchrodingerForm_eq_encard`: the **index theorem**. The Morse
  index is the number of negative eigenvalues in an eigenbasis, that is counted with multiplicity.
  It is the same on `C^∞(M)` and on `H¹(M)`
  (`TauCeti.Manifold.negativeIndex_dirichletForm_add_potentialForm`).

## The argument

By elliptic regularity (`TauCeti.Manifold.exists_ofSmooth_of_weakSchrodingerEigenfunction`) the
variational eigenvectors of the compact form pair of `L`
(`TauCeti.Manifold.SobolevH1.schrodingerFormPair`) are the smooth eigenfunctions, so the smooth
functions contain an eigenbasis and the abstract min–max and index theorems hold on `C^∞(M)`
itself, without approximating functions in `H¹(M)` by smooth ones.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

open SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The Schrödinger form on smooth functions -/

/-- The class in `L^∞(M)` of a smooth potential. -/
private def potentialClass (V : C^∞⟮I, M; ℝ⟯) : Lp ℝ ∞ (riemannianVolume I M) :=
  ContinuousMap.toLp ∞ (riemannianVolume I M) ℝ (ContinuousMap.ofClass V)

private theorem potentialClass_ae_eq (V : C^∞⟮I, M; ℝ⟯) :
    potentialClass V =ᵐ[riemannianVolume I M] V :=
  ContinuousMap.coeFn_toLp _ _

variable (I M) in
/-- The bilinear form `(u, v) ↦ ∫ ⟪∇u, ∇v⟫ + V u v` of the Schrödinger operator `-Δ + V` on the
smooth functions of a closed manifold (`TauCeti.Manifold.smoothSchrodingerForm_apply`). Its negative
index is the Morse index of `-Δ + V`. -/
def smoothSchrodingerForm (V : C^∞⟮I, M; ℝ⟯) : LinearMap.BilinForm ℝ C^∞⟮I, M; ℝ⟯ :=
  (dirichletForm + potentialForm (potentialClass V)).toLinearMap₁₂.compl₁₂ ofSmooth ofSmooth

/-- The form `(u, v) ↦ ∫ ⟪∇u, ∇v⟫ + V u v`. -/
@[simp]
theorem smoothSchrodingerForm_apply (V u v : C^∞⟮I, M; ℝ⟯) :
    smoothSchrodingerForm I M V u v =
      ∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ + V x * u x * v x ∂riemannianVolume I M := by
  have hP : ∫ x, potentialClass V x * u x * v x ∂riemannianVolume I M =
      ∫ x, V x * u x * v x ∂riemannianVolume I M :=
    integral_congr_ae ((potentialClass_ae_eq V).mono fun x hx ↦ by simp only [hx])
  have hint : Integrable (fun x ↦ V x * u x * v x) (riemannianVolume I M) :=
    (((map_continuous V).mul (map_continuous u)).mul (map_continuous v)).integrable_of_compactSpace
  have hint' : Integrable (fun x ↦ ⟪mgradient I u x, mgradient I v x⟫_ℝ) (riemannianVolume I M) :=
    (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
      (v.contMDiff.of_le (by simp))).integrable_of_compactSpace
  rw [integral_add hint' hint, ← hP, ← dirichletForm_ofSmooth, ← potentialForm_ofSmooth]
  rfl

/-- On `C^∞(M)`, the Schrödinger form on `H¹(M)` of the class `pV ∈ L^∞(M)` of a smooth potential
`V` is `smoothSchrodingerForm I M V`. -/
theorem dirichletForm_add_potentialForm_ofSmooth {V : C^∞⟮I, M; ℝ⟯}
    {pV : Lp ℝ ∞ (riemannianVolume I M)} (hpV : pV =ᵐ[riemannianVolume I M] V)
    (u v : C^∞⟮I, M; ℝ⟯) :
    dirichletForm (ofSmooth u) (ofSmooth v) + potentialForm pV (ofSmooth u) (ofSmooth v) =
      smoothSchrodingerForm I M V u v := by
  obtain rfl : pV = potentialClass V := Lp.ext (hpV.trans (potentialClass_ae_eq V).symm)
  rfl

/-- The quadratic form `u ↦ ∫ ‖∇u‖² + V u²` of the Schrödinger operator. -/
theorem smoothSchrodingerForm_apply_self (V u : C^∞⟮I, M; ℝ⟯) :
    smoothSchrodingerForm I M V u u =
      ∫ x, ‖mgradient I u x‖ ^ 2 + V x * u x ^ 2 ∂riemannianVolume I M := by
  simp only [smoothSchrodingerForm_apply, real_inner_self_eq_norm_sq, sq, mul_assoc]

/-- The Schrödinger form is symmetric. -/
theorem isSymm_smoothSchrodingerForm (V : C^∞⟮I, M; ℝ⟯) : (smoothSchrodingerForm I M V).IsSymm :=
  ⟨fun u v ↦ by simp [real_inner_comm, mul_right_comm]⟩

/-- For a nonnegative potential the Morse index is zero. -/
theorem negativeIndex_smoothSchrodingerForm_eq_zero {V : C^∞⟮I, M; ℝ⟯} (hV : ∀ x, 0 ≤ V x) :
    (smoothSchrodingerForm I M V).negativeIndex = 0 :=
  (LinearMap.BilinForm.negativeIndex_eq_zero_iff _).2 fun u ↦ by
    rw [smoothSchrodingerForm_apply_self]
    exact integral_nonneg fun x ↦ add_nonneg (sq_nonneg _) (mul_nonneg (hV x) (sq_nonneg _))

/-- If the potential has negative integral, the Morse index is positive: the form is negative on
the constants. -/
theorem negativeIndex_smoothSchrodingerForm_pos {V : C^∞⟮I, M; ℝ⟯}
    (hV : ∫ x, V x ∂riemannianVolume I M < 0) :
    0 < (smoothSchrodingerForm I M V).negativeIndex := by
  refine pos_iff_ne_zero.2 fun h ↦ hV.not_ge ?_
  have := (LinearMap.BilinForm.negativeIndex_eq_zero_iff _).1 h 1
  rw [smoothSchrodingerForm_apply_self] at this
  simpa [ContMDiffMap.coe_one, Pi.one_def, mgradient_const] using this

variable [I.Boundaryless] [T2Space M]

/-- **Green's identity.** The Schrödinger form is `(u, v) ↦ ∫ (-Δu + V u) v`. -/
theorem smoothSchrodingerForm_eq_integral_mul (V u v : C^∞⟮I, M; ℝ⟯) :
    smoothSchrodingerForm I M V u v =
      ∫ x, smoothSchrodinger I M V u x * v x ∂riemannianVolume I M := by
  have hu : Continuous (laplaceBeltrami I u) :=
    continuous_laplaceBeltrami (u.contMDiff.of_le (by simp))
  have hD : ∫ x, toLp (ofSmooth v) x * -laplaceBeltrami I u x ∂riemannianVolume I M =
      ∫ x, -laplaceBeltrami I u x * v x ∂riemannianVolume I M :=
    integral_congr_ae ((toLp_ofSmooth_ae_eq v).mono fun x hx ↦ by simp only [hx, mul_comm])
  have hP : ∫ x, potentialClass V x * u x * v x ∂riemannianVolume I M =
      ∫ x, V x * u x * v x ∂riemannianVolume I M :=
    integral_congr_ae ((potentialClass_ae_eq V).mono fun x hx ↦ by simp only [hx])
  have hint : Integrable (fun x ↦ V x * u x * v x) (riemannianVolume I M) :=
    (((map_continuous V).mul (map_continuous u)).mul (map_continuous v)).integrable_of_compactSpace
  have hint' : Integrable (fun x ↦ -laplaceBeltrami I u x * v x) (riemannianVolume I M) :=
    (hu.neg.mul (map_continuous v)).integrable_of_compactSpace
  simp only [smoothSchrodinger_apply, add_mul]
  rw [integral_add hint' hint, ← hD, ← hP, ← dirichletForm_ofSmooth_right, dirichletForm_comm,
    ← potentialForm_ofSmooth]
  rfl

/-! ### Smooth and weak eigenfunctions -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] [T2Space M] in
/-- The eigenfunctions of `-Δ + V` are the smooth solutions of `-Δu + V u = μ u`. -/
theorem mem_eigenspace_smoothSchrodinger_iff {V u : C^∞⟮I, M; ℝ⟯} {μ : ℝ} :
    u ∈ End.eigenspace (smoothSchrodinger I M V) μ ↔
      ∀ x, -laplaceBeltrami I u x + V x * u x = μ * u x := by
  simp only [End.mem_eigenspace_iff, ContMDiffMap.ext_iff, smoothSchrodinger_apply,
    ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]

section Pair

variable {V : C^∞⟮I, M; ℝ⟯} {pV : Lp ℝ ∞ (riemannianVolume I M)}

/-- A smooth eigenfunction of `-Δ + V` is a variational eigenvector of its compact form pair. -/
theorem ofSmooth_mem_formEigenspace_schrodingerFormPair (hpV : pV =ᵐ[riemannianVolume I M] V)
    {μ : ℝ} {u : C^∞⟮I, M; ℝ⟯} (hu : u ∈ End.eigenspace (smoothSchrodinger I M V) μ) :
    ofSmooth u ∈ (schrodingerFormPair pV).formEigenspace μ :=
  mem_formEigenspace_schrodingerFormPair_iff.2 fun v ↦ by
    rw [dirichletForm_comm, potentialForm_comm, real_inner_comm]
    exact dirichletForm_add_potentialForm_ofSmooth_eq_mul_inner (map_continuous V) pV hpV
      (mem_eigenspace_smoothSchrodinger_iff.1 hu) v

/-- **Weak eigenfunctions are smooth.** On a closed manifold, the inclusion `C^∞(M) → H¹(M)`
restricts to a linear equivalence from the `μ`-eigenspace of `-Δ + V` on smooth functions onto the
variational eigenspace of its compact form pair. -/
def eigenspaceSmoothSchrodingerEquiv (hpV : pV =ᵐ[riemannianVolume I M] V) (μ : ℝ) :
    End.eigenspace (smoothSchrodinger I M V) μ ≃ₗ[ℝ] (schrodingerFormPair pV).formEigenspace μ :=
  .ofBijective
    (ofSmooth.restrict fun _ hu ↦ ofSmooth_mem_formEigenspace_schrodingerFormPair hpV hu)
    ⟨fun _ _ huv ↦ Subtype.ext (ofSmooth_injective (congrArg Subtype.val huv)), fun w ↦ by
      obtain ⟨u, hwu, hu⟩ := exists_ofSmooth_of_weakSchrodingerEigenfunction V.contMDiff pV hpV
        fun φ ↦ mem_formEigenspace_schrodingerFormPair_iff.1 w.property (ofSmooth φ)
      exact ⟨⟨u, mem_eigenspace_smoothSchrodinger_iff.2 hu⟩, Subtype.ext hwu.symm⟩⟩

@[simp]
theorem coe_eigenspaceSmoothSchrodingerEquiv_apply (hpV : pV =ᵐ[riemannianVolume I M] V) (μ : ℝ)
    (u : End.eigenspace (smoothSchrodinger I M V) μ) :
    (eigenspaceSmoothSchrodingerEquiv hpV μ u : SobolevH1 I M) = ofSmooth (u : C^∞⟮I, M; ℝ⟯) :=
  (rfl)

@[simp]
theorem ofSmooth_eigenspaceSmoothSchrodingerEquiv_symm_apply
    (hpV : pV =ᵐ[riemannianVolume I M] V) (μ : ℝ)
    (w : (schrodingerFormPair pV).formEigenspace μ) :
    ofSmooth ((eigenspaceSmoothSchrodingerEquiv hpV μ).symm w : C^∞⟮I, M; ℝ⟯) = w := by
  rw [← coe_eigenspaceSmoothSchrodingerEquiv_apply hpV, LinearEquiv.apply_symm_apply]

end Pair

/-! ### Existence of an eigenbasis -/

/-- **The spectral theorem for Schrödinger operators.** On a closed manifold, `L²(M)` has a Hilbert
basis of classes of smooth eigenfunctions of `-Δ + V`. The statement with the eigenvalues in
nondecreasing order is `TauCeti.Manifold.exists_ordered_eigenbasis_smoothSchrodinger`. -/
theorem exists_hilbertBasis_smoothSchrodinger_eq_smul (V : C^∞⟮I, M; ℝ⟯) :
    ∃ (s : Set (Lp ℝ 2 (riemannianVolume I M)))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (riemannianVolume I M))) (μ : s → ℝ) (u : s → C^∞⟮I, M; ℝ⟯),
      (∀ x, toLp (ofSmooth (u x)) = b x) ∧ ∀ x, smoothSchrodinger I M V (u x) = μ x • u x := by
  set pV := potentialClass V
  have hc := lt_add_one ‖pV‖
  have hB (w v : SobolevH1 I M) :
      toLp.shiftedForm (dirichletForm + potentialForm pV) (‖pV‖ + 1) w v =
        dirichletForm w v + potentialForm pV w v + (‖pV‖ + 1) * ⟪toLp w, toLp v⟫_ℝ := by
    simp [ContinuousLinearMap.shiftedForm_apply]
  obtain ⟨s, b, κ, w, hb, -, -, hw, heq, -⟩ :=
    (isCoercive_shiftedForm_dirichletForm_add_potentialForm pV
      hc).exists_hilbertBasis_forall_apply_eq_smul_inner isCompactOperator_toLp denseRange_toLp
      fun w v ↦ by
        rw [hB, hB, dirichletForm_comm, potentialForm_comm, real_inner_comm]
  have hmem (x : s) : w x ∈ (schrodingerFormPair pV).formEigenspace (κ x - (‖pV‖ + 1)) :=
    mem_formEigenspace_schrodingerFormPair_iff.2 fun v ↦ by
      linear_combination (hB (w x) v).symm.trans (heq x v)
  refine ⟨s, b, fun x ↦ κ x - (‖pV‖ + 1), fun x ↦
    (eigenspaceSmoothSchrodingerEquiv (potentialClass_ae_eq V) _).symm ⟨w x, hmem x⟩,
    fun x ↦ ?_, fun x ↦ End.mem_eigenspace_iff.1 (Subtype.property _)⟩
  rw [ofSmooth_eigenspaceSmoothSchrodingerEquiv_symm_apply, hw, hb]

/-- **The ordered spectral theorem for Schrödinger operators.** On a nonempty closed manifold of
positive dimension, `L²(M)` has a Hilbert basis of classes of smooth eigenfunctions
`-Δ(u k) + V u k = μ k u k`, `k : ℕ`, whose eigenvalues are nondecreasing and tend to `+∞`. -/
theorem exists_ordered_eigenbasis_smoothSchrodinger [Nonempty M] [Nontrivial E]
    (V : C^∞⟮I, M; ℝ⟯) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M))) (μ : ℕ → ℝ) (u : ℕ → C^∞⟮I, M; ℝ⟯),
      (∀ k, toLp (ofSmooth (u k)) = b k) ∧ (∀ k, smoothSchrodinger I M V (u k) = μ k • u k) ∧
        Monotone μ ∧ Tendsto μ atTop atTop := by
  obtain ⟨b, w, μ, hb, hmono, hlim, hw⟩ := (schrodingerFormPair
    (potentialClass V)).exists_ordered_eigenbasis (not_finiteDimensional_Lp_riemannianVolume I M 2)
  refine ⟨b, μ, fun k ↦
    (eigenspaceSmoothSchrodingerEquiv (potentialClass_ae_eq V) _).symm ⟨w k, hw k⟩,
    fun k ↦ ?_, fun k ↦ End.mem_eigenspace_iff.1 (Subtype.property _), hmono, hlim⟩
  rw [ofSmooth_eigenspaceSmoothSchrodingerEquiv_symm_apply, ← hb, schrodingerFormPair_inclusion]

/-! ### Finiteness -/

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M)))
  {V : C^∞⟮I, M; ℝ⟯} {u : ι → C^∞⟮I, M; ℝ⟯} {μ : ι → ℝ}

private theorem inclusion_schrodingerFormPair_ofSmooth
    {b : ι → Lp ℝ 2 (riemannianVolume I M)} (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (pV : Lp ℝ ∞ (riemannianVolume I M)) (i : ι) :
    (schrodingerFormPair pV).inclusion (ofSmooth (u i)) = b i := by
  rw [schrodingerFormPair_inclusion, hu]

/-- An eigenbasis of smooth functions is an eigenbasis of the compact form pair. -/
private theorem ofSmooth_mem_formEigenspace {pV : Lp ℝ ∞ (riemannianVolume I M)}
    (hpV : pV =ᵐ[riemannianVolume I M] V) (hμ : ∀ i, smoothSchrodinger I M V (u i) = μ i • u i)
    (i : ι) : ofSmooth (u i) ∈ (schrodingerFormPair pV).formEigenspace (μ i) :=
  ofSmooth_mem_formEigenspace_schrodingerFormPair hpV (End.mem_eigenspace_iff.2 (hμ i))

/-- In a Hilbert basis of `L²(M)` formed by smooth eigenfunctions of `-Δ + V`, only finitely many
eigenvalues lie below any bound. -/
theorem finite_setOf_eigenvalue_smoothSchrodinger_le (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothSchrodinger I M V (u i) = μ i • u i) (C : ℝ) : {i | μ i ≤ C}.Finite :=
  (schrodingerFormPair (potentialClass V)).finite_setOf_eigenvalue_le
    (CompactFormPair.orthonormal_inclusion_of_hilbertBasis b
      (inclusion_schrodingerFormPair_ofSmooth hu _))
    (ofSmooth_mem_formEigenspace (potentialClass_ae_eq V) hμ) C

end Basis

/-- The eigenspaces of a Schrödinger operator on the smooth functions of a closed manifold are
finite dimensional. -/
instance finiteDimensional_eigenspace_smoothSchrodinger (V : C^∞⟮I, M; ℝ⟯) (ν : ℝ) :
    FiniteDimensional ℝ (End.eigenspace (smoothSchrodinger I M V) ν) :=
  have := CompactFormPair.finiteDimensional_formEigenspace
    (P := schrodingerFormPair (potentialClass V)) (lam := ν)
  (eigenspaceSmoothSchrodingerEquiv (potentialClass_ae_eq V) ν).symm.finiteDimensional

/-! ### The min–max formula -/

section MinMax

variable (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
  {V : C^∞⟮I, M; ℝ⟯} {u : ℕ → C^∞⟮I, M; ℝ⟯} {μ : ℕ → ℝ}

/-- **The min–max formula on smooth functions.** Let `u k`, `k : ℕ`, be smooth eigenfunctions of
`-Δ + V` with nondecreasing eigenvalues `μ k` whose classes form a Hilbert basis of `L²(M)`. Then
`μ n` is the least, over the `(n + 1)`-dimensional spaces `W` of smooth functions, of the maximum
over nonzero `v ∈ W` of the Rayleigh quotient `(∫ ‖∇v‖² + V v²) / ∫ v²`. -/
theorem isLeast_isGreatest_rayleigh_smoothSchrodinger
    (hu : ∀ k, toLp (ofSmooth (u k)) = b k)
    (hμ : ∀ k, smoothSchrodinger I M V (u k) = μ k • u k) (hmono : Monotone μ) (n : ℕ) :
    IsLeast {C | ∃ W : Submodule ℝ C^∞⟮I, M; ℝ⟯, finrank ℝ W = n + 1 ∧
      IsGreatest ((fun v : C^∞⟮I, M; ℝ⟯ ↦
        (∫ x, ‖mgradient I v x‖ ^ 2 + V x * v x ^ 2 ∂riemannianVolume I M) /
          ∫ x, v x ^ 2 ∂riemannianVolume I M) '' {v | v ∈ W ∧ v ≠ 0}) C} (μ n) := by
  have h := CompactFormPair.isLeast_isGreatest_rayleigh
    (P := schrodingerFormPair (potentialClass V)) ofSmooth ofSmooth_injective b (inclusion_schrodingerFormPair_ofSmooth hu _) hmono
    (ofSmooth_mem_formEigenspace (potentialClass_ae_eq V) hμ) n
  simpa only [schrodingerFormPair_energy, schrodingerFormPair_inclusion, norm_toLp_ofSmooth_sq,
    dirichletForm_add_potentialForm_ofSmooth (potentialClass_ae_eq V),
    smoothSchrodingerForm_apply_self] using h

/-- **The min–max formula on `H¹(M)`.** In an eigenbasis of smooth functions with nondecreasing
eigenvalues, `μ n` is also the least, over the `(n + 1)`-dimensional subspaces `W` of `H¹(M)`, of
the maximum over nonzero `w ∈ W` of `(D(w, w) + ∫ V w²) / ‖w‖²_{L²}`, where `pV ∈ L^∞(M)` is the
class of the potential. -/
theorem isLeast_isGreatest_rayleigh_dirichletForm_add_potentialForm
    {pV : Lp ℝ ∞ (riemannianVolume I M)} (hpV : pV =ᵐ[riemannianVolume I M] V)
    (hu : ∀ k, toLp (ofSmooth (u k)) = b k)
    (hμ : ∀ k, smoothSchrodinger I M V (u k) = μ k • u k) (hmono : Monotone μ) (n : ℕ) :
    IsLeast {C | ∃ W : Submodule ℝ (SobolevH1 I M), finrank ℝ W = n + 1 ∧
      IsGreatest ((fun w ↦ (dirichletForm w w + potentialForm pV w w) / ‖toLp w‖ ^ 2) ''
        {w | w ∈ W ∧ w ≠ 0}) C} (μ n) := by
  simpa only [schrodingerFormPair_energy, schrodingerFormPair_inclusion, LinearMap.id_apply] using
    CompactFormPair.isLeast_isGreatest_rayleigh (P := schrodingerFormPair pV) LinearMap.id
      Function.injective_id b (inclusion_schrodingerFormPair_ofSmooth hu _) hmono
      (ofSmooth_mem_formEigenspace hpV hμ) n

end MinMax

/-! ### The index theorem -/

/-- **The index theorem in an eigenbasis.** If a Hilbert basis of `L²(M)` consists of the classes of
smooth eigenfunctions of `-Δ + V` with eigenvalues `μ i`, then the Morse index of `-Δ + V`, the
largest dimension of a space of smooth functions `u` on which `∫ ‖∇u‖² + V u²` is negative definite,
is the number of negative `μ i`. This number is finite
(`TauCeti.Manifold.finite_setOf_eigenvalue_smoothSchrodinger_le`). -/
theorem negativeIndex_smoothSchrodingerForm_eq_encard {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))) {V : C^∞⟮I, M; ℝ⟯}
    {u : ι → C^∞⟮I, M; ℝ⟯} {μ : ι → ℝ} (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothSchrodinger I M V (u i) = μ i • u i) :
    (smoothSchrodingerForm I M V).negativeIndex = {i | μ i < 0}.encard :=
  (schrodingerFormPair (potentialClass V)).negativeIndex_eq_encard ofSmooth
    (fun _ _ ↦ by rw [schrodingerFormPair_form_apply,
      dirichletForm_add_potentialForm_ofSmooth (potentialClass_ae_eq V)]) b
    (inclusion_schrodingerFormPair_ofSmooth hu _)
    (ofSmooth_mem_formEigenspace (potentialClass_ae_eq V) hμ)

/-- **The index on `H¹(M)` is the index on smooth functions.** For the class `pV ∈ L^∞(M)` of a
smooth potential `V`, the forms `D + P_V` on `H¹(M)` and `smoothSchrodingerForm I M V` on `C^∞(M)`
have the same negative index. -/
theorem negativeIndex_dirichletForm_add_potentialForm {V : C^∞⟮I, M; ℝ⟯}
    {pV : Lp ℝ ∞ (riemannianVolume I M)} (hpV : pV =ᵐ[riemannianVolume I M] V) :
    LinearMap.BilinForm.negativeIndex
      (dirichletForm + potentialForm pV : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ).toLinearMap₁₂ =
        (smoothSchrodingerForm I M V).negativeIndex := by
  obtain ⟨s, b, μ, u, hu, hμ⟩ := exists_hilbertBasis_smoothSchrodinger_eq_smul V
  rw [negativeIndex_smoothSchrodingerForm_eq_encard b hu hμ]
  exact (schrodingerFormPair pV).negativeIndex_eq_encard LinearMap.id
    (fun _ _ ↦ (schrodingerFormPair_form_apply _ _ _).symm) b
    (inclusion_schrodingerFormPair_ofSmooth hu _)
    (ofSmooth_mem_formEigenspace hpV hμ)

end TauCeti.Manifold
