/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic

/-!
# The complex inner product of an orthogonal complex structure

An orthogonal almost complex structure `J` on a real inner product space gives a complex
inner product `⟨v,w⟩ = ⟪v,w⟫_ℝ + i ⟪J v,w⟫_ℝ` on `J.complexModule`.
The construction preserves the original norm and real scalar action. It is a named choice of
structure rather than a global instance, since it depends on `J`.

`TauCeti.AlmostComplexStructure.norm_apply` supplies norm preservation from preservation of the
real inner product, `TauCeti.AlmostComplexStructure.inner_apply_left_eq_neg_swap` the antisymmetry
`⟪J v, w⟫ = -⟪J w, v⟫`, and `TauCeti.AlmostComplexStructure.inner_apply_self` and
`TauCeti.AlmostComplexStructure.inner_self_apply` the orthogonality `⟪J v, v⟫ = ⟪v, J v⟫ = 0`.
Hence `p` and `J p` are orthogonal of equal norm, and Cauchy–Schwarz for the complex inner product
bounds the components of any vector along them
(`TauCeti.AlmostComplexStructure.inner_sq_add_inner_sq_le`). Consequently, by
`TauCeti.AlmostComplexStructure.norm_re_smul_add_im_smul`, the parametrization
`z ↦ Re z • n + Im z • J n` of the complex line of a unit vector `n` is isometric.

The form `⟪J u, v⟫` is the **Kähler form** of `J`, a symplectic form
(`TauCeti.AlmostComplexStructure.kahlerSymplecticForm`) compatible with `J`
(`TauCeti.AlmostComplexStructure.compatible_kahlerSymplecticForm`), whose compatible metric
`ω(u, J v)` is the inner product
(`TauCeti.AlmostComplexStructure.kahlerSymplecticForm_apply_apply`). In finite dimension, a
linear map `S` preserving it satisfies `S J S† = J`
(`TauCeti.AlmostComplexStructure.apply_apply_adjoint_apply`).

Conversely, on a complex normed space whose norm comes from a real inner product, such as
`Re ⟪·, ·⟫_ℂ` on a complex inner product space, multiplication by `i` preserves that inner product
(`TauCeti.AlmostComplexStructure.real_inner_ofComplexModule_ofComplexModule`).

Conversely, on a complex inner product space the imaginary part `Im ⟪·, ·⟫` of the inner product,
when it is given as a symplectic form, is compatible with multiplication by `i`
(`TauCeti.SymplecticForm.compatible_ofComplexModule_of_forall_eq_im_inner`): its associated metric
`Im ⟪v, i w⟫` is the real inner product `Re ⟪v, w⟫`
(`TauCeti.SymplecticForm.apply_ofComplexModule_eq_inner`).

This is the usual Hermitian metric associated with an orthogonal complex structure; see
H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §5.
-/

public section

namespace TauCeti.AlmostComplexStructure

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthogonal almost complex structure preserves norms. -/
@[simp]
theorem norm_apply {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (v : V) : ‖J v‖ = ‖v‖ :=
  (J.toLinearMap.isometryOfInner hJ).norm_map v

/-- For an orthogonal almost complex structure, `(v, w) ↦ ⟪J v, w⟫` is antisymmetric:
`⟪J v, w⟫ = -⟪J w, v⟫`. -/
theorem inner_apply_left_eq_neg_swap {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v w : V) : ⟪J v, w⟫ = -⟪J w, v⟫ := by
  simpa only [innerₗ_apply_apply, real_inner_comm v (J w)] using
    J.bilinForm_apply_left_eq_neg_apply_right (g := innerₗ V) hJ v w

/-- An orthogonal almost complex structure turns every vector by a right angle, `⟪J v, v⟫ = 0`. -/
theorem inner_apply_self {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (v : V) : ⟪J v, v⟫ = 0 := by
  rw [real_inner_comm]
  exact J.bilinForm_apply_apply_self_eq_zero (g := innerₗ V) ⟨fun x y ↦ real_inner_comm y x⟩ hJ v

/-- An orthogonal almost complex structure turns every vector by a right angle, `⟪v, J v⟫ = 0`. -/
theorem inner_self_apply {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (v : V) : ⟪v, J v⟫ = 0 := by
  rw [real_inner_comm, inner_apply_self hJ]

/-- **The complex line of a unit vector is isometric to `ℂ`.** For an orthogonal `J` and a unit
vector `n`, the vectors `n` and `J n` are orthonormal, so `‖Re z • n + Im z • J n‖ = ‖z‖`. -/
theorem norm_re_smul_add_im_smul (J : AlmostComplexStructure V)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {n : V} (hn : ‖n‖ = 1) (z : ℂ) :
    ‖z.re • n + z.im • J n‖ = ‖z‖ := by
  have hJn : ‖J n‖ = 1 := by rw [J.norm_apply hJ, hn]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    J.inner_self_apply hJ, hn, hJn, ← sq]

/-- The complex inner product induced by an orthogonal complex structure, using the original
norm on `V` and the scalar action `J.complexModule`. Its real part is the original inner product.
-/
@[implicit_reducible]
noncomputable def complexInnerProductSpace (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) : InnerProductSpace ℂ V := by
  letI := J.complexModule
  let c : InnerProductSpace.Core ℂ V := by
    have hinner (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ :=
      ({ J.toLinearMap with norm_map' := hJ } : V →ₗᵢ[ℝ] V).inner_map_map v w
    have hswap (v w : V) : ⟪J v, w⟫ = -⟪v, J w⟫ :=
      J.bilinForm_apply_left_eq_neg_apply_right (g := innerₗ V) hinner v w
    refine
      { inner := fun v w ↦ ⟨⟪v, w⟫, ⟪J v, w⟫⟩
        conj_inner_symm := ?_
        re_inner_nonneg := fun v ↦ real_inner_self_nonneg
        add_left := ?_
        smul_left := ?_
        definite := ?_ }
    · intro v w
      apply Complex.ext
      · exact real_inner_comm _ _
      · simp only [Complex.conj_im]
        rw [hswap, neg_neg, real_inner_comm]
    · intro v w x
      apply Complex.ext <;> simp [inner_add_left, map_add]
    · intro v w z
      rw [J.complexModule_smul_def]
      apply Complex.ext <;>
        simp [inner_add_left, inner_smul_left, map_add, map_smul, hswap]; ring
    · intro v hv
      exact inner_self_eq_zero.mp (congrArg Complex.re hv)
  have hnorm (v : V) : Real.sqrt ⟪v, v⟫ = ‖v‖ :=
    (norm_eq_sqrt_real_inner v).symm
  -- Use the core norm only to establish scalar compatibility; the resulting structure below
  -- keeps the original normed additive group, hence also its topology and real scalar action.
  have hsmul (z : ℂ) (v : V) :
      Real.sqrt ⟪z • v, z • v⟫ = ‖z‖ * Real.sqrt ⟪v, v⟫ := by
    let := c.toNormedAddCommGroup
    let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
    exact norm_smul z v
  letI : NormedSpace ℂ V :=
    { norm_smul_le := fun z v ↦ by simpa only [hnorm] using (hsmul z v).le }
  exact
    { inner := c.inner
      conj_inner_symm := c.conj_inner_symm
      add_left := c.add_left
      smul_left := c.smul_left
      norm_sq_eq_re_inner := fun v ↦ norm_sq_eq_re_inner (𝕜 := ℝ) v }

/-- The induced complex inner product uses exactly the complex scalar action determined by `J`.
This equation identifies the inherited module even when the construction is opaque downstream.
-/
@[simp]
lemma complexInnerProductSpace_toModule (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    (J.complexInnerProductSpace hJ).toNormedSpace.toModule = J.complexModule := by
  rfl

/-- The Hermitian structure extends the caller's original real scalar action. -/
lemma complexInnerProductSpace_isScalarTower (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    letI := J.complexInnerProductSpace hJ
    IsScalarTower ℝ ℂ V := by
  let := J.complexInnerProductSpace hJ
  exact J.complexModule_isScalarTower

/-- The scalar action inherited from the Hermitian structure is the action defined by `J`. -/
lemma complexInnerProductSpace_smul_def (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (z : ℂ) (v : V) :
    letI := J.complexInnerProductSpace hJ
    z • v = z.re • v + z.im • J v := by
  let := J.complexInnerProductSpace hJ
  exact J.complexModule_smul_def z v

/-- The Hermitian metric has real part the original metric and imaginary part `⟪J v,w⟫_ℝ`.
-/
@[simp]
lemma complexInnerProductSpace_inner (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (v w : V) :
    letI := J.complexInnerProductSpace hJ
    inner ℂ v w = (inner ℝ v w : ℂ) + Complex.I * (inner ℝ (J v) w : ℂ) := by
  let := J.complexInnerProductSpace hJ
  apply Complex.ext <;> simp <;> rfl

/-- Cauchy–Schwarz for the Hermitian metric of an orthogonal complex structure, in real terms: the
components of `d` along the orthogonal pair `p`, `J p` of equal norms satisfy
`⟪d, J p⟫² + ⟪d, p⟫² ≤ ‖d‖² ‖p‖²`. -/
theorem inner_sq_add_inner_sq_le {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (d p : V) :
    ⟪d, J p⟫ ^ 2 + ⟪d, p⟫ ^ 2 ≤ ‖d‖ ^ 2 * ‖p‖ ^ 2 := by
  let := J.complexInnerProductSpace (norm_apply hJ)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) p d) 2
  simp only [complexInnerProductSpace_inner, Complex.sq_norm, mul_comm Complex.I,
    Complex.normSq_add_mul_I, mul_pow] at h
  rw [real_inner_comm p d, real_inner_comm (J p) d]
  linarith

/-- **A map preserving the Kähler form satisfies `S J S† = J`.** If `S` preserves the form
`⟪J u, v⟫` of an almost complex structure `J`, then `S† J S = J`, so `-J S† J` is a left and hence,
in finite dimension, a right inverse of `S`. -/
theorem apply_apply_adjoint_apply [FiniteDimensional ℝ V] {J : AlmostComplexStructure V}
    {S : V →L[ℝ] V} (hS : ∀ u v, ⟪J (S u), S v⟫ = ⟪J u, v⟫) (w : V) :
    S (J (S.adjoint w)) = J w := by
  have hL (u : V) : S.adjoint (J (S u)) = J u :=
    ext_inner_right ℝ fun v ↦ by rw [ContinuousLinearMap.adjoint_inner_left, hS]
  have hleft : Function.LeftInverse (fun w ↦ -J (S.adjoint (J w))) S := fun u ↦ by
    simp only [hL, J.apply_apply, neg_neg]
  have hsurj : Function.Surjective S :=
    (LinearMap.injective_iff_surjective (f := (S : V →ₗ[ℝ] V))).1 hleft.injective
  simpa [J.apply_apply] using hleft.rightInverse_of_surjective hsurj (J w)

/-- Multiplication by `i` is an orthogonal complex structure on a complex normed space whose norm
comes from a real inner product; for a complex inner product space this real inner product is
`Re ⟪·, ·⟫_ℂ`. -/
theorem real_inner_ofComplexModule_ofComplexModule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (v w : E) :
    ⟪ofComplexModule E v, ofComplexModule E w⟫ = ⟪v, w⟫ :=
  ({ (ofComplexModule E).toLinearMap with
      norm_map' := fun u ↦ by simp [norm_smul] } : E →ₗᵢ[ℝ] E).inner_map_map v w

/-- The **Kähler form** `ω(v, w) = ⟪J v, w⟫` of an orthogonal almost complex structure `J`, as a
symplectic form. It is alternating since `J` turns every vector by a right angle, and it tames
`J`, with `ω(v, J v) = ‖v‖²`. Its compatible metric `ω(·, J ·)` is the inner product
(`TauCeti.AlmostComplexStructure.kahlerSymplecticForm_apply_apply`). -/
noncomputable def kahlerSymplecticForm (J : AlmostComplexStructure V)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) : SymplecticForm V :=
  SymplecticForm.ofTames ((innerₗ V).compl₁₂ J.toLinearMap LinearMap.id) (J := J)
    -- The ascription keeps the type of this proof `IsAlt`, as `ofTames` states it, rather than
    -- its unfolding: otherwise the evaluation lemma `SymplecticForm.ofTames_toBilinForm` does not
    -- match this term.
    (show LinearMap.BilinForm.IsAlt _ from fun v ↦ by simpa using J.inner_apply_self hJ v)
    fun v hv ↦ by simpa [hJ] using real_inner_self_pos.2 hv

/-- The Kähler form of an orthogonal almost complex structure is `ω(v, w) = ⟪J v, w⟫`. -/
@[simp]
theorem kahlerSymplecticForm_apply (J : AlmostComplexStructure V)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v w : V) : J.kahlerSymplecticForm hJ v w = ⟪J v, w⟫ := by
  simp [kahlerSymplecticForm]

/-- The compatible metric of the Kähler form of an orthogonal almost complex structure `J` is the
inner product: `ω(v, J w) = ⟪v, w⟫`. -/
theorem kahlerSymplecticForm_apply_apply (J : AlmostComplexStructure V)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v w : V) : J.kahlerSymplecticForm hJ v (J w) = ⟪v, w⟫ := by
  rw [kahlerSymplecticForm_apply, hJ]

/-- The Kähler form of an orthogonal almost complex structure `J` is compatible with `J`. -/
theorem compatible_kahlerSymplecticForm (J : AlmostComplexStructure V)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) : (J.kahlerSymplecticForm hJ).Compatible J :=
  .of_tames ((SymplecticForm.invariant_iff _ _).2 fun v w ↦ by
      rw [kahlerSymplecticForm_apply, kahlerSymplecticForm_apply, hJ])
    fun v hv ↦ by rw [kahlerSymplecticForm_apply_apply]; exact real_inner_self_pos.2 hv

end TauCeti.AlmostComplexStructure

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A unitary frame makes a complex structure compatible.** Let `Φ : F → V` be an invertible
real-linear map from a complex inner product space carrying `Im ⟪·, ·⟫` to `ω` and multiplication
by `i` to `J`. Then `J` is `ω`-compatible: `ω` is invariant under `J`, and
`ω(Φ v, J (Φ v)) = ‖v‖²`. -/
theorem compatible_of_isInvertible_of_forall_eq_im_inner {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ω : SymplecticForm V) {J : AlmostComplexStructure V}
    {Φ : F →L[ℝ] V} (hΦ : Φ.IsInvertible) (hω : ∀ v w, ω (Φ v) (Φ w) = (inner ℂ v w).im)
    (hJ : ∀ v, J (Φ v) = Φ (Complex.I • v)) : ω.Compatible J := by
  obtain ⟨e, rfl⟩ := hΦ
  refine .of_tames ((ω.invariant_iff _).2 fun v w ↦ ?_) fun v hv ↦ ?_
  · rw [← e.apply_symm_apply v, ← e.apply_symm_apply w]
    simp only [← ContinuousLinearEquiv.coe_coe e, hJ, hω, inner_smul_left, inner_smul_right]
    simp
  · rw [← e.apply_symm_apply v]
    simp only [← ContinuousLinearEquiv.coe_coe e, hJ, hω, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    exact_mod_cast pow_pos (norm_pos_iff.2 ((map_ne_zero_iff _ e.symm.injective).2 hv)) 2

/-- The imaginary part `Im ⟪·, ·⟫` of a complex inner product, as a symplectic form, is compatible
with multiplication by `i`: it is invariant under `i`, and `ω(v, i v) = ‖v‖²`. -/
theorem compatible_ofComplexModule_of_forall_eq_im_inner (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) :
    ω.Compatible (AlmostComplexStructure.ofComplexModule F) :=
  ω.compatible_of_isInvertible_of_forall_eq_im_inner (Φ := .id ℝ F)
    ⟨.refl ℝ F, rfl⟩ hω fun v ↦ by simp [AlmostComplexStructure.ofComplexModule_apply]

/-- When the symplectic form `ω` is `Im ⟪·, ·⟫`, the metric `ω(·, i ·)` is the real inner product
`Re ⟪·, ·⟫`. -/
theorem apply_ofComplexModule_eq_inner (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (v w : F) :
    ω v (AlmostComplexStructure.ofComplexModule F w) =
      @inner ℝ F InnerProductSpace.complexToReal.toInner v w := by
  rw [hω, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right, real_inner_eq_re_inner ℂ]
  simp

end TauCeti.SymplecticForm
