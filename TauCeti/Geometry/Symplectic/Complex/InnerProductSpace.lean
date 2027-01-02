/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# The complex inner product of an orthogonal complex structure

An orthogonal almost complex structure `J` on a real inner product space gives a complex
inner product `⟨v,w⟩ = ⟪v,w⟫_ℝ + i ⟪J v,w⟫_ℝ` on `J.complexModule`.
The construction preserves the original norm and real scalar action. It is a named choice of
structure rather than a global instance, since it depends on `J`.

When the map in `TauCeti.AlmostComplexStructure.ofLinearMap` is a linear isometry, the resulting
almost complex structure is orthogonal even on a seminormed space
(`TauCeti.AlmostComplexStructure.real_inner_ofLinearMap_ofLinearMap`). Orthogonality also
passes along complex-linear isometric equivalences
(`TauCeti.AlmostComplexStructure.inner_apply_apply_of_isComplexLinearMap`), and an almost complex
structure with a unitary frame, an orthonormal basis `(e_j, J e_j)_j`, is orthogonal
(`TauCeti.AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis_sum`).

`TauCeti.AlmostComplexStructure.norm_apply` supplies norm preservation from preservation of the
real inner product, and `TauCeti.AlmostComplexStructure.inner_apply_apply_of_norm_apply` the
converse; `TauCeti.AlmostComplexStructure.inner_apply_left_eq_neg_swap` the antisymmetry
`⟪J v, w⟫ = -⟪J w, v⟫`, and `TauCeti.AlmostComplexStructure.inner_apply_self` and
`TauCeti.AlmostComplexStructure.inner_self_apply` the orthogonality `⟪J v, v⟫ = ⟪v, J v⟫ = 0`.
Hence `p` and `J p` are orthogonal of equal norm, and Cauchy–Schwarz for the complex inner product
bounds the components of any vector along them
(`TauCeti.AlmostComplexStructure.inner_sq_add_inner_sq_le`). Consequently, by
`TauCeti.AlmostComplexStructure.norm_re_smul_add_im_smul`, the parametrization
`z ↦ Re z • n + Im z • J n` of the complex line of a unit vector `n` is isometric.
A map commuting with `J` and preserving the form `⟪J ·, ·⟫` is likewise an isometry
(`TauCeti.AlmostComplexStructure.norm_map_of_commute`).

Moving `J` across the trace of a bilinear form `β` over an orthonormal basis `f` changes its sign,
`∑ᵢ β(J fᵢ, fᵢ) = -∑ᵢ β(fᵢ, J fᵢ)` (`TauCeti.AlmostComplexStructure.sum_apply_apply_left_eq_neg`).

In finite dimension, a linear map `S` preserving the form `⟪J u, v⟫` satisfies `S J S† = J`
(`TauCeti.AlmostComplexStructure.apply_apply_adjoint_apply`), and on a complete space an orthogonal
`J` moves little under a perturbation of `S†S`
(`TauCeti.AlmostComplexStructure.norm_apply_adjoint_apply_sub_le`).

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

section Orthogonality

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthogonal almost complex structure preserves norms. -/
@[simp]
theorem norm_apply {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (v : V) : ‖J v‖ = ‖v‖ :=
  (J.toLinearMap.isometryOfInner hJ).norm_map v

/-- An almost complex structure preserving norms preserves the real inner product. This is the
converse of `TauCeti.AlmostComplexStructure.norm_apply`. -/
theorem inner_apply_apply_of_norm_apply {J : AlmostComplexStructure V}
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ :=
  (LinearMap.norm_map_iff_inner_map_map J.toLinearMap).mp hJ v w

/-- The almost complex structure induced by a linear isometry is orthogonal. -/
theorem real_inner_ofLinearMap_ofLinearMap {F : Type*} [FunLike F V V]
    [LinearIsometryClass F ℝ V V] (T : F) (hT : ∀ v, T (T v) = -v) (v w : V) :
    ⟪ofLinearMap T hT v, ofLinearMap T hT w⟫ = ⟪v, w⟫ :=
  inner_apply_apply_of_norm_apply (fun u ↦ by
    rw [ofLinearMap_apply, SemilinearIsometryClass.norm_map]) v w

/-- Orthogonality passes along a complex-linear linear isometry equivalence: if `J` is orthogonal
and `f` intertwines `J` with `J'`, then `J'` is orthogonal. -/
theorem inner_apply_apply_of_isComplexLinearMap {V' : Type*} [SeminormedAddCommGroup V']
    [InnerProductSpace ℝ V'] {J : AlmostComplexStructure V} {J' : AlmostComplexStructure V'}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {f : V ≃ₗᵢ[ℝ] V'}
    (hf : IsComplexLinearMap J J' f.toLinearMap) (v w : V') : ⟪J' v, J' w⟫ = ⟪v, w⟫ := by
  have hfJ : ∀ v, f (J v) = J' (f v) := (isComplexLinearMap_iff_apply J J' f.toLinearMap).1 hf
  obtain ⟨v, rfl⟩ := f.surjective v
  obtain ⟨w, rfl⟩ := f.surjective w
  rw [← hfJ, ← hfJ, f.inner_map_map, f.inner_map_map, hJ]

end Orthogonality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An almost complex structure with a **unitary frame**, an orthonormal basis of the form
`(e_j, J e_j)_j`, is orthogonal. -/
theorem inner_apply_apply_of_orthonormalBasis_sum {κ : Type*} [Fintype κ]
    {J : AlmostComplexStructure V} {e : OrthonormalBasis (κ ⊕ κ) ℝ V}
    (he : ∀ j, e (.inr j) = J (e (.inl j))) (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ := by
  classical
  have hon := orthonormal_iff_ite.1 e.orthonormal
  have hr (j : κ) : J (e (.inr j)) = -e (.inl j) := by rw [he, J.apply_apply]
  -- `J` permutes the unitary frame up to sign, so it is an isometry.
  have hf : Orthonormal ℝ (J.toLinearMap ∘ e.toBasis) := by
    rw [orthonormal_iff_ite]
    rintro (j | j) (j' | j') <;> simp [← he, hr, hon]
  exact (J.toLinearMap.isometryOfOrthonormal (by simp) hf).inner_map_map v w

/-- A map `C` commuting with an almost complex structure `J` and preserving the form `⟪J ·, ·⟫`
is an isometry. -/
theorem norm_map_of_commute (J : AlmostComplexStructure V) {C : V → V}
    (hCJ : ∀ v, C (J v) = J (C v)) (hCω : ∀ v w, ⟪J (C v), C w⟫ = ⟪J v, w⟫) (v : V) :
    ‖C v‖ = ‖v‖ := by
  have h := hCω (J v) v
  simp only [hCJ, apply_apply, inner_neg_left, neg_inj] at h
  simpa [real_inner_self_eq_norm_sq] using h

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

/-- **Moving an orthogonal `J` across a trace.** For an almost complex structure `J` preserving
the inner product, a bilinear form `β` and an orthonormal basis `f`,
`∑ᵢ β(J fᵢ, fᵢ) = -∑ᵢ β(fᵢ, J fᵢ)`, since `J` is skew-adjoint. -/
theorem sum_apply_apply_left_eq_neg (J : AlmostComplexStructure V)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (β : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) :
    ∑ i, β (J (f i)) (f i) = -∑ i, β (f i) (J (f i)) := by
  have h₁ (i : ι) : β (J (f i)) (f i) = ∑ j, ⟪f j, J (f i)⟫ * β (f j) (f i) := by
    conv_lhs => rw [← f.sum_repr' (J (f i))]
    simp
  have h₂ (j : ι) : β (f j) (J (f j)) = ∑ i, ⟪f i, J (f j)⟫ * β (f j) (f i) := by
    conv_lhs => rw [← f.sum_repr' (J (f j))]
    simp
  calc ∑ i, β (J (f i)) (f i) = ∑ i, ∑ j, -(⟪f i, J (f j)⟫ * β (f j) (f i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h₁]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm, inner_apply_left_eq_neg_swap hJ, real_inner_comm (f i), neg_mul]
    _ = -∑ j, β (f j) (J (f j)) := by
        rw [Finset.sum_comm]
        simp [h₂, Finset.sum_neg_distrib]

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
    have hinner (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ := inner_apply_apply_of_norm_apply hJ v w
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

/-- **Perturbing the adjoint square moves an orthogonal complex structure little.** If
`‖S - 1‖ ≤ ε`, then `J S†S` is within `(2 + ε) ε` of `J`. -/
theorem norm_apply_adjoint_apply_sub_le [CompleteSpace V] {J : AlmostComplexStructure V}
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) {S : V →L[ℝ] V} {ε : ℝ} (hS : ‖S - 1‖ ≤ ε) (v : V) :
    ‖J (S.adjoint (S v)) - J v‖ ≤ (2 + ε) * ε * ‖v‖ := by
  rw [← J.apply_sub, norm_apply hJ]
  have hε : 0 ≤ ε := (norm_nonneg _).trans hS
  exact (star S * S - 1).le_of_opNorm_le
    ((TauCeti.norm_star_mul_self_sub_one_le S).trans (by rw [mul_comm]; gcongr)) v

/-- Multiplication by `i` is an orthogonal complex structure on a complex normed space whose norm
comes from a real inner product; for a complex inner product space this real inner product is
`Re ⟪·, ·⟫_ℂ`. -/
theorem real_inner_ofComplexModule_ofComplexModule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (v w : E) :
    ⟪ofComplexModule E v, ofComplexModule E w⟫ = ⟪v, w⟫ :=
  ({ (ofComplexModule E).toLinearMap with
      norm_map' := fun u ↦ by simp [norm_smul] } : E →ₗᵢ[ℝ] E).inner_map_map v w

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
