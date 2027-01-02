/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.NormedAlgebra
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RootBounds.Basic
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Root bounds of smooth functions of uniform moderate growth on `GLₙ(𝔸)`

Let `K` be a number field with adele ring `𝔸 = K_∞ × 𝔸_f`. The smooth functions of finite level on
`G × D` (`TauCeti.adelicSmoothFunctions`) are defined for a Lie group `G`. For `GLₙ(𝔸)` this file
takes for `G` the units `Rˣ` of a finite-dimensional normed real algebra `R`, together with a
continuous ring homomorphism `e : Mₙ(K_∞) → R`, for instance `R = ∏_w Mₙ(K_w)`, or `R = Mₙ(ℝ)` for
`K = ℚ`. The pair `(e(g_∞), g_f)` defines a homomorphism `GLₙ(𝔸) → Rˣ × GLₙ(𝔸_f)`.

The main result is that the pullback to `GLₙ(𝔸)` of a smooth function `f` of uniform moderate growth
satisfies the bounds `TauCeti.GlobalNumberFields.HasRootBounds` along the root subgroups. So `f`
decays rapidly in the height of a frequency `c ∈ K` along a conjugate of a root subgroup, up to
powers of the heights of the conjugating element and of the variable of `f`, and the exponent for
the latter does not depend on the rate of decay.

For the bounds at the infinite places, `k e_{ab}(s y) k⁻¹` is `exp(s Y)` for an element `Y` of
square zero, of size at most a constant times `‖y‖ ‖k‖²`. The iterated differences of `f` along `s`
are then bounded by the iterated derivatives of `f` along `Y`, which all have the same growth
exponent.

## Main definitions

* `TauCeti.GlobalNumberFields.adelicGLToUnitsProd`: the homomorphism `GLₙ(𝔸) → Rˣ × GLₙ(𝔸_f)`
  defined by `e`.
* `TauCeti.GlobalNumberFields.adelicGLEquivUnitsProd`: it is an isomorphism of topological groups if
  `e` is an isomorphism of topological rings.

## Main results

* `TauCeti.GlobalNumberFields.exists_hasRootBounds_comp_adelicGLToUnitsProd`: smooth functions of
  uniform moderate growth have root bounds.
* `TauCeti.GlobalNumberFields.exists_norm_mul_mulHeight₁_pow_le_of_mem_uniformGrowth`: their
  decay in the height of a frequency along a conjugate of a root subgroup.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge Tracts
  in Mathematics 113 (1995), §I.2.10.
-/

public section

noncomputable section

open Height IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.GeneralLinearGroup
  NumberField
open scoped ContDiff Manifold NNReal NumberField.AdeleRing
  NumberField.InfinitePlace.Completion TensorProduct

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Separating the infinite places -/

section Semiring

variable {R : Type*} [Semiring R]

/-- For a ring homomorphism `e` from the matrices over `K_∞` to `R`, the homomorphism
`g ↦ (e(g_∞), g_f)` from `GLₙ(𝔸)` to `Rˣ × GLₙ(𝔸_f)`. -/
def adelicGLToUnitsProd (e : Matrix ι ι (InfiniteAdeleRing K) →+* R) :
    GL ι 𝔸[K] →* Rˣ × GL ι 𝔸ᶠ[K] :=
  -- `𝔸[K]` is by definition the product `K_∞ × 𝔸_f`, with the product ring structure and topology,
  -- so that `GeneralLinearGroup.prodEquiv` and its lemmas apply here and below.
  ((Units.map (e : Matrix ι ι (InfiniteAdeleRing K) →* R)).prodMap (MonoidHom.id _)).comp
    (GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K]).toMonoidHom

/-- The two components of `adelicGLToUnitsProd e g`: `e(g_∞)` and `g_f`. -/
@[simp]
theorem adelicGLToUnitsProd_apply (e : Matrix ι ι (InfiniteAdeleRing K) →+* R) (g : GL ι 𝔸[K]) :
    adelicGLToUnitsProd e g =
      (Units.map (e : Matrix ι ι (InfiniteAdeleRing K) →* R)
        (GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]) g),
        GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) g) :=
  (rfl)

/-- The homomorphism `adelicGLToUnitsProd e` is continuous if `e` is. -/
@[fun_prop]
theorem continuous_adelicGLToUnitsProd [TopologicalSpace R]
    {e : Matrix ι ι (InfiniteAdeleRing K) →+* R} (he : Continuous e) :
    Continuous (adelicGLToUnitsProd e : GL ι 𝔸[K] → Rˣ × GL ι 𝔸ᶠ[K]) :=
  ((Continuous.units_map _ he).prodMap continuous_id).comp
    (GeneralLinearGroup.continuous_prodEquiv (R := InfiniteAdeleRing K) (S := 𝔸ᶠ[K]))

/-- For an isomorphism `e` of topological rings from the matrices over `K_∞` to `R`, the isomorphism
`g ↦ (e(g_∞), g_f)` of topological groups from `GLₙ(𝔸)` to `Rˣ × GLₙ(𝔸_f)`. -/
def adelicGLEquivUnitsProd [TopologicalSpace R] (e : Matrix ι ι (InfiniteAdeleRing K) ≃+* R)
    (he : Continuous e) (he' : Continuous e.symm) : GL ι 𝔸[K] ≃ₜ* Rˣ × GL ι 𝔸ᶠ[K] where
  toMulEquiv := (GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K]).trans
    ((Units.mapEquiv e.toMulEquiv).prodCongr (MulEquiv.refl _))
  continuous_toFun := continuous_adelicGLToUnitsProd (e := e.toRingHom) he
  continuous_invFun := (GeneralLinearGroup.continuous_prodEquiv_symm
    (R := InfiniteAdeleRing K) (S := 𝔸ᶠ[K])).comp
      ((Continuous.units_map (e.symm : R →* Matrix ι ι (InfiniteAdeleRing K)) he').prodMap
        continuous_id)

@[simp]
theorem adelicGLEquivUnitsProd_apply [TopologicalSpace R]
    (e : Matrix ι ι (InfiniteAdeleRing K) ≃+* R) (he : Continuous e) (he' : Continuous e.symm)
    (g : GL ι 𝔸[K]) :
    adelicGLEquivUnitsProd e he he' g =
      adelicGLToUnitsProd (e : Matrix ι ι (InfiniteAdeleRing K) →+* R) g :=
  (rfl)

@[simp]
theorem coe_adelicGLEquivUnitsProd [TopologicalSpace R]
    (e : Matrix ι ι (InfiniteAdeleRing K) ≃+* R) (he : Continuous e) (he' : Continuous e.symm) :
    (adelicGLEquivUnitsProd e he he' : GL ι 𝔸[K] →* Rˣ × GL ι 𝔸ᶠ[K]) =
      adelicGLToUnitsProd (e : Matrix ι ι (InfiniteAdeleRing K) →+* R) :=
  MonoidHom.ext (adelicGLEquivUnitsProd_apply e he he')

/-- The component at infinity of the inverse of `adelicGLEquivUnitsProd`. -/
@[simp]
theorem map_fst_adelicGLEquivUnitsProd_symm [TopologicalSpace R]
    (e : Matrix ι ι (InfiniteAdeleRing K) ≃+* R) (he : Continuous e) (he' : Continuous e.symm)
    (x : Rˣ × GL ι 𝔸ᶠ[K]) :
    GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K])
        ((adelicGLEquivUnitsProd e he he').symm x) =
      Units.map (e.symm : R →* Matrix ι ι (InfiniteAdeleRing K)) x.1 := by
  have h := congrArg Prod.fst ((adelicGLEquivUnitsProd e he he').apply_symm_apply x)
  rw [adelicGLEquivUnitsProd_apply, adelicGLToUnitsProd_apply] at h
  refine Units.ext (e.injective ?_)
  simpa using congrArg Units.val h

/-- The finite component of the inverse of `adelicGLEquivUnitsProd`. -/
@[simp]
theorem map_snd_adelicGLEquivUnitsProd_symm [TopologicalSpace R]
    (e : Matrix ι ι (InfiniteAdeleRing K) ≃+* R) (he : Continuous e) (he' : Continuous e.symm)
    (x : Rˣ × GL ι 𝔸ᶠ[K]) :
    GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K])
        ((adelicGLEquivUnitsProd e he he').symm x) = x.2 := by
  have h := congrArg Prod.snd ((adelicGLEquivUnitsProd e he he').apply_symm_apply x)
  rwa [adelicGLEquivUnitsProd_apply, adelicGLToUnitsProd_apply] at h

/-- The two components of a conjugate of an elementary matrix. -/
private theorem adelicGLToUnitsProd_conj_transvectionUnit
    (e : Matrix ι ι (InfiniteAdeleRing K) →+* R) (k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b)
    (t : 𝔸[K]) :
    adelicGLToUnitsProd e (k * transvectionUnit hab t * k⁻¹) =
      (Units.map (e : Matrix ι ι (InfiniteAdeleRing K) →* R)
        (GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]) k *
          transvectionUnit hab t.1 *
          (GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]) k)⁻¹),
        GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) k *
          transvectionUnit hab t.2 *
          (GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) k)⁻¹) := by
  simp only [adelicGLToUnitsProd_apply, map_mul, map_inv, map_transvectionUnit, RingHom.coe_fst,
    RingHom.coe_snd, Prod.mk_mul_mk, Prod.inv_mk]

end Semiring

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

omit [NumberField K] in
/-- A continuous ring homomorphism from the matrices over `K_∞` to a normed real algebra is a
continuous real linear map for the componentwise real structure on the matrices. -/
private theorem exists_continuousLinearMap_eq {e : Matrix ι ι (InfiniteAdeleRing K) →+* R}
    (he : Continuous e) :
    ∃ L : (ι → ι → ∀ w : InfinitePlace K, w.Completion) →L[ℝ] R,
      ∀ X : Matrix ι ι (InfiniteAdeleRing K), L (fun i j w ↦ X i j w) = e X :=
  -- `InfiniteAdeleRing K` is by definition the product of the completions, and a matrix is by
  -- definition the function of its entries
  ⟨AddMonoidHom.toRealLinearMap (⟨⟨fun X ↦ e (.of X), map_zero e⟩, fun _ _ ↦ map_add e _ _⟩ :
    (ι → ι → ∀ w : InfinitePlace K, w.Completion) →+ R) he, fun _ ↦ rfl⟩

/-- **Conjugates of root subgroups over `K_∞` as one-parameter subgroups.** Let `k ∈ GLₙ(K_∞)` be
such that the entries of `k` and `k⁻¹` have all components of norm at most `B`, and let `y ∈ K_∞`
have components of norm at most `r`. Then there is `Y ∈ R`, of norm at most a constant times
`r B²`, such that `e` sends `k e_{ab}(s y) k⁻¹` to `exp(s Y)` for all real `s`. The constant depends
only on `e`. -/
private theorem exists_map_conj_transvectionUnit_eq_expUnit [CompleteSpace R]
    {e : Matrix ι ι (InfiniteAdeleRing K) →+* R} (he : Continuous e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : GL ι (InfiniteAdeleRing K)) {a b : ι} (hab : a ≠ b)
      (y : InfiniteAdeleRing K) (r B : ℝ), (∀ w, ‖y w‖ ≤ r) → (∀ q w, ‖k.entriesAndInv q w‖ ≤ B) →
      ∃ Y : R, ‖Y‖ ≤ C * r * B ^ 2 ∧ ∀ (s : ℝ) (z : InfiniteAdeleRing K), (∀ w, z w = s • y w) →
        Units.map (e : Matrix ι ι (InfiniteAdeleRing K) →* R) (k * transvectionUnit hab z * k⁻¹) =
          expUnit (s • Y) := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eq he
  refine ⟨‖L‖, L.opNorm_nonneg, fun k a b hab y r B hy hB ↦ ?_⟩
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hr : 0 ≤ r := (norm_nonneg _).trans (hy w₀)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (.inl (a, a)) w₀)
  -- `X z = u (z v)` with `u` the column `a` of `k` and `v` the row `b` of `k⁻¹`
  let X (z : InfiniteAdeleRing K) : Matrix ι ι (InfiniteAdeleRing K) :=
    vecMulVec (k.val.col a) (z • (k⁻¹).val.row b)
  have hX (z : InfiniteAdeleRing K) (i j : ι) (w : InfinitePlace K) :
      X z i j w = k.entriesAndInv (.inl (i, a)) w * (z w * k.entriesAndInv (.inr (b, j)) w) := by
    simp only [X, entriesAndInv_inl, entriesAndInv_inr, vecMulVec_apply, col_apply, row_apply,
      Pi.smul_apply, smul_eq_mul, InfiniteAdeleRing.mul_apply]
  have hXX : X y ^ 2 = 0 := by
    have h : (k⁻¹).val.row b ⬝ᵥ k.val.col a = 0 :=
      (mul_apply' ..).symm.trans ((congrFun₂ (Units.inv_mul k) b a).trans (one_apply_ne hab.symm))
    rw [sq, vecMulVec_mul_vecMulVec, smul_dotProduct, h, smul_zero, zero_smul, vecMulVec_zero]
  refine ⟨e (X y), ?_, fun s z hz ↦ Units.ext ?_⟩
  · rw [mul_assoc, ← hL]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ L.opNorm_nonneg)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
    rw [hX, norm_mul, norm_mul]
    calc _ ≤ B * (r * B) := by
          gcongr
          exacts [hB _ w, hy w, hB _ w]
      _ = _ := by ring
  · have hXz : e (X z) = s • e (X y) := by
      rw [← hL, ← hL, ← map_smul]
      congr 1
      funext i j w
      simp only [Pi.smul_apply, hX, hz, smul_mul_assoc, mul_smul_comm]
    have hsq : (s • e (X y)) ^ 2 = 0 := by rw [smul_pow, ← map_pow, hXX, map_zero, smul_zero]
    rw [expUnit_coe, NormedSpace.exp_eq_one_add_of_sq_eq_zero ℝ hsq, ← hXz, ← map_one e, ← map_add]
    refine congrArg e ?_
    rw [Units.val_mul, Units.val_mul, coe_transvectionUnit_eq_one_add_single]
    exact GeneralLinearGroup.coe_mul_one_add_single_mul_inv k a b z

/-- **Root subgroups at the infinite places as one-parameter subgroups.** For `k ∈ GLₙ(𝔸)` and
`y ∈ K_∞` with components of norm at most `r`, there is `Y ∈ R`, of norm at most a constant times
`r ‖k‖²`, such that the homomorphism defined by `e` sends `k e_{ab}(s y) k⁻¹` to `(exp(s Y), 1)` for
all real `s`. The constant depends only on `e`. -/
private theorem exists_adelicGLToUnitsProd_conj_transvectionUnit_eq [CompleteSpace R]
    {e : Matrix ι ι (InfiniteAdeleRing K) →+* R} (he : Continuous e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b)
      (y : InfiniteAdeleRing K) (r : ℝ), (∀ w, ‖y w‖ ≤ r) →
      ∃ Y : R, ‖Y‖ ≤ C * r * dualAugmentedHeight k ^ 2 ∧
        ∀ (s : ℝ) (t : 𝔸[K]), (∀ w, t.1 w = s • y w) → t.2 = 0 →
          adelicGLToUnitsProd e (k * transvectionUnit hab t * k⁻¹) = (expUnit (s • Y), 1) := by
  obtain ⟨C, hC, h⟩ := exists_map_conj_transvectionUnit_eq_expUnit he
  refine ⟨C, hC, fun k a b hab y r hy ↦ ?_⟩
  obtain ⟨Y, hY, hYs⟩ := h (GeneralLinearGroup.map (RingHom.fst _ 𝔸ᶠ[K]) k) hab y r
    (dualAugmentedHeight k) hy
    (fun q w ↦ by rw [entriesAndInv_map]; exact norm_entriesAndInv_fst_le k q w)
  refine ⟨Y, hY, fun s t ht1 ht2 ↦ ?_⟩
  rw [adelicGLToUnitsProd_conj_transvectionUnit, hYs s t.1 ht1, ht2, transvectionUnit_zero, mul_one,
    mul_inv_cancel]

/-! ### The three bounds -/

/-- **Iterated differences along root subgroups at the infinite places.** For a smooth function `f`
of uniform growth of exponent `n`, with respect to a height that pulls back to a function of
moderate growth on `GLₙ(𝔸)`. -/
private theorem exists_norm_sum_adelicGLToUnitsProd_le [FiniteDimensional ℝ R]
    {e : Matrix ι ι (InfiniteAdeleRing K) →+* R} (he : Continuous e)
    {H : Rˣ × GL ι 𝔸ᶠ[K] → ℝ} (h1 : ∀ x, 1 ≤ H x) {C₀ : ℝ} {A₀ n : ℕ} (hC₀ : 0 ≤ C₀)
    (hH : ∀ g, H (adelicGLToUnitsProd e g) ≤ C₀ * dualAugmentedHeight g ^ A₀)
    {f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ (GL ι 𝔸ᶠ[K])}
    (hf : f ∈ adelicSmoothFunctions.uniformGrowth 𝓘(ℝ, R) H n) (N : ℕ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧
      ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (t : 𝔸[K]) (r : ℝ), t.2 = 0 → r ≤ 1 →
        (∀ w, ‖t.1 w‖ ≤ r) →
        ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j *
            f.val (adelicGLToUnitsProd e (g * (k * transvectionUnit hab t * k⁻¹) ^ j))‖ ≤
          C * r ^ N * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ (A₀ * n) := by
  obtain ⟨c, hc₀, hc⟩ := exists_adelicGLToUnitsProd_conj_transvectionUnit_eq he
  obtain ⟨B, hB₀, hB⟩ := exists_dualAugmentedHeight_transvectionUnit_le ι
    (isCompact_closedAdeleBox K N)
  obtain ⟨C, hC, hD⟩ := adelicSmoothFunctions.exists_norm_derivedAction_pow_le
    (fun x ↦ zero_le_one.trans (h1 x)) N hf
  refine ⟨C * c ^ N * (C₀ * B ^ A₀) ^ n, 2 * N + 2 * (A₀ * n), by positivity,
    fun g k a b hab t r ht2 hr₁ hr ↦ ?_⟩
  obtain ⟨Y, hY, hsplit⟩ := hc k hab t.1 r hr
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have _ : 0 ≤ r := (norm_nonneg _).trans (hr w₀)
  have hk := (dualAugmentedHeight_pos k).le
  have hg := (dualAugmentedHeight_pos g).le
  set x := adelicGLToUnitsProd e g
  have hmul (s : ℝ) (t' : 𝔸[K]) (h1 : ∀ w, t'.1 w = s • t.1 w) (h2 : t'.2 = 0) :
      adelicGLToUnitsProd e (g * (k * transvectionUnit hab t' * k⁻¹)) =
        (x.1 * expUnit (s • Y), x.2) := by
    rw [map_mul, hsplit s t' h1 h2, Prod.mul_def, mul_one]
  have hval (j : ℕ) : adelicGLToUnitsProd e (g * (k * transvectionUnit hab t * k⁻¹) ^ j) =
      (x.1 * expUnit ((j : ℝ) • Y), x.2) := by
    rw [conj_pow, transvectionUnit_pow, hmul j]
    · intro w
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, AdeleRing.fst_mul, InfiniteAdeleRing.mul_apply,
        AdeleRing.fst_natCast, InfiniteAdeleRing.natCast_apply]
    · rw [Prod.snd_mul, ht2, mul_zero]
  simp only [hval]
  -- bound the iterated derivatives along `Y` at the points between `g` and `g k e_{ab}(N t) k⁻¹`
  refine (adelicSmoothFunctions.norm_alternating_sum_apply_mul_expUnit_le Y f x.1 x.2 N
    (B := C * ‖Y‖ ^ N * (C₀ * (dualAugmentedHeight g *
      (dualAugmentedHeight k * B * dualAugmentedHeight k)) ^ A₀) ^ n) fun s hs ↦ ?_).trans ?_
  · -- an adele is by definition a pair, and an infinite adele a family over the completions
    let ts : 𝔸[K] := ((fun w ↦ s • t.1 w : ∀ w : InfinitePlace K, w.Completion), 0)
    have hts : ts ∈ closedAdeleBox K N := by
      refine mem_closedAdeleBox.2 ⟨fun w ↦ ?_, zero_mem _⟩
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      simpa using mul_le_mul hs.2 ((hr w).trans hr₁) (norm_nonneg _) (Nat.cast_nonneg N)
    refine (hD Y _).trans ?_
    rw [Real.rpow_natCast, ← hmul s ts (fun _ ↦ rfl) rfl]
    have hle : dualAugmentedHeight (g * (k * transvectionUnit hab ts * k⁻¹)) ≤
        dualAugmentedHeight g * (dualAugmentedHeight k * B * dualAugmentedHeight k) :=
      (dualAugmentedHeight_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((dualAugmentedHeight_conj_le _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB hab ts hts) hk) hk)) hg)
    have hpos := (dualAugmentedHeight_pos (g * (k * transvectionUnit hab ts * k⁻¹))).le
    have hH₀ := zero_le_one.trans (h1 (adelicGLToUnitsProd e
      (g * (k * transvectionUnit hab ts * k⁻¹))))
    gcongr
    exact (hH _).trans (by gcongr)
  · calc _ ≤ C * (c * r * dualAugmentedHeight k ^ 2) ^ N * (C₀ * (dualAugmentedHeight g *
          (dualAugmentedHeight k * B * dualAugmentedHeight k)) ^ A₀) ^ n := by gcongr
      _ = _ := by ring

/-- **Invariance under root subgroups at the finite places** of a smooth function of finite
level. -/
private theorem exists_apply_adelicGLToUnitsProd_mul_eq [CompleteSpace R]
    (e : Matrix ι ι (InfiniteAdeleRing K) →+* R)
    (f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ (GL ι 𝔸ᶠ[K])) :
    ∃ d : K, d ≠ 0 ∧ ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (D : ℕ),
      (∀ s, (D : 𝔸ᶠ[K]) * (k.entriesAndInv s).2 ∈ integralAdeles (𝓞 K) K) →
      ∀ t : 𝔸[K], t.1 = 0 → (∃ u ∈ integralAdeles (𝓞 K) K,
        t.2 = algebraMap K 𝔸ᶠ[K] (d * D ^ 2) * u) →
      f.val (adelicGLToUnitsProd e (g * (k * transvectionUnit hab t * k⁻¹))) =
        f.val (adelicGLToUnitsProd e g) := by
  obtain ⟨U, hU⟩ := adelicSmoothFunctions.mem_iff.1 f.property
  obtain ⟨J, hJ, hJU⟩ := (hasBasis_nhds_one_principalLevel (R := 𝓞 K) K ι).mem_iff.1
    (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  refine ⟨r, RingOfIntegers.coe_ne_zero_iff.2 hr0, fun g k a b hab D hD t ht1 ⟨u, hu, ht2⟩ ↦ ?_⟩
  have hconj : adelicGLToUnitsProd e (k * transvectionUnit hab t * k⁻¹) =
      (1, GeneralLinearGroup.map (RingHom.snd _ _) k * transvectionUnit hab t.2 *
        (GeneralLinearGroup.map (RingHom.snd _ _) k)⁻¹) := by
    rw [adelicGLToUnitsProd_conj_transvectionUnit, ht1, transvectionUnit_zero, mul_one,
      mul_inv_cancel, map_one]
  have ht : t.2 = algebraMap (𝓞 K) 𝔸ᶠ[K] r * (D : 𝔸ᶠ[K]) ^ 2 * u := by
    rw [ht2, map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply]
  rw [map_mul, hconj, Prod.mul_def, mul_one, ht]
  exact mem_rightTranslationStabilizer.1 ((adelicSmoothFunctions.mem_level_iff.1 hU).2 _
    (hJU (mul_transvectionUnit_mul_inv_mem_principalLevel hr hab
      (fun s ↦ by rw [entriesAndInv_map]; exact hD s) hu))) _

/-! ### Smooth functions of uniform moderate growth -/

variable [FiniteDimensional ℝ R] {e : Matrix ι ι (InfiniteAdeleRing K) →+* R}
  {H : Rˣ × GL ι 𝔸ᶠ[K] → ℝ}
  {f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ (GL ι 𝔸ᶠ[K])} {n : ℝ}

/-- **Smooth functions of uniform moderate growth have root bounds.** Let `e` be a continuous ring
homomorphism from the matrices over `K_∞` to a finite-dimensional normed real algebra `R`, and let
`H ≥ 1` be a height on `Rˣ × GLₙ(𝔸_f)` whose pullback to `GLₙ(𝔸)` has moderate growth. Then the
pullback to `GLₙ(𝔸)` of every smooth function `f` of finite level, all of whose derivatives are
`O(Hⁿ)` for one real `n`, satisfies `HasRootBounds` for some exponent. No invariance of `f` under a
discrete subgroup is needed. -/
theorem exists_hasRootBounds_comp_adelicGLToUnitsProd (he : Continuous e) (h1 : ∀ x, 1 ≤ H x)
    (hH : HasModerateGrowth dualAugmentedHeight fun g ↦ H (adelicGLToUnitsProd e g))
    (hf : f ∈ adelicSmoothFunctions.uniformGrowth 𝓘(ℝ, R) H n) :
    ∃ M, HasRootBounds (fun g ↦ f.val (adelicGLToUnitsProd e g)) M := by
  obtain ⟨m, hnm⟩ := exists_nat_ge n
  have hm := adelicSmoothFunctions.uniformGrowth_monotone h1 hnm hf
  obtain ⟨C₀, A₀, hC₀, hHnorm⟩ := hH.exists_nonneg_nat one_le_dualAugmentedHeight
  have hH' g := (Real.le_norm_self _).trans (hHnorm g)
  have h0 (x) : 0 ≤ H x := zero_le_one.trans (h1 x)
  obtain ⟨C, hC, hCf⟩ := adelicSmoothFunctions.exists_norm_derivedAction_pow_le h0 0 hm
  refine ⟨A₀ * m, ⟨C * C₀ ^ m, by positivity, fun g ↦ ?_⟩,
    exists_norm_sum_adelicGLToUnitsProd_le he h1 hC₀ hH' hm,
    exists_apply_adelicGLToUnitsProd_mul_eq e f⟩
  have h := hCf 0 (adelicGLToUnitsProd e g)
  rw [pow_zero, one_apply_eq_self, pow_zero, mul_one, Real.rpow_natCast] at h
  have := h0 (adelicGLToUnitsProd e g)
  calc _ ≤ C * H (adelicGLToUnitsProd e g) ^ m := h
    _ ≤ C * (C₀ * dualAugmentedHeight g ^ A₀) ^ m := by
        gcongr
        exact hH' g
    _ = _ := by ring

/-- **Decay of a smooth function in the height of a frequency.** In the situation of
`exists_hasRootBounds_comp_adelicGLToUnitsProd`, let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`, and let `φ` be the pullback of `f` to `GLₙ(𝔸)`. There is an exponent `M` such that
for every `N` there are `C` and `A` with `‖φ(g)‖ h(c)ᴺ ≤ C ‖k‖ᴬ ‖g‖ᴹ`, where `h(c)` is the relative
height, for all `a ≠ b`, `c ∈ K` and `g, k ∈ GLₙ(𝔸)` such that `φ(g k e_{ab}(t) k⁻¹) = ψ(t c) φ(g)`
for all `t`. -/
theorem exists_norm_mul_mulHeight₁_pow_le_of_mem_uniformGrowth (he : Continuous e)
    (h1 : ∀ x, 1 ≤ H x)
    (hH : HasModerateGrowth dualAugmentedHeight fun g ↦ H (adelicGLToUnitsProd e g))
    (hf : f ∈ adelicSmoothFunctions.uniformGrowth 𝓘(ℝ, R) H n) {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    ∃ M : ℕ, ∀ N : ℕ, ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧
      ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (c : K),
        (∀ t, f.val (adelicGLToUnitsProd e (g * (k * transvectionUnit hab t * k⁻¹))) =
          ψ (t * algebraMap K 𝔸[K] c) * f.val (adelicGLToUnitsProd e g)) →
        ‖f.val (adelicGLToUnitsProd e g)‖ * mulHeight₁ c ^ N ≤
          C * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ M := by
  obtain ⟨M, hM⟩ := exists_hasRootBounds_comp_adelicGLToUnitsProd he h1 hH hf
  exact ⟨M, hM.exists_norm_mul_mulHeight₁_pow_le hψ hψ1 hK⟩

end TauCeti.GlobalNumberFields
