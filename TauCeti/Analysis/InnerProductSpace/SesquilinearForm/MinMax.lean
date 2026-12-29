/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import Mathlib.Data.EReal.Operations
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Topology.Algebra.Module.FiniteDimension.DenseRange

/-!
# The min-max values of a sesquilinear form

Let `B` be a sesquilinear form on a subspace `D` of an inner product space `E` over `ℝ` or `ℂ`. Its
`n`-th **min-max value** is

`μ_n(B) = ⨆ φ : Fin n → E, ⨅ ψ, re (B ψ ψ)`,

where `ψ` runs over the unit vectors of `D` orthogonal to `φ 0, …, φ (n - 1)`
(`LinearMap.minMaxValue`). It is an extended real number, the infimum over the empty set being `⊤`,
and the numbering starts at `n = 0`.

* The min-max values increase with `n` (`LinearMap.monotone_minMaxValue`) and with the form, where
  a form is larger if its domain is smaller and its values there are larger
  (`LinearMap.minMaxValue_le_minMaxValue`). They are at least every lower bound of the form
  (`LinearMap.le_minMaxValue`).
* **The variational count.** For a Hermitian form `B` such that every `B x` is represented by a
  vector of `E`, and a real `c`, `μ_n(B) < c` exactly when `D` has a subspace of dimension `n + 1`
  on whose nonzero vectors `re (B x x) < c ‖x‖²` (`LinearMap.minMaxValue_lt_iff`). One implication
  holds for every form (`LinearMap.minMaxValue_lt_of_forall_lt`). The other fails without symmetry:
  on the finitely supported sequences in `ℓ²` there is an operator `A` with
  `re ⟪A x, x⟫ = -|∑ i, x i|²`, all of whose min-max values are `⊥`, although no two-dimensional
  subspace is negative.
* **Dense subspaces.** The min-max values do not change when the domain is replaced by a subspace
  which is dense in a topology for which the quadratic form and the inclusion into `E` are
  continuous (`LinearMap.minMaxValue_eq_of_denseRange`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS (2009), §4.3, Theorem 4.10 and Corollary 4.11.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Academic Press (1978), §XIII.1.
-/

public section

open Module RCLike
open scoped ComplexConjugate InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace LinearMap

variable {D D' : Submodule 𝕜 E}

/-! ### Definition, monotonicity and lower bounds -/

/-- The `n`-th **min-max value** of a sesquilinear form `B` on a subspace `D` of `E`: the supremum
over all families `φ` of `n` vectors of `E` of the infimum of `re (B ψ ψ)` over the unit vectors `ψ`
of `D` orthogonal to `φ`. -/
noncomputable def minMaxValue (B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜) (n : ℕ) : EReal :=
  ⨆ φ : Fin n → E, ⨅ (ψ : D) (_ : ‖(ψ : E)‖ = 1) (_ : ∀ i, ⟪φ i, (ψ : E)⟫_𝕜 = 0),
    ((re (B ψ ψ) : ℝ) : EReal)

/-- Unfolding `LinearMap.minMaxValue`. -/
theorem minMaxValue_def (B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜) (n : ℕ) :
    B.minMaxValue n =
      ⨆ φ : Fin n → E, ⨅ (ψ : D) (_ : ‖(ψ : E)‖ = 1) (_ : ∀ i, ⟪φ i, (ψ : E)⟫_𝕜 = 0),
        ((re (B ψ ψ) : ℝ) : EReal) :=
  (rfl)

/-- The min-max values increase with the index. -/
theorem monotone_minMaxValue (B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜) : Monotone B.minMaxValue := by
  intro n m hnm
  rw [minMaxValue_def, minMaxValue_def]
  refine iSup_le fun φ ↦ ?_
  -- Extend `φ` by zero to a family of `m` vectors.
  refine le_iSup_of_le (fun i : Fin m ↦ if h : (i : ℕ) < n then φ ⟨i, h⟩ else 0) ?_
  refine iInf_mono fun ψ ↦ iInf_mono fun _ ↦ le_iInf fun h ↦ iInf_le_of_le (fun i ↦ ?_) le_rfl
  have hi := h (Fin.castLE hnm i)
  simpa using hi

/-- **The min-max values increase with the form.** If the domain of `B'` is contained in the domain
of `B` and `re (B x x) ≤ re (B' x x)` there, then every min-max value of `B` is at most that
of `B'`. -/
theorem minMaxValue_le_minMaxValue {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} {B' : D' →ₗ⋆[𝕜] D' →ₗ[𝕜] 𝕜}
    (hD : D' ≤ D)
    (hB : ∀ x : D', re (B (Submodule.inclusion hD x) (Submodule.inclusion hD x)) ≤ re (B' x x))
    (n : ℕ) : B.minMaxValue n ≤ B'.minMaxValue n := by
  rw [minMaxValue_def, minMaxValue_def]
  refine iSup_mono fun φ ↦ le_iInf fun ψ ↦ le_iInf fun hψ ↦ le_iInf fun hφ ↦ ?_
  exact iInf_le_of_le (Submodule.inclusion hD ψ) (iInf_le_of_le hψ (iInf_le_of_le hφ
    (EReal.coe_le_coe_iff.2 (hB ψ))))

/-- **The min-max values inherit lower bounds.** If `γ ‖x‖² ≤ re (B x x)` on the domain, then every
min-max value of `B` is at least `γ`. -/
theorem le_minMaxValue {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} {γ : ℝ}
    (hγ : ∀ x : D, γ * ‖(x : E)‖ ^ 2 ≤ re (B x x)) (n : ℕ) : (γ : EReal) ≤ B.minMaxValue n := by
  rw [minMaxValue_def]
  refine le_iSup_of_le 0 (le_iInf fun ψ ↦ le_iInf fun hψ ↦ le_iInf fun _ ↦
    EReal.coe_le_coe_iff.2 ?_)
  simpa [hψ] using hγ ψ

/-- If the `n`-th min-max value is less than `c`, then orthogonally to any `n` vectors there is a
unit vector of the domain on which the quadratic form is less than `c`. -/
theorem exists_re_apply_lt_of_minMaxValue_lt {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} {n : ℕ} {c : ℝ}
    (h : B.minMaxValue n < c) (φ : Fin n → E) :
    ∃ ψ : D, ‖(ψ : E)‖ = 1 ∧ (∀ i, ⟪φ i, (ψ : E)⟫_𝕜 = 0) ∧ re (B ψ ψ) < c := by
  rw [minMaxValue_def] at h
  obtain ⟨ψ, hψ⟩ := iInf_lt_iff.1 ((le_iSup (fun φ : Fin n → E ↦
    ⨅ (ψ : D) (_ : ‖(ψ : E)‖ = 1) (_ : ∀ i, ⟪φ i, (ψ : E)⟫_𝕜 = 0),
      ((re (B ψ ψ) : ℝ) : EReal)) φ).trans_lt h)
  obtain ⟨hψ1, hψ⟩ := iInf_lt_iff.1 hψ
  obtain ⟨hφ, hψ⟩ := iInf_lt_iff.1 hψ
  exact ⟨ψ, hψ1, hφ, EReal.coe_lt_coe_iff.1 hψ⟩

/-! ### Subspaces on which the form is small -/

/-- If `re (B x x) < c ‖x‖²` on the nonzero vectors of a subspace of dimension more than `n`,
possibly infinite, then the `n`-th min-max value of `B` is less than `c`. -/
theorem minMaxValue_lt_of_forall_lt {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} {n : ℕ} {c : ℝ}
    (L : Submodule 𝕜 D) (hn : (n : Cardinal) < Module.rank 𝕜 L)
    (hL : ∀ x ∈ L, x ≠ 0 → re (B x x) < c * ‖(x : E)‖ ^ 2) : B.minMaxValue n < c := by
  classical
  -- It suffices to consider a subspace `K` of dimension `n + 1` of `L`.
  obtain ⟨K, hKL, hK⟩ := Submodule.exists_le_rank_eq (k := n + 1) (by
    rw [Nat.cast_add_one]
    exact Cardinal.natCast_add_one_le_iff.2 hn)
  have : FiniteDimensional 𝕜 K := Module.rank_lt_aleph0_iff.1 (hK ▸ Cardinal.natCast_lt_aleph0)
  have hunit (φ : Fin n → E) : ∃ x : K, ‖x‖ = 1 ∧ ∀ i, ⟪φ i, ((x : D) : E)⟫_𝕜 = 0 := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hx1, hφ⟩ :=
      TauCeti.exists_mem_norm_eq_one_forall_inner_eq_zero_of_card_lt_rank (𝕜 := 𝕜)
        (S := K.map D.subtype) (t := Finset.univ.image φ) (by
          rw [← (K.equivMapOfInjective D.subtype D.injective_subtype).rank_eq, hK, Nat.cast_lt]
          exact Nat.lt_succ_of_le (Finset.card_image_le.trans_eq (Finset.card_fin n)))
    exact ⟨⟨x, hx⟩, hx1, fun i ↦ hφ _ (Finset.mem_image_of_mem φ (Finset.mem_univ i))⟩
  -- The form is represented by an operator on `K`, so its quadratic form is continuous.
  let T : K →ₗ[𝕜] K := (toSesqForm 𝕜 K K).symm (B.domRestrict₁₂ K K)
  have hT (x : K) : ⟪x, T x⟫_𝕜 = B x x := by
    simp only [T, inner_toSesqForm_symm_apply, LinearMap.domRestrict₁₂_apply]
  have hcont : Continuous fun x : K ↦ re (B x x) := by
    simp only [← hT]
    exact RCLike.continuous_re.comp (continuous_id.inner T.continuous_of_finiteDimensional)
  -- Hence it attains its maximum on the unit sphere of `K`.
  obtain ⟨x₁, hx₁, -⟩ := hunit 0
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : K) 1).exists_isMaxOn
    ⟨x₁, mem_sphere_zero_iff_norm.2 hx₁⟩ hcont.continuousOn
  have hx₀1 : ‖((x₀ : D) : E)‖ = 1 := mem_sphere_zero_iff_norm.1 hx₀
  have hlt : re (B x₀ x₀) < c := by
    have h0 : (x₀ : D) ≠ 0 := fun h ↦ by simp [h] at hx₀1
    simpa [hx₀1] using hL x₀ (hKL x₀.property) h0
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 hlt)
  rw [minMaxValue_def]
  refine iSup_le fun φ ↦ ?_
  obtain ⟨x, hx, hφ⟩ := hunit φ
  exact iInf_le_of_le (x : D) (iInf_le_of_le hx (iInf_le_of_le hφ
    (EReal.coe_le_coe_iff.2 (hmax (mem_sphere_zero_iff_norm.2 hx)))))

/-- If `B x ψ = c ⟪x, ψ⟫` for a Hermitian form `B`, then the quadratic form of `B - c` at
`x + a • ψ` is the sum of its values at `x` and at `a • ψ`. -/
private theorem re_apply_add_smul_sub {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} (hB : ∀ x y, B x y = conj (B y x))
    {c : ℝ} {x ψ : D} (hx : B x ψ = c * ⟪(x : E), (ψ : E)⟫_𝕜) (a : 𝕜) :
    re (B (x + a • ψ) (x + a • ψ)) - c * ‖((x + a • ψ : D) : E)‖ ^ 2 =
      (re (B x x) - c * ‖(x : E)‖ ^ 2) + ‖a‖ ^ 2 * (re (B ψ ψ) - c * ‖(ψ : E)‖ ^ 2) := by
  have hre (w : D) : re (B w w) - c * ‖(w : E)‖ ^ 2 =
      re (B w w - (c : 𝕜) * ⟪(w : E), (w : E)⟫_𝕜) := by
    rw [map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  have hx' : B ψ x = c * ⟪(ψ : E), (x : E)⟫_𝕜 := by
    rw [hB, hx, map_mul, RCLike.conj_ofReal, inner_conj_symm]
  have ha : (((‖a‖ ^ 2 : ℝ) : 𝕜)) = conj a * a := by
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hre, hre, hre, ← RCLike.re_ofReal_mul, ← map_add, ha]
  congr 1
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
    LinearMap.map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, hx, hx']
  ring

/-- A subspace `L` on which a Hermitian form `B` is less than `c` can be enlarged by a vector `ψ` on
which `B` is less than `c`, provided that `B x ψ = c ⟪x, ψ⟫` for all `x ∈ L`. -/
private theorem finrank_sup_span_singleton_and_forall_lt {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜}
    (hB : ∀ x y, B x y = conj (B y x)) {c : ℝ} {L : Submodule 𝕜 D} [FiniteDimensional 𝕜 L]
    (hL : ∀ x ∈ L, x ≠ 0 → re (B x x) < c * ‖(x : E)‖ ^ 2) {ψ : D}
    (hψ : re (B ψ ψ) < c * ‖(ψ : E)‖ ^ 2)
    (horth : ∀ x ∈ L, B x ψ = c * ⟪(x : E), (ψ : E)⟫_𝕜) :
    finrank 𝕜 ↥(L ⊔ Submodule.span 𝕜 {ψ}) = finrank 𝕜 L + 1 ∧
      ∀ x ∈ L ⊔ Submodule.span 𝕜 {ψ}, x ≠ 0 → re (B x x) < c * ‖(x : E)‖ ^ 2 := by
  have hψL : ψ ∉ L := fun h ↦ hψ.ne (by
    rw [horth ψ h, RCLike.re_ofReal_mul, inner_self_eq_norm_sq])
  refine ⟨TauCeti.finrank_sup_span_singleton_eq_add_one hψL, fun z hz hz0 ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [← sub_neg, re_apply_add_smul_sub hB (horth x hx) a]
  have hψ' : re (B ψ ψ) - c * ‖(ψ : E)‖ ^ 2 < 0 := sub_neg.2 hψ
  by_cases hx0 : x = 0
  · have ha : a ≠ 0 := fun ha ↦ hz0 (by rw [hx0, ha, zero_smul, add_zero])
    have ha' : 0 < ‖a‖ ^ 2 := by positivity
    have h0 : re (B x x) - c * ‖(x : E)‖ ^ 2 = 0 := by simp [hx0]
    rw [h0, zero_add]
    exact mul_neg_of_pos_of_neg ha' hψ'
  · exact add_neg_of_neg_of_nonpos (sub_neg.2 (hL x hx hx0))
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hψ'.le)

/-- **The variational count for a Hermitian form.** Let `B` be a Hermitian form such that every
`B x` is represented by a vector of `E`. Then the `n`-th min-max value of `B` is less than `c`
exactly when `re (B x x) < c ‖x‖²` on the nonzero vectors of some subspace of dimension `n + 1`. -/
theorem minMaxValue_lt_iff {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} (hB : ∀ x y, B x y = conj (B y x))
    (hrep : ∀ x, ∃ w : E, ∀ y : D, B x y = ⟪w, (y : E)⟫_𝕜) {n : ℕ} {c : ℝ} :
    B.minMaxValue n < c ↔ ∃ L : Submodule 𝕜 D, finrank 𝕜 L = n + 1 ∧
      ∀ x ∈ L, x ≠ 0 → re (B x x) < c * ‖(x : E)‖ ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hdim, hL⟩ ↦ minMaxValue_lt_of_forall_lt L
    (Module.lt_rank_of_lt_finrank (by lia)) hL⟩
  choose w hw using hrep
  have key : ∀ k ≤ n + 1, ∃ L : Submodule 𝕜 D, FiniteDimensional 𝕜 L ∧ finrank 𝕜 L = k ∧
      ∀ x ∈ L, x ≠ 0 → re (B x x) < c * ‖(x : E)‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      exact fun _ ↦ ⟨⊥, inferInstance, finrank_bot 𝕜 D,
        fun x hx hx0 ↦ absurd ((Submodule.mem_bot 𝕜).1 hx) hx0⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, hfin, hdim, hL⟩ := ih (by lia)
      -- Choose `ψ` orthogonal to the vectors representing `B - c` at a basis of `L`.
      set b := Module.finBasis 𝕜 L
      obtain ⟨ψ, hψ1, hψφ, hψ⟩ := exists_re_apply_lt_of_minMaxValue_lt
        ((B.monotone_minMaxValue (show finrank 𝕜 L ≤ n by lia)).trans_lt h)
        fun i ↦ w (b i) - (c : 𝕜) • ((b i : D) : E)
      have hbψ (i) : B (b i) ψ = c * ⟪((b i : D) : E), (ψ : E)⟫_𝕜 := by
        have hi : ⟪w (b i) - (c : 𝕜) • ((b i : D) : E), (ψ : E)⟫_𝕜 = 0 := hψφ i
        rwa [inner_sub_left, inner_smul_left, RCLike.conj_ofReal, ← hw (b i) ψ,
          sub_eq_zero] at hi
      -- Both sides are conjugate-linear in `x`, so it suffices to compare them on the basis.
      have horth (x) (hx : x ∈ L) : B x ψ = c * ⟪(x : E), (ψ : E)⟫_𝕜 :=
        LinearMap.congr_fun (b.ext (f₁ := (B.flip ψ).domRestrict L)
          (f₂ := ((c : 𝕜) • (innerₛₗ 𝕜).flip (ψ : E)).comp (D.subtype.comp L.subtype)) hbψ) ⟨x, hx⟩
      obtain ⟨hdim', hneg⟩ := finrank_sup_span_singleton_and_forall_lt hB hL
        (ψ := ψ) (by rwa [hψ1, one_pow, mul_one]) horth
      exact ⟨L ⊔ Submodule.span 𝕜 {ψ}, inferInstance, hdim'.trans (by rw [hdim]), hneg⟩
  obtain ⟨L, -, hdim, hL⟩ := key (n + 1) le_rfl
  exact ⟨L, hdim, hL⟩

/-! ### Dense subspaces -/

/-- **The min-max values can be computed on a dense subspace.** Let `B` be a form on `D`, and let
`j` map `D` to a topological vector space `V` in which the quadratic form of `B` and the inclusion
of `D` into `E` are continuous. If the image of a subspace `D'` of `D` is dense in `V`, then the
restriction `B'` of `B` to `D'` has the same min-max values as `B`. -/
theorem minMaxValue_eq_of_denseRange {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
    {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} {B' : D' →ₗ⋆[𝕜] D' →ₗ[𝕜] 𝕜} (hD : D' ≤ D)
    (hB : ∀ x : D', re (B' x x) = re (B (Submodule.inclusion hD x) (Submodule.inclusion hD x)))
    {j : D →ₗ[𝕜] V} (hj : DenseRange fun x : D' ↦ j (Submodule.inclusion hD x)) {p : V →L[𝕜] E}
    (hp : ∀ x, p (j x) = x) {Q : V → ℝ} (hQ : Continuous Q) (hjQ : ∀ x, Q (j x) = re (B x x))
    (n : ℕ) : B'.minMaxValue n = B.minMaxValue n := by
  refine le_antisymm ?_ (minMaxValue_le_minMaxValue hD (fun x ↦ (hB x).ge) n)
  rw [minMaxValue_def, minMaxValue_def]
  refine iSup_mono fun φ ↦ le_iInf fun ψ ↦ le_iInf fun hψ ↦ le_iInf fun hφ ↦
    EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ le_of_lt ?_
  -- Approximate `ψ` by a vector `x` of `D'` which is still orthogonal to `φ`.
  let f : V →L[𝕜] Fin n → 𝕜 := ContinuousLinearMap.pi fun i ↦ (innerSL 𝕜 (φ i)).comp p
  have hf (y : D) (i : Fin n) : f (j y) i = ⟪φ i, (y : E)⟫_𝕜 := congrArg (inner 𝕜 (φ i)) (hp y)
  have hopen : IsOpen {z | Q z < c * ‖p z‖ ^ 2} :=
    isOpen_lt hQ (continuous_const.mul (p.continuous.norm.pow 2))
  obtain ⟨x, hxc, hfx⟩ := DenseRange.exists_apply_mem_and_apply_eq_zero
    (T := j.comp (Submodule.inclusion hD)) hj f hopen (x := j ψ) (by
      rw [Set.mem_ofPred_eq, hjQ, hp, hψ, one_pow, mul_one]
      exact EReal.coe_lt_coe_iff.1 hc) (funext fun i ↦ (hf ψ i).trans (hφ i))
  have hxc' : re (B' x x) < c * ‖(x : E)‖ ^ 2 := by
    have h : Q (j (Submodule.inclusion hD x)) < c * ‖p (j (Submodule.inclusion hD x))‖ ^ 2 := hxc
    rwa [hjQ, hp, ← hB] at h
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxc'
  have hpos : 0 < ‖(x : E)‖ := norm_pos_iff.2 fun h ↦ hx0 (Subtype.ext h)
  -- Normalise `x`.
  have hx1 : ‖((((‖(x : E)‖⁻¹ : ℝ) : 𝕜) • x : D') : E)‖ = 1 := by
    rw [Submodule.coe_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_cancel₀ hpos.ne']
  have hscale (r : ℝ) : re (B' ((r : 𝕜) • x) ((r : 𝕜) • x)) = r ^ 2 * re (B' x x) := by
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    ring
  refine (iInf_le_of_le (((‖(x : E)‖⁻¹ : ℝ) : 𝕜) • x) (iInf_le_of_le hx1
    (iInf_le_of_le (fun i ↦ ?_) le_rfl))).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  · have h : ⟪φ i, (x : E)⟫_𝕜 = 0 := (hf (Submodule.inclusion hD x) i).symm.trans (congrFun hfx i)
    rw [Submodule.coe_smul, inner_smul_right, h, mul_zero]
  · rw [hscale, inv_pow, inv_mul_lt_iff₀ (pow_pos hpos 2), mul_comm]
    exact hxc'

end LinearMap
