/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# The min-max values of a sesquilinear form and of a partial linear map

Let `B` be a sesquilinear form on a subspace `D` of an inner product space `E` over `ℝ` or `ℂ`. Its
`n`-th **min-max value** is

`μ_n(B) = ⨆ φ : Fin n → E, ⨅ ψ, re (B ψ ψ)`,

where `ψ` runs over the unit vectors of `D` orthogonal to `φ 0, …, φ (n - 1)`
(`LinearMap.minMaxValue`). It is an extended real number, the infimum over the empty set being `⊤`,
and the numbering starts at `n = 0`. The min-max values of a partial linear map `A` on `E` are those
of the form `⟪A x, y⟫` on its domain (`LinearPMap.minMaxValue`). For a self-adjoint operator they
are the eigenvalues below the essential spectrum, in increasing order and with multiplicity.

This file proves the properties which only use the quadratic form.

* The min-max values increase with `n` (`LinearMap.monotone_minMaxValue`) and with the form, where
  a form is larger if its domain is smaller and its values there are larger
  (`LinearMap.minMaxValue_le_minMaxValue`, `LinearPMap.minMaxValue_le_minMaxValue`).
* **The variational count.** For a symmetric `A` and a real `c`, `μ_n(A) < c` exactly when the
  domain has a subspace of dimension `n + 1` on whose nonzero vectors `re ⟪A x, x⟫ < c ‖x‖²`
  (`LinearPMap.IsFormalAdjoint.minMaxValue_lt_iff`). One implication holds for every form
  (`LinearMap.minMaxValue_lt_of_forall_lt`). The other fails without symmetry: on the finitely
  supported sequences in `ℓ²` there is an operator with `re ⟪A x, x⟫ = -|∑ i, x i|²`, all of whose
  min-max values are `⊥`, although no two-dimensional subspace is negative.
* **Dense subspaces.** The min-max values do not change when the domain is replaced by a subspace
  which is dense in a topology for which the quadratic form and the inclusion into `E` are
  continuous (`LinearMap.minMaxValue_eq_of_denseRange`). So the min-max values of `A` can be
  computed on any core of `A` (`LinearPMap.HasCore.minMaxValue_domRestrict`), and `A` and its
  closure have the same ones (`LinearPMap.minMaxValue_closure`).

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

/-! ### Definition and monotonicity -/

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

/-- A sesquilinear form on a normed space has a continuous quadratic form on every
finite-dimensional subspace. -/
private theorem continuous_apply_self_of_finiteDimensional {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] (B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜) (L : Submodule 𝕜 V) [FiniteDimensional 𝕜 L] :
    Continuous fun x : L ↦ B x x := by
  set b := Module.finBasis 𝕜 L
  have h (x : L) : B x x = ∑ i, conj (b.coord i x) * (B (b i)).comp L.subtype x := by
    have hx : ∑ i, b.coord i x • ((b i : L) : V) = x := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply, Basis.coord_apply] using
        congrArg L.subtype (b.sum_repr x)
    calc B x x = B (∑ i, b.coord i x • ((b i : L) : V)) x := by rw [hx]
      _ = ∑ i, conj (b.coord i x) * (B (b i)).comp L.subtype x := by
        simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
          smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply]
  simp only [h]
  exact continuous_finsetSum _ fun i _ ↦
    (RCLike.continuous_conj.comp (b.coord i).continuous_of_finiteDimensional).mul
      ((B (b i)).comp L.subtype).continuous_of_finiteDimensional

/-- A subspace of dimension more than `n` contains a unit vector orthogonal to `n` given vectors. -/
private theorem exists_norm_eq_one_inner_eq_zero {n : ℕ} (L : Submodule 𝕜 D)
    (hn : n < finrank 𝕜 L) (φ : Fin n → E) :
    ∃ x : L, ‖x‖ = 1 ∧ ∀ i, ⟪φ i, ((x : D) : E)⟫_𝕜 = 0 := by
  have : FiniteDimensional 𝕜 L := .of_finrank_pos (by lia)
  let f : L →ₗ[𝕜] Fin n → 𝕜 :=
    LinearMap.pi fun i ↦ (innerₛₗ 𝕜 (φ i)).comp (D.subtype.comp L.subtype)
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hf
  have hzφ (i : Fin n) : ⟪φ i, ((z : D) : E)⟫_𝕜 = 0 := congrFun (LinearMap.mem_ker.1 hz) i
  refine ⟨(‖z‖⁻¹ : 𝕜) • z, norm_smul_inv_norm hz0, fun i ↦ ?_⟩
  rw [Submodule.coe_smul, Submodule.coe_smul, inner_smul_right, hzφ, mul_zero]

/-- If `re (B x x) < c ‖x‖²` on the nonzero vectors of a subspace of dimension more than `n`, then
the `n`-th min-max value of `B` is less than `c`. -/
theorem minMaxValue_lt_of_forall_lt {B : D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜} {n : ℕ} {c : ℝ}
    (L : Submodule 𝕜 D) (hn : n < finrank 𝕜 L)
    (hL : ∀ x ∈ L, x ≠ 0 → re (B x x) < c * ‖(x : E)‖ ^ 2) : B.minMaxValue n < c := by
  have : FiniteDimensional 𝕜 L := .of_finrank_pos (by lia)
  have hcont : Continuous fun x : L ↦ re (B x x) :=
    RCLike.continuous_re.comp (continuous_apply_self_of_finiteDimensional B L)
  -- The quadratic form attains its maximum on the unit sphere of `L`.
  obtain ⟨x₁, hx₁, -⟩ := exists_norm_eq_one_inner_eq_zero L hn 0
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : L) 1).exists_isMaxOn
    ⟨x₁, mem_sphere_zero_iff_norm.2 hx₁⟩ hcont.continuousOn
  have hx₀1 : ‖((x₀ : D) : E)‖ = 1 := mem_sphere_zero_iff_norm.1 hx₀
  have hlt : re (B x₀ x₀) < c := by
    have h0 : (x₀ : D) ≠ 0 := fun h ↦ by
      rw [h, Submodule.coe_zero, norm_zero] at hx₀1
      exact zero_ne_one hx₀1
    have h := hL x₀ x₀.property h0
    rwa [hx₀1, one_pow, mul_one] at h
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 hlt)
  rw [minMaxValue_def]
  refine iSup_le fun φ ↦ ?_
  obtain ⟨x, hx, hφ⟩ := exists_norm_eq_one_inner_eq_zero L hn φ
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
  have hψ0 : ψ ≠ 0 := fun h ↦ hψL (h ▸ L.zero_mem)
  constructor
  · have h := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span 𝕜 {ψ})
    rwa [(Submodule.disjoint_span_singleton_of_notMem hψL).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hψ0] at h
  · intro z hz hz0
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
  refine ⟨fun h ↦ ?_, fun ⟨L, hdim, hL⟩ ↦ minMaxValue_lt_of_forall_lt L (by lia) hL⟩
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
      have horth : ∀ x ∈ L, B x ψ = c * ⟪(x : E), (ψ : E)⟫_𝕜 := by
        intro x hx
        obtain ⟨a, rfl⟩ : ∃ a : Fin (finrank 𝕜 L) → 𝕜, ∑ i, a i • (b i : D) = x :=
          ⟨fun i ↦ b.repr ⟨x, hx⟩ i, by
            simpa only [map_sum, map_smul, Submodule.subtype_apply] using
              congrArg L.subtype (b.sum_repr ⟨x, hx⟩)⟩
        simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
          smul_eq_mul, hbψ, Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_smul_left,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      obtain ⟨hdim', hneg⟩ := finrank_sup_span_singleton_and_forall_lt hB hL
        (ψ := ψ) (by rwa [hψ1, one_pow, mul_one]) horth
      exact ⟨L ⊔ Submodule.span 𝕜 {ψ}, inferInstance, hdim'.trans (by rw [hdim]), hneg⟩
  obtain ⟨L, -, hdim, hL⟩ := key (n + 1) le_rfl
  exact ⟨L, hdim, hL⟩

/-! ### Dense subspaces -/

/-- The image of a linear map with dense range meets the common kernel of finitely many continuous
linear functionals in a dense subset of this kernel. -/
private theorem exists_mem_and_apply_eq_zero_of_denseRange {X V : Type*} [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] {n : ℕ} {ι : X →ₗ[𝕜] V} (hι : DenseRange ι) (f : V →L[𝕜] Fin n → 𝕜)
    {U : Set V} (hU : IsOpen U) {v : V} (hv : v ∈ U) (hfv : f v = 0) :
    ∃ x, ι x ∈ U ∧ f (ι x) = 0 := by
  -- A linear `s` with `f (ι (s (f (ι x)))) = f (ι x)`; it is continuous after composing with `ι`.
  let g : X →ₗ[𝕜] Fin n → 𝕜 := f.toLinearMap.comp ι
  obtain ⟨s₀, hs₀⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨s, hs⟩ := s₀.exists_extend
  have hgs (x : X) : f (ι (s (f (ι x)))) = f (ι x) := by
    have h₁ : s (f (ι x)) = s₀ (g.rangeRestrict x) := LinearMap.congr_fun hs (g.rangeRestrict x)
    have h₂ := congrArg Subtype.val (LinearMap.congr_fun hs₀ (g.rangeRestrict x))
    rw [h₁]
    exact h₂
  have hcont : Continuous fun z : V ↦ z - ι (s (f z)) :=
    continuous_id.sub ((ι.comp s).continuous_of_finiteDimensional.comp f.continuous)
  obtain ⟨x, hx⟩ := hι.exists_mem_open (hU.preimage hcont)
    ⟨v, by rwa [Set.mem_preimage, hfv, _root_.map_zero, _root_.map_zero, sub_zero]⟩
  refine ⟨x - s (f (ι x)), ?_, ?_⟩
  · rw [_root_.map_sub]
    exact hx
  · rw [_root_.map_sub, _root_.map_sub, hgs, sub_self]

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
  obtain ⟨x, hxc, hfx⟩ := exists_mem_and_apply_eq_zero_of_denseRange
    (ι := j.comp (Submodule.inclusion hD)) hj f hopen (v := j ψ) (by
      rw [Set.mem_ofPred_eq, hjQ, hp, hψ, one_pow, mul_one]
      exact EReal.coe_lt_coe_iff.1 hc) (funext fun i ↦ (hf ψ i).trans (hφ i))
  have hxc' : re (B' x x) < c * ‖(x : E)‖ ^ 2 := by
    have h : Q (j (Submodule.inclusion hD x)) < c * ‖p (j (Submodule.inclusion hD x))‖ ^ 2 := hxc
    rwa [hjQ, hp, ← hB] at h
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxc'
  have hpos : 0 < ‖(x : E)‖ := norm_pos_iff.2 fun h ↦ hx0 (Subtype.ext h)
  -- Normalise `x`.
  have hx1 : ‖(((‖(x : E)‖⁻¹ : 𝕜) • x : D') : E)‖ = 1 := by
    rw [Submodule.coe_smul]
    exact norm_smul_inv_norm (norm_pos_iff.1 hpos)
  refine (iInf_le_of_le ((‖(x : E)‖⁻¹ : 𝕜) • x) (iInf_le_of_le hx1
    (iInf_le_of_le (fun i ↦ ?_) le_rfl))).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  · have h : ⟪φ i, (x : E)⟫_𝕜 = 0 := (hf (Submodule.inclusion hD x) i).symm.trans (congrFun hfx i)
    rw [Submodule.coe_smul, inner_smul_right, h, mul_zero]
  · have h (a : 𝕜) : B' (a • x) (a • x) = conj a * a * B' x x := by
      simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
      ring
    rw [h, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, norm_inv,
      RCLike.norm_ofReal, abs_norm, inv_pow, inv_mul_lt_iff₀ (pow_pos hpos 2)]
    exact hxc'.trans_eq (mul_comm _ _)

end LinearMap

namespace LinearPMap

/-! ### Partial linear maps -/

/-- The `n`-th **min-max value** of a partial linear map `A` on `E`: that of the form `⟪A x, y⟫` on
the domain of `A`. It is the supremum over all families `φ` of `n` vectors of `E` of the infimum of
`re ⟪A ψ, ψ⟫` over the unit vectors `ψ` of the domain orthogonal to `φ`
(`LinearPMap.minMaxValue_def`). -/
noncomputable def minMaxValue (A : E →ₗ.[𝕜] E) (n : ℕ) : EReal :=
  LinearMap.minMaxValue (((innerₛₗ 𝕜).comp A.toFun).compl₂ A.domain.subtype) n

variable {A A' : E →ₗ.[𝕜] E}

/-- The min-max values of a partial linear map are those of its form `⟪A x, y⟫`. -/
theorem minMaxValue_eq_minMaxValue_form (A : E →ₗ.[𝕜] E) (n : ℕ) :
    A.minMaxValue n =
      LinearMap.minMaxValue (((innerₛₗ 𝕜).comp A.toFun).compl₂ A.domain.subtype) n :=
  (rfl)

/-- The min-max value of a partial linear map as a supremum of infima. -/
theorem minMaxValue_def (A : E →ₗ.[𝕜] E) (n : ℕ) :
    A.minMaxValue n =
      ⨆ φ : Fin n → E, ⨅ (ψ : A.domain) (_ : ‖(ψ : E)‖ = 1) (_ : ∀ i, ⟪φ i, (ψ : E)⟫_𝕜 = 0),
        ((re ⟪A ψ, (ψ : E)⟫_𝕜 : ℝ) : EReal) :=
  LinearMap.minMaxValue_def _ n

/-- The min-max values increase with the index. -/
theorem monotone_minMaxValue (A : E →ₗ.[𝕜] E) : Monotone A.minMaxValue :=
  LinearMap.monotone_minMaxValue _

/-- **The min-max values increase with the operator.** If the domain of `A'` is contained in the
domain of `A` and `re ⟪A x, x⟫ ≤ re ⟪A' x, x⟫` there, then every min-max value of `A` is at most
that of `A'`. -/
theorem minMaxValue_le_minMaxValue (hD : A'.domain ≤ A.domain)
    (h : ∀ x : A'.domain, re ⟪A (Submodule.inclusion hD x), (x : E)⟫_𝕜 ≤ re ⟪A' x, (x : E)⟫_𝕜)
    (n : ℕ) : A.minMaxValue n ≤ A'.minMaxValue n :=
  LinearMap.minMaxValue_le_minMaxValue hD h n

/-- **The variational count.** The `n`-th min-max value of a symmetric partial linear map `A` is
less than a real number `c` exactly when `re ⟪A x, x⟫ < c ‖x‖²` on the nonzero vectors of some
subspace of the domain of dimension `n + 1`. -/
theorem IsFormalAdjoint.minMaxValue_lt_iff (hA : A.IsFormalAdjoint A) {n : ℕ} {c : ℝ} :
    A.minMaxValue n < c ↔ ∃ L : Submodule 𝕜 A.domain, finrank 𝕜 L = n + 1 ∧
      ∀ x ∈ L, x ≠ 0 → re ⟪A x, (x : E)⟫_𝕜 < c * ‖(x : E)‖ ^ 2 :=
  -- The form of `A` is represented by the vector `A x` at every `x` of the domain.
  LinearMap.minMaxValue_lt_iff (fun x y ↦ (hA x y).trans (inner_conj_symm (x : E) (A y)).symm)
    fun x ↦ ⟨A x, fun _ ↦ rfl⟩

/-! ### Cores -/

/-- **The min-max values can be computed on a core.** If `S` is a core of a partial linear map `A`,
then the restriction of `A` to `S` has the same min-max values as `A`. -/
theorem HasCore.minMaxValue_domRestrict {S : Submodule 𝕜 E} (hS : A.HasCore S) (n : ℕ) :
    (A.domRestrict S).minMaxValue n = A.minMaxValue n := by
  have hle : (A.domRestrict S).domain ≤ A.domain := domRestrict_le.1
  -- The domain of the restriction is dense in the graph space of `A`.
  have hj : DenseRange fun x : (A.domRestrict S).domain ↦
      A.toGraphSpace (Submodule.inclusion hle x) := by
    refine Dense.mono ?_ hS.denseRange_toGraphSpace
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, x.property, hS.le_domain x.property⟩, rfl⟩
  exact LinearMap.minMaxValue_eq_of_denseRange hle
    (fun x ↦ congrArg (fun y ↦ re ⟪y, (x : E)⟫_𝕜) (apply_comp_inclusion domRestrict_le x))
    (j := A.toGraphSpace.toLinearMap) hj (p := A.graphFst) (fun x ↦ A.graphFst_toGraphSpace x)
    (Q := fun z ↦ re ⟪A.graphSnd z, A.graphFst z⟫_𝕜)
    (RCLike.continuous_re.comp (A.graphSnd.continuous.inner A.graphFst.continuous))
    (fun x ↦ congrArg₂ (fun y z ↦ re ⟪y, z⟫_𝕜) (A.graphSnd_toGraphSpace x)
      (A.graphFst_toGraphSpace x)) n

/-- A partial linear map and its closure have the same min-max values. -/
theorem minMaxValue_closure (A : E →ₗ.[𝕜] E) (n : ℕ) :
    A.closure.minMaxValue n = A.minMaxValue n := by
  refine le_antisymm (minMaxValue_le_minMaxValue A.le_closure.1
    (fun x ↦ by rw [apply_comp_inclusion A.le_closure x]) n) ?_
  -- The restriction of the closure to the core `A.domain` has the values of `A`.
  rw [← (closureHasCore A).minMaxValue_domRestrict n]
  refine minMaxValue_le_minMaxValue inf_le_left (fun x ↦ ?_) n
  rw [apply_comp_inclusion A.le_closure, apply_comp_inclusion domRestrict_le x]
  exact le_rfl

end LinearPMap
