/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.MinMax
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Codimension
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Courant–Fischer on the form domain of a compact form pair

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ`: a compact injective inclusion `j : V → H` of
dense range and a bounded Hermitian form `a` on `V` whose energy `q(u) = re a(u, u)` satisfies
`c ‖u‖² ≤ q(u) + ω ‖j u‖²` with `c > 0`. For a submodule `L` of `V` and `n : ℕ`, the
**min–max value** (`TauCeti.CompactFormPair.rayleighMinMax`) is

`inf_{M ≤ L, dim M = n + 1} sup_{u ∈ M, u ≠ 0} q(u) / ‖j u‖²`.

When `L` has no `(n + 1)`-dimensional subspace the infimum is over the empty set and the value is
the junk value `0` (`TauCeti.CompactFormPair.rayleighMinMax_eq_zero`). The Rayleigh quotient is
bounded below by `-ω` on the nonzero `u ∈ V`, and above on every finite-dimensional `M`, because
`j` is bounded below there; so the infimum and the suprema are genuine. Equivalently, the min–max
value is the infimum of the constants `C` with `q ≤ C ‖j ·‖²` on some `M ≤ L` of finite dimension at
least `n + 1` (`TauCeti.CompactFormPair.rayleighMinMax_eq_sInf`).

Only finitely many of the min–max values `rayleighMinMax ⊤ n`, for `n + 1` at most the
dimension of `V`, lie below any given bound
(`TauCeti.CompactFormPair.exists_forall_le_rayleighMinMax_top`). This needs no completeness: `j` is
small on a subspace of finite codimension.

The main theorem is the **Courant–Fischer min–max principle on the form domain**
(`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax`): if `j u₀, j u₁, …` is a Hilbert basis of
`H` formed by variational eigenvectors, `a(uₖ, v) = λₖ ⟪j uₖ, j v⟫` for every `v`, with
`λ₀ ≤ λ₁ ≤ ⋯`, then `λₙ = rayleighMinMax ⊤ n`. When `H` has finite dimension `d` the same holds
for an orthonormal basis `j u₀, …, j u_{d-1}` and `n < d`
(`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax_fin`). Both are cases of the statement for a
Hilbert basis indexed by any linear order, where `n` is the number of indices below the given one
(`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax_ncard_Iio`). In particular the eigenvalues do
not depend on the choice of the eigenbasis
(`TauCeti.CompactFormPair.eigenvalue_eq_of_hilbertBasis`). If the eigenbasis comes from vectors of a
space `S` along an injective linear map `φ : S → V`, for example smooth functions in a Sobolev
space, the same formula holds over the `(n + 1)`-dimensional subspaces of `S`, with the minimum and
the maximum attained (`TauCeti.CompactFormPair.isLeast_isGreatest_rayleigh`). No topology on `S` is
needed, and no density beyond the existence of the eigenbasis. The argument applies the estimates of
`TauCeti.re_apply_self_le_mul_norm_sq_of_mem_span`,
`TauCeti.sum_mul_norm_inner_sq_le_re_apply_self`,
`TauCeti.mul_norm_sq_sub_sum_le_re_apply_self` and
`TauCeti.exists_mem_apply_ne_zero_mul_norm_sq_le_re_apply_self`, stated for a Hermitian form `B`
with `re B v v ≥ 0` and a linear map `J`, to `J = j` and to `B = a + ω ⟪j ·, j ·⟫` for a shift
`ω` that makes this form nonnegative; the eigenvalues of the shifted form are `λₖ + ω`:

* on the span of any `uₖ` with `λₖ ≤ C` the form is diagonal, so `q(v) ≤ C ‖j v‖²` there; for
  `u₀, …, uₙ` and `C = λₙ` there is equality at `uₙ`
  (`TauCeti.CompactFormPair.energy_le_mul_norm_sq_of_mem_span`,
  `TauCeti.CompactFormPair.iSup_rayleigh_span_eq`);
* **Bessel's inequality for the shifted energy**: for every finite set of indices,
  `∑ₖ (λₖ + α) |⟪j uₖ, j v⟫|² ≤ q(v) + α ‖j v‖²` whenever `q + α ‖j ·‖² ≥ 0`
  (`TauCeti.CompactFormPair.sum_mul_norm_inner_sq_le_energy_add`); with Parseval's identity this
  gives `λₙ ‖j v‖² - ∑_{k < n} (λₙ - λₖ) |⟪j uₖ, j v⟫|² ≤ q(v)`
  (`TauCeti.CompactFormPair.mul_norm_sq_sub_sum_le_energy`), in particular `λₙ ‖j v‖² ≤ q(v)`
  whenever `j v` is orthogonal to `j u₀, …, j uₙ₋₁`
  (`TauCeti.CompactFormPair.mul_norm_sq_le_energy_of_forall_inner_eq_zero`). Only the lower bound
  `λₖ ≥ λₙ` for `k ≥ n` is used;
* every subspace of dimension at least `n + 1` contains a nonzero `v` with `j v` orthogonal to the
  `n` vectors `j u₀, …, j uₙ₋₁`, or to any `n` of the `j uₖ`
  (`TauCeti.CompactFormPair.exists_mem_ne_zero_mul_norm_sq_le_energy`).

The obstacle count is the first `n` eigenvectors for an `(n + 1)`-dimensional subspace. No
divergence `λₙ → ∞` and no completeness of `V` are used. For a real nonnegative form on a vector
space the same principle, in its least-bound form, is `TauCeti.isLeast_minMax_of_hilbertBasis`;
here the scalars are `ℝ` or `ℂ` and the form is only bounded below after a shift.

## References

* V. Ivrii, *Partial Differential Equations*, Chapter 13, §13.1, Corollary 1. As printed it
  imposes `n` obstacle conditions on an `n`-dimensional subspace, which may leave only `0`; the
  count used here is `n` conditions on an `(n + 1)`-dimensional subspace.
* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Chapter VI, §1.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : CompactFormPair 𝕜 V H)

/-! ### The min–max value -/

/-- The **min–max value** of a compact form pair on a submodule `L` of `V`: the infimum, over the
`(n + 1)`-dimensional submodules `M ≤ L`, of the supremum of the Rayleigh quotient
`q(u) / ‖j u‖²` over the nonzero `u ∈ M`. When `L` has no `(n + 1)`-dimensional submodule it is
the junk value `0`. -/
noncomputable def rayleighMinMax (L : Submodule 𝕜 V) (n : ℕ) : ℝ :=
  ⨅ M : {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1},
    ⨆ u : {u : V // u ∈ M.val ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2

theorem rayleighMinMax_def (L : Submodule 𝕜 V) (n : ℕ) :
    P.rayleighMinMax L n =
      ⨅ M : {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1},
        ⨆ u : {u : V // u ∈ M.val ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2 :=
  (rfl)

/-- The Rayleigh quotient `q(u) / ‖j u‖²` is bounded below on `V`. -/
theorem bddBelow_range_rayleigh :
    BddBelow (Set.range fun u : V ↦ P.energy u / ‖P.inclusion u‖ ^ 2) := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  refine ⟨-max ω 0, ?_⟩
  rintro _ ⟨u, rfl⟩
  rcases eq_or_ne (P.inclusion u) 0 with hu | hu
  · simp [hu]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h u, le_max_left ω 0, le_max_right ω 0, sq_nonneg ‖u‖, sq_nonneg ‖P.inclusion u‖]

/-- On a finite-dimensional submodule `M` of `V` the Rayleigh quotient `q(u) / ‖j u‖²` of the
nonzero `u ∈ M` is bounded above: `j` is injective, hence bounded below on `M`. -/
theorem bddAbove_range_rayleigh (M : Submodule 𝕜 V) [FiniteDimensional 𝕜 M] :
    BddAbove (Set.range fun u : {u : V // u ∈ M ∧ u ≠ 0} ↦
      P.energy u / ‖P.inclusion u‖ ^ 2) := by
  have hinj : Function.Injective ((P.inclusion : V →ₗ[𝕜] H) ∘ₗ M.subtype) :=
    P.injective.comp Subtype.val_injective
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz _).1 hinj
  refine ⟨‖P.form‖ * K ^ 2, ?_⟩
  rintro _ ⟨⟨u, huM, hu0⟩, rfl⟩
  have hju := P.norm_inclusion_pos hu0
  have hnorm : ‖u‖ ≤ K * ‖P.inclusion u‖ :=
    ZeroHomClass.bound_of_antilipschitz _ hK (⟨u, huM⟩ : M)
  have hq : P.energy u ≤ ‖P.form‖ * ‖u‖ ^ 2 := by
    rw [energy_def, sq, ← mul_assoc]
    exact (re_le_norm _).trans (P.form.le_opNorm₂ u u)
  rw [div_le_iff₀ (by positivity)]
  calc P.energy u ≤ ‖P.form‖ * ‖u‖ ^ 2 := hq
    _ ≤ ‖P.form‖ * (K * ‖P.inclusion u‖) ^ 2 := by gcongr
    _ = ‖P.form‖ * K ^ 2 * ‖P.inclusion u‖ ^ 2 := by ring

variable {P}

/-- The supremum of the Rayleigh quotient over the nonzero vectors of a submodule of positive
finite dimension is at least its value at any such vector. -/
theorem rayleigh_le_iSup {M : Submodule 𝕜 V} [FiniteDimensional 𝕜 M] {u : V}
    (huM : u ∈ M) (hu0 : u ≠ 0) :
    P.energy u / ‖P.inclusion u‖ ^ 2 ≤
      ⨆ w : {w : V // w ∈ M ∧ w ≠ 0}, P.energy w / ‖P.inclusion w‖ ^ 2 :=
  le_ciSup (f := fun w : {w : V // w ∈ M ∧ w ≠ 0} ↦ P.energy w / ‖P.inclusion w‖ ^ 2)
    (P.bddAbove_range_rayleigh M) ⟨u, huM, hu0⟩

/-- The suprema in the definition of `rayleighMinMax` are bounded below uniformly in `M`. -/
private theorem bddBelow_range_iSup_rayleigh (L : Submodule 𝕜 V) (n : ℕ) :
    BddBelow (Set.range fun M : {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} ↦
      ⨆ u : {u : V // u ∈ M.val ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2) := by
  obtain ⟨C, hC⟩ := P.bddBelow_range_rayleigh
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨M, -, hM⟩, rfl⟩
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, huM, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (by omega) : M ≠ ⊥)
  exact (hC ⟨u, rfl⟩).trans (rayleigh_le_iSup huM hu0)

/-- The min–max value of `L` is at most the supremum of the Rayleigh quotient on any
`(n + 1)`-dimensional submodule `M ≤ L`. -/
theorem rayleighMinMax_le_iSup {L M : Submodule 𝕜 V} {n : ℕ} (hML : M ≤ L)
    (hM : Module.finrank 𝕜 M = n + 1) :
    P.rayleighMinMax L n ≤ ⨆ u : {u : V // u ∈ M ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2 :=
  ciInf_le (bddBelow_range_iSup_rayleigh L n) ⟨M, hML, hM⟩

/-- **Upper bound by a test space.** If `M ≤ L` has dimension `n + 1` and `q(v) ≤ C ‖j v‖²` on `M`,
then the min–max value of `L` is at most `C`. -/
theorem rayleighMinMax_le_of_forall_mem {L M : Submodule 𝕜 V} {n : ℕ} {C : ℝ} (hML : M ≤ L)
    (hM : Module.finrank 𝕜 M = n + 1) (h : ∀ v ∈ M, P.energy v ≤ C * ‖P.inclusion v‖ ^ 2) :
    P.rayleighMinMax L n ≤ C := by
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v₀, hv₀M, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (by omega) : M ≠ ⊥)
  have : Nonempty {v : V // v ∈ M ∧ v ≠ 0} := ⟨⟨v₀, hv₀M, hv₀⟩⟩
  refine (rayleighMinMax_le_iSup hML hM).trans (ciSup_le fun ⟨v, hvM, hv0⟩ ↦ ?_)
  have hjv := P.norm_inclusion_pos hv0
  exact (div_le_iff₀ (by positivity)).2 (h v hvM)

/-- A lower bound for the min–max value: if `L` has an `(n + 1)`-dimensional submodule, and every
such submodule contains a nonzero `u` with Rayleigh quotient at least `C`, then
`C ≤ rayleighMinMax L n`. -/
theorem le_rayleighMinMax {L : Submodule 𝕜 V} {n : ℕ} {C : ℝ}
    (hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1)
    (h : ∀ M ≤ L, Module.finrank 𝕜 M = n + 1 →
      ∃ u ∈ M, u ≠ 0 ∧ C ≤ P.energy u / ‖P.inclusion u‖ ^ 2) :
    C ≤ P.rayleighMinMax L n := by
  obtain ⟨M₀, hM₀L, hM₀⟩ := hL
  have : Nonempty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨⟨M₀, hM₀L, hM₀⟩⟩
  refine le_ciInf fun ⟨M, hML, hM⟩ ↦ ?_
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, huM, hu0, hCu⟩ := h M hML hM
  exact hCu.trans (rayleigh_le_iSup huM hu0)

variable (P) in
/-- **All but finitely many min–max values exceed a given bound.** For every real `c` there is `N`
such that `c ≤ rayleighMinMax ⊤ n` for every `n ≥ N` for which `V` has an `(n + 1)`-dimensional
submodule; for the other `n` the min–max value is the junk value `0`. Completeness of `V` and `H`
is not needed. When both are complete these min–max values are the eigenvalues of the pair. -/
theorem exists_forall_le_rayleighMinMax_top (c : ℝ) :
    ∃ N, ∀ n ≥ N, (∃ M : Submodule 𝕜 V, Module.finrank 𝕜 M = n + 1) →
      c ≤ P.rayleighMinMax ⊤ n := by
  obtain ⟨c₀, hc₀, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  -- `j` is small on a subspace `W` of finite codimension, so `c ‖j u‖² ≤ q(u)` there. A submodule
  -- of dimension greater than the codimension of `W` meets `W` outside `0`.
  have hK : 0 < |c + ω| + 1 := by positivity
  obtain ⟨W, -, hW, hjW⟩ :=
    P.isCompactOperator.exists_finiteDimensional_quotient_norm_comp_subtype_le
      (Real.sqrt_pos.2 (div_pos hc₀ hK))
  refine ⟨Module.finrank 𝕜 (V ⧸ W), fun n hn ⟨M₀, hM₀⟩ ↦
    le_rayleighMinMax ⟨M₀, le_top, hM₀⟩ fun M _ hM ↦ ?_⟩
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := W.mkQ ∘ₗ M.subtype) (by omega))
  have huW : (u : V) ∈ W := by simpa using hu
  have hu0' : (u : V) ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  refine ⟨u, u.property, hu0', (le_div_iff₀ (pow_pos (P.norm_inclusion_pos hu0') 2)).2 ?_⟩
  have hju : ‖P.inclusion u‖ ≤ √(c₀ / (|c + ω| + 1)) * ‖(u : V)‖ :=
    (P.inclusion.comp W.subtypeL).le_of_opNorm_le hjW ⟨u, huW⟩
  have hsq : (|c + ω| + 1) * ‖P.inclusion u‖ ^ 2 ≤ c₀ * ‖(u : V)‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hju 2
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' hK] at h2
    exact h2
  have hle : (c + ω) * ‖P.inclusion u‖ ^ 2 ≤ (|c + ω| + 1) * ‖P.inclusion u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (lt_add_one _).le) (sq_nonneg _)
  linarith [h u]

/-- **The junk value.** If `L` has no `(n + 1)`-dimensional submodule, its min–max value is `0`. -/
theorem rayleighMinMax_eq_zero {L : Submodule 𝕜 V} {n : ℕ}
    (h : ∀ M ≤ L, Module.finrank 𝕜 M ≠ n + 1) : P.rayleighMinMax L n = 0 := by
  have : IsEmpty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨fun M ↦ h M.val M.property.1 M.property.2⟩
  exact Real.iInf_of_isEmpty _

variable (P) in
/-- **The least-bound form of the min–max value.** The min–max value of `L` is the infimum of the
constants `C` such that `q(v) ≤ C ‖j v‖²` on some submodule `M ≤ L` of finite dimension at least
`n + 1`. If `L` has no such submodule both sides are the junk value `0`. -/
theorem rayleighMinMax_eq_sInf (L : Submodule 𝕜 V) (n : ℕ) :
    P.rayleighMinMax L n = sInf {C : ℝ | ∃ M ≤ L, n + 1 ≤ Module.finrank 𝕜 M ∧
      ∀ v ∈ M, P.energy v ≤ C * ‖P.inclusion v‖ ^ 2} := by
  -- A test space may be shrunk to dimension `n + 1`.
  have hsub (M : Submodule 𝕜 V) (hM : n + 1 ≤ Module.finrank 𝕜 M) :
      ∃ N ≤ M, Module.finrank 𝕜 N = n + 1 := by
    have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
    obtain ⟨N, hNM, hN⟩ := Submodule.exists_le_rank_eq (M := M) (k := n + 1)
      (by rw [← Module.finrank_eq_rank]; exact_mod_cast hM)
    exact ⟨N, hNM, Module.finrank_eq_of_rank_eq hN⟩
  by_cases hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1
  swap
  · rw [rayleighMinMax_eq_zero fun M hML hM ↦ hL ⟨M, hML, hM⟩, eq_comm]
    refine (congrArg sInf (Set.eq_empty_iff_forall_notMem.2 ?_)).trans Real.sInf_empty
    rintro C ⟨M, hML, hM, -⟩
    obtain ⟨N, hNM, hN⟩ := hsub M hM
    exact hL ⟨N, hNM.trans hML, hN⟩
  have hle : P.rayleighMinMax L n ∈ lowerBounds {C : ℝ | ∃ M ≤ L, n + 1 ≤ Module.finrank 𝕜 M ∧
      ∀ v ∈ M, P.energy v ≤ C * ‖P.inclusion v‖ ^ 2} := by
    rintro C ⟨M, hML, hM, hC⟩
    obtain ⟨N, hNM, hN⟩ := hsub M hM
    exact rayleighMinMax_le_of_forall_mem (hNM.trans hML) hN fun v hv ↦ hC v (hNM hv)
  -- The supremum of the Rayleigh quotient over a test space is an admissible constant.
  have hmem (M : Submodule 𝕜 V) (hM : Module.finrank 𝕜 M = n + 1) (v : V) (hv : v ∈ M) :
      P.energy v ≤ (⨆ u : {u : V // u ∈ M ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2) *
        ‖P.inclusion v‖ ^ 2 := by
    have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [energy_def]
    · exact (div_le_iff₀ (pow_pos (P.norm_inclusion_pos hv0) 2)).1 (rayleigh_le_iSup hv hv0)
  obtain ⟨M₀, hM₀L, hM₀⟩ := hL
  have : Nonempty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨⟨M₀, hM₀L, hM₀⟩⟩
  exact le_antisymm (le_csInf ⟨_, M₀, hM₀L, hM₀.ge, hmem M₀ hM₀⟩ hle)
    (le_ciInf fun ⟨M, hML, hM⟩ ↦ csInf_le ⟨_, hle⟩ ⟨M, hML, hM.ge, hmem M hM⟩)

/-- **Monotonicity in the subspace.** Enlarging `L` can only lower the min–max value, as long as
the smaller subspace has an `(n + 1)`-dimensional submodule. -/
theorem rayleighMinMax_le_rayleighMinMax_of_le {L L' : Submodule 𝕜 V} {n : ℕ} (hLL' : L ≤ L')
    (hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1) :
    P.rayleighMinMax L' n ≤ P.rayleighMinMax L n := by
  obtain ⟨M₀, hM₀L, hM₀⟩ := hL
  have : Nonempty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨⟨M₀, hM₀L, hM₀⟩⟩
  exact le_ciInf fun ⟨_, hML, hM⟩ ↦ rayleighMinMax_le_iSup (hML.trans hLL') hM

/-! ### Estimates along an orthonormal family of eigenvectors -/

section Eigenvectors

/-- Variational eigenvectors of `P` are eigenvectors of the shifted form
`a + α ⟪j ·, j ·⟫`, with eigenvalues shifted by `α`. -/
private theorem shiftedForm_apply_of_mem_formEigenspace {ι : Type*} {u : ι → V} {lam : ι → ℝ}
    (α : ℝ) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (k : ι) (v : V) :
    (ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ (u k) v =
      ((lam k + α : ℝ) : 𝕜) *
        ⟪(P.inclusion : V →ₗ[𝕜] H) (u k), (P.inclusion : V →ₗ[𝕜] H) v⟫_𝕜 := by
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.shiftedForm_apply, mem_formEigenspace.1 (heq k), ofReal_add, add_mul]

/-- The diagonal of the shifted form `a + α ⟪j ·, j ·⟫` is the shifted energy. -/
private theorem re_shiftedForm_toLinearMap₁₂_self (α : ℝ) (w : V) :
    re ((ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ w w) =
      P.energy w + α * ‖P.inclusion w‖ ^ 2 := by
  rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.re_shiftedForm_self, energy_def]

/-- The shifted form `a + α ⟪j ·, j ·⟫`, viewed as a sesquilinear map, is Hermitian. -/
private theorem shiftedForm_toLinearMap₁₂_eq_star (α : ℝ) (v w : V) :
    (ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ v w =
      star ((ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ w v) := by
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  exact ContinuousLinearMap.shiftedForm_eq_star P.inclusion P.hermitian α v w

/-- Some shift `a + ω ⟪j ·, j ·⟫` of the form of `P` has nonnegative real part on the diagonal. -/
private theorem exists_re_shiftedForm_nonneg : ∃ ω : ℝ, ∀ w : V,
    0 ≤ re ((ContinuousLinearMap.shiftedForm P.inclusion P.form ω).toLinearMap₁₂ w w) := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  refine ⟨ω, fun w ↦ ?_⟩
  rw [re_shiftedForm_toLinearMap₁₂_self]
  exact (by positivity : 0 ≤ c * ‖w‖ ^ 2).trans (h w)

/-- **Bessel's inequality for the shifted energy.** Let `u` be variational eigenvectors,
`a(uₖ, v) = λₖ ⟪j uₖ, j v⟫`, with orthonormal images `j uₖ`, and let `α` be a shift for which
`q + α ‖j ·‖²` is nonnegative. Then for every finite set `s` of indices,
`∑_{k ∈ s} (λₖ + α) |⟪j uₖ, j v⟫|² ≤ q(v) + α ‖j v‖²`. This is
`TauCeti.sum_mul_norm_inner_sq_le_re_apply_self` for the shifted form. -/
theorem sum_mul_norm_inner_sq_le_energy_add {ι : Type*} {u : ι → V} {lam : ι → ℝ} {α : ℝ}
    (hα : ∀ w, 0 ≤ P.energy w + α * ‖P.inclusion w‖ ^ 2)
    (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k)) (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (v : V) (s : Finset ι) :
    ∑ k ∈ s, (lam k + α) * ‖⟪P.inclusion (u k), P.inclusion v⟫_𝕜‖ ^ 2 ≤
      P.energy v + α * ‖P.inclusion v‖ ^ 2 := by
  have := sum_mul_norm_inner_sq_le_re_apply_self
    (B := (ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂)
    (J := (P.inclusion : V →ₗ[𝕜] H)) (shiftedForm_toLinearMap₁₂_eq_star α)
    (fun w ↦ by rw [re_shiftedForm_toLinearMap₁₂_self]; exact hα w)
    (by simpa only [ContinuousLinearMap.coe_coe] using hu)
    (shiftedForm_apply_of_mem_formEigenspace α heq) v s
  simpa only [ContinuousLinearMap.coe_coe, re_shiftedForm_toLinearMap₁₂_self] using this

/-- **The upper half of Courant–Fischer.** Let the `uᵢ` be variational eigenvectors,
`a(uᵢ, v) = λᵢ ⟪j uᵢ, j v⟫`, with orthonormal images `j uᵢ` and `λᵢ ≤ C`. Every `v` in the span of
the `uᵢ` has `q(v) ≤ C ‖j v‖²`. This is
`TauCeti.re_apply_self_le_mul_norm_sq_of_mem_span` for the form of `P`. -/
theorem energy_le_mul_norm_sq_of_mem_span {ι : Type*} {u : ι → V} {lam : ι → ℝ} {C : ℝ}
    (hlam : ∀ i, lam i ≤ C) (hu : Orthonormal 𝕜 fun i ↦ P.inclusion (u i))
    (heq : ∀ i, u i ∈ P.formEigenspace (lam i)) {v : V}
    (hv : v ∈ Submodule.span 𝕜 (Set.range u)) :
    P.energy v ≤ C * ‖P.inclusion v‖ ^ 2 := by
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe,
    energy_def] using re_apply_self_le_mul_norm_sq_of_mem_span (B := P.form.toLinearMap₁₂)
      (J := (P.inclusion : V →ₗ[𝕜] H)) hlam
      (by simpa only [ContinuousLinearMap.coe_coe] using hu)
      (fun i ↦ by
        simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
          ContinuousLinearMap.coe_coe] using mem_formEigenspace.1 (heq i) v) hv

/-- **The lower half of Courant–Fischer, with defect.** Let `j u₀, j u₁, …` be a Hilbert basis of
`H` formed by variational eigenvectors, with eigenvalues `λₖ ≥ λₙ` for `k ≥ n`. Every `v` satisfies
`λₙ ‖j v‖² - ∑_{k < n} (λₙ - λₖ) |⟪j uₖ, j v⟫|² ≤ q(v)`. This is
`TauCeti.mul_norm_sq_sub_sum_le_re_apply_self` for a shifted form. -/
theorem mul_norm_sq_sub_sum_le_energy (P : CompactFormPair 𝕜 V H) (b : HilbertBasis ℕ 𝕜 H)
    {u : ℕ → V} {lam : ℕ → ℝ} {n : ℕ} (hb : ∀ k, P.inclusion (u k) = b k)
    (hlam : ∀ k, n ≤ k → lam n ≤ lam k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (v : V) :
    lam n * ‖P.inclusion v‖ ^ 2 -
      ∑ k ∈ Finset.range n, (lam n - lam k) * ‖⟪b k, P.inclusion v⟫_𝕜‖ ^ 2 ≤ P.energy v := by
  -- The shifted form `a + ω ⟪j ·, j ·⟫` is nonnegative, with eigenvalues `λₖ + ω`.
  obtain ⟨ω, hω⟩ := P.exists_re_shiftedForm_nonneg
  have := mul_norm_sq_sub_sum_le_re_apply_self
    (B := (ContinuousLinearMap.shiftedForm P.inclusion P.form ω).toLinearMap₁₂)
    (J := (P.inclusion : V →ₗ[𝕜] H)) (shiftedForm_toLinearMap₁₂_eq_star ω) hω b
    (c := lam n + ω) (by simpa only [ContinuousLinearMap.coe_coe] using hb)
    (shiftedForm_apply_of_mem_formEigenspace ω heq) (v := v) (Finset.range n) fun k hk hkn ↦ by
      linarith [hlam k (by simpa using hk)]
  simp only [re_shiftedForm_toLinearMap₁₂_self, ContinuousLinearMap.coe_coe,
    add_sub_add_right_eq_sub] at this
  linarith

/-- **The lower half of Courant–Fischer.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by
variational eigenvectors, with eigenvalues `λₖ ≥ λₙ` for `k ≥ n`. If `j v` is orthogonal to
`j u₀, …, j uₙ₋₁`, then `λₙ ‖j v‖² ≤ q(v)`. -/
theorem mul_norm_sq_le_energy_of_forall_inner_eq_zero (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V}
    {lam : ℕ → ℝ} {n : ℕ} (hb : ∀ k, P.inclusion (u k) = b k) (hlam : ∀ k, n ≤ k → lam n ≤ lam k)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {v : V}
    (hv : ∀ k < n, ⟪b k, P.inclusion v⟫_𝕜 = 0) :
    lam n * ‖P.inclusion v‖ ^ 2 ≤ P.energy v := by
  have h := P.mul_norm_sq_sub_sum_le_energy b hb hlam heq v
  rwa [Finset.sum_eq_zero fun k hk ↦ by simp [hv k (Finset.mem_range.1 hk)], sub_zero] at h

/-- **The obstacle estimate.** Let the `j uₖ` form a Hilbert basis of `H`, with `uₖ` variational
eigenvectors whose eigenvalues satisfy `c ≤ λₖ` for `k` outside a finite set `s`. Every submodule
`M` of `V` of dimension greater than the cardinality of `s` contains some `v ≠ 0` with
`c ‖j v‖² ≤ q(v)`: the conditions `⟪j uₖ, j v⟫ = 0`, `k ∈ s`, have a nonzero common solution in
`M`. -/
theorem exists_mem_ne_zero_mul_norm_sq_le_energy {ι : Type*} (b : HilbertBasis ι 𝕜 H) {u : ι → V}
    {lam : ι → ℝ} {c : ℝ} {s : Finset ι} (hb : ∀ k, P.inclusion (u k) = b k)
    (hlam : ∀ k ∉ s, c ≤ lam k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {M : Submodule 𝕜 V}
    (hM : s.card < Module.finrank 𝕜 M) :
    ∃ v ∈ M, v ≠ 0 ∧ c * ‖P.inclusion v‖ ^ 2 ≤ P.energy v := by
  -- The shifted form `a + ω ⟪j ·, j ·⟫` is nonnegative, with eigenvalues `λₖ + ω`.
  obtain ⟨ω, hω⟩ := P.exists_re_shiftedForm_nonneg
  -- `j` is injective, so `j M` has the dimension of `M`.
  have hjM : Module.finrank 𝕜 (M.map (P.inclusion : V →ₗ[𝕜] H)) = Module.finrank 𝕜 M :=
    (Submodule.equivMapOfInjective _ P.injective M).finrank_eq.symm
  obtain ⟨v, hvM, hv0, hv⟩ := exists_mem_apply_ne_zero_mul_norm_sq_le_re_apply_self
    (B := (ContinuousLinearMap.shiftedForm P.inclusion P.form ω).toLinearMap₁₂)
    (J := (P.inclusion : V →ₗ[𝕜] H)) (shiftedForm_toLinearMap₁₂_eq_star ω) hω b (c := c + ω)
    (fun k hk ↦ by linarith [hlam k hk]) (by simpa only [ContinuousLinearMap.coe_coe] using hb)
    (shiftedForm_apply_of_mem_formEigenspace ω heq) (hjM ▸ hM)
  refine ⟨v, hvM, fun h ↦ hv0 (by simp [h]), ?_⟩
  rw [re_shiftedForm_toLinearMap₁₂_self, ContinuousLinearMap.coe_coe] at hv
  linarith

/-- If the images `j uₖ` are the vectors of a Hilbert basis `b` of `H`, they are orthonormal. -/
theorem orthonormal_inclusion_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H) {u : ι → V}
    (hb : ∀ k, P.inclusion (u k) = b k) : Orthonormal 𝕜 fun k ↦ P.inclusion (u k) := by
  simpa only [hb] using b.orthonormal

/-- If the images `j u₀, j u₁, …` are orthonormal, then `u₀, …, uₙ` span an `(n + 1)`-dimensional
submodule of `V`. -/
theorem finrank_span_eq_of_orthonormal {u : ℕ → V} (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k))
    (n : ℕ) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i)) = n + 1 := by
  have hli : LinearIndependent 𝕜 fun i : Fin (n + 1) ↦ u i :=
    LinearIndependent.of_comp (P.inclusion : V →ₗ[𝕜] H) (by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_coe] using
        (hu.comp _ Fin.val_injective).linearIndependent)
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- **Attainment of the min–max value.** For variational eigenvectors `uₖ` with orthonormal images
and eigenvalues `λₖ ≤ λᵢ`, the supremum of the Rayleigh quotient over the nonzero vectors of the
span of the `uₖ` is `λᵢ`, attained at `uᵢ`. -/
theorem iSup_rayleigh_span_eq {ι : Type*} {u : ι → V} {lam : ι → ℝ} {i : ι}
    (hlam : ∀ k, lam k ≤ lam i) (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k))
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) :
    ⨆ v : {v : V // v ∈ Submodule.span 𝕜 (Set.range u) ∧ v ≠ 0},
      P.energy v / ‖P.inclusion v‖ ^ 2 = lam i := by
  have hui : u i ∈ Submodule.span 𝕜 (Set.range u) := Submodule.subset_span ⟨i, rfl⟩
  have hjui : ‖P.inclusion (u i)‖ = 1 := hu.1 i
  have hui0 : u i ≠ 0 := fun h ↦ by simp [h] at hjui
  have hle (v : {v : V // v ∈ Submodule.span 𝕜 (Set.range u) ∧ v ≠ 0}) :
      P.energy v / ‖P.inclusion v‖ ^ 2 ≤ lam i := by
    have hjv := P.norm_inclusion_pos v.property.2
    rw [div_le_iff₀ (by positivity)]
    exact energy_le_mul_norm_sq_of_mem_span hlam hu heq v.property.1
  have : Nonempty {v : V // v ∈ Submodule.span 𝕜 (Set.range u) ∧ v ≠ 0} := ⟨⟨u i, hui, hui0⟩⟩
  refine le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨lam i, Set.forall_mem_range.2 hle⟩
    ⟨u i, hui, hui0⟩ ?_)
  simp [hjui, energy_eq_of_mem_formEigenspace (heq i)]

/-- **The Courant–Fischer min–max principle on the form domain, for any ordered eigenbasis.** Let
`ι` be linearly ordered and let the `j uₖ`, `k : ι`, form a Hilbert basis of `H`, with `uₖ`
variational eigenvectors, `a(uₖ, v) = λₖ ⟪j uₖ, j v⟫` for every `v`, whose eigenvalues `λₖ` are
nondecreasing in `k`. Then `λᵢ` is the min–max value of the whole form domain over the subspaces
of dimension `m + 1`, where `m` is the number of indices below `i`. This number is finite, because
only finitely many eigenvalues are at most `λᵢ`. The infimum is attained on the span of the `uₖ`
with `k ≤ i` (`TauCeti.CompactFormPair.iSup_rayleigh_span_eq`).

For `ι = ℕ` this is `TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax`, and for `ι = Fin d` it
is `TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax_fin`. -/
theorem eigenvalue_eq_rayleighMinMax_ncard_Iio {ι : Type*} [LinearOrder ι]
    (b : HilbertBasis ι 𝕜 H) {u : ι → V} {lam : ι → ℝ} (hb : ∀ k, P.inclusion (u k) = b k)
    (hlam : Monotone lam) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (i : ι) :
    lam i = P.rayleighMinMax ⊤ (Set.Iio i).ncard := by
  have hu := orthonormal_inclusion_of_hilbertBasis b hb
  have hfin : (Set.Iic i).Finite :=
    (finite_setOf_eigenvalue_le (linearIndependent_of_orthonormal_inclusion hu) heq (lam i)).subset
      fun _ hk ↦ hlam hk
  have hfin' : (Set.Iio i).Finite := hfin.subset Set.Iio_subset_Iic_self
  have := hfin.fintype
  -- The test space is the span of the `uₖ` with `k ≤ i`.
  have hu' : Orthonormal 𝕜 fun k : Set.Iic i ↦ P.inclusion (u k) :=
    hu.comp _ Subtype.val_injective
  have hspan : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun k : Set.Iic i ↦ u k)) =
      (Set.Iio i).ncard + 1 := by
    rw [finrank_span_eq_card (linearIndependent_of_orthonormal_inclusion hu'),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Set.insert_Iio,
      Set.ncard_insert_of_notMem Set.self_notMem_Iio hfin']
  refine le_antisymm (le_rayleighMinMax ⟨_, le_top, hspan⟩ fun M _ hM ↦ ?_) ?_
  · obtain ⟨v, hvM, hv0, hv⟩ := exists_mem_ne_zero_mul_norm_sq_le_energy b (c := lam i)
      (s := hfin'.toFinset) hb (fun k hk ↦ hlam (by simpa using hk)) heq (M := M)
      (by rw [← Set.ncard_eq_toFinset_card _ hfin']; omega)
    have hjv := P.norm_inclusion_pos hv0
    exact ⟨v, hvM, hv0, (le_div_iff₀ (by positivity)).2 hv⟩
  · exact rayleighMinMax_le_of_forall_mem le_top hspan fun v hv ↦
      energy_le_mul_norm_sq_of_mem_span (fun k : Set.Iic i ↦ hlam k.property) hu'
        (fun k ↦ heq k) hv

/-- **The Courant–Fischer min–max principle on the form domain.** Let `j u₀, j u₁, …` be a Hilbert
basis of `H` formed by variational eigenvectors, `a(uₖ, v) = λₖ ⟪j uₖ, j v⟫` for every `v`, with
nondecreasing eigenvalues `λₖ`. Then `λₙ` is the min–max value
`inf_{dim M = n + 1} sup_{u ∈ M, u ≠ 0} q(u) / ‖j u‖²` of the whole form domain. The infimum is
attained on the span of `u₀, …, uₙ` (`TauCeti.CompactFormPair.iSup_rayleigh_span_eq`). -/
theorem eigenvalue_eq_rayleighMinMax (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V} {lam : ℕ → ℝ}
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (n : ℕ) :
    lam n = P.rayleighMinMax ⊤ n := by
  simpa only [Set.ncard_Iio_nat] using eigenvalue_eq_rayleighMinMax_ncard_Iio b hb hlam heq n

/-- **The Courant–Fischer min–max principle in finite dimension.** Let `j u₀, …, j u_{d-1}` be an
orthonormal basis of `H` formed by variational eigenvectors, `a(uₖ, v) = λₖ ⟪j uₖ, j v⟫` for every
`v`, with nondecreasing eigenvalues `λₖ`. Then, for `i < d`, `λᵢ` is the min–max value
`inf_{dim M = i + 1} sup_{u ∈ M, u ≠ 0} q(u) / ‖j u‖²` of the whole form domain. -/
theorem eigenvalue_eq_rayleighMinMax_fin {d : ℕ} (b : OrthonormalBasis (Fin d) 𝕜 H)
    {u : Fin d → V} {lam : Fin d → ℝ} (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (i : Fin d) :
    lam i = P.rayleighMinMax ⊤ i := by
  have : FiniteDimensional 𝕜 H := b.toBasis.finiteDimensional_of_finite
  have := FiniteDimensional.completeSpace 𝕜 H
  have h := eigenvalue_eq_rayleighMinMax_ncard_Iio b.toHilbertBasis (by simpa using hb) hlam heq i
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Fin.card_Iio] at h

/-- **The min–max principle on a core.** Let `j (φ (s k))`, `k : ℕ`, be a Hilbert basis of `H`
formed by variational eigenvectors with nondecreasing eigenvalues `λ k`, where `φ : S → V` is an
injective linear map. Then `λ n` is the least of the maxima of the Rayleigh quotient
`q(φ v) / ‖j (φ v)‖²` over the nonzero vectors `v` of an `(n + 1)`-dimensional submodule of `S`. -/
theorem isLeast_isGreatest_rayleigh {S : Type*} [AddCommGroup S] [Module 𝕜 S] (φ : S →ₗ[𝕜] V)
    (hφ : Function.Injective φ) (b : HilbertBasis ℕ 𝕜 H) {s : ℕ → S} {lam : ℕ → ℝ}
    (hb : ∀ k, P.inclusion (φ (s k)) = b k) (hlam : Monotone lam)
    (heq : ∀ k, φ (s k) ∈ P.formEigenspace (lam k)) (n : ℕ) :
    IsLeast {C | ∃ W : Submodule 𝕜 S, Module.finrank 𝕜 W = n + 1 ∧
      IsGreatest ((fun v ↦ P.energy (φ v) / ‖P.inclusion (φ v)‖ ^ 2) '' {v | v ∈ W ∧ v ≠ 0}) C}
      (lam n) := by
  have hu : Orthonormal 𝕜 fun k ↦ P.inclusion (φ (s k)) :=
    orthonormal_inclusion_of_hilbertBasis b hb
  have hne {v : S} (hv : v ≠ 0) : 0 < ‖P.inclusion (φ v)‖ ^ 2 :=
    pow_pos (P.norm_inclusion_pos ((map_ne_zero_iff φ hφ).2 hv)) 2
  constructor
  · set W : Submodule 𝕜 S := Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ s i)
    have hW : W.map φ = Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ φ (s i)) := by
      rw [Submodule.map_span, ← Set.range_comp, Function.comp_def]
    refine ⟨W, ?_, ⟨s n, ⟨Submodule.subset_span ⟨Fin.last n, rfl⟩,
      fun h ↦ hu.ne_zero n (by simp [h])⟩, ?_⟩, ?_⟩
    · rw [← finrank_span_eq_of_orthonormal hu n, ← hW]
      exact (Submodule.equivMapOfInjective φ hφ W).finrank_eq
    · dsimp only
      rw [energy_eq_of_mem_formEigenspace (heq n), hu.1 n, one_pow, mul_one, div_one]
    · rintro _ ⟨v, ⟨hvW, hv⟩, rfl⟩
      exact (div_le_iff₀ (hne hv)).2 (energy_le_mul_norm_sq_of_mem_span
        (fun i : Fin (n + 1) ↦ hlam i.is_le) (hu.comp _ Fin.val_injective) (fun i ↦ heq i)
        (hW ▸ Submodule.mem_map_of_mem hvW))
  · rintro C ⟨W, hW, hC⟩
    obtain ⟨_, ⟨v, hvW, rfl⟩, hv, hle⟩ := exists_mem_ne_zero_mul_norm_sq_le_energy b
      (s := Finset.range n) hb (fun _ hk ↦ hlam (by simpa using hk)) heq (M := W.map φ)
      (by rw [Finset.card_range, ← (Submodule.equivMapOfInjective φ hφ W).finrank_eq]; omega)
    have hv0 : v ≠ 0 := fun h ↦ hv (by rw [h, map_zero])
    exact ((le_div_iff₀ (hne hv0)).2 hle).trans (hC.2 ⟨v, ⟨hvW, hv0⟩, rfl⟩)

/-- **The eigenvalues do not depend on the eigenbasis.** Two Hilbert bases of `H` formed by
variational eigenvectors, indexed by the same linear order, with nondecreasing eigenvalues have the
same eigenvalues. This covers sequences and, in finite dimension, families indexed by `Fin d`. -/
theorem eigenvalue_eq_of_hilbertBasis {ι : Type*} [LinearOrder ι] (b b' : HilbertBasis ι 𝕜 H)
    {u u' : ι → V} {lam lam' : ι → ℝ} (hb : ∀ k, P.inclusion (u k) = b k)
    (hb' : ∀ k, P.inclusion (u' k) = b' k)
    (hlam : Monotone lam) (hlam' : Monotone lam') (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (heq' : ∀ k, u' k ∈ P.formEigenspace (lam' k)) : lam = lam' :=
  funext fun i ↦ (eigenvalue_eq_rayleighMinMax_ncard_Iio b hb hlam heq i).trans
    (eigenvalue_eq_rayleighMinMax_ncard_Iio b' hb' hlam' heq' i).symm

end Eigenvectors

end CompactFormPair

end TauCeti
