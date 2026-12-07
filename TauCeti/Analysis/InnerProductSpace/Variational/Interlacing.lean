/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Analysis.InnerProductSpace.Variational.RitzGalerkin
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# The max–min formula, interlacing and the counting function of a compact form pair

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ`: a compact injective inclusion `j : V → H` of
dense range and a bounded Hermitian form `a` on `V` with energy `q(u) = re a(u, u)`. Suppose that
`j u₀, j u₁, …` is a Hilbert basis of `H` formed by variational eigenvectors,
`a(uₖ, v) = λₖ ⟪j uₖ, j v⟫` for every `v`, with `λ₀ ≤ λ₁ ≤ ⋯`. Courant–Fischer
(`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax`) identifies `λₙ` as a min–max value over
`(n + 1)`-dimensional subspaces of `V`. This file proves three further characterizations and
consequences of it.

* **The max–min formula with obstacles in `H`**
  (`TauCeti.CompactFormPair.eigenvalue_eq_iSup_iInf_rayleigh`):
  `λₙ = sup_{Z ≤ H, dim Z = n} inf_{v ≠ 0, j v ⊥ Z} q(v) / ‖j v‖²`. Every obstacle space `Z` of
  dimension at most `n` misses some nonzero `v` of the span of `u₀, …, uₙ`, where
  `q(v) ≤ λₙ ‖j v‖²` (`TauCeti.CompactFormPair.exists_ne_zero_inclusion_mem_orthogonal_energy_le`),
  and the supremum is attained at `Z = span {j u₀, …, j uₙ₋₁}`, where the infimum is the
  minimum `λₙ`, attained at `uₙ`
  (`TauCeti.CompactFormPair.isLeast_rayleigh_inclusion_mem_orthogonal_span`). The obstacles are
  arbitrary subspaces of `H`, not images of subspaces of `V`.
* **Interlacing under finite codimension**: if `L ≤ V` has codimension at most `d`, every
  `(n + d + 1)`-dimensional subspace of `V` meets `L` in at least `n + 1` dimensions, so
  `rayleighMinMax L n ≤ rayleighMinMax L' (n + d)` for every submodule `L'`
  (`TauCeti.CompactFormPair.rayleighMinMax_le_rayleighMinMax_add`). With the eigenbasis this
  reads `λₙ ≤ rayleighMinMax L n ≤ λ_{n+d}`
  (`TauCeti.CompactFormPair.eigenvalue_le_rayleighMinMax_of_finiteDimensional_quotient`,
  `TauCeti.CompactFormPair.rayleighMinMax_le_eigenvalue_add`).
* **The counting function**: `λₙ < t` exactly when `V` has an `(n + 1)`-dimensional subspace on
  which `q(v) < t ‖j v‖²` for all `v ≠ 0`
  (`TauCeti.CompactFormPair.eigenvalue_lt_iff_exists_finrank_eq`). Every value is taken only
  finitely often below any bound, because variational eigenspaces are finite dimensional and only
  finitely many eigenvalues lie below any bound
  (`TauCeti.CompactFormPair.finite_setOf_eigenvalue_le`). Hence the number `#{n | λₙ < t}` of
  eigenvalues below `t`, counted with multiplicity, is the largest dimension of a subspace of `V`
  on which `q(v) < t ‖j v‖²` for all `v ≠ 0`
  (`TauCeti.CompactFormPair.isGreatest_finrank_energy_lt`).

For the Dirichlet Laplacian, `t ↦ #{n | λₙ < t}` is the eigenvalue counting function of Weyl's law,
and the interlacing inequalities compare the eigenvalues of a domain with those of the form
restricted to a subspace of finite codimension, such as functions with finitely many prescribed
linear constraints.

## References

* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Chapter VI, §1
  (the maximum–minimum principle with arbitrary obstacle functions) and §2 (constraints).
* V. Ivrii, *Partial Differential Equations*, Chapter 13, §13.1, Corollary 1.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}

/-! ### The max–min formula -/

section MaxMin

/-- **The obstacle estimate with obstacles in `H`.** Let `u₀, u₁, …` be variational eigenvectors
with orthonormal images `j uₖ` and eigenvalues `λᵢ ≤ λₙ` for `i ≤ n`. Every finite-dimensional
`Z ≤ H` of dimension at most `n` is orthogonal to `j v` for some `v ≠ 0` with
`q(v) ≤ λₙ ‖j v‖²`. -/
theorem exists_ne_zero_inclusion_mem_orthogonal_energy_le {u : ℕ → V} {lam : ℕ → ℝ} {n : ℕ}
    (hlam : ∀ i ≤ n, lam i ≤ lam n) (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k))
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (Z : Submodule 𝕜 H) [FiniteDimensional 𝕜 Z]
    (hZ : Module.finrank 𝕜 Z ≤ n) :
    ∃ v, v ≠ 0 ∧ P.inclusion v ∈ Zᗮ ∧ P.energy v ≤ lam n * ‖P.inclusion v‖ ^ 2 := by
  set M := Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i)
  have hM : Module.finrank 𝕜 M = n + 1 := finrank_span_eq_of_orthonormal hu n
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  -- The orthogonal projection of `j v` onto `Z` vanishes at some nonzero `v ∈ M`.
  let f : M →ₗ[𝕜] Z :=
    (Z.orthogonalProjectionOnto : H →ₗ[𝕜] Z) ∘ₗ (P.inclusion : V →ₗ[𝕜] H) ∘ₗ M.subtype
  obtain ⟨x, hx, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by omega))
  refine ⟨x, fun h ↦ hx0 (Subtype.ext h), ?_,
    energy_le_mul_norm_sq_of_mem_span hlam hu heq x.property⟩
  simpa [f] using LinearMap.mem_ker.1 hx

/-- **The minimum off the first `n` eigenvectors.** Let `j u₀, j u₁, …` be a Hilbert basis of `H`
formed by variational eigenvectors with nondecreasing eigenvalues `λₖ`. Over the `v ≠ 0` with
`j v` orthogonal to `j u₀, …, j uₙ₋₁`, the least value of the Rayleigh quotient `q(v) / ‖j v‖²`
is `λₙ`, attained at `uₙ`. -/
theorem isLeast_rayleigh_inclusion_mem_orthogonal_span (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V}
    {lam : ℕ → ℝ} (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (n : ℕ) :
    IsLeast {r | ∃ v, v ≠ 0 ∧
      P.inclusion v ∈ (Submodule.span 𝕜 (Set.range fun i : Fin n ↦ b i))ᗮ ∧
      r = P.energy v / ‖P.inclusion v‖ ^ 2} (lam n) := by
  have hun : u n ≠ 0 := fun h ↦ by
    have h1 := b.orthonormal.1 n
    rw [← hb n, h, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨⟨u n, hun, ?_, ?_⟩, ?_⟩
  · -- `b n` is orthogonal to `b 0, …, b (n - 1)`.
    rw [hb]
    refine ((Submodule.isOrtho_span (s := {b n}) (t := Set.range fun i : Fin n ↦ b i)).2 ?_).le
      (Submodule.subset_span (Set.mem_singleton _))
    rintro _ hx _ ⟨i, rfl⟩
    rw [Set.mem_singleton_iff.1 hx]
    exact b.orthonormal.2 i.isLt.ne'
  · rw [energy_eq_of_mem_formEigenspace (heq n), hb, b.orthonormal.1 n]
    simp
  · rintro _ ⟨v, hv0, hv, rfl⟩
    have hjv : 0 < ‖P.inclusion v‖ := norm_pos_iff.2 ((map_ne_zero_iff _ P.injective).2 hv0)
    refine (le_div_iff₀ (by positivity)).2 (mul_norm_sq_le_energy_of_forall_inner_eq_zero b hb
      (fun _ hk ↦ hlam hk) heq fun k hk ↦ ?_)
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (s := Set.range fun i : Fin n ↦ b i) ⟨⟨k, hk⟩, rfl⟩) hv

/-- **The max–min formula on the form domain.** Let `j u₀, j u₁, …` be a Hilbert basis of `H`
formed by variational eigenvectors, `a(uₖ, v) = λₖ ⟪j uₖ, j v⟫` for every `v`, with nondecreasing
eigenvalues `λₖ`. Then `λₙ` is the supremum, over the `n`-dimensional subspaces `Z` of `H`, of the
infimum of the Rayleigh quotient `q(v) / ‖j v‖²` over the `v ≠ 0` with `j v ⊥ Z`. The supremum is
attained at `Z = span {j u₀, …, j uₙ₋₁}`
(`TauCeti.CompactFormPair.isLeast_rayleigh_inclusion_mem_orthogonal_span`). -/
theorem eigenvalue_eq_iSup_iInf_rayleigh (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V} {lam : ℕ → ℝ}
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (n : ℕ) :
    lam n = ⨆ Z : {Z : Submodule 𝕜 H // FiniteDimensional 𝕜 Z ∧ Module.finrank 𝕜 Z = n},
      ⨅ v : {v : V // v ≠ 0 ∧ P.inclusion v ∈ Z.valᗮ}, P.energy v / ‖P.inclusion v‖ ^ 2 := by
  have hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k) := by simpa only [hb] using b.orthonormal
  obtain ⟨C, hC⟩ := P.bddBelow_range_rayleigh
  -- For every obstacle space `Z`, the infimum is genuine and at most `λₙ`.
  have hinf (Z : {Z : Submodule 𝕜 H // FiniteDimensional 𝕜 Z ∧ Module.finrank 𝕜 Z = n}) :
      ⨅ v : {v : V // v ≠ 0 ∧ P.inclusion v ∈ Z.valᗮ}, P.energy v / ‖P.inclusion v‖ ^ 2 ≤
        lam n := by
    have := Z.property.1
    obtain ⟨v, hv0, hvZ, hv⟩ := exists_ne_zero_inclusion_mem_orthogonal_energy_le
      (fun _ hi ↦ hlam hi) hu heq Z.val Z.property.2.le
    have hjv : 0 < ‖P.inclusion v‖ := norm_pos_iff.2 ((map_ne_zero_iff _ P.injective).2 hv0)
    have hbdd : BddBelow (Set.range fun w : {w : V // w ≠ 0 ∧ P.inclusion w ∈ Z.valᗮ} ↦
        P.energy w / ‖P.inclusion w‖ ^ 2) := ⟨C, by rintro _ ⟨w, rfl⟩; exact hC ⟨w.val, rfl⟩⟩
    exact (ciInf_le hbdd ⟨v, hv0, hvZ⟩).trans
      ((div_le_iff₀ (by positivity)).2 hv)
  -- The span of `j u₀, …, j uₙ₋₁` is an `n`-dimensional obstacle space attaining the supremum.
  set Z₀ := Submodule.span 𝕜 (Set.range fun i : Fin n ↦ b i)
  have hZ₀ : FiniteDimensional 𝕜 Z₀ ∧ Module.finrank 𝕜 Z₀ = n := by
    refine ⟨FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _), ?_⟩
    have hli : LinearIndependent 𝕜 fun i : Fin n ↦ b i :=
      (b.orthonormal.comp _ Fin.val_injective).linearIndependent
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hleast := isLeast_rayleigh_inclusion_mem_orthogonal_span b hb hlam heq n
  have : Nonempty {Z : Submodule 𝕜 H // FiniteDimensional 𝕜 Z ∧ Module.finrank 𝕜 Z = n} :=
    ⟨⟨Z₀, hZ₀⟩⟩
  refine le_antisymm (le_ciSup_of_le ⟨lam n, Set.forall_mem_range.2 hinf⟩ ⟨Z₀, hZ₀⟩ ?_)
    (ciSup_le hinf)
  obtain ⟨v₀, hv₀, hv₀Z, -⟩ := hleast.1
  have : Nonempty {v : V // v ≠ 0 ∧ P.inclusion v ∈ Z₀ᗮ} := ⟨⟨v₀, hv₀, hv₀Z⟩⟩
  exact le_ciInf fun v ↦ hleast.2 ⟨v.val, v.property.1, v.property.2, rfl⟩

end MaxMin

/-! ### Interlacing under finite codimension -/

section Interlacing

/-- A submodule `M` of dimension `n + d` meets a submodule `L` of codimension at most `d` in a
subspace containing an `n`-dimensional submodule. -/
private theorem exists_le_inf_finrank_eq {L M : Submodule 𝕜 V} {n d : ℕ}
    (hL : Module.rank 𝕜 (V ⧸ L) ≤ d) (hM : Module.finrank 𝕜 M = n + d) :
    ∃ N ≤ M ⊓ L, Module.finrank 𝕜 N = n := by
  rcases Nat.eq_zero_or_pos (n + d) with h | h
  · exact ⟨⊥, bot_le, by rw [finrank_bot]; omega⟩
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  -- The preimage of `L` in `M` has codimension at most `d` there, and it is `M ⊓ L`.
  have hq : Module.finrank 𝕜 (M ⧸ L.comap M.subtype) ≤ d :=
    Module.finrank_le_of_rank_le (Submodule.rank_quotient_comap_le_of_le hL M.subtype)
  have hsum := (L.comap M.subtype).finrank_quotient_add_finrank
  rw [Submodule.finrank_comap_subtype, inf_comm] at hsum
  have : FiniteDimensional 𝕜 ↥(M ⊓ L) := Submodule.finiteDimensional_inf_left M L
  obtain ⟨N, hN, hNr⟩ := Submodule.exists_le_rank_eq (M := M ⊓ L) (k := n) (by
    rw [← Module.finrank_eq_rank, Nat.cast_le]
    omega)
  exact ⟨N, hN, Module.finrank_eq_of_rank_eq hNr⟩

/-- **Interlacing under finite codimension.** If `L ≤ V` has codimension at most `d`, then for
every submodule `L'` of `V` with an `(n + d + 1)`-dimensional submodule,
`rayleighMinMax L n ≤ rayleighMinMax L' (n + d)`. No eigenbasis is assumed. -/
theorem rayleighMinMax_le_rayleighMinMax_add {L L' : Submodule 𝕜 V} {n d : ℕ}
    (hL : Module.rank 𝕜 (V ⧸ L) ≤ d) (hL' : ∃ M ≤ L', Module.finrank 𝕜 M = n + d + 1) :
    P.rayleighMinMax L n ≤ P.rayleighMinMax L' (n + d) := by
  obtain ⟨M₀, hM₀L', hM₀⟩ := hL'
  have : Nonempty {M : Submodule 𝕜 V // M ≤ L' ∧ Module.finrank 𝕜 M = n + d + 1} :=
    ⟨⟨M₀, hM₀L', hM₀⟩⟩
  rw [P.rayleighMinMax_def L' (n + d)]
  refine le_ciInf fun ⟨M, _, hM⟩ ↦ ?_
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨N, hNML, hN⟩ := exists_le_inf_finrank_eq (M := M) (n := n + 1) hL (by omega)
  have : FiniteDimensional 𝕜 N := Module.finite_of_finrank_pos (by omega)
  obtain ⟨w₀, hw₀N, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (by omega) : N ≠ ⊥)
  have : Nonempty {w : V // w ∈ N ∧ w ≠ 0} := ⟨⟨w₀, hw₀N, hw₀⟩⟩
  refine (rayleighMinMax_le_iSup (hNML.trans inf_le_right) hN).trans
    (ciSup_le fun w ↦ rayleigh_le_iSup ((hNML.trans inf_le_left) w.property.1) w.property.2)

variable (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V} {lam : ℕ → ℝ}

/-- **The lower interlacing bound.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by
variational eigenvectors with nondecreasing eigenvalues `λₖ`. Every submodule `L ≤ V` of finite
codimension has `λₙ ≤ rayleighMinMax L n`. -/
theorem eigenvalue_le_rayleighMinMax_of_finiteDimensional_quotient
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {L : Submodule 𝕜 V}
    [FiniteDimensional 𝕜 (V ⧸ L)] (n : ℕ) :
    lam n ≤ P.rayleighMinMax L n := by
  have hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k) := by simpa only [hb] using b.orthonormal
  obtain ⟨N, hN, hNr⟩ := exists_le_inf_finrank_eq (L := L) (n := n + 1)
    (Module.finrank_eq_rank 𝕜 _).ge
    (finrank_span_eq_of_orthonormal hu (n + Module.finrank 𝕜 (V ⧸ L)) |>.trans (by omega))
  exact eigenvalue_le_rayleighMinMax b hb hlam heq ⟨N, hN.trans inf_le_right, hNr⟩

/-- **The upper interlacing bound.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by
variational eigenvectors with nondecreasing eigenvalues `λₖ`. A submodule `L ≤ V` of codimension
at most `d` has `rayleighMinMax L n ≤ λ_{n+d}`. -/
theorem rayleighMinMax_le_eigenvalue_add (hb : ∀ k, P.inclusion (u k) = b k)
    (hlam : Monotone lam) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {L : Submodule 𝕜 V}
    {d : ℕ} (hL : Module.rank 𝕜 (V ⧸ L) ≤ d) (n : ℕ) :
    P.rayleighMinMax L n ≤ lam (n + d) := by
  have hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k) := by simpa only [hb] using b.orthonormal
  rw [eigenvalue_eq_rayleighMinMax b hb hlam heq (n + d)]
  exact rayleighMinMax_le_rayleighMinMax_add hL ⟨_, le_top, finrank_span_eq_of_orthonormal hu _⟩

end Interlacing

/-! ### The counting function -/

section Counting

/-- **Finite multiplicities.** For variational eigenvectors `uₖ` with orthonormal images `j uₖ`
and eigenvalues `λₖ`, only finitely many indices `k` have `λₖ ≤ t`. -/
theorem finite_setOf_eigenvalue_le {ι : Type*} {u : ι → V} {lam : ι → ℝ}
    (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k)) (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (t : ℝ) : {k | lam k ≤ t}.Finite := by
  have hli : LinearIndependent 𝕜 u :=
    LinearIndependent.of_comp (P.inclusion : V →ₗ[𝕜] H) hu.linearIndependent
  -- Each eigenvalue is taken by only finitely many indices.
  have hfib (μ : ℝ) : {k | lam k = μ}.Finite := by
    let w : {k | lam k = μ} → P.formEigenspace μ := fun k ↦ ⟨u k, by
      have h := heq k.val
      rwa [show lam k.val = μ from k.property] at h⟩
    have hw : LinearIndependent 𝕜 w :=
      LinearIndependent.of_comp (P.formEigenspace μ).subtype (hli.comp _ Subtype.val_injective)
    exact Set.finite_coe_iff.1 hw.finite
  refine ((P.finite_setOf_formEigenspace_ne_bot_le t).biUnion fun μ _ ↦ hfib μ).subset
    fun k hk ↦ Set.mem_biUnion (x := lam k) ⟨fun h ↦ ?_, hk⟩ rfl
  have hk0 : u k ≠ 0 := fun h0 ↦ by simpa [h0] using hu.1 k
  exact hk0 ((Submodule.eq_bot_iff _).1 h (u k) (heq k))

variable (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V} {lam : ℕ → ℝ}

/-- **Eigenvalues below a threshold.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by
variational eigenvectors with nondecreasing eigenvalues `λₖ`. Then `λₙ < t` exactly when `V` has
an `(n + 1)`-dimensional submodule on which `q(v) < t ‖j v‖²` for every `v ≠ 0`. -/
theorem eigenvalue_lt_iff_exists_finrank_eq (hb : ∀ k, P.inclusion (u k) = b k)
    (hlam : Monotone lam) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (t : ℝ) (n : ℕ) :
    lam n < t ↔ ∃ M : Submodule 𝕜 V, Module.finrank 𝕜 M = n + 1 ∧
      ∀ v ∈ M, v ≠ 0 → P.energy v < t * ‖P.inclusion v‖ ^ 2 := by
  have hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k) := by simpa only [hb] using b.orthonormal
  refine ⟨fun ht ↦ ⟨_, finrank_span_eq_of_orthonormal hu n, fun v hv hv0 ↦ ?_⟩, ?_⟩
  · have hjv : 0 < ‖P.inclusion v‖ := norm_pos_iff.2 ((map_ne_zero_iff _ P.injective).2 hv0)
    calc P.energy v ≤ lam n * ‖P.inclusion v‖ ^ 2 :=
          energy_le_mul_norm_sq_of_mem_span (fun _ hi ↦ hlam hi) hu heq hv
      _ < t * ‖P.inclusion v‖ ^ 2 := by gcongr
  · rintro ⟨M, hM, hMt⟩
    obtain ⟨v, hvM, hv0, hv⟩ :=
      exists_mem_ne_zero_mul_norm_sq_le_energy b hb (fun _ hk ↦ hlam hk) heq hM.ge
    have hjv : 0 < ‖P.inclusion v‖ := norm_pos_iff.2 ((map_ne_zero_iff _ P.injective).2 hv0)
    exact lt_of_mul_lt_mul_right (hv.trans_lt (hMt v hvM hv0)) (by positivity)

/-- **The counting function.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by variational
eigenvectors with nondecreasing eigenvalues `λₖ`. The number `#{n | λₙ < t}` of eigenvalues below
`t`, counted with multiplicity, is the largest dimension of a submodule of `V` on which
`q(v) < t ‖j v‖²` for every `v ≠ 0`. -/
theorem isGreatest_finrank_energy_lt (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (t : ℝ) :
    IsGreatest {d | ∃ M : Submodule 𝕜 V, Module.finrank 𝕜 M = d ∧
      ∀ v ∈ M, v ≠ 0 → P.energy v < t * ‖P.inclusion v‖ ^ 2} {n | lam n < t}.ncard := by
  have hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k) := by simpa only [hb] using b.orthonormal
  -- The indices with `λₙ < t` are finitely many and form an initial segment `{n | n < m}`.
  have hfin : {n | lam n < t}.Finite :=
    (P.finite_setOf_eigenvalue_le hu heq t).subset fun _ (h : _ < t) ↦ (h.le : _ ≤ t)
  obtain ⟨m, hset⟩ : ∃ m, {n | lam n < t} = Set.Iio m := by
    obtain ⟨m, hm⟩ : ∃ m, m ∉ {n | lam n < t} := hfin.exists_notMem
    have hex : ∃ m, ¬lam m < t := ⟨m, hm⟩
    exact ⟨Nat.find hex, Set.ext fun n ↦
      ⟨fun hn ↦ lt_of_not_ge fun h ↦ Nat.find_spec hex ((hlam h).trans_lt hn),
        fun hn ↦ not_not.1 (Nat.find_min hex hn)⟩⟩
  rw [hset, Set.ncard_Iio_nat]
  have hiff := eigenvalue_lt_iff_exists_finrank_eq b hb hlam heq t
  refine ⟨?_, ?_⟩
  · cases m with
    | zero =>
      exact ⟨⊥, finrank_bot 𝕜 V, fun v hv hv0 ↦ absurd ((Submodule.mem_bot 𝕜).1 hv) hv0⟩
    | succ k =>
      have hk : k ∈ {n | lam n < t} := hset ▸ Set.mem_Iio.2 (Nat.lt_succ_self k)
      exact (hiff k).1 hk
  · rintro _ ⟨M, rfl, hM⟩
    by_contra! hlt
    obtain ⟨k, hk⟩ : ∃ k, Module.finrank 𝕜 M = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
      (by omega)).symm⟩
    have hkm : k ∈ {n | lam n < t} := (hiff k).2 ⟨M, hk, hM⟩
    rw [hset, Set.mem_Iio] at hkm
    omega

end Counting

end CompactFormPair

end TauCeti
