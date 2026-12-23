/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.LinearAlgebra.LinearIndependent.Card
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counting surjective linear maps

Over any ring, a surjection `M → N` is a submodule of `M` with an isomorphism from the quotient
to `N`, so `TauCeti.natCard_linearMap_surjective_eq_mul` expresses the number of surjections
through the number of submodules of `M` with quotient isomorphic to `N` and the order of the
automorphism group of `N`. For a finite module `M`,
`TauCeti.tendsto_natCard_linearMap_surjective_div` says that the proportion of surjections among
the linear maps `R ^ k → M` tends to `1` as `k` grows. Together the two results compute weighted
counts `∑ 1 / |Aut M|` of finite modules as limits of counts of submodules of free modules, as
Cohen and Lenstra do for finite abelian groups.

Over a finite field, `TauCeti.natCard_linearMap_surjective` counts surjective `LinearMap`s between
finite-dimensional vector spaces. Taking the target to be a prescribed column space gives the
number of matrices with that image. Mathlib's `littleWedderburn` supplies commutativity,
`Matrix.toLin_surjective_iff_linearIndependent_row` identifies the surjectivity condition in
coordinates, and `TauCeti.natCard_linearIndependent` gives the independent-row count.

## References

* H. Cohen and H. W. Lenstra, *Heuristics on class groups of number fields*, in *Number Theory
  Noordwijkerhout 1983*, Lecture Notes in Math. 1068, Springer, 1984, §3.
-/

public section

namespace TauCeti

open Filter Module Submodule Topology

section Ring

variable {R : Type*} [Ring R]

/-- **Surjections, quotients and automorphisms.** A surjection `M → N` is a submodule `L` of `M`,
its kernel, with an isomorphism `M ⧸ L ≃ N`, and these isomorphisms are a torsor under the
automorphisms of `N`. So the number of surjections `M → N` is the number of submodules with
quotient isomorphic to `N` times the number of automorphisms of `N`. -/
theorem natCard_linearMap_surjective_eq_mul (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    Nat.card {f : M →ₗ[R] N // Function.Surjective f} =
      Nat.card {L : Submodule R M // Nonempty ((M ⧸ L) ≃ₗ[R] N)} * Nat.card (N ≃ₗ[R] N) := by
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun p : {L : Submodule R M // Nonempty ((M ⧸ L) ≃ₗ[R] N)} ×
    (N ≃ₗ[R] N) ↦ (⟨(p.fst.property.some.trans p.snd : (M ⧸ p.fst.val) →ₗ[R] N) ∘ₗ p.fst.val.mkQ,
      (p.fst.property.some.trans p.snd).surjective.comp p.fst.val.mkQ_surjective⟩ :
        {f : M →ₗ[R] N // Function.Surjective f})) ⟨?_, ?_⟩).symm
  · rintro ⟨L, e⟩ ⟨L', e'⟩ h
    have h' := congrArg Subtype.val h
    dsimp only at h'
    have hL : L = L' := Subtype.ext <| by
      have := congrArg LinearMap.ker h'
      rwa [LinearEquiv.ker_comp, LinearEquiv.ker_comp, ker_mkQ, ker_mkQ] at this
    subst hL
    refine Prod.ext rfl (LinearEquiv.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := L.property.some.surjective x
    obtain ⟨m, rfl⟩ := L.val.mkQ_surjective y
    exact LinearMap.congr_fun h' m
  · rintro ⟨f, hf⟩
    let e : (M ⧸ LinearMap.ker f) ≃ₗ[R] N := f.quotKerEquivOfSurjective hf
    refine ⟨(⟨LinearMap.ker f, ⟨e⟩⟩, (Nonempty.some ⟨e⟩).symm.trans e), Subtype.ext ?_⟩
    ext m
    simp [e]

/-- The `k`-tuples of elements of a finite module `M` which do not generate `M` make up a
proportion of at most `#{N ≤ M} * 2⁻ᵏ` of all `k`-tuples: each of them lies in a proper submodule,
which contains at most half of the elements of `M`. -/
private theorem natCard_span_range_ne_top_le (M : Type*) [AddCommGroup M] [Module R M] [Finite M]
    (k : ℕ) :
    (Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} : ℝ) ≤
      Nat.card (Submodule R M) * 2⁻¹ ^ k * Nat.card M ^ k := by
  have : Finite (Submodule R M) := .of_injective _ SetLike.coe_injective
  have hhalf (L : Submodule R M) (hL : L ≠ ⊤) : 2 * Nat.card L ≤ Nat.card M := by
    have h := L.toAddSubgroup.one_lt_index_of_ne_top fun h ↦ hL (toAddSubgroup_injective h)
    rw [← L.toAddSubgroup.card_mul_index, mul_comm]
    exact Nat.mul_le_mul_left _ h
  let g : {v : Fin k → M // span R (Set.range v) ≠ ⊤} →
      Σ L : {L : Submodule R M // L ≠ ⊤}, Fin k → L.val :=
    fun v ↦ ⟨⟨_, v.property⟩, fun i ↦ ⟨v.val i, subset_span ⟨i, rfl⟩⟩⟩
  have hg : Function.Injective g := fun v w h ↦ Subtype.ext <| funext fun i ↦
    congrArg (fun p : Σ L : {L : Submodule R M // L ≠ ⊤}, Fin k → L.val ↦ (p.snd i : M)) h
  have := Fintype.ofFinite {L : Submodule R M // L ≠ ⊤}
  calc (Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} : ℝ)
      ≤ ∑ L : {L : Submodule R M // L ≠ ⊤}, (Nat.card L.val : ℝ) ^ k := by
        exact_mod_cast (Nat.card_le_card_of_injective g hg).trans_eq
          (by simp [Nat.card_sigma, Nat.card_fun])
    _ ≤ ∑ _L : {L : Submodule R M // L ≠ ⊤}, (2⁻¹ * Nat.card M : ℝ) ^ k := by
        gcongr with L
        rw [← div_eq_inv_mul, le_div_iff₀' two_pos]
        exact_mod_cast hhalf L.val L.property
    _ ≤ Nat.card (Submodule R M) * 2⁻¹ ^ k * Nat.card M ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc, Finset.card_univ,
          ← Nat.card_eq_fintype_card]
        gcongr
        exact Finite.card_subtype_le _

/-- **Many random elements generate a finite module.** For a finite module `M`, the proportion of
the linear maps `R ^ k → M`, that is of the `k`-tuples of elements of `M`, which are surjective
tends to `1` as `k` tends to infinity. -/
theorem tendsto_natCard_linearMap_surjective_div (M : Type*) [AddCommGroup M] [Module R M]
    [Finite M] :
    Tendsto (fun k : ℕ ↦ (Nat.card {f : (Fin k → R) →ₗ[R] M // Function.Surjective f} : ℝ) /
      Nat.card M ^ k) atTop (𝓝 1) := by
  have hM : (0 : ℝ) < Nat.card M := by exact_mod_cast Nat.card_pos
  -- Linear maps out of `R ^ k` are `k`-tuples, and surjections are the generating ones.
  have hcard (k : ℕ) : Nat.card {f : (Fin k → R) →ₗ[R] M // Function.Surjective f} +
      Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} = Nat.card M ^ k := by
    rw [← Nat.card_congr (((Pi.basisFun R (Fin k)).constr ℕ).toEquiv.subtypeEquiv
        (p := fun v ↦ span R (Set.range v) = ⊤) fun v ↦ by
      rw [← LinearMap.range_eq_top, LinearEquiv.coe_toEquiv, Basis.constr_range]),
      ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_fun, Nat.card_fin]
  have hlim : Tendsto (fun k : ℕ ↦ 1 - (Nat.card (Submodule R M) : ℝ) * 2⁻¹ ^ k) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_mul (Nat.card (Submodule R M) : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun k ↦ ?_) fun k ↦ ?_
  · have h := natCard_span_range_ne_top_le (R := R) M k
    have h' : (Nat.card {f : (Fin k → R) →ₗ[R] M // Function.Surjective f} : ℝ) +
        Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} = Nat.card M ^ k := by
      exact_mod_cast hcard k
    rw [le_div_iff₀ (pow_pos hM k), sub_mul, one_mul]
    linarith
  · rw [div_le_one (pow_pos hM k)]
    exact_mod_cast (Nat.le_add_right _ _).trans_eq (hcard k)

end Ring

/-- Over a finite division ring of order `q`, the number of surjections from dimension `n` to
dimension `r` is `∏_{i<r} (q^n - q^i)`, with subtraction in `ℕ`. -/
theorem natCard_linearMap_surjective (K V W : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card {f : V →ₗ[K] W // Function.Surjective f} =
      ∏ i : Fin (finrank K W), (Nat.card K ^ finrank K V - Nat.card K ^ i.val) := by
  classical
  let : Field K := littleWedderburn K
  let v := finBasis K V
  let w := finBasis K W
  let e := (Matrix.toLin v w).toEquiv.subtypeEquiv
    (p := fun A ↦ LinearIndependent K A.row) (q := fun f : V →ₗ[K] W ↦ Function.Surjective f)
    (fun A ↦ (A.toLin_surjective_iff_linearIndependent_row v w).symm)
  let rows := (Matrix.rowEquiv (Fin (finrank K W)) (Fin (finrank K V)) K).subtypeEquiv
    (q := fun s ↦ LinearIndependent K s) (fun A ↦ by rw [Matrix.coe_rowEquiv])
  rw [Nat.card_congr (e.symm.trans rows), natCard_linearIndependent, Nat.card_fin, finrank_fin_fun]

end TauCeti
