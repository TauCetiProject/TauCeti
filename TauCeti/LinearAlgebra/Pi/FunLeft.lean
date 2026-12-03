/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi

/-!
# Tuples in a submodule up to tuples constant on blocks

Let `S` be a submodule of an `R`-module `M` and `b : ι → κ` a map, whose fibres cut `ι` into
blocks. Precomposition with `b` (`LinearMap.funLeft R M b`) sends `u : κ → M` to the tuple `u ∘ b`,
which is constant on each block, and its range consists exactly of these tuples. This file studies
the submodule

`Submodule.pi Set.univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b)`

of `ι → M`: the tuples that differ from a tuple with values in `S` by a tuple constant on each
block. Within a block such a tuple is determined up to `S`; across different blocks it is
unconstrained.

This is the linear algebra of additive characters of a torus that are smooth up to twists by
characters of the block determinants. Let `T = (Kˣ)ⁿ` be the diagonal torus of `GL_n(K)` over a
finite extension `K` of `ℚ_p`, let `H` be the space of locally analytic additive characters
`Kˣ → E`, with smooth subspace `H_sm`, and identify the additive characters of `T` with `Fin n → H`
through `ψ(t) = ∑ i, ψ i (t i)`. For a standard Levi subgroup `GL_{n₁} × ⋯ × GL_{n_r}` and its block
map `b : Fin n → Fin r`, the characters `ψ_sm + ∑ⱼ ψⱼ ∘ detⱼ` with `ψ_sm` smooth are exactly the
submodule above for `M = H` and `S = H_sm`; with a single block (`κ = Unit`) these are the
characters smooth up to a twist `ψ₀ ∘ det` (Ding, (2.17) and Corollary 2.15). Since `H_sm` is a line
and `H` has dimension `1 + [K : ℚ_p]`, the dimension formula below gives `n + r [K : ℚ_p]`.

## Main results

* `LinearMap.mem_range_funLeft_iff`: a tuple is of the form `u ∘ b` exactly when it factors
  through `b`, that is, when it is constant on each block.
* `Submodule.mem_pi_sup_range_funLeft_iff`: a tuple `v` lies in
  `pi univ (fun _ ↦ S) ⊔ range (funLeft R M b)` exactly when `v i - v j ∈ S` whenever
  `b i = b j`.
* `Submodule.pi_univ_inf_range_funLeft`: the tuples with values in `S` that are constant on each
  block are the tuples `u ∘ b` with `u` taking values in `S`.
* `Submodule.funLeft_mem_pi_sup_range_funLeft`: precomposition with `f : ι' → ι` carries the
  submodule attached to `b` into the one attached to `b ∘ f`; in particular a permutation of `ι`
  preserving every block preserves the submodule.
* `Submodule.pi_sup_range_funLeft_comp_le`: coarsening the blocks along `g : κ → κ'` enlarges the
  submodule; for instance the characters smooth up to a twist by `ψ₀ ∘ det` are among those smooth
  up to twists by the block determinants.
* `Submodule.finrank_pi_univ`: the dimension of `pi univ p` is `∑ i, finrank R (p i)`.
* `Submodule.finrank_pi_sup_range_funLeft`: for finite `ι`, `κ`, finite-dimensional `M` over a
  division ring and surjective `b`, the dimension of the submodule is
  `card ι * finrank R S + card κ * (finrank R M - finrank R S)`.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.3.1, (2.17) and Corollary 2.15.
-/

public section

open Function Module Set

namespace LinearMap

variable (R : Type*) (M : Type*) {ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A tuple `v : ι → M` is of the form `u ∘ b` exactly when it factors through `b`, that is, when
`v i = v j` whenever `b i = b j`. -/
theorem mem_range_funLeft_iff (b : ι → κ) {v : ι → M} :
    v ∈ range (funLeft R M b) ↔ v.FactorsThrough b := by
  rw [factorsThrough_iff, mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩

end LinearMap

namespace Submodule

variable {R M ι κ : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- The tuples with values in `S` that are constant on the fibres of `b` are the tuples `u ∘ b`
with `u` taking values in `S`. -/
theorem pi_univ_inf_range_funLeft (S : Submodule R M) (b : ι → κ) :
    pi univ (fun _ ↦ S) ⊓ LinearMap.range (LinearMap.funLeft R M b) =
      (pi univ fun _ ↦ S).map (LinearMap.funLeft R M b) := by
  classical
  apply le_antisymm
  · rintro _ ⟨hs, u, rfl⟩
    -- Replace `u` by a tuple agreeing with it on the range of `b` and vanishing elsewhere.
    refine ⟨extend b (u ∘ b) 0, fun k _ ↦ ?_, ?_⟩
    · by_cases h : ∃ a, b a = k
      · simpa [extend_def, h] using hs (Classical.choose h) trivial
      · simp [h]
    · ext i
      have hu : (u ∘ b).FactorsThrough b := fun _ _ h ↦ congrArg u h
      simpa [LinearMap.funLeft_apply] using hu.extend_apply (0 : κ → M) i
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨fun i _ ↦ hu (b i) trivial, LinearMap.mem_range_self _ _⟩

/-- Precomposition with `f : ι' → ι` carries the tuples that lie in `S` up to tuples constant on
the fibres of `b` to the tuples that lie in `S` up to tuples constant on the fibres of `b ∘ f`.
For a permutation `f` of `ι` with `b ∘ f = b`, this says that permutations preserving every fibre
of `b` preserve the submodule. -/
theorem funLeft_mem_pi_sup_range_funLeft {ι' : Type*} (S : Submodule R M) (b : ι → κ)
    (f : ι' → ι) {v : ι → M}
    (hv : v ∈ pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b)) :
    LinearMap.funLeft R M f v ∈
      pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M (b ∘ f)) := by
  obtain ⟨s, hs, _, ⟨u, rfl⟩, rfl⟩ := mem_sup.mp hv
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.funLeft_comp]
  exact add_mem (mem_sup_left fun i _ ↦ hs (f i) trivial)
    (mem_sup_right (LinearMap.mem_range_self _ _))

/-- Coarsening the blocks enlarges the submodule: a tuple constant on the fibres of `g ∘ b` up to
`S` is constant on the fibres of `b` up to `S`. -/
theorem pi_sup_range_funLeft_comp_le {κ' : Type*} (S : Submodule R M) (b : ι → κ) (g : κ → κ') :
    pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M (g ∘ b)) ≤
      pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b) := by
  rw [LinearMap.funLeft_comp]
  exact sup_le_sup_left (LinearMap.range_comp_le_range _ _) _

end Semiring

section Ring

variable [Ring R] [AddCommGroup M] [Module R M]

/-- A tuple `v : ι → M` differs from a tuple with values in `S` by a tuple constant on the fibres
of `b` exactly when `v i - v j ∈ S` whenever `b i = b j`. -/
theorem mem_pi_sup_range_funLeft_iff (S : Submodule R M) (b : ι → κ) {v : ι → M} :
    v ∈ pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b) ↔
      ∀ i j, b i = b j → v i - v j ∈ S := by
  classical
  constructor
  · intro hv
    obtain ⟨s, hs, w, ⟨u, rfl⟩, rfl⟩ := mem_sup.mp hv
    intro i j hij
    simpa [LinearMap.funLeft_apply, hij] using S.sub_mem (hs i trivial) (hs j trivial)
  · intro hv
    -- Subtract the tuple `u ∘ b`, where `u` reads off `v` at a chosen point of each fibre.
    refine mem_sup.mpr ⟨v - LinearMap.funLeft R M b (extend b v 0), fun i _ ↦ ?_,
      LinearMap.funLeft R M b (extend b v 0), LinearMap.mem_range_self _ _, sub_add_cancel _ _⟩
    have h : ∃ a, b a = b i := ⟨i, rfl⟩
    simpa [LinearMap.funLeft_apply, extend_def, h] using hv i _ (Classical.choose_spec h).symm

/-- The dimension of the submodule of a finite product cut out by a submodule of each factor is
the sum of the dimensions of these submodules. -/
theorem finrank_pi_univ [StrongRankCondition R] [Fintype ι] {φ : ι → Type*}
    [∀ i, AddCommGroup (φ i)] [∀ i, Module R (φ i)] (p : ∀ i, Submodule R (φ i))
    [∀ i, Module.Free R (p i)] [∀ i, Module.Finite R (p i)] :
    finrank R (pi univ p) = ∑ i, finrank R (p i) := by
  have hrange : LinearMap.range (LinearMap.piMap fun i ↦ (p i).subtype) = pi univ p := by
    ext x
    simp only [LinearMap.mem_range, mem_pi, mem_univ, forall_const, funext_iff,
      LinearMap.coe_piMap, Pi.map_apply, subtype_apply]
    exact ⟨fun ⟨y, hy⟩ i ↦ hy i ▸ (y i).property, fun hx ↦ ⟨fun i ↦ ⟨x i, hx i⟩, fun _ ↦ rfl⟩⟩
  have hinj : Injective (LinearMap.piMap fun i ↦ (p i).subtype) :=
    Pi.map_injective.mpr fun i ↦ (p i).injective_subtype
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_pi_fintype]

end Ring

section DivisionRing

variable [DivisionRing R] [AddCommGroup M] [Module R M]

/-- For finite `ι` and `κ`, finite-dimensional `M` and surjective `b`, the tuples in `ι → M` that
lie in `S` up to tuples constant on the fibres of `b` form a submodule of dimension
`card ι * finrank R S + card κ * (finrank R M - finrank R S)`. -/
theorem finrank_pi_sup_range_funLeft [Fintype ι] [Fintype κ] [FiniteDimensional R M]
    (S : Submodule R M) {b : ι → κ} (hb : Surjective b) :
    finrank R ↥(pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b)) =
      Fintype.card ι * finrank R S + Fintype.card κ * (finrank R M - finrank R S) := by
  have hinj := LinearMap.funLeft_injective_of_surjective R M b hb
  have h := finrank_sup_add_finrank_inf_eq (pi univ fun _ ↦ S)
    (LinearMap.range (LinearMap.funLeft R M b))
  rw [pi_univ_inf_range_funLeft, ← (equivMapOfInjective _ hinj _).finrank_eq, finrank_pi_univ,
    finrank_pi_univ, LinearMap.finrank_range_of_inj hinj, finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have hS : Fintype.card κ * finrank R S ≤ Fintype.card κ * finrank R M :=
    Nat.mul_le_mul_left _ S.finrank_le
  rw [Nat.mul_sub]
  omega

end DivisionRing

end Submodule
