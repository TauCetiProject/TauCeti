/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FreeModule.ModN

/-!
# The period cell of a basis of a free `ℤ`-module

Let `b` be a finite `ℤ`-basis of an additive commutative group `G` and `N` a natural number. The
period cell of `b` with side `N` is the finite set of the combinations `∑ i, m i • b i` with
`0 ≤ m i < N`. For `N ≠ 0` it is a set of representatives of `G / NG`, so the sum over it of a
function with all the periods `N • z` depends neither on the basis nor on a translation of the
cell. It is the discrete counterpart of `ZSpan.fundamentalDomain`.

## Main definitions and statements

* `Module.Basis.periodCell`: the period cell, with `Module.Basis.mem_periodCell` and
  `Module.Basis.card_periodCell`.
* `Module.Basis.bijOn_mkQ_periodCell`: for `N ≠ 0` it represents every class of `G / NG` once.
* `Module.Basis.sum_periodCell_eq_sum_of_bijOn`: in the sum of an `N`-periodic function the cell
  can be replaced by any set of representatives of `G / NG`.
* `Module.Basis.sum_periodCell_comp_add`: the sum of an `N`-periodic function over the cell is
  invariant under translations and under a change of the basis.
* `Module.Basis.sum_periodCell_mul`: the sum of an `N`-periodic function over the cell with side
  `k * N` is `k ^ rank` times its sum over the cell with side `N`.
-/

public section

namespace Module.Basis

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

private theorem repr_sum_nsmul (b : Basis ι ℤ G) (m : ι → ℕ) (i : ι) :
    b.repr (∑ j, m j • b j) i = m i := by
  simpa only [natCast_zsmul] using congrFun (b.repr_sum_self fun j ↦ (m j : ℤ)) i

private theorem sum_fin_nsmul_injective (b : Basis ι ℤ G) (N : ℕ) :
    Function.Injective fun m : ι → Fin N ↦ ∑ i, (m i : ℕ) • b i := fun m m' h ↦ funext fun i ↦ by
  have := congrArg (b.repr · i) h
  simpa only [repr_sum_nsmul, Nat.cast_inj, Fin.val_inj] using this

open scoped Classical in
/-- The period cell `{∑ i, m i • b i | 0 ≤ m i < N}` with side `N` of a finite `ℤ`-basis `b`. -/
noncomputable def periodCell (b : Basis ι ℤ G) (N : ℕ) : Finset G :=
  Finset.univ.map ⟨fun m : ι → Fin N ↦ ∑ i, (m i : ℕ) • b i, b.sum_fin_nsmul_injective N⟩

/-- A sum over the period cell is a sum over the coordinates `0 ≤ m i < N`. -/
theorem sum_periodCell [DecidableEq ι] {M : Type*} [AddCommMonoid M] (b : Basis ι ℤ G) (N : ℕ)
    (f : G → M) :
    ∑ x ∈ b.periodCell N, f x = ∑ m : ι → Fin N, f (∑ i, (m i : ℕ) • b i) := by
  rw [periodCell, Finset.sum_map]
  congr!

/-- An element lies in the period cell with side `N` exactly when all its coordinates lie in
`[0, N)`. -/
@[simp]
theorem mem_periodCell {b : Basis ι ℤ G} {N : ℕ} {x : G} :
    x ∈ b.periodCell N ↔ ∀ i, b.repr x i ∈ Set.Ico (0 : ℤ) N := by
  simp only [periodCell, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨m, rfl⟩ i
    rw [repr_sum_nsmul]
    exact ⟨by positivity, by exact_mod_cast (m i).isLt⟩
  · intro h
    refine ⟨fun i ↦ ⟨(b.repr x i).toNat, (Int.toNat_lt (h i).1).mpr (h i).2⟩,
      b.ext_elem fun i ↦ ?_⟩
    rw [repr_sum_nsmul]
    exact Int.toNat_of_nonneg (h i).1

/-- The period cell with side `N` has `N ^ rank` elements. -/
@[simp]
theorem card_periodCell (b : Basis ι ℤ G) (N : ℕ) :
    (b.periodCell N).card = N ^ Fintype.card ι := by
  classical simp [periodCell]

/-- The period cell with side `1` is `{0}`. -/
@[simp]
theorem periodCell_one (b : Basis ι ℤ G) : b.periodCell 1 = {0} := by
  ext x
  rw [mem_periodCell, Finset.mem_singleton, b.ext_elem_iff]
  refine forall_congr' fun i ↦ ?_
  rw [map_zero, zero_apply, Set.mem_Ico, Nat.cast_one]
  omega

/-- For `N ≠ 0` the period cell with side `N` contains exactly one representative of every class
of `G / NG`. -/
theorem bijOn_mkQ_periodCell (b : Basis ι ℤ G) (N : ℕ) [NeZero N] :
    Set.BijOn (ModN.mkQ N) (b.periodCell N : Set G) Set.univ := by
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨Set.mapsTo_univ _ _, fun x hx y hy h ↦ b.ext_elem fun i ↦ ?_, fun q _ ↦ ?_⟩
  · have hxi := mem_periodCell.mp hx i
    have hyi := mem_periodCell.mp hy i
    have := congrArg ((ModN.basis b).repr · i) h
    rw [ModN.basis_repr_mkQ, ModN.basis_repr_mkQ, ZMod.intCast_eq_intCast_iff'] at this
    rwa [Int.emod_eq_of_lt hxi.1 hxi.2, Int.emod_eq_of_lt hyi.1 hyi.2] at this
  · obtain ⟨x, rfl⟩ := ModN.mkQ_surjective N q
    refine ⟨∑ i, (b.repr x i % N) • b i, mem_periodCell.mpr fun i ↦ ?_,
      (ModN.basis b).ext_elem fun i ↦ ?_⟩
    · rw [b.repr_sum_self]
      exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
    · rw [ModN.basis_repr_mkQ, ModN.basis_repr_mkQ, b.repr_sum_self, ZMod.intCast_mod]

variable {M : Type*} [AddCommMonoid M] {N : ℕ} {f : G → M}

/-- The sum of an `N`-periodic function over the period cell with side `N` is its sum over any
finite set of representatives of `G / NG`. -/
theorem sum_periodCell_eq_sum_of_bijOn (b : Basis ι ℤ G) (hf : ∀ z, Function.Periodic f (N • z))
    {s : Finset G} (hs : Set.BijOn (ModN.mkQ N) (s : Set G) Set.univ) :
    ∑ x ∈ b.periodCell N, f x = ∑ x ∈ s, f x := by
  refine ModN.sum_eq_sum_of_bijOn_mkQ hf ?_ hs
  rcases eq_or_ne N 0 with rfl | hN
  · -- For `N = 0` the group is finite, hence trivial, since `G / 0` has finitely many elements.
    have hinj : Function.Injective (ModN.mkQ (G := G) 0) := fun x y h ↦ by
      simpa [eq_comm] using ModN.mkQ_eq_mkQ_iff.mp h
    have : Finite (ModN G 0) := Set.finite_univ_iff.mp (hs.finite_iff_finite.mp s.finite_toSet)
    have : Finite G := .of_injective _ hinj
    have : IsEmpty ι := not_nonempty_iff.mp fun ⟨i⟩ ↦
      not_injective_infinite_finite (fun n : ℤ ↦ n • b i) fun m n h ↦ by
        simpa using congrArg (b.repr · i) h
    refine ⟨Set.mapsTo_univ _ _, hinj.injOn, fun q _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := ModN.mkQ_surjective 0 q
    exact ⟨x, mem_periodCell.mpr isEmptyElim, rfl⟩
  · have : NeZero N := ⟨hN⟩
    exact b.bijOn_mkQ_periodCell N

/-- The sum of an `N`-periodic function over the period cell with side `k * N` is `k ^ rank` times
its sum over the period cell with side `N`. -/
theorem sum_periodCell_mul (b : Basis ι ℤ G) (k : ℕ) (hf : ∀ z, Function.Periodic f (N • z)) :
    ∑ x ∈ b.periodCell (k * N), f x = k ^ Fintype.card ι • ∑ x ∈ b.periodCell N, f x := by
  classical
  -- Write each coordinate `0 ≤ m < k * N` as `m₂ + N * m₁` with `m₁ < k` and `m₂ < N`.
  let e : (ι → Fin k) × (ι → Fin N) ≃ (ι → Fin (k * N)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  have he (m : (ι → Fin k) × (ι → Fin N)) :
      f (∑ i, (e m i : ℕ) • b i) = f (∑ i, (m.2 i : ℕ) • b i) := by
    rw [← hf (∑ i, (m.1 i : ℕ) • b i) (∑ i, (m.2 i : ℕ) • b i)]
    simp [e, Equiv.arrowProdEquivProdArrow, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
      mul_smul]
  simp [sum_periodCell, ← e.sum_comp, he, Fintype.sum_prod_type]

/-- The sum of an `N`-periodic function over a period cell with side `N` is invariant under
translations, and it does not depend on the basis. -/
theorem sum_periodCell_comp_add {ι' : Type*} [Fintype ι'] (b : Basis ι ℤ G) (b' : Basis ι' ℤ G)
    (hf : ∀ z, Function.Periodic f (N • z)) (z : G) :
    ∑ x ∈ b.periodCell N, f (x + z) = ∑ x ∈ b'.periodCell N, f x := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- For `N = 0` both cells are empty, unless `G` is trivial.
    have e := b.indexEquiv b'
    cases isEmpty_or_nonempty ι
    · have := e.symm.isEmpty
      have : Subsingleton G := b.repr.toEquiv.subsingleton
      classical simp [sum_periodCell, Subsingleton.elim z 0]
    · have := e.symm.nonempty
      classical simp [sum_periodCell]
  · have : NeZero N := ⟨hN⟩
    have h := (Equiv.addRight (ModN.mkQ N z)).bijective.bijOn_univ.comp (b.bijOn_mkQ_periodCell N)
    rw [← ModN.sum_eq_sum_of_bijOn_mkQ hf (s := (b.periodCell N).map (addRightEmbedding z)) ?_
      (b'.bijOn_mkQ_periodCell N), Finset.sum_map]
    · simp only [addRightEmbedding_apply]
    · rw [Finset.coe_map]
      refine (Set.bijOn_comp_iff (addRightEmbedding z).injective.injOn).mp (h.congr fun x _ ↦ ?_)
      simp

end Module.Basis
