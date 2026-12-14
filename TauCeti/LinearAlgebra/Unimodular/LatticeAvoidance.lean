/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Unimodular
public import TauCeti.Order.Filter.AtTopBot.PowerSum

/-!
# Primitive lattice vectors avoiding linear constraints

A vector is primitive (unimodular) when an integral linear form takes value one on it.
In a free lattice of rank at least two, including infinite rank, a primitive vector can
simultaneously exceed prescribed bounds in absolute value under finitely many nonzero
linear forms with values in an Archimedean linearly ordered abelian group. In finite rank
a single sequence of primitive vectors works for every nonzero form.

The growth step uses `Filter.tendsto_abs_add_sum_pow_zsmul_atTop`, which combines
`Archimedean.exists_orderAddMonoidHom_real_injective` and `Polynomial.abs_tendsto_atTop`.

This supplies the lattice estimate used in B. Lawrence and A. Venkatesh,
*Diophantine problems and p-adic period mappings*, §8.5–8.6.
-/

public section

open Filter

namespace TauCeti

variable {M : Type*} [AddCommGroup M]
variable {r : ℕ}

private def path (b : Fin r → M) (j : Fin r) (n : ℕ) : M :=
  b j + ∑ i, ((n : ℤ) ^ (i.val + 1)) • b i

private theorem path_coord {I : Type*} (b : Module.Basis I ℤ M) (e : Fin r ↪ I)
    (j i : Fin r) (n : ℕ) :
    b.coord (e i) (path (b ∘ e) j n) = (if j = i then 1 else 0) + (n : ℤ) ^ (i.val + 1) := by
  classical
  simp [path, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private theorem unimodular_path {I : Type*} (b : Module.Basis I ℤ M) (e : Fin r ↪ I)
    (hr : 2 ≤ r) (n : ℕ) : Module.IsUnimodular ℤ (path (b ∘ e) ⟨1, by omega⟩ n) := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  apply Module.isUnimodular_iff.mpr
  refine ⟨b.coord (e j) - (n : ℤ) • b.coord (e i), ?_⟩
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [path_coord, path_coord]
  simp [i, j, pow_two]

section OrderedGroup

variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] [Archimedean K]

private theorem tendsto_path (b : Fin r → M) (j : Fin r) (f : M →ₗ[ℤ] K)
    (hf : ∃ i, f (b i) ≠ 0) : Tendsto (fun n ↦ |f (path b j n)|) atTop atTop := by
  simpa [path, map_sum, map_zsmul] using
    tendsto_abs_add_sum_pow_zsmul_atTop (f (b j)) (fun i ↦ f (b i)) hf

/-- In a free lattice of finite rank at least two, one sequence of primitive vectors escapes
every bounded interval under each nonzero linear form with values in an Archimedean linearly
ordered abelian group. -/
theorem exists_seq_isUnimodular_and_abs_tendsto_atTop [Module.Free ℤ M]
    (hr : 2 ≤ Module.finrank ℤ M) :
    ∃ v : ℕ → M, (∀ n, Module.IsUnimodular ℤ (v n)) ∧ ∀ f : M →ₗ[ℤ] K, f ≠ 0 →
      Tendsto (fun n ↦ |f (v n)|) atTop atTop := by
  have : Module.Finite ℤ M := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis ℤ M
  refine ⟨path b ⟨1, by omega⟩, ?_, ?_⟩
  · simpa [Function.Embedding.coe_refl] using unimodular_path b (Function.Embedding.refl _) hr
  intro f hf
  apply tendsto_path
  by_contra! h
  exact hf (b.ext fun i ↦ h i)

/-- Given at least two basis vectors and finitely many nonzero linear forms with values in
an Archimedean linearly ordered abelian group, a primitive vector makes all the absolute
values exceed the specified bounds. -/
theorem _root_.Module.Basis.exists_isUnimodular_and_forall_lt_abs {I J : Type*}
    [Nontrivial I] [Finite J] (b : Module.Basis I ℤ M)
    (f : J → M →ₗ[ℤ] K) (hf : ∀ j, f j ≠ 0) (B : J → K) :
    ∃ x : M, Module.IsUnimodular ℤ x ∧ ∀ j, B j < |f j x| := by
  classical
  let := Fintype.ofFinite J
  have witnesses (j : J) : ∃ i, f j (b i) ≠ 0 := by
    by_contra! h
    exact hf j (b.ext fun i ↦ h i)
  choose i hi using witnesses
  obtain ⟨u, v, huv⟩ := exists_pair_ne I
  let s : Finset I := insert u (insert v (Finset.univ.image i))
  have hr : 2 ≤ s.card := by
    have hs : ({u, v} : Finset I) ⊆ s := by simp [s]
    simpa [huv] using Finset.card_le_card hs
  let e : Fin s.card ≃ s := s.equivFin.symm
  let emb : Fin s.card ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  let v₀ := path (b ∘ emb) ⟨1, by omega⟩
  have hl (j : J) : Tendsto (fun n ↦ |f j (v₀ n)|) atTop atTop := by
    apply tendsto_path
    have hm : i j ∈ s := by simp [s]
    refine ⟨e.symm ⟨i j, hm⟩, ?_⟩
    have he : emb (e.symm ⟨i j, hm⟩) = i j := by
      unfold emb
      rw [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply,
        Function.Embedding.subtype_apply]
    simpa only [Function.comp_apply, he] using hi j
  have hB (j : J) : ∀ᶠ n in atTop, B j < |f j (v₀ n)| := by
    have : Nontrivial K := ⟨_, _, hi j⟩
    exact (hl j).eventually_gt_atTop (B j)
  obtain ⟨n, hn⟩ := (eventually_all.mpr hB).exists
  exact ⟨v₀ n, unimodular_path b emb hr n, hn⟩

/-- In any free lattice of rank at least two, finitely many nonzero linear forms with
values in an Archimedean linearly ordered abelian group simultaneously exceed prescribed
bounds in absolute value at a primitive vector. -/
theorem exists_isUnimodular_and_forall_lt_abs {J : Type*} [Finite J] [Module.Free ℤ M]
    (hr : 2 ≤ Module.rank ℤ M) (f : J → M →ₗ[ℤ] K) (hf : ∀ j, f j ≠ 0) (B : J → K) :
    ∃ x : M, Module.IsUnimodular ℤ x ∧ ∀ j, B j < |f j x| := by
  rw [Module.Free.rank_eq_card_chooseBasisIndex, Cardinal.two_le_iff_one_lt,
    Cardinal.one_lt_iff_nontrivial] at hr
  exact (Module.Free.chooseBasis ℤ M).exists_isUnimodular_and_forall_lt_abs f hf B

end OrderedGroup

variable {K : Type*} [Ring K] [LinearOrder K] [IsOrderedAddMonoid K] [Archimedean K]

/-- For finitely many nonzero linear forms on the direct sum of at least two copies of a
ring with an Archimedean linear order compatible with addition, a primitive finitely supported
integral vector makes every absolute value exceed its bound. -/
theorem exists_isUnimodular_and_forall_lt_abs_intCast_finsupp {I J : Type*}
    [Nontrivial I] [Finite J] (f : J → (I →₀ K) →ₗ[K] K) (hf : ∀ j, f j ≠ 0) (B : J → K) :
    ∃ x : I →₀ ℤ, Module.IsUnimodular ℤ x ∧
      ∀ j, B j < |f j (x.mapRange (Int.castAddHom K) (map_zero _))| := by
  let c : (I →₀ ℤ) →ₗ[ℤ] I →₀ K := Finsupp.mapRange.linearMap (Int.castAddHom K).toIntLinearMap
  have hn (j : J) : ((f j).restrictScalars ℤ).comp c ≠ 0 := by
    intro hj
    apply hf j
    apply Finsupp.basisSingleOne.ext
    intro i
    simpa [c, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.coe_basisSingleOne] using DFunLike.congr_fun hj (Finsupp.single i 1)
  simpa only [c, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Finsupp.mapRange.linearMap_apply, AddMonoidHom.coe_toIntLinearMap] using
    Finsupp.basisSingleOne.exists_isUnimodular_and_forall_lt_abs _ hn B

/-- On a finite coordinate space of dimension at least two over a ring with an Archimedean
linear order compatible with addition, finitely many nonzero linear forms simultaneously
exceed prescribed bounds in absolute value at a primitive integral point. -/
theorem exists_isUnimodular_and_forall_lt_abs_intCast {I J : Type*}
    [Finite I] [Nontrivial I] [Finite J]
    (f : J → (I → K) →ₗ[K] K) (hf : ∀ j, f j ≠ 0) (B : J → K) :
    ∃ x : I → ℤ, Module.IsUnimodular ℤ x ∧ ∀ j, B j < |f j (fun i ↦ (x i : K))| := by
  let e := Finsupp.linearEquivFunOnFinite K K I
  have hn (j : J) : (f j).comp e.toLinearMap ≠ 0 := by
    intro hj
    apply hf j
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simpa using DFunLike.congr_fun hj y
  obtain ⟨x, hu, hx⟩ := exists_isUnimodular_and_forall_lt_abs_intCast_finsupp _ hn B
  obtain ⟨g, hg⟩ := Module.isUnimodular_iff.mp hu
  let z := Finsupp.linearEquivFunOnFinite ℤ ℤ I
  refine ⟨z x, Module.isUnimodular_iff.mpr ⟨g.comp z.symm.toLinearMap, ?_⟩, fun j ↦ ?_⟩
  · simpa using hg
  have hc : e (x.mapRange (Int.castAddHom K) (map_zero _)) = fun i ↦ (z x i : K) := by
    funext i
    simp [e, z, Finsupp.mapRange_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hc] using hx j

end TauCeti
