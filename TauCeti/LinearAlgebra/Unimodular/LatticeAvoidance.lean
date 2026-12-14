/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Basic.Real.Embedding
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Primitive lattice vectors avoiding linear constraints

A vector is primitive (unimodular) when an integral linear form takes value one on it.
In finite rank at least two, one sequence of such vectors escapes every bounded
interval under each nonzero linear form with values in an Archimedean ordered abelian group.

In basis coordinates the sequence begins with $t$ and $1+t^2$, followed by successive powers
of $t$. Subtracting $t$ times the first coordinate from the second proves primitivity. After
embedding the ordered group into the reals, every nonzero form gives a nonconstant polynomial
along the sequence. For finitely many forms in a lattice of arbitrary rank, choose a finite
set of basis vectors on which each form takes at least one nonzero value.

This supplies the lattice estimate used in B. Lawrence and A. Venkatesh,
*Diophantine problems and p-adic period mappings*, §8.5–8.6.
-/

public section

open Filter Polynomial

namespace Module.IsUnimodular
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

section Polynomial
variable {K : Type*} [CommRing K]

private noncomputable def evalPolynomial (b : Fin r → M) (j : Fin r)
    (f : M →ₗ[ℤ] K) : K[X] :=
  C (f (b j)) + ∑ i, monomial (i.val + 1) (f (b i))

private theorem coeff_succ (b : Fin r → M) (j i : Fin r) (f : M →ₗ[ℤ] K) :
    (evalPolynomial b j f).coeff (i.val + 1) = f (b i) := by
  classical
  simp only [evalPolynomial, coeff_add, coeff_C_succ, zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro l _ hl
    exact coeff_monomial_of_ne _ (fun he ↦ hl (Fin.ext (Nat.add_right_cancel he).symm))
  · simp

private theorem eval_path (b : Fin r → M) (j : Fin r) (f : M →ₗ[ℤ] K) (n : ℕ) :
    (evalPolynomial b j f).eval (n : K) = f (path b j n) := by
  simp [evalPolynomial, path, eval_finsetSum, zsmul_eq_mul, mul_comm]

end Polynomial

private theorem tendsto_real_path (b : Fin r → M) (j : Fin r) (f : M →ₗ[ℤ] ℝ)
    (hf : ∃ i, f (b i) ≠ 0) : Tendsto (fun n ↦ |f (path b j n)|) atTop atTop := by
  obtain ⟨i, hi⟩ := hf
  have hc : (evalPolynomial b j f).coeff (i.val + 1) ≠ 0 := by rwa [coeff_succ]
  have hdeg : 0 < (evalPolynomial b j f).degree :=
    lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ i.val)) (le_degree_of_ne_zero hc)
  simpa only [Function.comp_def, eval_path] using
    (Polynomial.abs_tendsto_atTop hdeg).comp (tendsto_natCast_atTop_atTop (R := ℝ))

section OrderedGroup

variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] [Archimedean K]

private theorem tendsto_path (b : Fin r → M) (j : Fin r) (f : M →ₗ[ℤ] K)
    (hf : ∃ i, f (b i) ≠ 0) : Tendsto (fun n ↦ |f (path b j n)|) atTop atTop := by
  obtain ⟨g, hg⟩ := Archimedean.exists_orderAddMonoidHom_real_injective K
  let F := g.toAddMonoidHom.toIntLinearMap.comp f
  have hF (x : M) : F x = g (f x) := by
    unfold F
    rw [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      OrderAddMonoidHom.toAddMonoidHom_eq_coe, OrderAddMonoidHom.coe_toAddMonoidHom]
  obtain ⟨i, hi⟩ := hf
  have hne : F (b i) ≠ 0 := by
    rw [hF, ← map_zero g]
    exact hg.ne hi
  refine tendsto_atTop.2 fun B ↦ ?_
  filter_upwards [(tendsto_real_path b j F ⟨i, hne⟩).eventually_gt_atTop (g B)] with n hn
  rw [hF, ← map_abs] at hn
  exact ((OrderHomClass.mono g).strictMono_of_injective hg).le_iff_le.mp hn.le

/-- A single sequence of primitive vectors in a finite free lattice of rank at least two
escapes every bounded interval under each nonzero form. -/
theorem exists_seq_tendsto_abs [Module.Free ℤ M]
    (hr : 2 ≤ Module.finrank ℤ M) :
    ∃ v : ℕ → M, (∀ n, Module.IsUnimodular ℤ (v n)) ∧ ∀ f : M →ₗ[ℤ] K, f ≠ 0 →
      Tendsto (fun n ↦ |f (v n)|) atTop atTop := by
  have : Module.Finite ℤ M := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis ℤ M
  refine ⟨path b ⟨1, by omega⟩, unimodular_path b (Function.Embedding.refl _) hr, ?_⟩
  intro f hf
  apply tendsto_path
  by_contra! h
  exact hf (b.ext fun i ↦ h i)

/-- In a free lattice with at least two basis vectors, finitely many nonzero linear forms
simultaneously exceed prescribed bounds in absolute value at a primitive vector. -/
theorem exists_forall_lt_abs {I J : Type*} [Nontrivial I] [Finite J] (b : Module.Basis I ℤ M)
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
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let emb : Fin s.card ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  let v₀ := path (b ∘ emb) ⟨1, by omega⟩
  have hl (j : J) : Tendsto (fun n ↦ |f j (v₀ n)|) atTop atTop := by
    apply tendsto_path
    have hm : i j ∈ s := by simp [s]
    refine ⟨e.symm ⟨i j, hm⟩, ?_⟩
    simpa [emb] using hi j
  have hB (j : J) : ∀ᶠ n in atTop, B j < |f j (v₀ n)| := by
    have : Nontrivial K := ⟨_, _, hi j⟩
    exact (hl j).eventually_gt_atTop (B j)
  obtain ⟨n, hn⟩ := (eventually_all.mpr hB).exists
  exact ⟨v₀ n, unimodular_path b emb hr n, hn⟩

end OrderedGroup

variable {K : Type*} [Ring K] [LinearOrder K] [IsOrderedAddMonoid K] [Archimedean K]

/-- Given nonzero forms on a coordinate space, their absolute values on one primitive integral
point simultaneously exceed the specified bounds. In particular this applies to rational forms
on the standard lattice. -/
theorem exists_forall_lt_abs_intCast {I J : Type*} [Finite I] [Nontrivial I] [Finite J]
    (f : J → (I → K) →ₗ[K] K) (hf : ∀ j, f j ≠ 0) (B : J → K) :
    ∃ x : I → ℤ, IsUnimodular ℤ x ∧ ∀ j, B j < |f j (fun i ↦ (x i : K))| := by
  classical
  let := Fintype.ofFinite I
  let c := (Int.castAddHom K).toIntLinearMap.compLeft I
  apply exists_forall_lt_abs (Pi.basisFun ℤ I) (fun j ↦ ((f j).restrictScalars ℤ).comp c) _ B
  intro j hj
  apply hf j
  apply (Pi.basisFun K I).ext
  intro i
  have hc : c ((Pi.basisFun ℤ I) i) = (Pi.basisFun K I) i := by
    funext l
    by_cases h : l = i <;>
      simp [c, LinearMap.compLeft_apply, AddMonoidHom.coe_toIntLinearMap, Pi.basisFun_apply, h]
  simpa only [LinearMap.comp_apply, hc, LinearMap.restrictScalars_apply, LinearMap.zero_apply]
    using DFunLike.congr_fun hj ((Pi.basisFun ℤ I) i)

end Module.IsUnimodular
