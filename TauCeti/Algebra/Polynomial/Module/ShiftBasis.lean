/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polynomial bases from an injective shift

For an injective endomorphism `T`, vectors independent modulo its range are
polynomially independent when the variable acts by `T`. An exhaustive family
of submodules with a one-step reduction then gives generation. Over a field,
linear growth of the dimensions and an exact shift of filtration indices give
such a reduction and compute the number of basis vectors.
-/

public section

open Polynomial

namespace Module.AEval'

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {T : Module.End R M} {v : ι → M}

private theorem split_relation (s : Finset ι) (p : ι → R[X])
    (hp : ∑ i ∈ s, p i • of T (v i) = 0) :
    T ((of T).symm (∑ i ∈ s, (p i).divX • of T (v i))) +
      ∑ i ∈ s, (p i).coeff 0 • v i = 0 := by
  apply (of T).injective
  rw [map_add, map_zero, ← X_smul_of, LinearEquiv.apply_symm_apply, Finset.smul_sum, map_sum,
    ← Finset.sum_add_distrib]
  simpa only [map_smul, ← AEval.C_smul, ← mul_smul, ← add_smul, X_mul_divX_add] using hp

private theorem constant_relation
    (hv : LinearIndependent R (fun i ↦ (LinearMap.range T).mkQ (v i)))
    (s : Finset ι) (p : ι → R[X]) (hp : ∑ i ∈ s, p i • of T (v i) = 0) :
    ∀ i ∈ s, (p i).coeff 0 = 0 := by
  apply linearIndependent_iff'.mp hv s (fun j ↦ (p j).coeff 0)
  simp only [← map_smul, ← map_sum]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    eq_neg_of_add_eq_zero_right (split_relation s p hp)]
  exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)

/-- Independence modulo the range of an injective shift implies polynomial independence. -/
theorem linearIndependent_of_mkQ_range (hT : Function.Injective T)
    (hv : LinearIndependent R (fun i ↦ (LinearMap.range T).mkQ (v i))) :
    LinearIndependent R[X] (fun i ↦ of T (v i)) := by
  rw [linearIndependent_iff']
  intro s p hp i hi
  ext n
  rw [coeff_zero]
  induction n generalizing p with
  | zero => exact constant_relation hv s p hp i hi
  | succ n ih =>
    rw [← coeff_divX]
    apply ih (fun j ↦ (p j).divX)
    have hc : ∑ j ∈ s, (p j).coeff 0 • v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [constant_relation hv s p hp j hj, zero_smul]
    have hz := split_relation s p hp
    rw [hc, add_zero] at hz
    exact (of T).symm.injective (hT (by rw [hz, map_zero, map_zero]))

/-- One-step reduction along an exhaustive filtration gives polynomial generators. -/
theorem span_eq_top_of_shift (A : ℕ → Submodule R M) (hA : ∀ x, ∃ n, x ∈ A n)
    (h₀ : A 0 ≤ Submodule.span R (Set.range v))
    (hs : ∀ n, A (n + 1) ≤ Submodule.span R (Set.range v) ⊔ (A n).map T) :
    Submodule.span R[X] (Set.range fun i ↦ of T (v i)) = ⊤ := by
  let S := Submodule.span R[X] (Set.range fun i ↦ of T (v i))
  have h : Submodule.span R (Set.range v) ≤
      (S.restrictScalars R).comap (of T).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change of T (v i) ∈ S
    exact Submodule.subset_span (Set.mem_range_self (f := fun j ↦ of T (v j)) i)
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨x, rfl⟩ := (of T).surjective y
  obtain ⟨n, hn⟩ := hA x
  induction n generalizing x with
  | zero => exact h (h₀ hn)
  | succ n ih =>
    obtain ⟨w, hw, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hs n hn)
    rw [map_add, ← X_smul_of]
    exact S.add_mem (h hw) (S.smul_mem _ (ih z hz))

/-- A basis of a submodule disjoint from the range gives a polynomial basis
if each step reduces to that submodule and the previous step. -/
noncomputable def shiftBasis (hT : Function.Injective T)
    {W : Submodule R M} (b : Basis ι R W) (hd : Disjoint W (LinearMap.range T))
    (A : ℕ → Submodule R M) (hA : ∀ x, ∃ n, x ∈ A n)
    (h₀ : A 0 ≤ W) (hs : ∀ n, A (n + 1) ≤ W ⊔ (A n).map T) :
    Basis ι R[X] (AEval' T) := by
  let v := W.subtype ∘ b
  have he : Submodule.span R (Set.range v) = W := by
    unfold v
    rw [Set.range_comp, Submodule.span_image, b.span_eq,
      Submodule.map_subtype_top]
  refine Basis.mk (linearIndependent_of_mkQ_range (v := v) hT ?_) ?_
  · apply b.linearIndependent.map' ((LinearMap.range T).mkQ.comp W.subtype)
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hd x x.property
      ((Submodule.Quotient.mk_eq_zero _).mp hx))
  · exact (span_eq_top_of_shift A hA (he.symm ▸ h₀) (by rw [he]; exact hs)).ge

@[simp]
theorem shiftBasis_apply (hT : Function.Injective T)
    {W : Submodule R M} (b : Basis ι R W) (hd : Disjoint W (LinearMap.range T))
    (A : ℕ → Submodule R M) (hA : ∀ x, ∃ n, x ∈ A n)
    (h₀ : A 0 ≤ W) (hs : ∀ n, A (n + 1) ≤ W ⊔ (A n).map T) (i : ι) :
    shiftBasis hT b hd A hA h₀ hs i = of T (b i).val := by
  simp [shiftBasis]

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {f : Module.End K V} (A : ℕ → Submodule K V)

private theorem exists_reduction (hm : Monotone A) (hd : Disjoint (A 0) (LinearMap.range f))
    (hi : A 1 ⊓ LinearMap.range f ≤ (A 0).map f)
    (hs : ∀ n, A (n + 2) ≤ A (n + 1) ⊔ (A (n + 1)).map f) :
    ∃ W : Submodule K V, A 0 ≤ W ∧ Disjoint W (LinearMap.range f) ∧
      (A 1 ⊓ LinearMap.range f) ⊔ W = A 1 ∧ ∀ n, A (n + 1) ≤ W ⊔ (A n).map f := by
  let B := A 1 ⊓ LinearMap.range f
  obtain ⟨C, hC, e⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (sup_le (show B ≤ A 1 from inf_le_left) (hm (Nat.zero_le 1)))
  let W := A 0 ⊔ C
  have he : B ⊔ W = A 1 := (sup_assoc _ _ _).symm.trans e
  have hw : W ≤ A 1 := le_sup_right.trans_eq he
  have hdis : Disjoint B W :=
    Disjoint.disjoint_sup_right_of_disjoint_sup_left (hd.symm.mono_left inf_le_right) hC
  refine ⟨W, le_sup_left, ?_, he, ?_⟩
  · exact Submodule.disjoint_def.mpr fun x hx hy ↦
      Submodule.disjoint_def.mp hdis x ⟨hw hx, hy⟩ hx
  intro n
  induction n with
  | zero => exact he.ge.trans (sup_le (hi.trans le_sup_right) le_sup_left)
  | succ n ih =>
    exact (hs n).trans (sup_le (ih.trans (sup_le_sup_left
      (Submodule.map_mono (hm (Nat.le_succ n))) W)) le_sup_right)

/-- For an exhaustive increasing filtration, suppose the initial step avoids the range
of the shift and elements of the next step in the range reduce to the initial step.
If later steps are generated by the previous step and its shift, the module has a
polynomial basis in step one. Its size is the dimension of step one modulo the range. -/
theorem exists_basis_of_shift [FiniteDimensional K (A 1)]
    (hf : Function.Injective f) (hm : Monotone A) (hA : ∀ x, ∃ n, x ∈ A n)
    (hd : Disjoint (A 0) (LinearMap.range f))
    (hi : A 1 ⊓ LinearMap.range f ≤ (A 0).map f)
    (hs : ∀ n, A (n + 2) ≤ A (n + 1) ⊔ (A (n + 1)).map f) :
    ∃ b : Basis (Fin (finrank K (A 1) - finrank K ↥(A 1 ⊓ LinearMap.range f))) K[X] (AEval' f),
      ∀ i, (of f).symm (b i) ∈ A 1 := by
  obtain ⟨W, h₀, hw, he, hr⟩ := exists_reduction A hm hd hi hs
  have hW : W ≤ A 1 := le_sup_right.trans_eq he
  have := Submodule.finiteDimensional_of_le hW
  have hD : Disjoint (A 1 ⊓ LinearMap.range f) W := hw.symm.mono_left inf_le_right
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (A 1 ⊓ LinearMap.range f) W
  rw [he, hD.eq_bot, finrank_bot] at hu
  have heq : finrank K (A 1) - finrank K ↥(A 1 ⊓ LinearMap.range f) = finrank K W := by omega
  rw [heq]
  refine ⟨shiftBasis hf (finBasis K W) hw A hA h₀ hr, fun i ↦ ?_⟩
  rw [shiftBasis_apply, LinearEquiv.symm_apply_apply]
  exact hW (Subtype.property _)

private theorem shift_sup_of_growth (hf : Function.Injective f) (hm : Monotone A)
    (hc : ∀ n, (A (n + 1)).comap f = A n) [∀ n, FiniteDimensional K (A n)]
    {r : ℕ} (hr : ∀ n, finrank K (A n) = finrank K (A 0) + n * r) (n : ℕ) :
    A (n + 1) ⊔ (A (n + 1)).map f = A (n + 2) := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le (hm (Nat.le_succ _))
    (Submodule.map_le_iff_le_comap.mpr (hc (n + 1)).ge))
  have hi : A (n + 1) ⊓ (A (n + 1)).map f = (A n).map f := by
    rw [inf_comm, Submodule.map_inf_eq_map_inf_comap, hc, inf_eq_right.mpr (hm (Nat.le_succ n))]
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (A (n + 1)) ((A (n + 1)).map f)
  rw [hi, ← (Submodule.equivMapOfInjective f hf _).finrank_eq,
    ← (Submodule.equivMapOfInjective f hf _).finrank_eq, hr n, hr (n + 1)] at hu
  rw [hr (n + 2)]
  simp only [add_mul, one_mul] at hu ⊢
  omega

/-- Linear dimension growth gives a polynomial basis of the prescribed size.
The shift must raise the filtration index exactly, and the initial step must be
disjoint from its translate. No finite-dimensional ambient space is needed. -/
theorem exists_basis_of_linear_growth [∀ n, FiniteDimensional K (A n)]
    (hf : Function.Injective f) (hm : Monotone A) (hA : ∀ x, ∃ n, x ∈ A n)
    (hc : ∀ n, (A (n + 1)).comap f = A n) (hd : Disjoint (A 0) ((A 0).map f))
    {r : ℕ} (hr : ∀ n, finrank K (A n) = finrank K (A 0) + n * r) :
    ∃ b : Basis (Fin r) K[X] (AEval' f), ∀ i, (of f).symm (b i) ∈ A 1 := by
  have hi : A 1 ⊓ LinearMap.range f = (A 0).map f := by
    rw [← hc 0, Submodule.map_comap_eq, inf_comm]
  have hdis : Disjoint (A 0) (LinearMap.range f) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact Submodule.disjoint_def.mp hd x hx (hi.le ⟨hm (Nat.zero_le 1) hx, hy⟩)
  have he := exists_basis_of_shift A hf hm hA hdis hi.le
    (fun n ↦ (shift_sup_of_growth A hf hm hc hr n).ge)
  rwa [hi, ← (Submodule.equivMapOfInjective f hf _).finrank_eq, hr 1, one_mul,
    Nat.add_sub_cancel_left] at he

end Field

end Module.AEval'
