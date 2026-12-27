/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted

/-!
# Maps out of a restricted tensor product from commuting algebras of endomorphisms

Let `B i` be algebras of endomorphisms of a module `M` which commute with each other, let `u : M`,
and let `W i` be submodules of `M` with `u ∈ W i` and `W i ⊆ B i • u`. Then

`⨂ₜ (a i u) ↦ (∏ a i) u`,    `a i ∈ B i`, `a i = 1` for almost all `i`,

is a well-defined linear map from the restricted tensor product of the `W i` with respect to the
reference vector `u` in every factor to `M` (`TauCeti.RestrictedTensor.ofCommute`). It does not
depend on the choice of the operators `a i`: if `a i u = b i u`, then `a i` and `b i` agree on
`x u` for every endomorphism `x` commuting with both.

This is how a representation of a restricted product of groups is compared with a restricted
tensor product of representations of the factors.

## Main definitions

* `TauCeti.RestrictedTensor.ofCommute`: the linear map.

## Main results

* `TauCeti.pairwise_commute_of_mem`: operators chosen from the algebras commute.
* `TauCeti.RestrictedTensor.ofCommute_tprod`: its value on pure tensors.
* `TauCeti.RestrictedTensor.ofCommute_tprod_ref`: it sends the pure tensor of the references to `u`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public noncomputable section

namespace TauCeti

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {B : ι → Subalgebra R (Module.End R M)}
  (hB : Pairwise fun i j ↦ ∀ a ∈ B i, ∀ b ∈ B j, Commute a b)

include hB in
/-- Operators chosen from pairwise commuting algebras commute pairwise. -/
theorem pairwise_commute_of_mem {a : ι → Module.End R M} (ha : ∀ i, a i ∈ B i) (s : Set ι) :
    s.Pairwise (Function.onFun Commute a) :=
  fun i _ j _ hij ↦ hB hij _ (ha i) _ (ha j)

namespace RestrictedTensor

/-- The value at `u` of a product of operators from pairwise commuting algebras depends only on
the values of the operators at `u`. -/
private theorem noncommProd_apply_congr {u : M} {a b : ι → Module.End R M} (ha : ∀ i, a i ∈ B i)
    (hb : ∀ i, b i ∈ B i) {S : Finset ι} (h : ∀ i ∈ S, a i u = b i u) :
    S.noncommProd a (pairwise_commute_of_mem hB ha S) u =
      S.noncommProd b (pairwise_commute_of_mem hB hb S) u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    set P := S.noncommProd b (pairwise_commute_of_mem hB hb S)
    -- Operators in `B j` commute with the product `P` of the operators `b i`, `i ∈ S`.
    have hP (c : Module.End R M) (hc : c ∈ B j) (x : M) : c (P x) = P (c x) :=
      LinearMap.congr_fun (Finset.noncommProd_commute _ _ _ _ fun i hi ↦
        hB (ne_of_mem_of_not_mem hi hj).symm _ hc _ (hb i)).eq x
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hj, mul_apply_eq_comp, mul_apply_eq_comp]
    calc a j (S.noncommProd a (pairwise_commute_of_mem hB ha S) u)
      _ = a j (P u) := by rw [ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]
      _ = P (a j u) := hP _ (ha j) u
      _ = P (b j u) := by rw [h j (Finset.mem_insert_self j S)]
      _ = b j (P u) := (hP _ (hb j) u).symm

variable {u : M} {W : ι → Submodule R M} (hW : ∀ i, ∀ w ∈ W i, ∃ a ∈ B i, a u = w)

include hW in
/-- A family of vectors `f i ∈ W i`, `i ∈ S`, is `a i u` for operators `a i ∈ B i`, which can be
taken to be `1` outside `S`. -/
private theorem exists_operators (S : Finset ι) (f : ∀ i : S, W i) :
    ∃ a : ι → Module.End R M, (∀ i, a i ∈ B i) ∧ (∀ i : S, a i u = f i) ∧ ∀ i ∉ S, a i = 1 := by
  classical
  choose a haB ha using fun i : S ↦ hW i (f i) (f i).property
  refine ⟨fun i ↦ if h : i ∈ S then a ⟨i, h⟩ else 1, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only
    split_ifs with h
    exacts [haB ⟨i, h⟩, (B i).one_mem]
  · simp [ha]
  · simp [hi]

/-- The value at `u` of the product of the operators chosen for a family of vectors. -/
private def stageFun (S : Finset ι) (f : ∀ i : S, W i) : M :=
  S.noncommProd (exists_operators hW S f).choose
    (pairwise_commute_of_mem hB (exists_operators hW S f).choose_spec.1 S) u

private theorem stageFun_eq {S : Finset ι} {f : ∀ i : S, W i} {a : ι → Module.End R M}
    (haB : ∀ i, a i ∈ B i) (ha : ∀ i : S, a i u = f i) :
    stageFun hB hW S f = S.noncommProd a (pairwise_commute_of_mem hB haB S) u :=
  noncommProd_apply_congr hB (exists_operators hW S f).choose_spec.1 haB fun i hi ↦
    ((exists_operators hW S f).choose_spec.2.1 ⟨i, hi⟩).trans (ha ⟨i, hi⟩).symm

/-- In each slot, the value of the product is computed by an operator applied to a vector which does
not depend on that slot. -/
private theorem exists_stageFun_update {S : Finset ι} [DecidableEq S] (f : ∀ i : S, W i)
    (j : S) :
    ∃ v : M, ∀ c ∈ B j, ∀ x : W j, c u = x →
      stageFun hB hW S (Function.update f j x) = c v := by
  classical
  obtain ⟨a, haB, ha, -⟩ := exists_operators hW S f
  refine ⟨(S.erase j).noncommProd a (pairwise_commute_of_mem hB haB _) u, fun c hc x hx ↦ ?_⟩
  have hB' (i : ι) : Function.update a j c i ∈ B i := by
    obtain rfl | hij := eq_or_ne i j
    · simpa using hc
    · simpa [hij] using haB i
  rw [stageFun_eq hB hW hB' fun i ↦ ?_, ← Finset.mul_noncommProd_erase S j.property,
    mul_apply_eq_comp, Function.update_self]
  · congr 2
    exact Finset.noncommProd_congr rfl
      (fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _) _
  · obtain rfl | hij := eq_or_ne i j
    · simpa using hx
    · rw [Function.update_of_ne (Subtype.coe_injective.ne hij), Function.update_of_ne hij, ha]

/-- The products of commuting operators, as a multilinear map on the families of vectors. -/
private def stageMultilinearOfCommute (S : Finset ι) :
    (Π i : S, W i) →ₘₗ[R] M where
  toFun := stageFun hB hW S
  map_update_add' f j x y := by
    obtain ⟨v, hv⟩ := exists_stageFun_update hB hW f j
    obtain ⟨a, haB, ha⟩ := hW j x x.property
    obtain ⟨b, hbB, hb⟩ := hW j y y.property
    rw [hv a haB x ha, hv b hbB y hb, hv (a + b) ((B j).add_mem haB hbB) (x + y) (by simp [ha, hb]),
      LinearMap.add_apply]
  map_update_smul' f j c x := by
    obtain ⟨v, hv⟩ := exists_stageFun_update hB hW f j
    obtain ⟨a, haB, ha⟩ := hW j x x.property
    rw [hv a haB x ha, hv (c • a) ((B j).smul_mem haB c) (c • x) (by simp [ha]),
      LinearMap.smul_apply, RingHom.id_apply]

private theorem stageMultilinearOfCommute_apply (S : Finset ι) (f : ∀ i : S, W i) :
    stageMultilinearOfCommute hB hW S f = stageFun hB hW S f :=
  rfl

/-- Adjoining the reference `u` in further slots does not change the value. -/
private theorem stageFun_restrict_updateFinset [DecidableEq ι] {w : ∀ i, W i}
    (hw : ∀ i, (w i : M) = u) {S T : Finset ι} (h : S ⊆ T) (f : ∀ i : S, W i) :
    stageFun hB hW T (T.restrict (Function.updateFinset w S f)) =
      stageFun hB hW S f := by
  obtain ⟨a, haB, ha, ha1⟩ := exists_operators hW S f
  rw [stageFun_eq hB hW haB ha, stageFun_eq hB hW haB fun i ↦ ?_]
  · obtain ⟨T', hd, rfl⟩ : ∃ T', Disjoint S T' ∧ T = S ∪ T' :=
      ⟨T \ S, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
    rw [Finset.noncommProd_union_of_disjoint hd, Finset.noncommProd_eq_pow_card T' _ _ 1
      fun i hi ↦ ha1 i (Finset.disjoint_right.1 hd hi), one_pow, mul_one]
  · by_cases hi : (i : ι) ∈ S
    · simpa [Finset.restrict, Function.updateFinset_apply_of_mem hi] using ha ⟨i, hi⟩
    · simp [Finset.restrict, Function.updateFinset_apply_of_notMem hi, ha1 i hi, hw]

variable [DecidableEq ι] {w : ∀ i, W i} (hw : ∀ i, (w i : M) = u)

/-- **The map from a restricted tensor product defined by commuting operators.** Let `B i` be
algebras of endomorphisms of `M` commuting with each other, and `W i ∋ u` submodules of `M` each of
whose elements is `a u` for some `a ∈ B i`. The reference in every factor is `u`, given as an
element `w i` of `W i`. The map sends `⨂ₜ (a i u)`, where `a i ∈ B i` and `a i u = u` for almost all
`i`, to `(∏ a i) u`. -/
def ofCommute : RestrictedTensor R (fun i ↦ W i) w →ₗ[R] M :=
  lift (fun S ↦ PiTensorProduct.lift (stageMultilinearOfCommute hB hW S)) fun S T h x ↦ by
    refine LinearMap.congr_fun (f := PiTensorProduct.lift (stageMultilinearOfCommute hB hW T) ∘ₗ
      stageMap R w h)
      (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_) x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, stageMap_tprod,
      PiTensorProduct.lift.tprod, stageMultilinearOfCommute_apply]
    exact stageFun_restrict_updateFinset hB hW hw h f

/-- **The value on pure tensors**: if `f i = a i u` with `a i ∈ B i` for `i` in a finite set `S`,
and `f i` is the reference for `i ∉ S`, then `⨂ₜ f` is sent to `(∏_{i ∈ S} a i) u`. -/
theorem ofCommute_tprod {f : ∀ i, W i} (hf : {i | f i ≠ w i}.Finite) {S : Finset ι}
    (hS : ∀ i ∉ S, f i = w i) {a : ι → Module.End R M} (haB : ∀ i, a i ∈ B i)
    (ha : ∀ i ∈ S, a i u = f i) :
    ofCommute hB hW hw (tprod R w f hf) =
      S.noncommProd a (pairwise_commute_of_mem hB haB S) u := by
  rw [tprod_eq_ofFinite f hf S hS, ofCommute, lift_ofFinite, PiTensorProduct.lift.tprod,
    stageMultilinearOfCommute_apply, stageFun_eq hB hW haB fun i ↦ ha i i.property]

/-- The pure tensor of the references is sent to the reference vector `u`. -/
@[simp]
theorem ofCommute_tprod_ref :
    ofCommute hB hW hw (tprod R w w (by simp)) =
      u := by
  refine (ofCommute_tprod hB hW hw (S := ∅) (a := fun _ ↦ 1) _ (fun _ _ ↦ rfl)
    (fun i ↦ (B i).one_mem) (by simp)).trans ?_
  rw [Finset.noncommProd_empty, one_apply_eq_self]

end RestrictedTensor

end TauCeti
