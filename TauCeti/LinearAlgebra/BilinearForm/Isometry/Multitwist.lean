/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic
public import TauCeti.LinearAlgebra.Projection.Transfer
public import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Homological multitwists and the rank on a transfer kernel

For a finite family of orthogonal directions `u i`, the product of twists of
multiplicities `c i` adds the sum of `(c i * B x (u i)) • u i` to `x`. We take
the parameter of the symplectic transvection to be `-c i` because that API
uses the opposite order of the two arguments of the alternating form.

Suppose `push (u i) = d i • w` with each `d i ≠ 0`, the transfer satisfies
`transfer w = ∑ i, u i`, and `transfer ∘ₗ push` is self-adjoint for `B`. For
multiplicities `n / d i`, the displacement commutes with `transfer ∘ₗ push`.
Assume also that `push (transfer y) = q • y` for every `y`, with
`q ≠ 0`. If the pairing functionals are independent and `n ≠ 0`, the
displacement on the kernel of pushforward has rank one less than the number
of directions. This persists for every power whose exponent is nonzero
in the coefficient field.

## References

This is the linear-algebra component of Brian Lawrence and Akshay Venkatesh,
*Diophantine problems and p-adic period mappings*, Invent. Math. 221 (2020),
§8.3, Lemma 8.2.
-/

public section

open Module Submodule

namespace LinearMap.BilinForm.IsAlt

section Ring

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : LinearMap.BilinForm R M} (hB : B.IsAlt)

variable (u : ι → M) (hu : Pairwise fun i j ↦ B (u i) (u j) = 0) (c : ι → R)

include hB hu in
private theorem pair_twist_sum (s : Finset ι) (x : M) (i : ι) :
    B (u i) (∑ j ∈ s, (c j * B x (u j)) • u j) = 0 := by
  have he (j : ι) : B (u i) (u j) = 0 := by
    by_cases h : i = j
    · rw [h, hB.self_eq_zero]
    exact hu h
  simp [map_sum, he]

include hu in
private theorem pairwise_symplecticTransvectionHom :
    Pairwise fun i j ↦ ∀ a b, Commute (hB.symplecticTransvectionHom (u i) a)
      (hB.symplecticTransvectionHom (u j) b) := by
  intro i j h a b
  simp only [hB.symplecticTransvectionHom_apply]
  exact hB.commute_symplecticTransvection (hu h) _ _

variable [Fintype ι]

/-- The multitwist as a homomorphism from the additive group of multiplicities.
Inversion accounts for the order of the arguments of the alternating form. -/
noncomputable def multitwistHom : Multiplicative (ι → R) →* B.isometryGroup :=
  (MonoidHom.noncommPiCoprod (fun i ↦ hB.symplecticTransvectionHom (u i))
    (hB.pairwise_symplecticTransvectionHom u hu)).comp
      ((MulEquiv.funMultiplicative ι R).toMonoidHom.comp invMonoidHom)

/-- Product of twists along a finite collection of orthogonal directions,
with multiplicities using the pairing `B x (u i)`. -/
noncomputable def multitwist : B.isometryGroup :=
  hB.multitwistHom u hu (Multiplicative.ofAdd c)

/-- The homomorphism acts by the multitwist with the underlying additive multiplicities. -/
@[simp]
theorem multitwistHom_apply (x : Multiplicative (ι → R)) :
    hB.multitwistHom u hu x = hB.multitwist u hu x.toAdd := by
  rw [multitwist, ofAdd_toAdd]

/-- A multitwist is the commuting product of the transvections in its twisting directions. -/
theorem multitwist_eq_noncommProd :
    hB.multitwist u hu c =
      Finset.univ.noncommProd (fun i ↦ hB.symplecticTransvection (u i) (-c i))
        (fun _ _ _ _ hij ↦ hB.commute_symplecticTransvection (hu hij) _ _) := by
  have hparams :
      ((MulEquiv.funMultiplicative ι R).toMonoidHom.comp invMonoidHom)
          (Multiplicative.ofAdd c) = fun i ↦ Multiplicative.ofAdd (-c i) := by
    funext i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, invMonoidHom_apply,
      MulEquiv.funMultiplicative, MulEquiv.piMultiplicative_apply, toAdd_inv, toAdd_ofAdd,
      Pi.neg_apply]
  rw [multitwist, multitwistHom, MonoidHom.comp_apply, hparams,
    MonoidHom.noncommPiCoprod_apply]
  exact Finset.noncommProd_congr rfl
    (fun i _ ↦ by rw [hB.symplecticTransvectionHom_apply, toAdd_ofAdd]) _

/-- A multitwist adds the sum of the individual displacements. -/
@[simp]
theorem multitwist_apply (x : M) :
    (hB.multitwist u hu c).val x = x + ∑ i, (c i * B x (u i)) • u i := by
  classical
  let F (i : ι) := hB.symplecticTransvection (u i) (-c i)
  let T (s : Finset ι) := s.noncommProd F
    (fun _ _ _ _ h ↦ hB.commute_symplecticTransvection (hu h) _ _)
  have he (s : Finset ι) :
      (T s).val x = x + ∑ i ∈ s, (c i * B x (u i)) • u i := by
    induction s using Finset.induction_on with
    | empty =>
      have ht : T ∅ = 1 := Finset.noncommProd_empty F _
      rw [ht, Subgroup.coe_one, one_apply_eq_self, Finset.sum_empty, add_zero]
    | @insert i s hi ih =>
      have ht : T (insert i s) = F i * T s :=
        Finset.noncommProd_insert_of_notMem _ _ _ _ hi
      rw [ht, Subgroup.coe_mul, mul_apply_eq_comp, ih, Finset.sum_insert hi]
      simp only [F, hB.symplecticTransvection_apply, map_add, hB.pair_twist_sum u hu c,
        add_zero, neg_mul, ← mul_neg, hB.neg_eq]
      abel
  rw [hB.multitwist_eq_noncommProd]
  exact he Finset.univ

/-- The displacement is the sum of the individual rank-at-most-one contributions. -/
theorem multitwist_sub_one_apply (x : M) :
    ((hB.multitwist u hu c).val.toLinearMap - 1 : Module.End R M) x =
      ∑ i, (c i * B x (u i)) • u i := by
  rw [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, hB.multitwist_apply,
    one_apply_eq_self, add_sub_cancel_left]

/-- The displacement is square-zero since all twisting directions are orthogonal. -/
theorem multitwist_sub_one_sq_eq_zero :
    ((hB.multitwist u hu c).val.toLinearMap - 1 : Module.End R M) ^ 2 = 0 := by
  ext x
  simp only [sq, mul_apply_eq_comp, hB.multitwist_sub_one_apply, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [← hB.neg_eq]
  simp [hB.pair_twist_sum u hu c]

/-- The multitwist with all multiplicities zero is the identity. -/
@[simp]
theorem multitwist_zero : hB.multitwist u hu 0 = 1 := by
  rw [multitwist, ofAdd_zero, map_one]

/-- Inverting a multitwist negates all its multiplicities. -/
@[simp]
theorem multitwist_inv : (hB.multitwist u hu c)⁻¹ = hB.multitwist u hu (-c) := by
  rw [multitwist, multitwist, ofAdd_neg, map_inv]

/-- Twists with the same directions compose by adding their multiplicities. -/
@[simp]
theorem multitwist_add (d : ι → R) :
    hB.multitwist u hu (c + d) = hB.multitwist u hu c * hB.multitwist u hu d := by
  rw [multitwist, multitwist, multitwist, ofAdd_add, map_mul]

/-- An integral power multiplies all multiplicities by the exponent. -/
@[simp]
theorem multitwist_zpow (m : ℤ) :
    hB.multitwist u hu c ^ m = hB.multitwist u hu (fun i ↦ (m : R) * c i) := by
  rw [multitwist, multitwist, ← map_zpow, ← ofAdd_zsmul]
  have hmul : m • c = fun i ↦ (m : R) * c i := by
    funext i
    rw [Pi.smul_apply, zsmul_eq_mul]
  rw [hmul]

/-- A natural power multiplies all multiplicities by the exponent. -/
@[simp]
theorem multitwist_pow (m : ℕ) :
    hB.multitwist u hu c ^ m = hB.multitwist u hu (fun i ↦ (m : R) * c i) := by
  rw [multitwist, multitwist, ← map_pow, ← ofAdd_nsmul]
  have hmul : m • c = fun i ↦ (m : R) * c i := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
  rw [hmul]

end Ring

section Field

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype ι]
variable {B : LinearMap.BilinForm K V} (hB : B.IsAlt) (u : ι → V)
  (hu : Pairwise fun i j ↦ B (u i) (u j) = 0)

/-- If the pairing functionals are independent and the multiplicities nonzero,
the displacement of a multitwist has image exactly the span of its directions.
This works even in an infinite-dimensional ambient space. -/
theorem range_multitwist_sub_one (hli : LinearIndependent K (B ∘ u))
    {c : ι → K} (hc : ∀ i, c i ≠ 0) :
    LinearMap.range ((hB.multitwist u hu c).val.toLinearMap - 1 : Module.End K V) =
      Submodule.span K (Set.range u) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [hB.multitwist_sub_one_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx⟩ := hli.pi_surjective (fun j ↦ if j = i then -(c i)⁻¹ else 0)
  have he (j : ι) : B x (u j) = if j = i then (c i)⁻¹ else 0 := by
    have hj : B (u j) x = if j = i then -(c i)⁻¹ else 0 := by
      simpa only [LinearMap.pi_apply, Function.comp_apply] using congrFun hx j
    rw [← hB.neg_eq, hj]
    split <;> simp
  refine ⟨x, ?_⟩
  rw [hB.multitwist_sub_one_apply]
  rw [Finset.sum_eq_single i]
  · simp [he, hc i]
  · intro j _ hj
    simp [he, hj]
  exact fun h ↦ False.elim (h (Finset.mem_univ _))

variable {push : V →ₗ[K] W} {transfer : W →ₗ[K] V} {w : W}
  {d : ι → K} {q : K}

/-- The pushforward of the displacement has only one direction. Each local
degree cancels its reciprocal in the multiplicity, leaving an unweighted sum. -/
theorem push_multitwist_sub_one (hd : ∀ i, d i ≠ 0) (hp : ∀ i, push (u i) = d i • w)
    (ht : transfer w = ∑ i, u i) (n : K) (x : V) :
    push (((hB.multitwist u hu (fun i ↦ n / d i)).val.toLinearMap - 1 :
      Module.End K V) x) = (n * B x (transfer w)) • w := by
  simp only [hB.multitwist_sub_one_apply, map_sum, ht]
  rw [Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hp, smul_smul, mul_right_comm, div_mul_cancel₀ _ (hd i)]

/-- The multitwist displacement commutes with the transfer of the pushforward. -/
theorem multitwist_sub_one_comp_transfer_push
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, push (u i) = d i • w)
    (ht : transfer w = ∑ i, u i)
    (ha : B.IsSelfAdjoint (transfer ∘ₗ push))
    (n : K) :
    ((hB.multitwist u hu (fun i ↦ n / d i)).val.toLinearMap - 1 : Module.End K V) ∘ₗ
      (transfer ∘ₗ push) = (transfer ∘ₗ push) ∘ₗ
        ((hB.multitwist u hu (fun i ↦ n / d i)).val.toLinearMap - 1 : Module.End K V) := by
  ext x
  simp only [LinearMap.comp_apply]
  rw [hB.push_multitwist_sub_one u hu hd hp ht]
  simp only [hB.multitwist_sub_one_apply, map_smul]
  have he (i : ι) : B (transfer (push x)) (u i) = d i * B x (transfer w) := by
    have h := ha x (u i)
    simpa only [LinearMap.comp_apply, hp, map_smul, smul_eq_mul] using h
  conv_rhs => rhs; rw [ht]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he, ← mul_assoc, div_mul_cancel₀ _ (hd i)]

/-- On the kernel of pushforward, the displacement has image equal to the
intersection of the full span with the kernel. The transfer composite is
self-adjoint for an adjoint pushforward and transfer of alternating forms. -/
theorem map_ker_multitwist_sub_one (hli : LinearIndependent K (B ∘ u))
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, push (u i) = d i • w)
    (ht : transfer w = ∑ i, u i) (hq : q ≠ 0)
    (hdeg : ∀ y, push (transfer y) = q • y)
    (ha : B.IsSelfAdjoint (transfer ∘ₗ push))
    {n : K} (hn : n ≠ 0) :
    (LinearMap.ker push).map
      ((hB.multitwist u hu (fun i ↦ n / d i)).val.toLinearMap - 1 : Module.End K V) =
        Submodule.span K (Set.range u) ⊓ LinearMap.ker push := by
  rw [LinearMap.map_ker_eq_range_inf_ker_of_transfer _ hq hdeg
    (LinearMap.congr_fun (hB.multitwist_sub_one_comp_transfer_push u hu hd hp ht ha n)),
    hB.range_multitwist_sub_one u hu hli (fun i ↦ div_ne_zero hn (hd i))]

/-- The rank of the displacement of an integral power on the kernel of pushforward.
A lift with local degrees `d i` contributes multiplicities `n / d i`. Over the
rationals the conclusion holds for every nonzero power when `n ≠ 0`. -/
theorem finrank_map_ker_multitwist_zpow_sub_one (hli : LinearIndependent K (B ∘ u))
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, push (u i) = d i • w)
    (ht : transfer w = ∑ i, u i) (hq : q ≠ 0)
    (hdeg : ∀ y, push (transfer y) = q • y)
    (ha : B.IsSelfAdjoint (transfer ∘ₗ push))
    {m : ℤ} {n : K} (hn : (m : K) * n ≠ 0) :
    finrank K ((LinearMap.ker push).map
      (((hB.multitwist u hu (fun i ↦ n / d i)) ^ m).val.toLinearMap - 1 : Module.End K V)) =
        Fintype.card ι - 1 := by
  rw [hB.multitwist_zpow]
  have hc : (fun i ↦ (m : K) * (n / d i)) = fun i ↦ ((m : K) * n) / d i :=
    funext fun _ ↦ (mul_div_assoc _ _ _).symm
  rw [hc]
  rw [hB.map_ker_multitwist_sub_one u hu hli hd hp ht hq hdeg ha hn]
  exact push.finrank_span_inf_ker_of_transfer u (hli.of_comp B) hp ht hq (hdeg w)

/-- The kernel rank for a natural power, when the exponent times the common
numerator is nonzero in the coefficient field. -/
theorem finrank_map_ker_multitwist_pow_sub_one (hli : LinearIndependent K (B ∘ u))
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, push (u i) = d i • w)
    (ht : transfer w = ∑ i, u i) (hq : q ≠ 0)
    (hdeg : ∀ y, push (transfer y) = q • y)
    (ha : B.IsSelfAdjoint (transfer ∘ₗ push))
    {m : ℕ} {n : K} (hn : (m : K) * n ≠ 0) :
    finrank K ((LinearMap.ker push).map
      (((hB.multitwist u hu (fun i ↦ n / d i)) ^ m).val.toLinearMap - 1 : Module.End K V)) =
        Fintype.card ι - 1 := by
  rw [← zpow_natCast]
  exact hB.finrank_map_ker_multitwist_zpow_sub_one u hu hli hd hp ht hq hdeg ha
    (by simpa only [Int.cast_natCast] using hn)

end Field

end LinearMap.BilinForm.IsAlt
