/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.Geometry.Group.WordMetric.Basic
public import TauCeti.Geometry.Group.WordMetric.Growth
public import TauCeti.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.Normed.Group.Int
import TauCeti.Algebra.MonoidAlgebra.FreeGroup

/-!
# Word lengths in free groups and free abelian groups

For a free basis of a group, the word length is the length of the reduced word. For a `ℤ`-basis of
an abelian group, it is the `ℓ¹` norm `∑ |cᵢ|` of the coordinates. In particular the word length on
`ℤⁿ` for the standard basis is the `ℓ¹` norm. The bases may be infinite.

For a finite free basis of `k` elements, counting reduced words gives the growth function
`|B(n)| = 1 + 2k ∑_{m < n} (2k - 1)ᵐ` and the volume growth exponent `log (2k - 1)`.

## Main definitions

* `Module.Basis.addGenerators`: a `ℤ`-basis as a generating family of the additive group.

## Main results

* `Group.Generators.wordLength_lift_of_lift_injective`: word length for a free basis.
* `FreeGroup.wordLength_ofFreeGroupHom_id`: word length for the free generators of a free group.
* `MonoidHom.freeGroupNorm_apply_le_mul`: a homomorphism of free groups that sends free generators
  to elements of length at most `M` multiplies the word length by at most `M`.
* `MulEquiv.freeGroupNorm_apply`: an isomorphism of free groups that sends free generators to
  elements of length at most one preserves the word length.
* `Group.Generators.growth_of_lift_injective` and
  `Group.Generators.growthExponent_of_lift_injective`: growth function and growth exponent for a
  finite free basis.
* `Module.Basis.wordLength_addGenerators`: word length for a `ℤ`-basis.
* `Module.Basis.wordLength_addGenerators_repr_smul_add_wordLength_neg_add`: the part of an
  element along one basis element lies on a geodesic from `0` to it.
* `TauCeti.wordLength_ofSet_int_singleton_one`: word length on `ℤ` for the generator `1`.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §7.9.
* `FreeGroupBasis.growth_eq_geom` in facebookresearch/atlas-lean,
  `MathlibExt/GroupTheory/FreeBasisGrowth.lean`, is a prior formalization of the growth function of
  a finite free basis of rank at least two.
-/

public section

/-- If the elements of `P` form a free basis of the group, that is if `P.lift` is injective, then
the word length of an element is the length of its reduced word. -/
theorem Group.Generators.wordLength_lift_of_lift_injective {G ι : Type*} [Group G] [DecidableEq ι]
    (P : Group.Generators G ι) (hP : Function.Injective P.lift) (w : FreeGroup ι) :
    P.wordLength (P.lift w) = w.norm := by
  apply le_antisymm
  · have := P.wordLength_wordProd_le w.toWord
    rwa [wordProd, FreeGroup.mk_toWord] at this
  · obtain ⟨l, hl, he⟩ := P.exists_isGeodesic (P.lift w)
    rw [← he, hl.eq, ← hP he]
    exact FreeGroup.norm_mk_le

/-- The `n`-th power of an element of a free basis has word length `|n|`. -/
theorem Group.Generators.wordLength_val_zpow_of_lift_injective {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (hP : Function.Injective P.lift) (i : ι) (n : ℤ) :
    P.wordLength (P.val i ^ n) = n.natAbs := by
  classical
  simpa using P.wordLength_lift_of_lift_injective hP (.of i ^ n)

/-- For the free generators of a free group, the word length is the length of the reduced word. -/
theorem FreeGroup.wordLength_ofFreeGroupHom_id {ι : Type*} [DecidableEq ι] (g : FreeGroup ι) :
    (Group.Generators.ofFreeGroupHom (.id (FreeGroup ι)) Function.surjective_id).wordLength g =
      g.norm := by
  have h := Group.Generators.ofFreeGroupHom_lift (.id (FreeGroup ι)) Function.surjective_id
  have hinj : Function.Injective
      (Group.Generators.ofFreeGroupHom (.id (FreeGroup ι)) Function.surjective_id).lift := by
    rw [h]
    exact Function.injective_id
  simpa [h] using Group.Generators.wordLength_lift_of_lift_injective _ hinj g

/-- If a homomorphism of free groups sends each free generator to an element of word length at most
`M`, then it multiplies the word length by at most `M`. -/
theorem MonoidHom.freeGroupNorm_apply_le_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : FreeGroup α →* FreeGroup β) {M : ℕ} (hf : ∀ a, (f (.of a)).norm ≤ M) (g : FreeGroup α) :
    (f g).norm ≤ M * g.norm := by
  simp only [← FreeGroup.wordLength_ofFreeGroupHom_id] at hf ⊢
  exact Group.Generators.wordLength_map_le_mul _ _ f (by simpa using hf) g

/-- If an isomorphism of free groups sends free generators to elements of word length at most one,
then so does its inverse. -/
private theorem MulEquiv.freeGroupNorm_symm_of_le_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : FreeGroup α ≃* FreeGroup β) (he : ∀ a, (e (.of a)).norm ≤ 1) (b : β) :
    (e.symm (.of b)).norm ≤ 1 := by
  -- Some generator is sent to `b` or its inverse: otherwise the exponent sum of `b` vanishes on
  -- the image of `e`, which is the whole group.
  obtain ⟨a, s, ha⟩ : ∃ a s, e (.of a) = .mk [(b, s)] := by
    by_contra! h
    let φ : FreeGroup β →* Multiplicative ℤ := FreeGroup.lift (Pi.mulSingle b (.ofAdd 1))
    have hφ : φ.comp e.toMonoidHom = 1 := by
      ext a
      have hlen := he a
      have hmk := FreeGroup.mk_toWord (x := e (.of a))
      rw [FreeGroup.norm] at hlen
      match hw : (e (.of a)).toWord with
      | [] => simp [FreeGroup.toWord_eq_nil_iff.1 hw]
      | [(c, s)] =>
        rw [hw] at hmk
        have hc : c ≠ b := by
          rintro rfl
          exact h a s hmk.symm
        simp [← hmk, φ, hc]
      | _ :: _ :: _ => simp [hw] at hlen
    have hb := DFunLike.congr_fun hφ (e.symm (.of b))
    simp [φ] at hb
  cases s
  · have hb : e.symm (.of b) = (.of a)⁻¹ := by
      rw [e.symm_apply_eq, _root_.map_inv, ha, FreeGroup.mk_eq_inv_of, inv_inv]
    simp [hb]
  · have hb : e.symm (.of b) = .of a := by
      rw [e.symm_apply_eq, ha, FreeGroup.mk_eq_of]
    simp [hb]

/-- An isomorphism of free groups that sends free generators to elements of word length at most one
preserves the word length. -/
theorem MulEquiv.freeGroupNorm_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : FreeGroup α ≃* FreeGroup β) (he : ∀ a, (e (.of a)).norm ≤ 1) (g : FreeGroup α) :
    (e g).norm = g.norm := by
  refine le_antisymm (by simpa using e.toMonoidHom.freeGroupNorm_apply_le_mul he g) ?_
  simpa using e.symm.toMonoidHom.freeGroupNorm_apply_le_mul (e.freeGroupNorm_symm_of_le_one he)
    (e g)

/-- **Growth of a free group.** If the finite family `P` of `k` elements is a free basis of the
group, that is if `P.lift` is injective, then the ball of radius `n` has
`1 + 2k ∑_{m < n} (2k - 1)ᵐ` elements. -/
theorem Group.Generators.growth_of_lift_injective {G ι : Type*} [Group G] [Fintype ι]
    (P : Group.Generators G ι) (hP : Function.Injective P.lift) (n : ℕ) :
    P.growth n = 1 + 2 * Fintype.card ι * ∑ m ∈ Finset.range n, (2 * Fintype.card ι - 1) ^ m := by
  classical
  -- The ball is the image of the union of the spheres of radius `m ≤ n` of the free group.
  have hball : {g : G | P.wordLength g ≤ n} =
      P.lift '' ((Finset.range (n + 1)).biUnion fun m ↦ FreeGroup.sphere (α := ι) m) := by
    ext g
    obtain ⟨w, rfl⟩ := P.lift_surjective g
    simp [hP.mem_set_image, P.wordLength_lift_of_lift_injective hP]
  rw [growth_def, hball, Set.ncard_image_of_injective _ hP, Set.ncard_coe_finset,
    Finset.card_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.2 fun w ha hb ↦
      hab ((FreeGroup.mem_sphere.1 ha).symm.trans (FreeGroup.mem_sphere.1 hb)),
    Finset.sum_range_succ']
  simp only [FreeGroup.card_sphere_succ, FreeGroup.sphere_zero, Finset.card_singleton,
    ← Finset.mul_sum, add_comm]

/-- **Growth exponent of a free group.** If the finite family `P` of `k` elements is a free basis of
the group, that is if `P.lift` is injective, then its volume growth exponent is `log (2k - 1)`. For
`k = 0` both sides are `0`, the right one because `Real.log (-1) = 0`. -/
theorem Group.Generators.growthExponent_of_lift_injective {G ι : Type*} [Group G] [Fintype ι]
    (P : Group.Generators G ι) (hP : Function.Injective P.lift) :
    P.growthExponent = Real.log (2 * Fintype.card ι - 1) := by
  have hgrowth := P.growth_of_lift_injective hP
  rcases (Fintype.card ι).eq_zero_or_pos with hk | hk
  · rw [P.growthExponent_eq_zero_of_growth_le (C := 1) (d := 0) fun n ↦ by simp [hgrowth, hk], hk]
    simp
  have hk' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  set r : ℝ := 2 * Fintype.card ι - 1 with hr
  have hr1 : 1 ≤ r := by linarith
  have hgrowth' (n : ℕ) : (P.growth n : ℝ) = 1 + (r + 1) * ∑ m ∈ Finset.range n, r ^ m := by
    rw [hgrowth, hr]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * Fintype.card ι by omega)]
    ring
  refine le_antisymm (P.growthExponent_le_log_of_growth_le (C := r + 2) (d := 1) hr1 fun n ↦ ?_)
    (P.le_growthExponent_iff.2 fun n hn ↦ ?_)
  · -- `|B(n)| ≤ 1 + (r + 1) n rⁿ ≤ (r + 2) (n + 1) rⁿ`
    have hsum : ∑ m ∈ Finset.range n, r ^ m ≤ n * r ^ n := by
      simpa using Finset.sum_le_card_nsmul (Finset.range n) (r ^ ·) (r ^ n) fun m hm ↦
        pow_le_pow_right₀ hr1 (Finset.mem_range.1 hm).le
    have hpow : 1 ≤ r ^ n := one_le_pow₀ hr1
    rw [hgrowth']
    nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ r + 1),
      mul_nonneg n.cast_nonneg (zero_le_one.trans hpow)]
  · -- `|B(n)| ≥ 1 + (r - 1) ∑_{m < n} rᵐ = rⁿ`
    have hle : r ^ n ≤ P.growth n := by
      rw [hgrowth']
      nlinarith [mul_geom_sum r n, Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) ↦
        pow_nonneg (zero_le_one.trans hr1) m]
    rw [le_div_iff₀ (Nat.cast_pos.2 hn.bot_lt), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hle

namespace Module.Basis

variable {M ι : Type*} [AddCommGroup M] (b : Basis ι ℤ M)

/-- A `ℤ`-basis of an abelian group, as a generating family. -/
noncomputable def addGenerators : AddGroup.Generators M ι where
  val := b
  closure_eq_top := b.addSubgroupClosure_range_eq_top

@[simp]
theorem addGenerators_val : b.addGenerators.val = b :=
  (rfl)

/-- The word length for a `ℤ`-basis is the sum of the absolute values of the coordinates. -/
theorem wordLength_addGenerators (x : M) :
    b.addGenerators.wordLength x = (b.repr x).sum fun _ n ↦ n.natAbs := by
  apply le_antisymm
  · conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.le_sum_of_subadditive _ (by simp)
      b.addGenerators.wordLength_add_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (b.addGenerators.wordLength_zsmul_le _ _).trans (mul_le_of_le_one_right' ?_)
    simpa using b.addGenerators.wordLength_val_le_one i
  · -- The homomorphism `f` sends `b i` to the sign of the `i`-th coordinate of `x`.
    let f : M →+ ℤ := (b.constr ℤ fun i ↦ (b.repr x i).sign).toAddMonoidHom
    have hf : f x = ((b.repr x).sum fun _ n ↦ n.natAbs : ℕ) := by
      simp [f, Basis.constr_apply, Finsupp.sum, Int.mul_sign_self]
    have h := b.addGenerators.norm_map_le_mul_wordLength f (M := 1) (fun i ↦ by
      simp only [f, addGenerators_val, LinearMap.toAddMonoidHom_coe, constr_basis]
      rcases (b.repr x i).sign_trichotomy with h | h | h <;> simp [h]) x
    rw [hf, one_mul, Int.norm_natCast] at h
    exact_mod_cast h

/-- For distinct elements `b i` and `b j` of a `ℤ`-basis, `m • b i + n • b j` has word length
`|m| + |n|`. -/
theorem wordLength_addGenerators_smul_add_smul {i j : ι} (hij : i ≠ j) (m n : ℤ) :
    b.addGenerators.wordLength (m • b i + n • b j) = m.natAbs + n.natAbs := by
  simp only [wordLength_addGenerators, map_add, map_smul, repr_self, Finsupp.smul_single_one]
  exact Finsupp.sum_single_add_single _ _ _ _ _ hij (by simp)

/-- The absolute value of a coordinate for a `ℤ`-basis is at most the word length. -/
theorem natAbs_repr_le_wordLength_addGenerators (x : M) (i : ι) :
    (b.repr x i).natAbs ≤ b.addGenerators.wordLength x := by
  rw [wordLength_addGenerators]
  simpa using Finsupp.single_le_sum (b.repr x) (g := fun _ n ↦ n.natAbs) (fun _ _ ↦ Nat.zero_le _) i

/-- For a `ℤ`-basis, the part of `x` along `b i` lies on a geodesic from `0` to `x`: the word length
of `x` is the sum of the word lengths of this part and of the remainder. -/
theorem wordLength_addGenerators_repr_smul_add_wordLength_neg_add (x : M) (i : ι) :
    b.addGenerators.wordLength (b.repr x i • b i) +
      b.addGenerators.wordLength (-(b.repr x i • b i) + x) = b.addGenerators.wordLength x := by
  classical
  have hr : b.repr (-(b.repr x i • b i) + x) = (b.repr x).erase i := by
    rw [neg_add_eq_sub, map_sub, map_smul, repr_self, Finsupp.smul_single_one,
      Finsupp.erase_eq_sub_single]
  simp only [wordLength_addGenerators, hr, map_smul, repr_self, Finsupp.smul_single_one]
  rw [Finsupp.sum_single_index (by simp)]
  by_cases hi : i ∈ (b.repr x).support
  · exact Finsupp.add_sum_erase _ _ (fun _ n ↦ n.natAbs) hi
  · rw [Finsupp.erase_of_notMem_support hi, Finsupp.notMem_support_iff.1 hi]
    simp

/-- If the basis consists of `b i` alone, the word length is the absolute value of the
coordinate. -/
theorem wordLength_addGenerators_of_subsingleton [Subsingleton ι] (i : ι) (x : M) :
    b.addGenerators.wordLength x = (b.repr x i).natAbs := by
  let := uniqueOfSubsingleton i
  rw [wordLength_addGenerators, Finsupp.sum_unique (by simp), Subsingleton.elim default i]

end Module.Basis

/-- The word length on `ℤ` for the generator `1` is the absolute value. -/
@[simp]
theorem TauCeti.wordLength_ofSet_int_singleton_one (n : ℤ) :
    (AddGroup.Generators.ofSet Int.addSubgroupClosure_one).wordLength n = n.natAbs := by
  rw [← AddGroup.Generators.wordLength_eq_of_range_eq
    (Module.Basis.singleton Unit ℤ).addGenerators _ (by simp)]
  simpa using (Module.Basis.singleton Unit ℤ).wordLength_addGenerators_of_subsingleton () n
