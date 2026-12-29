/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Octad
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.NormEightVectors

/-!
# Normal subgroups of the Conway group meeting the monomial subgroup

Let `N = 2¹² : M₂₄` be the monomial subgroup `TauCeti.Sporadic.Co0.monomialSubgroup` of the
isometry group `Co₀` of the Leech lattice. This file proves that a normal subgroup `K` of `Co₀`
containing a monomial isometry other than `±1` is all of `Co₀`. Consequently `Co₀` and `Co₁` are
perfect, and every nontrivial element of `Co₁` that fixes one of the classes of norm `8` of
`Λ / 2Λ` normally generates `Co₁`: these classes form the orbit of the frame class, whose
stabilizer is the image `2¹¹ : M₂₄` of `N`.

## The argument

Write `ε_c` for the sign change on a Golay codeword `c`, `π_σ` for the coordinate permutation by
a Golay automorphism `σ`, and `ξ` for Conway's isometry of the standard sextet.

* If `K` contains a sign change `ε_c` with `c ≠ 0, 1`, move two points of the support of `c` and
  two points off it to `0, 1` and `2, 3`. Then `ξ ε_c ξ ∈ K` carries `4 e₀` to `4 e₁`, so it is a
  monomial isometry with a nontrivial permutation part
  (`TauCeti.Sporadic.Co0.mem_monomialSubgroup_of_apply_single_four`).
* If `K` contains `ε_c π_σ` with `σ ≠ 1`, the permutation parts of the monomial elements of `K`
  form a nontrivial normal subgroup of the simple group `M₂₄`, so every `σ` occurs. The
  commutators `[ε_d π_σ, ε_c] = ε_(σ • c - c)` lie in `K`, and these codewords generate the Golay
  code (`TauCeti.BinaryGolay.closure_range_smul_sub_eq_top`), so `K` contains every sign change,
  and then every `π_σ`: it contains `N`.
* The braid relation `ξ ε ξ = ε ξ ε`
  (`TauCeti.Sporadic.Co0.sextetIsometry_mul_signChangeHom_mul_sextetIsometry`), for the sign
  change `ε` on an octad meeting the negated tetrad in three points and the other tetrads in one,
  puts `ξ = ε⁻¹ (ξ ε ξ⁻¹) ε⁻¹` in `K`. On each tetrad `ξ` and `ε` are, up to a common sign, the
  reflections in `(1, 1, 1, 1)` and in a coordinate vector, which make an angle of `π / 3`.
* Finally `N` and `ξ` generate `Co₀`
  (`TauCeti.Sporadic.Co0.eq_top_of_monomialSubgroup_le_of_sextetIsometry_mem`).

## Main results

* `TauCeti.Sporadic.Co0.eq_top_of_normal_of_mem_monomialSubgroup`: a normal subgroup of `Co₀`
  containing a monomial isometry other than `±1` is `⊤`.
* `TauCeti.Sporadic.Co0.normalClosure_singleton_eq_top_of_mem_monomialSubgroup`: such an isometry
  normally generates `Co₀`.
* `TauCeti.Sporadic.Co0.instIsPerfect`: `Co₀` is perfect, and hence so is `Co₁`.
* `TauCeti.Sporadic.Co0.det_eq_one`: every isometry of the Leech lattice has determinant one.
* `TauCeti.Sporadic.Co1.eq_top_of_normal_of_mem_map_monomialSubgroup`: a normal subgroup of `Co₁`
  containing a nontrivial element of the image of the monomial subgroup is `⊤`.
* `TauCeti.Sporadic.Co1.eq_top_of_normal_of_smul_eq`,
  `TauCeti.Sporadic.Co1.normalClosure_singleton_eq_top_of_smul_eq`: a nontrivial element of `Co₁`
  fixing a class of norm `8` of `Λ / 2Λ` normally generates `Co₁`.
* `TauCeti.Sporadic.Co1.normalClosure_singleton_eq_top_of_orderOf_eq_prime_pow`: so does a
  nontrivial element of order a power of a prime not dividing the number of these classes.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, third edition,
  Springer, 1999, Chapter 10, §3.
-/

public section

open Finset

namespace TauCeti.Sporadic

open IntegralLattice BinaryGolay

namespace Co0

/-! ### Conway's isometry in a normal subgroup containing the sign changes -/

/-- An octad meeting the first tetrad of the standard sextet in three points and every other
tetrad in one point: its support is `{0, 1, 2, 13, 16, 17, 19, 20}`. -/
private def braidOctad : Fin 24 → ZMod 2 :=
  ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0]

/-- The octad `braidOctad` is the sum of the first three rows of the systematic generator. -/
private theorem braidOctad_mem_code : braidOctad ∈ BinaryGolay.code := by
  have h : braidOctad = generator 0 + generator 1 + generator 2 := by
    rw [generator_def, funext₂ block_apply]
    decide +kernel
  rw [h, code_def]
  exact add_mem (add_mem (Matrix.row_mem_generatedBy generator 0)
    (Matrix.row_mem_generatedBy generator 1)) (Matrix.row_mem_generatedBy generator 2)

/-- **A normal subgroup of `Co₀` containing the sign changes contains Conway's isometry** `ξ` of
the standard sextet: the braid relation `ξ ε ξ = ε ξ ε` writes `ξ` as `ε⁻¹ (ξ ε ξ⁻¹) ε⁻¹`. -/
theorem sextetIsometry_mem_of_forall_signChangeHom_mem {K : Subgroup Co0} [hK : K.Normal]
    (h : ∀ c, signChangeHom c ∈ K) : sextetIsometry isSextet_standardSextet 0 ∈ K := by
  set ξ := sextetIsometry isSextet_standardSextet 0
  set ε := signChangeHom (Multiplicative.ofAdd ⟨braidOctad, braidOctad_mem_code⟩)
  have hbraid : ξ * ε * ξ = ε * ξ * ε :=
    sextetIsometry_mul_signChangeHom_mul_sextetIsometry _ (j := ![3, 17, 19, 20, 16, 13])
      (by rw [standardSextet_def]; decide) (by rw [standardSextet_def]; decide)
  have hξ : ξ = ε⁻¹ * (ξ * ε * ξ⁻¹) * ε⁻¹ := by
    rw [sextetIsometry_inv, hbraid]
    group
  rw [hξ]
  exact K.mul_mem (K.mul_mem (K.inv_mem (h _)) (hK.conj_mem _ (h _) _)) (K.inv_mem (h _))

/-! ### Monomial isometries moving a frame vector -/

/-- A monomial isometry `ε_c π_σ` moving the frame vector `4 eᵢ` to another frame vector `4 eⱼ`
has a nontrivial permutation part. -/
private theorem right_ne_one_of_monomialHom_apply_single_four
    {p : Multiplicative BinaryGolay.code.toAddSubgroup ⋊[AdditiveCode.permutationAutToMulAut _]
      AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup} {i j : Fin 24} (hij : i ≠ j)
    (h : monomialHom p (Pi.single i 4) = Pi.single j 4) : p.right ≠ 1 := by
  intro hp
  have hj := congrFun h j
  rw [monomialHom_apply, hp, map_one, mul_one, signChangeHom_apply] at hj
  simp [Pi.single_eq_of_ne hij.symm] at hj

/-- Conjugating by Conway's isometry a sign change which negates the coordinates `0` and `1` but
not `2` and `3` gives an isometry carrying `4 e₀` to `4 e₁`. -/
private theorem sextetIsometry_mul_signChangeHom_mul_sextetIsometry_apply_single
    {c : Multiplicative BinaryGolay.code.toAddSubgroup}
    (h0 : (c.toAdd : Fin 24 → ZMod 2) 0 ≠ 0) (h1 : (c.toAdd : Fin 24 → ZMod 2) 1 ≠ 0)
    (h2 : (c.toAdd : Fin 24 → ZMod 2) 2 = 0) (h3 : (c.toAdd : Fin 24 → ZMod 2) 3 = 0) :
    (sextetIsometry isSextet_standardSextet 0 * signChangeHom c *
      sextetIsometry isSextet_standardSextet 0) (Pi.single 0 4) = Pi.single 1 4 := by
  have key : signChangeHom c (sextetIsometry isSextet_standardSextet 0 (Pi.single 0 4)) =
      sextetIsometry isSextet_standardSextet 0 (Pi.single 1 4) := by
    funext l
    rw [signChangeHom_apply, sextetIsometry_single, sextetIsometry_single]
    fin_cases l <;> simp [standardSextet_def, h0, h1, h2, h3] <;> norm_num
  -- Conway's isometry is an involution.
  rw [Isometry.mul_apply, Isometry.mul_apply, key, ← Isometry.mul_apply, sextetIsometry_mul_self,
    Isometry.one_apply]

/-! ### Normal subgroups meeting the monomial subgroup -/

section Normal

variable {K : Subgroup Co0} [hK : K.Normal]

/-- The commutator of a monomial element `ε_d π_σ` of a normal subgroup with the sign change
`ε_c` is the sign change `ε_(σ • c - c)`, which therefore lies in the subgroup. -/
private theorem signChangeHom_smul_sub_mem
    {p : Multiplicative BinaryGolay.code.toAddSubgroup ⋊[AdditiveCode.permutationAutToMulAut _]
      AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup} (hp : monomialHom p ∈ K)
    (c : BinaryGolay.code.toAddSubgroup) :
    signChangeHom (Multiplicative.ofAdd (p.right • c - c)) ∈ K := by
  have h : monomialHom p * signChangeHom (Multiplicative.ofAdd c) * (monomialHom p)⁻¹ =
      signChangeHom (Multiplicative.ofAdd (p.right • c)) := by
    rw [monomialHom_mul_signChangeHom_mul_inv, AdditiveCode.permutationAutToMulAut_apply,
      toAdd_ofAdd]
  rw [ofAdd_sub, map_div, div_eq_mul_inv, ← h, mul_assoc (monomialHom p),
    mul_assoc (monomialHom p)]
  exact K.mul_mem hp (hK.conj_mem _ (K.inv_mem hp) _)

/-- **A normal subgroup of `Co₀` containing a monomial isometry with a nontrivial permutation
part is the whole group.** Its monomial elements map onto `M₂₄`, which is simple, so their
commutators with the sign changes exhaust the sign changes; it then contains the monomial
subgroup and Conway's isometry. -/
theorem eq_top_of_normal_of_monomialHom_mem
    {p : Multiplicative BinaryGolay.code.toAddSubgroup ⋊[AdditiveCode.permutationAutToMulAut _]
      AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup} (hp : monomialHom p ∈ K)
    (hright : p.right ≠ 1) : K = ⊤ := by
  -- The permutation parts of the monomial elements of `K` form a normal subgroup of `M₂₄`.
  have hnormal : ((K.comap monomialHom).map SemidirectProduct.rightHom).Normal :=
    Subgroup.Normal.map inferInstance _ SemidirectProduct.rightHom_surjective
  have htop : (K.comap monomialHom).map SemidirectProduct.rightHom = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left fun h ↦
      hright (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_map_of_mem _ hp))
  have hlift (σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup) :
      ∃ q, monomialHom q ∈ K ∧ q.right = σ := by
    obtain ⟨q, hq, rfl⟩ : σ ∈ (K.comap monomialHom).map SemidirectProduct.rightHom :=
      htop ▸ Subgroup.mem_top σ
    exact ⟨q, hq, rfl⟩
  -- The codewords `σ • c - c` generate the Golay code, so `K` contains every sign change.
  have hsign (c : Multiplicative BinaryGolay.code.toAddSubgroup) : signChangeHom c ∈ K := by
    have hle : AddSubgroup.closure (Set.range fun p : AdditiveCode.permutationAut
        BinaryGolay.code.toAddSubgroup × BinaryGolay.code.toAddSubgroup ↦ p.1 • p.2 - p.2) ≤
        Subgroup.toAddSubgroup' (K.comap signChangeHom) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨⟨σ, d⟩, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hlift σ
      exact signChangeHom_smul_sub_mem hq d
    rw [closure_range_smul_sub_eq_top] at hle
    exact hle (AddSubgroup.mem_top c.toAdd)
  -- Hence it contains every coordinate permutation, and so the monomial subgroup.
  have hperm (σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup) :
      coordPermHom σ ∈ K := by
    obtain ⟨q, hq, rfl⟩ := hlift σ
    rw [monomialHom_apply] at hq
    exact (K.mul_mem_cancel_left (hsign q.left)).mp hq
  refine eq_top_of_monomialSubgroup_le_of_sextetIsometry_mem ?_
    (sextetIsometry_mem_of_forall_signChangeHom_mem hsign)
  rw [monomialSubgroup_def]
  rintro _ ⟨q, rfl⟩
  rw [monomialHom_apply]
  exact K.mul_mem (hsign _) (hperm _)

/-- A normal subgroup of `Co₀` containing the sign change on a Golay codeword other than `0` and
the all-ones word is the whole group: after a coordinate permutation the codeword contains `0`
and `1` but not `2` and `3`, and conjugating its sign change by Conway's isometry gives a monomial
isometry with a nontrivial permutation part. -/
private theorem eq_top_of_normal_of_signChangeHom_mem
    {c : Multiplicative BinaryGolay.code.toAddSubgroup} (hc : signChangeHom c ∈ K)
    (h0 : (c.toAdd : Fin 24 → ZMod 2) ≠ 0) (h1 : (c.toAdd : Fin 24 → ZMod 2) ≠ 1) : K = ⊤ := by
  -- Two points of the support of the codeword and two points off it.
  have hmem := hammingNorm_mem c.toAdd.property
  have hne0 : hammingNorm (c.toAdd : Fin 24 → ZMod 2) ≠ 0 := hammingNorm_ne_zero_iff.mpr h0
  have hne24 : hammingNorm (c.toAdd : Fin 24 → ZMod 2) ≠ 24 := fun h ↦ h1 <| funext fun i ↦
    ((c.toAdd : Fin 24 → ZMod 2) i).eq_zero_or_eq_one.resolve_left
      ((card_filter_eq_iff.mp (h.trans (by simp))) i (mem_univ i))
  have hoff := card_filter_add_card_filter_not (s := (univ : Finset (Fin 24)))
    fun i ↦ (c.toAdd : Fin 24 → ZMod 2) i ≠ 0
  rw [card_univ, Fintype.card_fin] at hoff
  have hw : hammingNorm (c.toAdd : Fin 24 → ZMod 2) =
      #{i | (c.toAdd : Fin 24 → ZMod 2) i ≠ 0} := rfl
  simp only [mem_insert, mem_singleton, hw] at hmem hne0 hne24
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp
    (by omega : 1 < #{i | (c.toAdd : Fin 24 → ZMod 2) i ≠ 0})
  obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp
    (by omega : 1 < #{i | ¬(c.toAdd : Fin 24 → ZMod 2) i ≠ 0})
  simp only [mem_filter, mem_univ, true_and, not_not] at ha hb he hf
  have hinj : Function.Injective ![a, b, e, f] := by
    have hae : a ≠ e := fun h ↦ ha (h ▸ he)
    have haf : a ≠ f := fun h ↦ ha (h ▸ hf)
    have hbe : b ≠ e := fun h ↦ hb (h ▸ he)
    have hbf : b ≠ f := fun h ↦ hb (h ▸ hf)
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all
  -- A Golay automorphism moving them to `0, 1` and `2, 3`.
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 4) (by norm_num)
    ⟨![a, b, e, f], hinj⟩ ⟨![0, 1, 2, 3], by decide⟩
  have hσa : (σ : Equiv.Perm (Fin 24)) a = 0 := by simpa using hσ 0
  have hσb : (σ : Equiv.Perm (Fin 24)) b = 1 := by simpa using hσ 1
  have hσe : (σ : Equiv.Perm (Fin 24)) e = 2 := by simpa using hσ 2
  have hσf : (σ : Equiv.Perm (Fin 24)) f = 3 := by simpa using hσ 3
  have hval {i i' : Fin 24} (h : (σ : Equiv.Perm (Fin 24)) i = i') :
      ((AdditiveCode.permutationAutToMulAut _ σ c).toAdd : Fin 24 → ZMod 2) i' =
        (c.toAdd : Fin 24 → ZMod 2) i := by
    subst h
    simp [AdditiveCode.permutationAutToMulAut_apply]
  have hcK : signChangeHom (AdditiveCode.permutationAutToMulAut _ σ c) ∈ K :=
    coordPermHom_mul_signChangeHom_mul_inv σ c ▸ hK.conj_mem _ hc _
  have hg := sextetIsometry_mul_signChangeHom_mul_sextetIsometry_apply_single
    (c := AdditiveCode.permutationAutToMulAut _ σ c)
    (by rwa [hval hσa]) (by rwa [hval hσb]) (by rwa [hval hσe]) (by rwa [hval hσf])
  obtain ⟨p, hp⟩ := monomialSubgroup_def ▸ mem_monomialSubgroup_of_apply_single_four hg
  refine eq_top_of_normal_of_monomialHom_mem (p := p) ?_
    (right_ne_one_of_monomialHom_apply_single_four (by decide) (hp ▸ hg))
  rw [hp]
  simpa using hK.conj_mem _ hcK (sextetIsometry isSextet_standardSextet 0)

/-- **A normal subgroup of `Co₀` containing a monomial isometry other than `±1` is the whole
group.** -/
theorem eq_top_of_normal_of_mem_monomialSubgroup {g : Co0} (hgK : g ∈ K)
    (hg : g ∈ monomialSubgroup) (hone : g ≠ 1) (hneg : g ≠ Isometry.neg leechLattice) :
    K = ⊤ := by
  rw [monomialSubgroup_def] at hg
  obtain ⟨p, rfl⟩ := hg
  by_cases hright : p.right = 1
  · have hp : monomialHom p = signChangeHom p.left := by
      rw [monomialHom_apply, hright, map_one, mul_one]
    rw [hp] at hgK hone hneg
    refine eq_top_of_normal_of_signChangeHom_mem hgK (fun h ↦ hone ?_) fun h ↦ hneg ?_
    · rw [toAdd_eq_zero.mp (ZeroMemClass.coe_eq_zero.mp h), map_one]
    · have hp1 : p.left.toAdd = ⟨1, BinaryCode.one_mem_of_isSelfDual isSelfDual_code⟩ :=
        Subtype.ext h
      rw [← signChangeHom_ofAdd_one, ← hp1, ofAdd_toAdd]
  · exact eq_top_of_normal_of_monomialHom_mem hgK hright

end Normal

/-- **A monomial isometry other than `±1` normally generates `Co₀`.** -/
theorem normalClosure_singleton_eq_top_of_mem_monomialSubgroup {g : Co0}
    (hg : g ∈ monomialSubgroup) (hone : g ≠ 1) (hneg : g ≠ Isometry.neg leechLattice) :
    Subgroup.normalClosure {g} = ⊤ :=
  eq_top_of_normal_of_mem_monomialSubgroup
    (Subgroup.subset_normalClosure (Set.mem_singleton g)) hg hone hneg

/-- **The isometry group `Co₀` of the Leech lattice is perfect**: its commutator subgroup is
normal and contains the coordinate permutations by the perfect group `M₂₄`. Hence the quotient
`Co₁` is perfect too. -/
instance instIsPerfect : Group.IsPerfect Co0 := by
  obtain ⟨σ, hσ⟩ := exists_ne (1 : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)
  have hmem : coordPermHom σ ∈ commutator Co0 :=
    (Subgroup.map_commutator _ _ coordPermHom).trans_le (Subgroup.commutator_mono le_top le_top)
      (Subgroup.mem_map_of_mem _ Group.IsPerfect.mem_commutator)
  rw [Group.isPerfect_def]
  refine eq_top_of_normal_of_monomialHom_mem (p := SemidirectProduct.inr σ) ?_ (by simpa using hσ)
  rwa [monomialHom_apply, SemidirectProduct.left_inr, map_one, one_mul,
    SemidirectProduct.right_inr]

/-- **Every isometry of the Leech lattice has determinant one**, since `Co₀` is perfect. -/
@[simp]
theorem det_eq_one (e : Co0) : Isometry.det leechLattice e = 1 :=
  MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker (Isometry.det leechLattice)
    Group.IsPerfect.mem_commutator)

end Co0

namespace Co1

/-- **A normal subgroup of `Co₁` containing a nontrivial element of the image `2¹¹ : M₂₄` of the
monomial subgroup is the whole group.** -/
theorem eq_top_of_normal_of_mem_map_monomialSubgroup {K : Subgroup Co1} [K.Normal] {g : Co1}
    (hgK : g ∈ K) (hg : g ∈ Co0.monomialSubgroup.map (QuotientGroup.mk' _)) (hone : g ≠ 1) :
    K = ⊤ := by
  obtain ⟨e, he, rfl⟩ := hg
  refine Subgroup.comap_injective (QuotientGroup.mk'_surjective _) ?_
  rw [Subgroup.comap_top]
  refine Co0.eq_top_of_normal_of_mem_monomialSubgroup (g := e) hgK he (fun h ↦ hone ?_)
    fun h ↦ hone ?_
  · rw [h, map_one]
  · exact (QuotientGroup.eq_one_iff _).mpr (h ▸ Subgroup.mem_zpowers _)

/-- **A normal subgroup of `Co₁` containing a nontrivial element that fixes a class of norm `8`
of `Λ / 2Λ` is the whole group.** The classes of norm `8` form one orbit, that of the frame
class, whose stabilizer is the image of the monomial subgroup; so a conjugate of the element lies
in that image. -/
theorem eq_top_of_normal_of_smul_eq {K : Subgroup Co1} [hK : K.Normal] {g : Co1} (hgK : g ∈ K)
    (hone : g ≠ 1) {c : QuotSMulTop (2 : ℤ) leechLattice}
    (hc : c ∈ leechLattice.normClassesModTwo 8) (hg : g • c = c) : K = ⊤ := by
  rw [← orbit_leechFrameClass] at hc
  obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hc
  refine eq_top_of_normal_of_mem_map_monomialSubgroup (g := h⁻¹ * g * h) ?_ ?_ fun h1 ↦ ?_
  · simpa using hK.conj_mem g hgK h⁻¹
  · rw [← stabilizer_leechFrameClass, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg,
      inv_smul_smul]
  · exact hone (conj_eq_one_iff.mp (by simpa using h1 : h⁻¹ * g * h⁻¹⁻¹ = 1))

/-- **A nontrivial element of `Co₁` fixing a class of norm `8` of `Λ / 2Λ` normally generates
`Co₁`.** In particular this holds for the nontrivial elements of the image `2¹¹ : M₂₄` of the
monomial subgroup, which fix the frame class. -/
theorem normalClosure_singleton_eq_top_of_smul_eq {g : Co1} (hone : g ≠ 1)
    {c : QuotSMulTop (2 : ℤ) leechLattice} (hc : c ∈ leechLattice.normClassesModTwo 8)
    (hg : g • c = c) : Subgroup.normalClosure {g} = ⊤ :=
  eq_top_of_normal_of_smul_eq (Subgroup.subset_normalClosure (Set.mem_singleton g)) hone hc hg

/-- **A nontrivial element of `Co₁` of prime power order `p ^ n` normally generates `Co₁` when `p`
does not divide the number of classes of norm `8` of `Λ / 2Λ`**: it then fixes one of these
classes. There are `8292375 = 3⁶ · 5³ · 7 · 13` such classes, so this applies to the primes
`2`, `11` and `23`. -/
theorem normalClosure_singleton_eq_top_of_orderOf_eq_prime_pow {g : Co1} {p n : ℕ}
    [Fact p.Prime] (hg : orderOf g = p ^ n) (hone : g ≠ 1)
    (hp : ¬p ∣ (leechLattice.normClassesModTwo 8).ncard) : Subgroup.normalClosure {g} = ⊤ := by
  have hP : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := n) (by rw [Nat.card_zpowers, hg])
  rw [← orbit_leechFrameClass, ← Nat.card_coe_set_eq] at hp
  obtain ⟨⟨c, hc⟩, hfix⟩ :=
    hP.nonempty_fixed_point_of_prime_not_dvd_card (MulAction.orbit Co1 leechFrameClass) hp
  exact normalClosure_singleton_eq_top_of_smul_eq hone (orbit_leechFrameClass ▸ hc)
    (congrArg Subtype.val (hfix ⟨g, Subgroup.mem_zpowers g⟩))

end Co1

end TauCeti.Sporadic
