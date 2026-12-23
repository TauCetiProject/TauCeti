/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length
public import Mathlib.Data.Set.Card
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.CorootForm

/-!
# The admissible set of a cocharacter

Let `P` be a reduced finite root datum with cocharacter lattice `N` and Weyl group `W`, and let `b`
be a base. For a cocharacter `μ`, the *`μ`-admissible set* of Kottwitz and Rapoport is the set

`Adm(μ) = {x ∈ N ⋊ W | x ≤ t_ν for some ν ∈ W μ}`

of the elements of the Iwahori–Weyl group that lie below a translation by a Weyl conjugate of `μ` in
the Bruhat order (`RootPairing.Base.admissibleSet`). It is a finite lower set, contained in a single
coset of the affine Weyl group, and its maximal elements are the translations `t_ν` with `ν ∈ W μ`,
which all have the same length. The elements of `Adm(μ)` index the Iwahori orbits in the special
fibre of a local model, and the maximal ones index its irreducible components.

There can be many maximal elements, but only two of them lie above a given element `x` of
codimension one, that is, with `ℓ(x) + 1 = ℓ(t_μ)`: if `x ≤ t_ν`, they are `t_ν` and `t_{w ν}`,
where `w ∈ W` is the linear part of `x`
(`RootPairing.Base.setOf_iwahoriWeylBruhatLE_cocharacterTranslation_eq`). Thus an orbit of
codimension one lies in the closures of exactly two orbits of maximal dimension.

The upper bound is the argument of Gleason and Lourenço. If `x ≤ t_ν` has codimension one, then
`t_ν = s x` for an affine reflection `s`, whose linear part is therefore the linear part `s_α` of
`x`. If also `t_ν' = s' x`, then `s'` is a reflection in a parallel hyperplane, so `ν'` lies on the
line through `ν` in the direction of `α^∨`, and this line contains only the two vectors `ν` and
`s_α ν` of the norm of `μ`. Conversely `t_{w ν} = x t_ν x⁻¹ = (x s x⁻¹) x`, so that `x ≤ t_{w ν}`
because conjugation by `x` preserves the affine reflections. The two translations are distinct: if
`w ν = ν`, then `x` commutes with `t_ν = s x`, so `x² = t_ν²` has length `2 ℓ(t_ν) > 2 ℓ(x)`, but
the length is subadditive.

For a ramified group the Iwahori–Weyl group has the lattice of inertia coinvariants of the
cocharacters in place of `N`, and this group can have torsion. Dividing by the torsion gives a
homomorphism to a group `N ⋊ W` that is injective on the affine Weyl group, which is all that is
needed for the upper bound (`RootPairing.Base.encard_setOf_mul_inv_mem_le_two`).

## Main definitions

* `RootPairing.Base.admissibleSet`: the `μ`-admissible set.

## Main results

* `RootPairing.Base.finite_admissibleSet`: the admissible set is finite.
* `RootPairing.Base.maximal_mem_admissibleSet_iff`: its maximal elements are the translations by
  the Weyl conjugates of `μ`.
* `RootPairing.Base.setOf_iwahoriWeylBruhatLE_cocharacterTranslation_eq`: the Weyl conjugates of `μ`
  whose translations lie above an element `x ≤ t_ν` of codimension one are `ν` and `w ν`.
* `RootPairing.Base.encard_setOf_maximal_mem_admissibleSet`: **exactly two maximal elements of the
  admissible set lie above an element of codimension one.**
* `RootPairing.Base.encard_setOf_mul_inv_mem_le_two`: at most two, for a group mapping to `N ⋊ W`
  with a kernel that meets the affine Weyl group trivially.

## References

* I. Gleason and J. Lourenço, *Tubular neighborhoods of local models*, Duke Math. J. 173
  (2024), Lemma 3.1.
* R. Kottwitz and M. Rapoport, *Minuscule alcoves for `GLₙ` and `GSp₂ₙ`*, Manuscripta Math. 102
  (2000).
* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
-/

public section

open Module Set

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] (b : P.Base)
  [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-! ### The admissible set -/

/-- The **`μ`-admissible set** of a cocharacter `μ`: the elements of `N ⋊ W` that lie below the
translation by a Weyl conjugate of `μ` in the Bruhat order. -/
def admissibleSet (μ : N) : Set P.extendedAffineWeylGroup :=
  {f | ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
    b.IwahoriWeylBruhatLE f (P.cocharacterTranslation (.ofAdd ν))}

/-- Membership in the admissible set. -/
theorem mem_admissibleSet_iff {μ : N} {f : P.extendedAffineWeylGroup} :
    f ∈ b.admissibleSet μ ↔ ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
      b.IwahoriWeylBruhatLE f (P.cocharacterTranslation (.ofAdd ν)) :=
  Iff.rfl

/-- The admissible set contains the translations by the Weyl conjugates of `μ`. -/
theorem cocharacterTranslation_mem_admissibleSet {μ ν : N}
    (hν : ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ) :
    P.cocharacterTranslation (.ofAdd ν) ∈ b.admissibleSet μ :=
  ⟨ν, hν, b.iwahoriWeylBruhatLE_refl _⟩

/-- The admissible set contains the translation by `μ`. -/
@[simp]
theorem cocharacterTranslation_self_mem_admissibleSet (μ : N) :
    P.cocharacterTranslation (.ofAdd μ) ∈ b.admissibleSet μ :=
  b.cocharacterTranslation_mem_admissibleSet (MulAction.mem_orbit_self μ)

variable {b} in
/-- The admissible set is a lower set for the Bruhat order. -/
theorem IwahoriWeylBruhatLE.mem_admissibleSet {μ : N} {f g : P.extendedAffineWeylGroup}
    (h : b.IwahoriWeylBruhatLE f g) (hg : g ∈ b.admissibleSet μ) : f ∈ b.admissibleSet μ := by
  obtain ⟨ν, hν, hgν⟩ := hg
  exact ⟨ν, hν, h.trans hgν⟩

/-- The admissible set depends only on the Weyl orbit of the cocharacter. -/
theorem admissibleSet_eq_of_mem_orbit {μ ν : N}
    (hν : ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ) :
    b.admissibleSet ν = b.admissibleSet μ := by
  ext f
  rw [mem_admissibleSet_iff, mem_admissibleSet_iff, MulAction.orbit_eq_iff.mpr hν]

/-- **The admissible set is finite.** -/
theorem finite_admissibleSet (μ : N) : (b.admissibleSet μ).Finite := by
  have := P.finite_weylGroup_of_base b
  have h : b.admissibleSet μ = ⋃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
      {f | b.IwahoriWeylBruhatLE f (P.cocharacterTranslation (.ofAdd ν))} := by
    ext f
    simp only [mem_admissibleSet_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h]
  exact (finite_range _).biUnion fun _ _ ↦ b.finite_setOf_iwahoriWeylBruhatLE _

/-- The translation parts of the elements of the admissible set of `μ` are congruent to `μ` modulo
the coroot lattice, so the admissible set lies in one coset of the affine Weyl group. -/
theorem apply_zero_sub_mem_corootSpan_of_mem_admissibleSet {μ : N}
    {f : P.extendedAffineWeylGroup} (hf : f ∈ b.admissibleSet μ) :
    f.val 0 - μ ∈ P.corootSpan ℤ := by
  obtain ⟨_, ⟨w, rfl⟩, h⟩ := hf
  have h₁ := ((b.iwahoriWeylBruhatLE_iff_forall _ _).mp h).1
  have h₂ := P.sub_mem_corootSpan_of_mem_closure_range_coreflection w.property (x := μ) (by simp)
  simpa [Subgroup.smul_def] using add_mem h₁ h₂

/-! ### The maximal elements -/

/-- No element of the admissible set is longer than the translation by `μ`. -/
theorem iwahoriWeylLength_le_of_mem_admissibleSet {μ : N} {f : P.extendedAffineWeylGroup}
    (hf : f ∈ b.admissibleSet μ) :
    b.iwahoriWeylLength f ≤ b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) := by
  obtain ⟨ν, hν, h⟩ := hf
  exact (h.length_le b).trans_eq (b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hν)

/-- **The elements of maximal length of the admissible set** are the translations by the Weyl
conjugates of `μ`. -/
theorem iwahoriWeylLength_eq_iff_of_mem_admissibleSet {μ : N} {f : P.extendedAffineWeylGroup}
    (hf : f ∈ b.admissibleSet μ) :
    b.iwahoriWeylLength f = b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) ↔
      ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
        f = P.cocharacterTranslation (.ofAdd ν) := by
  constructor
  · intro hl
    obtain ⟨ν, hν, h⟩ := hf
    refine ⟨ν, hν, h.eq_of_length_le ?_⟩
    rw [hl, b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hν]
  · rintro ⟨ν, hν, rfl⟩
    exact b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hν

/-- **The maximal elements of the admissible set** for the Bruhat order are the translations by the
Weyl conjugates of `μ`. -/
theorem maximal_mem_admissibleSet_iff {μ : N} {f : P.extendedAffineWeylGroup} :
    @Maximal _ b.iwahoriWeylBruhatPartialOrder.toLE (· ∈ b.admissibleSet μ) f ↔
      ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
        f = P.cocharacterTranslation (.ofAdd ν) := by
  let := b.iwahoriWeylBruhatPartialOrder
  constructor
  · intro hf
    obtain ⟨ν, hν, h⟩ := hf.prop
    exact ⟨ν, hν, hf.eq_of_le (b.cocharacterTranslation_mem_admissibleSet hν)
      ((b.iwahoriWeylBruhatPartialOrder_le_iff _ _).mpr h)⟩
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨b.cocharacterTranslation_mem_admissibleSet hν, fun g hg h ↦ ?_⟩
    refine (((b.iwahoriWeylBruhatPartialOrder_le_iff _ _).mp h).eq_of_length_le ?_).ge
    rw [b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hν]
    exact b.iwahoriWeylLength_le_of_mem_admissibleSet hg

/-- If every root vanishes on `μ`, then the admissible set of `μ` consists of the translation by
`μ`. -/
theorem admissibleSet_eq_singleton {μ : N} (hμ : ∀ j, P.root' j μ = 0) :
    b.admissibleSet μ = {P.cocharacterTranslation (.ofAdd μ)} := by
  have := Fintype.ofFinite ι
  have hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) = 0 := by
    simp [iwahoriWeylLength_cocharacterTranslation, hμ]
  refine Subset.antisymm (fun f hf ↦ ?_) (by simp)
  obtain ⟨ν, ⟨w, rfl⟩, rfl⟩ := (b.iwahoriWeylLength_eq_iff_of_mem_admissibleSet hf).mp <|
    le_antisymm (b.iwahoriWeylLength_le_of_mem_admissibleSet hf) (hl ▸ Nat.zero_le _)
  have hw : Subgroup.closure (range P.coreflection) ≤ MulAction.stabilizer (N ≃ₗ[ℤ] N) μ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    simp [MulAction.mem_stabilizer_iff, coreflection_apply, hμ]
  exact congrArg (fun ν ↦ P.cocharacterTranslation (.ofAdd ν))
    (MulAction.mem_stabilizer_iff.mp (hw w.property))

/-- The admissible set of the trivial cocharacter consists of the identity. -/
@[simp]
theorem admissibleSet_zero : b.admissibleSet (0 : N) = {1} := by
  simpa using b.admissibleSet_eq_singleton (μ := (0 : N)) (by simp)

/-! ### Two maximal elements above an element of codimension one -/

variable {b}

/-- If `x ≤ t_ν` and `t_ν` is one longer than `x`, so that `t_ν = s_{αᵢ,k} x`, then the linear part
of `x` is the coreflection `sᵢ`, and `ν = sᵢ (x 0) + k αᵢ^∨`. -/
theorem exists_linear_eq_coreflection_of_length_eq_add_one {x : P.extendedAffineWeylGroup}
    {ν : N} (h : b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν)))
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd ν)) = b.iwahoriWeylLength x + 1) :
    ∃ (i : ι) (k : ℤ), x.val.linear = P.coreflection i ∧
      ν = P.coreflection i (x.val 0) + k • P.coroot i := by
  obtain ⟨t, ht, htx⟩ := (b.iwahoriWeylBruhatLE_iff_of_length_eq_add_one hl).mp h
  obtain ⟨i, k, hik⟩ := b.exists_affineCoreflection_of_isReflection ht
  rw [hik, coe_cocharacterTranslation, toAdd_ofAdd] at htx
  refine ⟨i, k, ?_, ?_⟩
  · have h1 := congrArg AffineEquiv.linearHom htx
    rw [map_mul] at h1
    simp only [AffineEquiv.linearHom_apply, AffineEquiv.linear_constVAdd,
      linear_affineCoreflection] at h1
    ext y
    have := congrArg (fun e : N ≃ₗ[ℤ] N ↦ P.coreflection i (e y)) h1
    simpa using this.symm
  · have h0 := congrArg (fun f : N ≃ᵃ[ℤ] N ↦ f 0) htx
    simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero, AffineEquiv.coe_mul,
      Function.comp_apply, affineCoreflection_apply_eq_sub] at h0
    rw [h0, coreflection_apply]
    module

/-- If `x ≤ t_ν` and `t_ν` is one longer than `x`, then the linear part of `x` moves `ν`. -/
theorem linear_apply_ne_of_length_eq_add_one {x : P.extendedAffineWeylGroup} {ν : N}
    (h : b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν)))
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd ν)) = b.iwahoriWeylLength x + 1) :
    x.val.linear ν ≠ ν := by
  intro hν
  obtain ⟨t, ht, htx⟩ := (b.iwahoriWeylBruhatLE_iff_of_length_eq_add_one hl).mp h
  set T := P.cocharacterTranslation (.ofAdd ν)
  have htx : T = Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup t * x :=
    Subtype.ext htx
  set s := Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup t
  have hs : s * s = 1 := by rw [← map_mul, ht.mul_self, map_one]
  have hc : x * T = T * x := by
    have := P.mul_cocharacterTranslation_mul_inv x ν
    rwa [hν, mul_inv_eq_iff_eq_mul] at this
  -- As `x` commutes with the translation, their squares agree.
  have hsq : T * T = x * x := by
    have : x = s * T := by rw [htx, ← mul_assoc, hs, one_mul]
    calc T * T = s * x * T := by rw [← htx]
      _ = s * T * x := by rw [mul_assoc, hc, ← mul_assoc]
      _ = x * x := by rw [← this]
  have h2 := b.iwahoriWeylLength_cocharacterTranslation_nsmul 2 ν
  rw [two_nsmul, ofAdd_add, map_mul, hsq, hl] at h2
  have := b.iwahoriWeylLength_mul_le x x
  omega

/-- If `x ≤ t_ν` and `t_ν` is one longer than `x`, then `x` also lies below the translation by the
image of `ν` under the linear part of `x`. -/
theorem iwahoriWeylBruhatLE_cocharacterTranslation_linear_apply {x : P.extendedAffineWeylGroup}
    {ν : N} (h : b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν)))
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd ν)) = b.iwahoriWeylLength x + 1) :
    b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd (x.val.linear ν))) := by
  obtain ⟨t, ht, htx⟩ := (b.iwahoriWeylBruhatLE_iff_of_length_eq_add_one hl).mp h
  have hw : x.val.linear ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) ν :=
    ⟨⟨_, P.mem_extendedAffineWeylGroup_iff_linear_mem.mp x.property⟩, rfl⟩
  refine (b.iwahoriWeylBruhatLE_iff_of_length_eq_add_one ?_).mpr
    ⟨_, b.isReflection_normalizerMonoidHom ht x, ?_⟩
  · rw [b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hw, hl]
  · rw [← mul_cocharacterTranslation_mul_inv, Subgroup.coe_mul, Subgroup.coe_mul, htx]
    simp [mul_assoc]

/-- If `x` lies below the translations by two Weyl conjugates `μ` and `ν`, which are one longer
than `x`, then `ν` is `μ` or its image under the linear part of `x`: the reflections relating `x` to
the two translations have parallel hyperplanes, so `ν - μ` is a multiple of a coroot, and `μ` and
`ν` have the same norm. -/
private theorem eq_or_eq_linear_apply_of_iwahoriWeylBruhatLE {x : P.extendedAffineWeylGroup}
    {μ ν : N} (hν : ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ)
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) = b.iwahoriWeylLength x + 1)
    (hxμ : b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd μ)))
    (hxν : b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν))) :
    ν = μ ∨ ν = x.val.linear μ := by
  have := Fintype.ofFinite ι
  obtain ⟨i, k, hi, hμ⟩ := exists_linear_eq_coreflection_of_length_eq_add_one hxμ hl
  obtain ⟨j, m, hj, hν'⟩ := exists_linear_eq_coreflection_of_length_eq_add_one hxν
    ((b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hν).trans hl)
  rw [hi]
  refine P.eq_or_eq_coreflection_apply_of_corootForm_eq ?_ ?_
  · have hd : ν - μ = m • P.coroot j - k • P.coroot i := by
      rw [hν', hμ, ← hj, ← hi]
      abel
    have hjj : P.coreflection i (P.coroot j) = -P.coroot j := by
      rw [← hi, hj, coreflection_apply_self]
    rw [hd, map_sub, map_zsmul, map_zsmul, hjj, coreflection_apply_self]
    module
  · obtain ⟨w, rfl⟩ := hν
    exact P.corootForm_apply_apply_of_mem_closure_range_coreflection w.property μ μ

/-- **The translations above an element of codimension one.** Let `ν` be a Weyl conjugate of `μ` and
`x ≤ t_ν` with `ℓ(x) + 1 = ℓ(t_μ)`. Then the Weyl conjugates of `μ` whose translations lie above `x`
are `ν` and its image under the linear part of `x`. -/
theorem setOf_iwahoriWeylBruhatLE_cocharacterTranslation_eq {x : P.extendedAffineWeylGroup}
    {μ ν : N} (hν : ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ)
    (hx : b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν)))
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) = b.iwahoriWeylLength x + 1) :
    {ν' ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ |
      b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν'))} = {ν, x.val.linear ν} := by
  rw [← MulAction.orbit_eq_iff.mpr hν]
  rw [← b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hν] at hl
  refine Subset.antisymm (fun ν' h ↦ eq_or_eq_linear_apply_of_iwahoriWeylBruhatLE h.1 hl hx h.2) ?_
  rintro ν' (rfl | rfl)
  · exact ⟨MulAction.mem_orbit_self _, hx⟩
  · exact ⟨⟨⟨_, P.mem_extendedAffineWeylGroup_iff_linear_mem.mp x.property⟩, rfl⟩,
      iwahoriWeylBruhatLE_cocharacterTranslation_linear_apply hx hl⟩

/-- **There are exactly two Weyl conjugates of `μ` whose translations lie above an element of
codimension one** of the admissible set. -/
theorem encard_setOf_iwahoriWeylBruhatLE_cocharacterTranslation {x : P.extendedAffineWeylGroup}
    {μ : N} (hx : x ∈ b.admissibleSet μ)
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) = b.iwahoriWeylLength x + 1) :
    {ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ |
      b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν))}.encard = 2 := by
  obtain ⟨ν, hν, hx⟩ := hx
  rw [setOf_iwahoriWeylBruhatLE_cocharacterTranslation_eq hν hx hl, encard_pair]
  rw [← b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit hν] at hl
  exact (linear_apply_ne_of_length_eq_add_one hx hl).symm

/-- **Exactly two maximal elements of the admissible set lie above an element of codimension one.**
The whole admissible set has one maximal element for each Weyl conjugate of `μ`. -/
theorem encard_setOf_maximal_mem_admissibleSet {x : P.extendedAffineWeylGroup} {μ : N}
    (hx : x ∈ b.admissibleSet μ)
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) = b.iwahoriWeylLength x + 1) :
    {f | @Maximal _ b.iwahoriWeylBruhatPartialOrder.toLE (· ∈ b.admissibleSet μ) f ∧
      b.IwahoriWeylBruhatLE x f}.encard = 2 := by
  have h : {f | @Maximal _ b.iwahoriWeylBruhatPartialOrder.toLE (· ∈ b.admissibleSet μ) f ∧
      b.IwahoriWeylBruhatLE x f} = (fun ν ↦ P.cocharacterTranslation (.ofAdd ν)) ''
        {ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ |
          b.IwahoriWeylBruhatLE x (P.cocharacterTranslation (.ofAdd ν))} := by
    ext f
    simp only [maximal_mem_admissibleSet_iff, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨ν, hν, rfl⟩, hxν⟩
      exact ⟨ν, ⟨hν, hxν⟩, rfl⟩
    · rintro ⟨ν, ⟨hν, hxν⟩, rfl⟩
      exact ⟨⟨ν, hν, rfl⟩, hxν⟩
  have hinj : Function.Injective fun ν : N ↦ P.cocharacterTranslation (.ofAdd ν) :=
    P.cocharacterTranslation_injective.comp Multiplicative.ofAdd.injective
  rw [h, hinj.encard_image, encard_setOf_iwahoriWeylBruhatLE_cocharacterTranslation hx hl]

/-- **At most two translations lie above an element of codimension one, in the presence of
torsion.** Let `ρ` be a homomorphism from a group `G` to `N ⋊ W` and `A` a subgroup of `G` that
meets the kernel of `ρ` trivially. If `ℓ(ρ x) + 1 = ℓ(t_μ)`, then the coset `A x` contains at most
two elements `y` such that `ρ y` is the translation by a Weyl conjugate of `μ` and `ρ x ≤ ρ y`.

For the Iwahori–Weyl group `G` of a ramified group, `A` is its affine Weyl group and `ρ` is the
quotient by the torsion subgroup of the lattice of inertia coinvariants; two elements of `G` are
comparable in the Bruhat order only if they lie in the same coset of `A`. -/
theorem encard_setOf_mul_inv_mem_le_two {G : Type*} [Group G] (ρ : G →* P.extendedAffineWeylGroup)
    {A : Subgroup G} (hA : Disjoint A ρ.ker) {x : G} {μ : N}
    (hl : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd μ)) =
      b.iwahoriWeylLength (ρ x) + 1) :
    {y | y * x⁻¹ ∈ A ∧ b.IwahoriWeylBruhatLE (ρ x) (ρ y) ∧
      ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
        ρ y = P.cocharacterTranslation (.ofAdd ν)}.encard ≤ 2 := by
  set S := {ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ |
    b.IwahoriWeylBruhatLE (ρ x) (P.cocharacterTranslation (.ofAdd ν))}
  have hS2 : S.encard ≤ 2 := by
    rcases S.eq_empty_or_nonempty with h | ⟨ν, hν, hxν⟩
    · simp [h]
    · exact (encard_setOf_iwahoriWeylBruhatLE_cocharacterTranslation ⟨ν, hν, hxν⟩ hl).le
  refine le_trans ?_ ((encard_image_le (fun ν ↦ P.cocharacterTranslation (.ofAdd ν)) S).trans hS2)
  refine encard_le_encard_of_injOn (f := ρ) ?_ ?_
  · rintro y ⟨-, hy, ν, hν, hyν⟩
    exact ⟨ν, ⟨hν, hyν ▸ hy⟩, hyν.symm⟩
  · rintro y ⟨hy, -⟩ z ⟨hz, -⟩ hyz
    have hk : y * z⁻¹ ∈ ρ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hyz, mul_inv_cancel]
    have ha : y * z⁻¹ ∈ A := by simpa [mul_assoc] using A.mul_mem hy (A.inv_mem hz)
    exact mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hA ha hk)

end RootPairing.Base
