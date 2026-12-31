/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Component
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Semidirect
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The Iwahori–Weyl group of a root datum: the length-zero subgroup

The Iwahori–Weyl group of a split reductive group with cocharacter lattice `N` and Weyl group `W` is
`N ⋊ W`. For a finite root datum `P` it is the extended affine Weyl group
`RootPairing.extendedAffineWeylGroup`, which acts on `N` by affine automorphisms
(`RootPairing.cocharacterSemidirectMulEquiv`). Here the roots need not span, so the group contains
the translations by the cocharacters of the central torus, and the root system may be reducible or
empty.

Let `b` be a base of a reduced root datum. The group acts on the coroot space of each irreducible
component `C` of the rational root system
(`RootPairing.extendedAffineWeylGroupComponentHom`), and the base picks out a fundamental alcove
there. The elements that stabilize the fundamental alcoves of all components form a subgroup `Ω`
(`RootPairing.componentAlcoveStabilizer`). It is a complement of the affine Weyl group
`W_aff = Q∨ ⋊ W`,

`W_aff ⋊ Ω ≃* N ⋊ W`

(`RootPairing.componentAlcoveStabilizerMulEquiv`), and it is isomorphic to `N / Q∨`
(`RootPairing.componentAlcoveStabilizerEquivQuotient`), the fundamental group of the root datum. In
general `N / Q∨` is infinite and `Ω` acts on the alcoves with a kernel, which contains the
translations by the central cocharacters. If there are no roots, `Ω` is the whole group.

## Main definitions

* `RootPairing.componentAlcoveStabilizer`: the subgroup `Ω`.
* `RootPairing.componentAlcoveStabilizerMulEquiv`: **the isomorphism `W_aff ⋊ Ω ≃* N ⋊ W`.**
* `RootPairing.componentAlcoveStabilizerEquivQuotient`: **the isomorphism `Ω ≃* N / Q∨`.**

## Main results

* `RootPairing.affineWeylGroup_inf_componentAlcoveStabilizer` and
  `RootPairing.affineWeylGroup_sup_componentAlcoveStabilizer`: `W_aff ∩ Ω = 1` and
  `W_aff ⊔ Ω = N ⋊ W`.
* `RootPairing.componentAlcoveStabilizer_eq_of_isEmpty`: for a torus `Ω` is the whole group.
* `RootPairing.bijOn_quotientMk_apply_zero_componentAlcoveStabilizer`: every class in `N / Q∨` is
  the class of the translation part of exactly one element of `Ω`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2.3.
* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open Function Module Set

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  [Finite ι] [Free ℤ N] [Module.Finite ℤ N] (b : P.Base)

/-! ### The subgroup `Ω` -/

/-- The **length-zero subgroup `Ω` of the Iwahori–Weyl group** of a root datum: the elements of
`N ⋊ W` that stabilize the fundamental alcove of every irreducible component. -/
noncomputable def componentAlcoveStabilizer : Subgroup (N ≃ᵃ[ℤ] N) :=
  (⨅ C, (((P.rationalRootSystem.componentPairing C).fundamentalAlcoveStabilizer
    (b.rationalBase.componentBase C)).subgroupOf _).comap
      (P.extendedAffineWeylGroupComponentHom C)).map P.extendedAffineWeylGroup.subtype

variable {P}

/-- An element of `N ⋊ W` lies in `Ω` exactly when its image in the extended affine Weyl group of
every irreducible component stabilizes the fundamental alcove. -/
theorem coe_mem_componentAlcoveStabilizer_iff {f : P.extendedAffineWeylGroup} :
    (f : N ≃ᵃ[ℤ] N) ∈ P.componentAlcoveStabilizer b ↔
      ∀ C, (P.extendedAffineWeylGroupComponentHom C f).val ∈
        (P.rationalRootSystem.componentPairing C).fundamentalAlcoveStabilizer
          (b.rationalBase.componentBase C) := by
  simp [componentAlcoveStabilizer, Subgroup.mem_iInf, Subgroup.mem_subgroupOf]

/-- `Ω` is a subgroup of `N ⋊ W`. -/
theorem componentAlcoveStabilizer_le_extendedAffineWeylGroup :
    P.componentAlcoveStabilizer b ≤ P.extendedAffineWeylGroup :=
  Subgroup.map_subtype_le _

/-- `Ω` normalizes the affine Weyl group. -/
theorem componentAlcoveStabilizer_le_normalizer_affineWeylGroup :
    P.componentAlcoveStabilizer b ≤ Subgroup.normalizer (P.affineWeylGroup : Set (N ≃ᵃ[ℤ] N)) :=
  (componentAlcoveStabilizer_le_extendedAffineWeylGroup b).trans
    P.extendedAffineWeylGroup_le_normalizer_affineWeylGroup

/-- For a torus, a root datum without roots, `Ω` is the whole Iwahori–Weyl group. -/
theorem componentAlcoveStabilizer_eq_of_isEmpty [IsEmpty ι] :
    P.componentAlcoveStabilizer b = P.extendedAffineWeylGroup := by
  refine (componentAlcoveStabilizer_le_extendedAffineWeylGroup b).antisymm fun f hf ↦ ?_
  exact (coe_mem_componentAlcoveStabilizer_iff b (f := ⟨f, hf⟩)).mpr fun C ↦
    isEmptyElim (Classical.arbitrary C.supp : ι)

variable [P.IsReduced]

/-! ### `N ⋊ W = W_aff ⋊ Ω` -/

/-- **`W_aff ∩ Ω` is trivial.** -/
theorem affineWeylGroup_inf_componentAlcoveStabilizer :
    P.affineWeylGroup ⊓ P.componentAlcoveStabilizer b = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun f hf ↦ ?_
  have h : P.affineWeylGroupComponentEquiv ⟨f, hf.1⟩ = 1 := by
    ext1 C
    refine Subtype.ext (Subgroup.mem_bot.mp ?_)
    rw [← affineWeylGroup_inf_fundamentalAlcoveStabilizer (b.rationalBase.componentBase C)]
    refine ⟨Subtype.property _, ?_⟩
    rw [coe_affineWeylGroupComponentEquiv_apply]
    exact (coe_mem_componentAlcoveStabilizer_iff b (f := ⟨f, _⟩)).mp hf.2 C
  exact congrArg Subtype.val ((map_eq_one_iff _ (MulEquiv.injective _)).mp h)

/-- **`W_aff ⊔ Ω = N ⋊ W`.** -/
theorem affineWeylGroup_sup_componentAlcoveStabilizer :
    P.affineWeylGroup ⊔ P.componentAlcoveStabilizer b = P.extendedAffineWeylGroup := by
  refine le_antisymm (sup_le P.affineWeylGroup_le_extendedAffineWeylGroup
    (componentAlcoveStabilizer_le_extendedAffineWeylGroup b)) fun f hf ↦ ?_
  -- Carry the alcove of each component back, and assemble the elements that do so.
  choose g hg hgf using fun C ↦ exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer
    (b.rationalBase.componentBase C) (P.extendedAffineWeylGroupComponentHom C ⟨f, hf⟩).property
  obtain ⟨w, hw⟩ := P.affineWeylGroupComponentEquiv.surjective fun C ↦ ⟨g C, hg C⟩
  have hwf : (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w *
      ⟨f, hf⟩ : P.extendedAffineWeylGroup).val ∈ P.componentAlcoveStabilizer b := by
    refine (coe_mem_componentAlcoveStabilizer_iff b).mpr fun C ↦ ?_
    rw [map_mul, Subgroup.coe_mul, ← coe_affineWeylGroupComponentEquiv_apply, hw]
    exact hgf C
  simpa using mul_mem (Subgroup.mem_sup_left (inv_mem w.property)) (Subgroup.mem_sup_right hwf)

variable (P) in
/-- **The Iwahori–Weyl group of a root datum is the semidirect product `W_aff ⋊ Ω`** of the affine
Weyl group and the length-zero subgroup, which acts on `W_aff` by conjugation; the isomorphism is
multiplication `(w, ω) ↦ w ω`. -/
noncomputable def componentAlcoveStabilizerMulEquiv :
    P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b ≃* P.extendedAffineWeylGroup :=
  (SemidirectProduct.mulEquivSup _ (affineWeylGroup_inf_componentAlcoveStabilizer b)).trans
    (MulEquiv.subgroupCongr (affineWeylGroup_sup_componentAlcoveStabilizer b))

@[simp]
theorem coe_componentAlcoveStabilizerMulEquiv_apply
    (x : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) :
    (P.componentAlcoveStabilizerMulEquiv b x : N ≃ᵃ[ℤ] N) = x.left * x.right :=
  SemidirectProduct.coe_mulEquivSup_apply _ _ x

/-- Multiplication on the left by an element `v` of the affine Weyl group acts on the affine factor:
`v (w ω) = (v w) ω`. -/
theorem inclusion_mul_componentAlcoveStabilizerMulEquiv (v : P.affineWeylGroup)
    (x : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) :
    Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup v *
        P.componentAlcoveStabilizerMulEquiv b x =
      P.componentAlcoveStabilizerMulEquiv b ⟨v * x.left, x.right⟩ :=
  Subtype.ext (by simp [mul_assoc])

/-- The affine Weyl component of `f = wω` is `fω⁻¹`. -/
theorem coe_componentAlcoveStabilizerMulEquiv_symm_apply_left
    (f : P.extendedAffineWeylGroup) :
    (((P.componentAlcoveStabilizerMulEquiv b).symm f).left : N ≃ᵃ[ℤ] N) =
      f.val * (((P.componentAlcoveStabilizerMulEquiv b).symm f).right : N ≃ᵃ[ℤ] N)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← coe_componentAlcoveStabilizerMulEquiv_apply,
    MulEquiv.apply_symm_apply]

/-- The inclusion of the affine Weyl group is the inclusion of the first factor. -/
theorem inclusion_affineWeylGroup_eq_componentAlcoveStabilizerMulEquiv_inl
    (w : P.affineWeylGroup) :
    Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w =
      P.componentAlcoveStabilizerMulEquiv b (.inl w) :=
  Subtype.ext (by simp)

/-- The inclusion of `Ω` is the inclusion of the second factor. -/
theorem inclusion_componentAlcoveStabilizer_eq_componentAlcoveStabilizerMulEquiv_inr
    (ω : P.componentAlcoveStabilizer b) :
    Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω =
      P.componentAlcoveStabilizerMulEquiv b (.inr ω) :=
  Subtype.ext (by simp)

/-- The translation parts of `wω` and of `ω` have the same class in `N / Q∨`. -/
theorem componentAlcoveStabilizerMulEquiv_apply_zero_sub_mem
    (x : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) :
    (P.componentAlcoveStabilizerMulEquiv b x).val 0 - x.right.val 0 ∈ P.corootSpan ℤ := by
  obtain ⟨hl, h0⟩ := P.mem_affineWeylGroup_iff.mp x.left.property
  rw [coe_componentAlcoveStabilizerMulEquiv_apply, AffineEquiv.coe_mul, comp_apply,
    AffineEquiv.apply_eq_linear_add x.left.val, add_sub_right_comm]
  exact add_mem (P.sub_mem_corootSpan_of_mem_closure_range_coreflection hl (by simp)) h0

/-! ### `Ω ≃ N / Q∨` -/

omit [P.IsReduced] in
variable (P) in
/-- The homomorphism from `Ω` to `N / Q∨` taking an element to the class of its translation
part. -/
private noncomputable def componentAlcoveStabilizerToQuotient :
    P.componentAlcoveStabilizer b →* Multiplicative (N ⧸ P.corootSpan ℤ) :=
  ((Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ P.coweightLattice_eq_top) (by
      ext x
      simp)).toAddEquiv.toMultiplicative.toMonoidHom.comp
    P.extendedAffineWeylGroupToQuotient).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b))

omit [P.IsReduced] in
private theorem componentAlcoveStabilizerToQuotient_apply (ω : P.componentAlcoveStabilizer b) :
    P.componentAlcoveStabilizerToQuotient b ω = .ofAdd (Submodule.Quotient.mk (ω.val 0)) := by
  simp [componentAlcoveStabilizerToQuotient]

private theorem componentAlcoveStabilizerToQuotient_bijective :
    Bijective (P.componentAlcoveStabilizerToQuotient b) := by
  constructor
  · refine (injective_iff_map_eq_one _).mpr fun ω hω ↦ Subtype.ext (Subgroup.mem_bot.mp ?_)
    rw [← affineWeylGroup_inf_componentAlcoveStabilizer b]
    refine ⟨P.mem_affineWeylGroup_iff.mpr ⟨(P.mem_extendedAffineWeylGroup_iff.mp
      (componentAlcoveStabilizer_le_extendedAffineWeylGroup b ω.property)).1, ?_⟩, ω.property⟩
    rw [componentAlcoveStabilizerToQuotient_apply, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff, Submodule.Quotient.mk_eq_zero] at hω
    exact hω
  · intro q
    induction q using Multiplicative.rec with | ofAdd q => ?_
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    -- The `Ω`-component of the translation by `x` differs from it by an element of `W_aff`.
    obtain ⟨y, hy⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective
      ⟨AffineEquiv.constVAdd ℤ N x, by simp⟩
    refine ⟨y.right, ?_⟩
    rw [componentAlcoveStabilizerToQuotient_apply, Multiplicative.ofAdd.injective.eq_iff,
      eq_comm, Submodule.Quotient.eq]
    simpa [hy] using componentAlcoveStabilizerMulEquiv_apply_zero_sub_mem b y

variable (P) in
/-- **`Ω ≃ N / Q∨`.** The length-zero subgroup of the Iwahori–Weyl group of a root datum is
isomorphic to the quotient of the cocharacter lattice by the coroot lattice, through the class of
the translation part. -/
noncomputable def componentAlcoveStabilizerEquivQuotient :
    P.componentAlcoveStabilizer b ≃* Multiplicative (N ⧸ P.corootSpan ℤ) :=
  MulEquiv.ofBijective _ (componentAlcoveStabilizerToQuotient_bijective b)

@[simp]
theorem componentAlcoveStabilizerEquivQuotient_apply (ω : P.componentAlcoveStabilizer b) :
    P.componentAlcoveStabilizerEquivQuotient b ω = .ofAdd (Submodule.Quotient.mk (ω.val 0)) :=
  componentAlcoveStabilizerToQuotient_apply b ω

omit [P.IsReduced] in
/-- **Every class in `N / Q∨` is the class of the translation part of exactly one element of `Ω`.**
This is `RootPairing.componentAlcoveStabilizerEquivQuotient` for `Ω` as a subset of `N ⋊ W`. -/
theorem bijOn_quotientMk_apply_zero_componentAlcoveStabilizer :
    BijOn (fun f : P.extendedAffineWeylGroup ↦
        (Submodule.Quotient.mk (f.val 0) : N ⧸ P.corootSpan ℤ))
      {f | f.val ∈ P.componentAlcoveStabilizer b} univ := by
  have := b.isReduced
  refine ⟨mapsTo_univ _ _, fun f hf g hg hfg ↦ ?_, fun q _ ↦ ?_⟩
  · have := (P.componentAlcoveStabilizerEquivQuotient b).injective (a₁ := ⟨_, hf⟩) (a₂ := ⟨_, hg⟩)
      (by simpa using hfg)
    exact Subtype.ext congr(($this).val)
  · obtain ⟨ω, hω⟩ := (P.componentAlcoveStabilizerEquivQuotient b).surjective (.ofAdd q)
    exact ⟨Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω,
      ω.property, by simpa using hω⟩

/-- **The inverse of `W_aff ⋊ Ω ≃* N ⋊ W`**: the `Ω`-component of `f` is the element of `Ω` whose
translation part is congruent to that of `f` modulo `Q∨`. -/
theorem componentAlcoveStabilizerMulEquiv_symm_apply_right (f : P.extendedAffineWeylGroup) :
    ((P.componentAlcoveStabilizerMulEquiv b).symm f).right =
      (P.componentAlcoveStabilizerEquivQuotient b).symm
        (.ofAdd (Submodule.Quotient.mk (f.val 0))) := by
  rw [MulEquiv.eq_symm_apply, componentAlcoveStabilizerEquivQuotient_apply,
    Multiplicative.ofAdd.injective.eq_iff, eq_comm, Submodule.Quotient.eq]
  simpa using componentAlcoveStabilizerMulEquiv_apply_zero_sub_mem b
    ((P.componentAlcoveStabilizerMulEquiv b).symm f)

end RootPairing
