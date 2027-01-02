/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.RootSystem.Hom
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.LinearAlgebra.Reflection
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# Coroots of the characters of a diagonalizable subgroup

Let `D(X) → G` be a homomorphism from a diagonalizable group to an affine group over a commutative
ring, where `X` is the group of characters. An additive function `β : X → ℤ`, that is, a cocharacter
of `D(X)`, is a coroot of the character `α` if `⟨α, β⟩ = 2` and the reflection `χ ↦ χ - ⟨χ, β⟩ α` is
the action on `X` of a rational point of `G` that normalizes `D(X)`.

If `G` is of finite type and `D(X)` is a closed subgroup, then over a nonzero ring a character has
at most one coroot, because over a field the Weyl group of `D(X)` is finite, and a finite group
contains at most one reflection in a given vector.

For a split maximal torus see `TauCeti.SplitMaximalTorus.IsCoroot`. The definition does not ask the
torus to be maximal, so it also applies to a maximal split torus of a group that is not split.

## Main definitions

* `BialgHom.IsCoroot`: the predicate.

## Main results

* `BialgHom.isCoroot_iff_reflection_mem_weylGroup` and `BialgHom.isCoroot_coroot'_iff`: the
  predicate in terms of the Weyl group, for a character and for a root of a root datum.
* `BialgHom.IsCoroot.unique`: a character has at most one coroot, for a closed subgroup `D(X)` of a
  group of finite type over a nonzero ring.
* `BialgHom.IsCoroot.neg` and `BialgHom.IsCoroot.map_of_conjugatesBy`: the coroot of the opposite
  character, and of a conjugate under the normalizer of `D(X)`.
* `BialgHom.IsCoroot.comp`, `BialgHom.IsCoroot.mapDomainBialgHom_comp` and
  `BialgHom.IsCoroot.monoidAlgebraBaseChange`: functoriality in `G`, in `X` and in the base ring.
* `BialgHom.IsCoroot.ofAdd_sub_smul_mem_nontrivialAdjointWeights_iff`: the reflection in a character
  with a coroot permutes the nontrivial adjoint weights.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §7.1, §7.3 and §15.3.
-/

public section

open Module Multiplicative TauCeti

namespace BialgHom

section Bialgebra

variable {R H X : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [AddCommGroup X]

/-- An additive function `β` on the characters of `D(X)`, that is, a cocharacter of `D(X)`, is a
**coroot** of the character `α` for a homomorphism `D(X) → G` if `⟨α, β⟩ = 2` and the reflection
`χ ↦ χ - ⟨χ, β⟩ α` is the action of a rational point of `G` on the characters of `D(X)`. -/
structure IsCoroot (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X)) (α : X) (β : X →ₗ[ℤ] ℤ) :
    Prop where
  /-- The pairing of a character with its coroot is `2`. -/
  apply_self : β α = 2
  /-- A rational point normalizes `D(X)` and acts on its characters as the reflection. -/
  exists_conjugatesBy : ∃ g : WithConv (H →ₐ[R] R),
    π.ConjugatesBy g (reflection apply_self).toAddEquiv.toAddMonoidHom.toMultiplicative

variable {π : H →ₐc[R] MonoidAlgebra R (Multiplicative X)} {α : X} {β : X →ₗ[ℤ] ℤ}

/-- A character with a coroot is nonzero. -/
theorem IsCoroot.ne_zero (h : π.IsCoroot α β) : α ≠ 0 := by
  rintro rfl
  simpa using h.apply_self

/-- If `β` is a coroot of `α`, then `-β` is a coroot of `-α`. -/
theorem IsCoroot.neg (h : π.IsCoroot α β) : π.IsCoroot (-α) (-β) where
  apply_self := by simpa using h.apply_self
  exists_conjugatesBy := by
    obtain ⟨g, hg⟩ := h.exists_conjugatesBy
    refine ⟨g, ?_⟩
    convert hg using 3
    ext χ : 1
    simp [reflection_apply]

/-- **Coroots in a subgroup are coroots in the group**: a coroot for `D(X) → G'` is a coroot for the
composite `D(X) → G' → G`. -/
theorem IsCoroot.comp {H' : Type*} [Semiring H'] [Bialgebra R H'] (h : π.IsCoroot α β)
    (f : H' →ₐc[R] H) : (π.comp f).IsCoroot α β where
  apply_self := h.apply_self
  exists_conjugatesBy := by
    obtain ⟨g, hg⟩ := h.exists_conjugatesBy
    exact ⟨_, hg.comp f⟩

/-- **Functoriality in the characters.** Let `D(Y) → D(X)` be the homomorphism given by
`q : X → Y`. If the restriction `β ∘ q` of `β` is a coroot of `α` for `D(X) → G`, then `β` is a
coroot of `q α` for `D(Y) → D(X) → G`. -/
theorem IsCoroot.mapDomainBialgHom_comp {Y : Type*} [AddCommGroup Y] {β : Y →ₗ[ℤ] ℤ} (q : X →+ Y)
    (h : π.IsCoroot α (β ∘ₗ q.toIntLinearMap)) :
    ((MonoidAlgebra.mapDomainBialgHom R q.toMultiplicative).comp π).IsCoroot (q α) β := by
  obtain ⟨g, hg⟩ := h.exists_conjugatesBy
  have h2 : β (q α) = 2 := by simpa using h.apply_self
  refine ⟨h2, g, hg.mapDomainBialgHom_comp _ (MonoidHom.ext fun χ ↦ toAdd.injective ?_)⟩
  simp [reflection_apply]

/-- **Coroots are stable under base change.** -/
theorem IsCoroot.monoidAlgebraBaseChange (S : Type*) [CommSemiring S] [Algebra R S]
    (h : π.IsCoroot α β) : (π.monoidAlgebraBaseChange S).IsCoroot α β where
  apply_self := h.apply_self
  exists_conjugatesBy := by
    obtain ⟨g, hg⟩ := h.exists_conjugatesBy
    exact ⟨_, (conjugatesBy_baseChangePointsMulEquiv_iff fun _ ↦ by simp).mpr
      (hg.mapValue (Algebra.ofId R S))⟩

end Bialgebra

section HopfAlgebra

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative X)} {α : X} {β : X →ₗ[ℤ] ℤ}

/-- **The reflection in a character with a coroot permutes the nontrivial adjoint weights**, the
nontrivial weights of `D(X)` on the Lie algebra of `G`. -/
theorem IsCoroot.ofAdd_sub_smul_mem_nontrivialAdjointWeights_iff
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (h : π.IsCoroot α β) {χ : X} :
    ofAdd (χ - β χ • α) ∈ Derivation.nontrivialAdjointWeights π ↔
      ofAdd χ ∈ Derivation.nontrivialAdjointWeights π := by
  obtain ⟨g, hg⟩ := h.exists_conjugatesBy
  rw [← toMonoidHom_mulAutMultiplicativeEquivIntLinearEquiv_symm] at hg
  have hw := Derivation.mem_nontrivialAdjointWeights_apply_iff π g⁻¹ _
    (by rw [inv_inv]
        exact conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp hg) (ofAdd χ)
  rwa [mulAutMultiplicativeEquivIntLinearEquiv_symm_apply_apply, toAdd_ofAdd, reflection_apply]
    at hw

/-- **The normalizer acts on the characters with a coroot.** If `β` is a coroot of `α` and a
rational point acts on the characters of `D(X)` through `w`, then `β ∘ w⁻¹` is a coroot of `w α`. By
`mem_weylGroup_iff_exists_conjugatesBy` this applies to every `w` in the Weyl group of `D(X)`. -/
theorem IsCoroot.map_of_conjugatesBy (h : π.IsCoroot α β) {g : WithConv (H →ₐ[R] R)}
    {w : X ≃ₗ[ℤ] X} (hg : π.ConjugatesBy g w.toAddEquiv.toAddMonoidHom.toMultiplicative) :
    π.IsCoroot (w α) (β ∘ₗ w.symm.toLinearMap) := by
  obtain ⟨s, hs⟩ := h.exists_conjugatesBy
  have h2 : (β ∘ₗ w.symm.toLinearMap) (w α) = 2 := by simpa using h.apply_self
  have hw : w.toAddEquiv.toAddMonoidHom.toMultiplicative =
      w.toAddEquiv.toMultiplicative.toMonoidHom := MonoidHom.ext fun χ ↦ by simp
  rw [hw] at hg
  -- The reflection in `w α` is the conjugate by `w` of the reflection in `α`.
  refine ⟨h2, g⁻¹ * s * g, ?_⟩
  convert (hg.inv.mul hs).mul hg using 1
  exact MonoidHom.ext fun χ ↦ toAdd.injective (by simp [reflection_apply])

section WeylGroup

variable [ConnectedSpace (PrimeSpectrum R)]

/-- A cocharacter `β` with `⟨α, β⟩ = 2` is a coroot of `α` exactly when the reflection is in the
Weyl group of `D(X)`. -/
theorem isCoroot_iff_reflection_mem_weylGroup (hπ : Function.Surjective π) (hβ : β α = 2) :
    π.IsCoroot α β ↔
      (mulAutMultiplicativeEquivIntLinearEquiv X).symm (reflection hβ) ∈ weylGroup π hπ := by
  rw [mem_weylGroup_iff_exists_conjugatesBy,
    toMonoidHom_mulAutMultiplicativeEquivIntLinearEquiv_symm]
  exact ⟨fun h ↦ h.exists_conjugatesBy, fun h ↦ ⟨hβ, h⟩⟩

/-- **The reflection in a character with a coroot is in the Weyl group.** -/
theorem IsCoroot.reflection_mem_weylGroup (h : π.IsCoroot α β) (hπ : Function.Surjective π) :
    (mulAutMultiplicativeEquivIntLinearEquiv X).symm (reflection h.apply_self) ∈ weylGroup π hπ :=
  (isCoroot_iff_reflection_mem_weylGroup hπ h.apply_self).mp h

/-- The coroot functional `P.coroot' i` of a root datum with weight lattice `X` is a coroot of
`P.root i` exactly when the reflection in `P.root i` is in the Weyl group of `D(X)`. -/
theorem isCoroot_coroot'_iff {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι X Y}
    (hπ : Function.Surjective π) (i : ι) :
    π.IsCoroot (P.root i) (P.coroot' i) ↔
      MulDistribMulAction.toMulAut P.Aut (Multiplicative X) (RootPairing.Equiv.reflection P i) ∈
        weylGroup π hπ := by
  rw [← RootPairing.Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection,
    isCoroot_iff_reflection_mem_weylGroup hπ (by simp : P.coroot' i (P.root i) = 2)]
  have hr : P.reflection i = reflection (by simp : P.coroot' i (P.root i) = 2) :=
    LinearEquiv.ext fun χ ↦ by rw [RootPairing.reflection_apply, reflection_apply]
  rw [hr]

end WeylGroup

private theorem IsCoroot.unique_of_field {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}
    {β' : X →ₗ[ℤ] ℤ} (h : π.IsCoroot α β) (h' : π.IsCoroot α β') (hπ : Function.Surjective π) :
    β = β' := by
  let φ := (mulAutMultiplicativeEquivIntLinearEquiv X).symm
  let W := (weylGroup π hπ).comap φ.toMonoidHom
  have : Finite W := .of_injective (β := weylGroup π hπ)
    (fun w ↦ ⟨φ w, w.property⟩) fun v w hvw ↦ Subtype.ext (φ.injective (congrArg Subtype.val hvw))
  exact Dual.eq_of_reflection_mem W h.apply_self h'.apply_self (h.reflection_mem_weylGroup hπ)
    (h'.reflection_mem_weylGroup hπ)

/-- **A character has at most one coroot**, for a closed subgroup `D(X)` of a group of finite type
over a nonzero ring. -/
theorem IsCoroot.unique [Nontrivial R] [Algebra.FiniteType R H] {β' : X →ₗ[ℤ] ℤ}
    (h : π.IsCoroot α β) (h' : π.IsCoroot α β') (hπ : Function.Surjective π) : β = β' := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  exact (h.monoidAlgebraBaseChange (R ⧸ m)).unique_of_field
    (h'.monoidAlgebraBaseChange (R ⧸ m)) (monoidAlgebraBaseChange_surjective _ hπ)

end HopfAlgebra

end BialgHom
