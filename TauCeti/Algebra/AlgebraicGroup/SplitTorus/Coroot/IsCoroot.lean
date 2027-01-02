/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.LinearAlgebra.Reflection

/-!
# Coroots of the characters of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` over a commutative ring, with character
lattice `X`. An additive function `β : X → ℤ`, that is, a cocharacter of `T`, is a coroot of the
character `α` if `⟨α, β⟩ = 2` and the reflection `χ ↦ χ - ⟨χ, β⟩ α` is the action on `X` of a
rational point of `G` that normalizes `T`. Over a nonzero ring a character has at most one coroot,
because over a field the Weyl group of `T` is finite, and a finite group contains at most one
reflection in a given vector.

Over a field of characteristic zero, `sl₂`-triples of root vectors give coroots
(`TauCeti.SplitMaximalTorus.exists_isCoroot_of_isSl2Triple`), and every root of a reductive group
has a coroot (`TauCeti.SplitMaximalTorus.existsUnique_isCoroot`).

The homomorphisms `𝔾ₘ → G` and the tangent vectors given by the coroots of a root datum are in
`TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot.Basic`. If `G` is reductive over a field of
characteristic zero and `T` has the root datum `P`, then the coroots of `P` are coroots in the sense
of this file (`TauCeti.SplitMaximalTorus.HasRootDatum.isCoroot`).

## Main definitions

* `TauCeti.SplitMaximalTorus.IsCoroot`: the predicate.

## Main results

* `TauCeti.SplitMaximalTorus.isCoroot_iff_reflection_mem_weylGroup`: the predicate in terms of the
  Weyl group.
* `TauCeti.SplitMaximalTorus.IsCoroot.unique`: a character has at most one coroot.
* `TauCeti.SplitMaximalTorus.IsCoroot.neg`, `TauCeti.SplitMaximalTorus.IsCoroot.baseChange` and
  `TauCeti.SplitMaximalTorus.IsCoroot.map_of_mem_weylGroup`: the coroot of the opposite character,
  after base change, and of a conjugate under the Weyl group.
* `TauCeti.SplitMaximalTorus.IsCoroot.ofAdd_sub_smul_mem_nontrivialAdjointWeights_iff`: the
  reflection in a character with a coroot permutes the roots.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §7.1 and §7.3.
-/

public section

open Module Multiplicative TauCeti

universe u

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- An additive function `β` on the characters of a split maximal torus `T`, that is, a cocharacter
of `T`, is a **coroot** of the character `α` if `⟨α, β⟩ = 2` and the reflection
`χ ↦ χ - ⟨χ, β⟩ α` is the action of a rational point of the group on the characters of `T`. -/
structure IsCoroot (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ) : Prop where
  /-- The pairing of a character with its coroot is `2`. -/
  apply_self : β α = 2
  /-- A rational point normalizes the torus and acts on its characters as the reflection. -/
  exists_conjugatesBy : ∃ g : WithConv (H →ₐ[R] R), T.coordinateMap.hom.ConjugatesBy g
    (reflection apply_self).toAddEquiv.toAddMonoidHom.toMultiplicative

variable {T : SplitMaximalTorus R H r} {α : ULift.{u} (Fin r) →₀ ℤ}
  {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ}

/-- A character with a coroot is nonzero. -/
theorem IsCoroot.ne_zero (h : T.IsCoroot α β) : α ≠ 0 := by
  rintro rfl
  simpa using h.apply_self

/-- A cocharacter `β` with `⟨α, β⟩ = 2` is a coroot of `α` exactly when the reflection is in the
Weyl group of the torus. -/
theorem isCoroot_iff_reflection_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (hβ : β α = 2) :
    T.IsCoroot α β ↔ (mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection hβ) ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  rw [BialgHom.mem_weylGroup_iff_exists_conjugatesBy,
    toMonoidHom_mulAutMultiplicativeEquivIntLinearEquiv_symm]
  exact ⟨fun h ↦ h.exists_conjugatesBy, fun h ↦ ⟨hβ, h⟩⟩

/-- **The reflection in a character with a coroot is in the Weyl group** of the torus. -/
theorem IsCoroot.reflection_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (h : T.IsCoroot α β) :
    (mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection h.apply_self) ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  (isCoroot_iff_reflection_mem_weylGroup h.apply_self).mp h

/-- If `β` is a coroot of `α`, then `-β` is a coroot of `-α`. -/
theorem IsCoroot.neg (h : T.IsCoroot α β) : T.IsCoroot (-α) (-β) where
  apply_self := by simpa using h.apply_self
  exists_conjugatesBy := by
    obtain ⟨g, hg⟩ := h.exists_conjugatesBy
    refine ⟨g, ?_⟩
    convert hg using 3
    ext χ : 1
    simp [reflection_apply]

/-- **The Weyl group acts on the characters with a coroot.** If `β` is a coroot of `α`, then
`β ∘ w⁻¹` is a coroot of `w α`, for every `w` in the Weyl group of the torus. -/
theorem IsCoroot.map_of_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (h : T.IsCoroot α β)
    {w : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)}
    (hw : (mulAutMultiplicativeEquivIntLinearEquiv _).symm w ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    T.IsCoroot (w α) (β ∘ₗ w.symm.toLinearMap) := by
  have h2 : (β ∘ₗ w.symm.toLinearMap) (w α) = 2 := by simpa using h.apply_self
  refine (isCoroot_iff_reflection_mem_weylGroup h2).mpr ?_
  have hr : reflection h2 = w * reflection h.apply_self * w⁻¹ := by
    ext χ : 1
    simp [reflection_apply]
  rw [hr, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hw h.reflection_mem_weylGroup) (inv_mem hw)

/-- **The reflection in a character with a coroot permutes the roots**, the nontrivial weights of
the torus on the Lie algebra. -/
theorem IsCoroot.ofAdd_sub_smul_mem_nontrivialAdjointWeights_iff
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (h : T.IsCoroot α β) {χ : ULift.{u} (Fin r) →₀ ℤ} :
    ofAdd (χ - β χ • α) ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      ofAdd χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  obtain ⟨g, hg⟩ := h.exists_conjugatesBy
  rw [← toMonoidHom_mulAutMultiplicativeEquivIntLinearEquiv_symm] at hg
  have hw := Derivation.mem_nontrivialAdjointWeights_apply_iff
    (M := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom g⁻¹ _
    (by rw [inv_inv]
        exact BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp hg) (ofAdd χ)
  rwa [mulAutMultiplicativeEquivIntLinearEquiv_symm_apply_apply, toAdd_ofAdd, reflection_apply]
    at hw

/-- **Coroots are stable under base change.** -/
theorem IsCoroot.baseChange (S : Type u) [CommRing S] [Algebra R S] (h : T.IsCoroot α β) :
    (T.baseChange S).IsCoroot α β where
  apply_self := h.apply_self
  exists_conjugatesBy := by
    obtain ⟨g, hg⟩ := h.exists_conjugatesBy
    exact ⟨_, (BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff
      (baseChange_coordinateMap_hom_one_tmul S T)).mpr (hg.mapValue (Algebra.ofId R S))⟩

private theorem IsCoroot.unique_of_field {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {T : SplitMaximalTorus k H r}
    {β β' : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ} (h : T.IsCoroot α β) (h' : T.IsCoroot α β') :
    β = β' := by
  let φ := (mulAutMultiplicativeEquivIntLinearEquiv (ULift.{u} (Fin r) →₀ ℤ)).symm
  let W := (BialgHom.weylGroup T.coordinateMap.hom T.surjective).comap φ.toMonoidHom
  have : Finite W := .of_injective (β := BialgHom.weylGroup T.coordinateMap.hom T.surjective)
    (fun w ↦ ⟨φ w, w.property⟩) fun v w hvw ↦ Subtype.ext (φ.injective (congrArg Subtype.val hvw))
  exact Dual.eq_of_reflection_mem W h.apply_self h'.apply_self h.reflection_mem_weylGroup
    h'.reflection_mem_weylGroup

/-- **A character has at most one coroot**, over a nonzero ring. -/
theorem IsCoroot.unique [Nontrivial R] {β' : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ}
    (h : T.IsCoroot α β) (h' : T.IsCoroot α β') : β = β' := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  exact (h.baseChange (R ⧸ m)).unique_of_field (h'.baseChange (R ⧸ m))

end TauCeti.SplitMaximalTorus
