/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Equivariant
public import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Simple.Basic
import TauCeti.LinearAlgebra.Dimension.DivisionRing

/-!
# Abelian subvarieties stable under an action by endomorphisms

Let an `R`-algebra `E` act on an abelian variety `A` through endomorphisms with coefficients in
`R`, that is, through an `R`-algebra homomorphism `ι : E →ₐ[R] R ⊗[ℤ] End A`. A homomorphism
`f : B ⟶ A`, typically the inclusion of an abelian subvariety, is stable under `ι` when every
`ι x` restricts along `f`: some endomorphism `β` of `B` with coefficients in `R` satisfies
`f ∘ β = ι x ∘ f`. For rational coefficients this is the classical condition with a denominator:
some nonzero integer `n` makes `n • ι x` an integral endomorphism `a` of `A` with `a ∘ f = f ∘ b`
for an integral endomorphism `b` of `B` (`AbelianVariety.isStable_iff_exists_comp_eq`). The
excluded denominator `n = 0` would make every homomorphism stable.

The main result is that a nonzero abelian subvariety stable under a division algebra of large
degree is the whole variety. Over a field `K`, let `ι` be an action of a division `K`-algebra `E`
with coefficients in `K`, and `f : B ⟶ A` a closed immersion stable under `ι`. The differential of
`f` is injective, and its image in `T₀A` is invariant under the action of `E` on the tangent
space, so `[E : K]` divides `dim B`. If moreover `dim A ≤ [E : K]` and `B` has positive dimension,
then `dim A ≤ [E : K] ≤ dim B`, and since a proper closed abelian subvariety has strictly smaller
dimension, `f` is an isomorphism. Over `ℚ` this is the statement that a nonzero abelian subvariety
of an abelian variety of `GL₂(E)`-type stable under `E` is the whole variety.

## Main declarations

* `AbelianVariety.IsStable f ι`: the homomorphism `f : B ⟶ A` is stable under the action `ι`.
* `AbelianVariety.isStable_iff_exists_comp_eq`: for rational coefficients, stability is the
  integral condition with a common nonzero denominator.
* `AbelianVariety.isStable_imageι_of_commute`: the image of an endomorphism commuting with a
  rational action is stable under it.
* `AbelianVariety.IsStable.finrank_dvd_finrank_tangentSpace`: the degree of a division algebra
  under which a closed abelian subvariety `B` is stable divides `dim B`.
* `AbelianVariety.IsStable.isIso`: a closed abelian subvariety of positive dimension, stable under
  a division algebra of degree at least `dim A`, is all of `A`.
* `AbelianVariety.IsStable.surjective`: the same closed immersion is surjective.

## References

* K. A. Ribet, *Abelian varieties over `ℚ` and modular forms*, Algebra and Topology 1992
  (Taejon), §2.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v w

variable {K : Type u} [Field K] {A B : AbelianVariety K}

open CoefficientHom

section Defs

variable {R : Type v} [CommRing R] {E : Type w} [Semiring E] [Algebra R E]

/-- A homomorphism `f : B ⟶ A` of abelian varieties, typically the inclusion of an abelian
subvariety, is stable under an action `ι` of an `R`-algebra `E` on `A` with coefficients in `R`
when every `ι x` restricts along `f`: some endomorphism `β` of `B` with coefficients in `R`
satisfies `f ∘ β = ι x ∘ f`, that is, `f` intertwines `β` and `ι x`. -/
def IsStable (f : B ⟶ A) (ι : E →ₐ[R] R ⊗[ℤ] End A) : Prop :=
  ∀ x : E, ∃ β : R ⊗[ℤ] End B, Intertwines (ofHom R f) β (ι x)

/-- Unfold stability to the existence of a restriction of every element of the action. -/
lemma isStable_iff {f : B ⟶ A} {ι : E →ₐ[R] R ⊗[ℤ] End A} :
    IsStable f ι ↔ ∀ x : E, ∃ β : R ⊗[ℤ] End B, Intertwines (ofHom R f) β (ι x) :=
  Iff.rfl

/-- The identity of `A` is stable under every action on `A`. -/
@[simp] lemma isStable_id (ι : E →ₐ[R] R ⊗[ℤ] End A) : IsStable (𝟙 A) ι :=
  fun x ↦ ⟨ι x, by rw [ofHom_id]; exact intertwines_id (ι x)⟩

/-- Every homomorphism is stable under the scalar action of the coefficients. -/
@[simp] lemma isStable_ofId (f : B ⟶ A) : IsStable f (Algebra.ofId R (R ⊗[ℤ] End A)) :=
  fun r ↦ ⟨_, isEquivariant_iff.mp (isEquivariant_ofId (ofHom R f)) r⟩

end Defs

/-- With rational coefficients, a homomorphism `f : B ⟶ A` is stable under an action `ι` exactly
when for every `x : E` some nonzero integer `n` makes `n • ι x` the image of an integral
endomorphism `a` of `A` that restricts along `f` to an integral endomorphism `b` of `B`:
`b ≫ f = f ≫ a`. -/
theorem isStable_iff_exists_comp_eq {E : Type w} [Semiring E] [Algebra ℚ E] {f : B ⟶ A}
    {ι : E →ₐ[ℚ] End0 A} :
    IsStable f ι ↔ ∀ x : E, ∃ n : ℤ, n ≠ 0 ∧ ∃ (a : A ⟶ A) (b : B ⟶ B),
      (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = n • ι x ∧ b ≫ f = f ≫ a := by
  refine forall_congr' fun x ↦ ⟨fun ⟨β, hβ⟩ ↦ ?_, fun ⟨n, hn, a, b, ha, hab⟩ ↦ ?_⟩
  · obtain ⟨n, hn, b, a, -, ha, hab⟩ := intertwines_ofHom_iff.mp hβ
    exact ⟨n, hn, a, b, ha, hab⟩
  · refine ⟨(n : ℚ)⁻¹ • (1 : ℚ) ⊗ₜ[ℤ] End.ofHom b, intertwines_ofHom_iff.mpr
      ⟨n, hn, b, a, ?_, ha, hab⟩⟩
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn),
      one_smul]

/-- The image of an endomorphism `a` of `A` whose rational image `1 ⊗ a` commutes with an action
`ι` with rational coefficients is stable under `ι`. -/
theorem isStable_imageι_of_commute {E : Type w} [Semiring E] [Algebra ℚ E] {a : A ⟶ A}
    {ι : E →ₐ[ℚ] End0 A} (h : ∀ x : E, Commute ((1 : ℚ) ⊗ₜ[ℤ] End.ofHom a) (ι x)) :
    IsStable (imageι a) ι := by
  -- For each `x`, some nonzero integer multiple `n • ι x` is an integral endomorphism that `a`
  -- intertwines with itself, so it restricts to the image of `a`.
  refine isStable_iff_exists_comp_eq.mpr fun x ↦ ?_
  have hx : Intertwines (ofHom ℚ a) (ι x) (ι x) := by
    rw [intertwines_iff]
    apply (endEquiv ℚ A).injective
    rw [endEquiv_comp, endEquiv_comp, LinearEquiv.apply_symm_apply, endEquiv_ofHom,
      Algebra.TensorProduct.includeRight_apply]
    exact h x
  obtain ⟨n, hn, c, d, -, hd, hcd⟩ := intertwines_ofHom_iff.mp hx
  obtain ⟨e, he⟩ := exists_comp_imageι_eq a hcd
  exact ⟨n, hn, d, e, hd, he⟩

variable {D : Type v} [DivisionRing D] [Algebra K D]

/-- **The degree of an acting division algebra divides the dimension of a stable subvariety.**
If a homomorphism `f : B ⟶ A` that is surjective on stalks, such as a closed immersion, is stable
under an action of a division `K`-algebra `D` on `A` with coefficients in `K`, then `dim_K D`
divides `dim_K T₀B`, which is `dim B` by `finrank_tangentSpace_eq_dim`. -/
theorem IsStable.finrank_dvd_finrank_tangentSpace {f : B ⟶ A}
    [SurjectiveOnStalks (Hom.toSchemeHom f)] {ι : D →ₐ[K] K ⊗[ℤ] End A} (h : IsStable f ι) :
    Module.finrank K D ∣ Module.finrank K B.TangentSpace := by
  rw [← LinearMap.finrank_range_of_inj (tangentSpaceMap_injective f)]
  refine ((End.tangentSpaceAlgHom A).comp ι).finrank_dvd_finrank_of_mem_invtSubmodule
    fun x ↦ ?_
  obtain ⟨β, hβ⟩ := h x
  -- The differential of `f` intertwines the actions of `β` and `ι x`, so its range is invariant.
  have hd := congrArg CoefficientHom.tangentSpaceMap (intertwines_iff.mp hβ)
  simp only [CoefficientHom.tangentSpaceMap_comp, CoefficientHom.tangentSpaceMap_ofHom,
    CoefficientHom.tangentSpaceMap_endEquiv_symm] at hd
  rintro _ ⟨v, rfl⟩
  refine ⟨End.tangentSpaceAlgHom B β v, ?_⟩
  rw [AlgHom.comp_apply, ← LinearMap.comp_apply, hd, LinearMap.comp_apply]

/-- **A stable abelian subvariety of positive dimension is the whole variety.** Let a division
`K`-algebra `E` act on `A` with coefficients in `K`, with `dim A ≤ dim_K E`. A closed immersion
`f : B ⟶ A` from an abelian variety of positive dimension that is stable under the action is an
isomorphism. Over `ℚ`, this applies to an abelian variety of `GL₂(E)`-type, where
`[E : ℚ] = dim A`. -/
theorem IsStable.isIso {E : Type v} [DivisionRing E] [Algebra K E] {f : B ⟶ A}
    [IsClosedImmersion (Hom.toSchemeHom f)] {ι : E →ₐ[K] K ⊗[ℤ] End A} (h : IsStable f ι)
    (hB : B.dim ≠ 0) (hA : A.dim ≤ Module.finrank K E) : IsIso f := by
  by_contra hf
  have hlt := dim_lt_of_isClosedImmersion_of_not_isIso f hf
  rw [← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim, Nat.cast_lt] at hlt
  rw [← finrank_tangentSpace_eq_dim, Nat.cast_le] at hA
  rw [← finrank_tangentSpace_eq_dim, Nat.cast_ne_zero] at hB
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) h.finrank_dvd_finrank_tangentSpace
  omega

/-- A closed immersion from an abelian variety of positive dimension into `A`, stable under an
action on `A` of a division `K`-algebra `E` with `dim A ≤ dim_K E`, is surjective. -/
theorem IsStable.surjective {E : Type v} [DivisionRing E] [Algebra K E] {f : B ⟶ A}
    [IsClosedImmersion (Hom.toSchemeHom f)] {ι : E →ₐ[K] K ⊗[ℤ] End A} (h : IsStable f ι)
    (hB : B.dim ≠ 0) (hA : A.dim ≤ Module.finrank K E) : Surjective (Hom.toSchemeHom f) := by
  have := h.isIso hB hA
  infer_instance

end TauCeti.AlgebraicGeometry.AbelianVariety
