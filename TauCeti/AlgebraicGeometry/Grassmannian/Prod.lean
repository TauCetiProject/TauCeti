/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import TauCeti.RingTheory.Grassmannian.Prod

/-!
# The direct-sum morphism of Grassmannian schemes

Let `M` and `N` be modules over a commutative ring `R`. A point of the fibre product
`G(k, M) ×_{Spec R} G(l, N)` of Grassmannian schemes over an `R`-algebra `A` is a pair of
submodules `N₁ ⊆ A ⊗[R] M` and `N₂ ⊆ A ⊗[R] N` whose quotients are finite projective of constant
ranks `k` and `l`. Their direct sum `N₁ × N₂ ⊆ A ⊗[R] (M × N)` has quotient of rank `k + l`
(`Module.Grassmannian.prodBaseChange`). This file constructs the morphism of schemes

```text
G(k, M) ×_{Spec R} G(l, N) ⟶ G(k + l, M × N)
```

which does this on points (`Module.Grassmannian.schemeProdHom`). It is a monomorphism, and when
`M` and `N` are finite over `R` it is proper, hence a closed immersion: a proper monomorphism of
schemes is a closed immersion (`AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono`), and
finiteness makes the Grassmannians proper over `Spec R`. This is the two-factor case
of the direct-sum embedding of a finite product of Grassmannians of lattices `Λᵢ` into the
Grassmannian of `⊕ Λᵢ`, through which the local model of a periodic lattice chain is compared with
a Grassmannian of its total lattice.

## Main definitions

* `Module.Grassmannian.schemeProdHom R M N k l`: the direct-sum morphism
  `G(k, M) ×_{Spec R} G(l, N) ⟶ G(k + l, M × N)`.

## Main results

* `Module.Grassmannian.lift_toSchemeHom_comp_schemeProdHom`: on points it sends `(N₁, N₂)` to
  `N₁ × N₂`.
* `Module.Grassmannian.eq_schemeProdHom`: it is the unique morphism doing so.
* `Module.Grassmannian.pullbackAffinePoint_induction`: every affine point of
  `G(k, M) ×_{Spec R} G(l, N)` is a pair of points of the factors.
* `Module.Grassmannian.schemeProdHom_toSpec`: it is a morphism over `Spec R`.
* `Module.Grassmannian.mono_schemeProdHom`: it is a monomorphism.
* `Module.Grassmannian.isClosedImmersion_schemeProdHom`: for finite `M` and `N` it is a closed
  immersion.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the direct-sum embedding of products of
  Grassmannians of lattices.
* [The Stacks Project, Tag 04XV](https://stacks.math.columbia.edu/tag/04XV), for proper
  monomorphisms.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {k l : ℕ}

/-- **Points of a fibre product of Grassmannians.** Every morphism
`Spec A ⟶ G(k, M) ×_{Spec R} G(l, N)` over `Spec R` is the pair of morphisms classifying a point of
each factor over `A`. -/
theorem exists_pullbackLift_eq {A : Type u} [CommRing A] [Algebra R A]
    (a : Spec (.of A) ⟶ pullback (toSpec R M k) (toSpec R N l))
    (ha : a ≫ pullback.fst _ _ ≫ toSpec R M k = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ (N₁ : G(k, A ⊗[R] M; A)) (N₂ : G(l, A ⊗[R] N; A)),
      pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
        ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) = a := by
  obtain ⟨N₁, hN₁⟩ := exists_toSchemeHom_eq (A := A) (a ≫ pullback.fst _ _)
    (by rw [Category.assoc, ha])
  obtain ⟨N₂, hN₂⟩ := exists_toSchemeHom_eq (A := A) (a ≫ pullback.snd _ _)
    (by rw [Category.assoc, ← pullback.condition, ha])
  exact ⟨N₁, N₂,
    pullback.hom_ext (by rw [pullback.lift_fst, hN₁]) (by rw [pullback.lift_snd, hN₂])⟩

/-- **Induction on affine points of a fibre product of Grassmannians.** Every morphism
`Spec B ⟶ G(k, M) ×_{Spec R} G(l, N)` is the pair of morphisms classifying a point of each
factor over `B`, for the algebra structure of `B` read off from the composite to `Spec R`. -/
@[elab_as_elim]
theorem pullbackAffinePoint_induction
    {motive : ∀ {B : CommRingCat.{u}}, (Spec B ⟶ pullback (toSpec R M k) (toSpec R N l)) → Prop}
    (lift : ∀ (A : Type u) [CommRing A] [Algebra R A] (N₁ : G(k, A ⊗[R] M; A))
      (N₂ : G(l, A ⊗[R] N; A)),
      motive (pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
        ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm)))
    {B : CommRingCat.{u}} (a : Spec B ⟶ pullback (toSpec R M k) (toSpec R N l)) : motive a := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ pullback.fst _ _ ≫ toSpec R M k)
  let _ : Algebra R B := φ.hom.toAlgebra
  obtain ⟨N₁, N₂, rfl⟩ := exists_pullbackLift_eq (A := B) a
    (hφ.symm.trans (by rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]))
  exact lift B N₁ N₂

variable (R M N k l) in
/-- **The direct-sum morphism of Grassmannian schemes.** The morphism
`G(k, M) ×_{Spec R} G(l, N) ⟶ G(k + l, M × N)` sending a pair of points `(N₁, N₂)` over an
`R`-algebra `A` to their direct sum `N₁ × N₂ ⊆ A ⊗[R] (M × N)`
(`Module.Grassmannian.lift_toSchemeHom_comp_schemeProdHom`). -/
noncomputable def schemeProdHom :
    pullback (toSpec R M k) (toSpec R N l) ⟶ scheme R (M × N) (k + l) :=
  Scheme.homOfAffinePointsOver (pullback.fst _ _ ≫ toSpec R M k)
    (fun A _ _ a ha ↦ toSchemeHom (prodBaseChange
      ((schemeHomEquiv R M k A).symm ⟨a ≫ pullback.fst _ _, by rw [Category.assoc, ha]⟩)
      ((schemeHomEquiv R N l A).symm
        ⟨a ≫ pullback.snd _ _, by rw [Category.assoc, ← pullback.condition, ha]⟩)))
    fun A B _ _ _ _ f a ha hb ↦ by
      rw [← toSchemeHom_map, map_prodBaseChange]
      congr 2 <;> exact (Equiv.symm_apply_eq _).2 (Subtype.ext (by simp [toSchemeHom_map]))

/-- **The direct-sum morphism on points.** The pair of morphisms classifying points `N₁` and `N₂`
over an `R`-algebra `A`, followed by `schemeProdHom`, classifies their direct sum. -/
@[reassoc (attr := simp)]
theorem lift_toSchemeHom_comp_schemeProdHom {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k, A ⊗[R] M; A)) (N₂ : G(l, A ⊗[R] N; A)) :
    pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) ≫ schemeProdHom R M N k l =
      toSchemeHom (prodBaseChange N₁ N₂) :=
  (Scheme.comp_homOfAffinePointsOver _ _ _ _ (by simp)).trans <| by
    congr 2 <;> exact (Equiv.symm_apply_eq _).2 (Subtype.ext (by simp))

/-- **Uniqueness of the direct-sum morphism.** A morphism
`G(k, M) ×_{Spec R} G(l, N) ⟶ G(k + l, M × N)` sending every pair of points `(N₁, N₂)` over every
`R`-algebra to their direct sum is `schemeProdHom`. -/
theorem eq_schemeProdHom
    {g : pullback (toSpec R M k) (toSpec R N l) ⟶ scheme R (M × N) (k + l)}
    (hg : ∀ (A : Type u) [CommRing A] [Algebra R A] (N₁ : G(k, A ⊗[R] M; A))
      (N₂ : G(l, A ⊗[R] N; A)),
      pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
        ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) ≫ g =
        toSchemeHom (prodBaseChange N₁ N₂)) :
    g = schemeProdHom R M N k l :=
  Scheme.hom_ext_of_forall_spec fun _ a ↦ by
    induction a using pullbackAffinePoint_induction with
    | lift A N₁ N₂ => rw [hg, lift_toSchemeHom_comp_schemeProdHom]

/-- The direct-sum morphism is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem schemeProdHom_toSpec :
    schemeProdHom R M N k l ≫ toSpec R (M × N) (k + l) = pullback.fst _ _ ≫ toSpec R M k :=
  Scheme.hom_ext_of_forall_spec fun _ a ↦ by
    induction a using pullbackAffinePoint_induction with
    | lift A N₁ N₂ => simp

/-- **The direct-sum morphism is a monomorphism**: a pair of points is determined by its direct
sum. -/
instance mono_schemeProdHom : Mono (schemeProdHom R M N k l) := by
  refine ⟨fun {T} g h hgh ↦ Scheme.hom_ext_of_forall_spec fun B b ↦ ?_⟩
  have hb : (b ≫ h) ≫ schemeProdHom R M N k l = (b ≫ g) ≫ schemeProdHom R M N k l := by
    simp [hgh]
  generalize b ≫ g = a at hb ⊢
  generalize b ≫ h = a' at hb ⊢
  induction a using pullbackAffinePoint_induction with
  | lift A N₁ N₂ =>
    -- `a'` lies over `Spec R` through the same algebra structure, so it is a pair of points too
    have ha' : a' ≫ pullback.fst _ _ ≫ toSpec R M k =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      simpa using congrArg (· ≫ toSpec R (M × N) (k + l)) hb
    obtain ⟨N₁', N₂', rfl⟩ := exists_pullbackLift_eq a' ha'
    rw [lift_toSchemeHom_comp_schemeProdHom, lift_toSchemeHom_comp_schemeProdHom] at hb
    obtain ⟨rfl, rfl⟩ := prodBaseChange_inj.1 (toSchemeHom_injective hb)
    rfl

/-- For finite `M` and `N`, the direct-sum morphism is proper. -/
instance isProper_schemeProdHom [Module.Finite R M] [Module.Finite R N] :
    IsProper (schemeProdHom R M N k l) := by
  have : IsProper (schemeProdHom R M N k l ≫ toSpec R (M × N) (k + l)) := by
    rw [schemeProdHom_toSpec]
    infer_instance
  exact IsProper.of_comp _ (toSpec R (M × N) (k + l))

/-- **The direct-sum embedding of Grassmannians.** For finite `M` and `N`, the direct-sum
morphism `G(k, M) ×_{Spec R} G(l, N) ⟶ G(k + l, M × N)` is a closed immersion. -/
instance isClosedImmersion_schemeProdHom [Module.Finite R M] [Module.Finite R N] :
    IsClosedImmersion (schemeProdHom R M N k l) :=
  (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, inferInstance⟩

end Module.Grassmannian
