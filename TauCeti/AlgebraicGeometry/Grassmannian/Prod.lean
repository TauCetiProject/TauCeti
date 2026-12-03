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

/-- The pair of points classified by a morphism `Spec A ⟶ G(k, M) ×_{Spec R} G(l, N)` whose first
component lies over `Spec R` through the given algebra structure: its two components, as points
over `A`. The algebra structure is an explicit argument so that `prodPointAux_congr` can compare
different choices. -/
private noncomputable def prodPointAux (A : Type u) [CommRing A] (_ : Algebra R A)
    (a : Spec (.of A) ⟶ pullback (toSpec R M k) (toSpec R N l))
    (ha : a ≫ pullback.fst _ _ ≫ toSpec R M k = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    Spec (.of A) ⟶ scheme R (M × N) (k + l) :=
  toSchemeHom (prodBaseChange
    ((schemeHomEquiv R M k A).symm ⟨a ≫ pullback.fst _ _, by rw [Category.assoc, ha]⟩)
    ((schemeHomEquiv R N l A).symm
      ⟨a ≫ pullback.snd _ _, by rw [Category.assoc, ← pullback.condition, ha]⟩))

-- `prodPointAux` depends on the algebra structure on `A` only through its equality class.
private lemma prodPointAux_congr (A : Type u) [CommRing A] (i j : Algebra R A) (h : i = j)
    (a : Spec (.of A) ⟶ pullback (toSpec R M k) (toSpec R N l)) (ha ha') :
    prodPointAux A i a ha = prodPointAux A j a ha' := by
  subst h
  rfl

/-- The map of affine points underlying `schemeProdHom`: the algebra structure of `A` over `R` is
read off from the composite `Spec A ⟶ G(k, M) ×_{Spec R} G(l, N) ⟶ Spec R`. -/
private noncomputable def prodPoint {A : CommRingCat.{u}}
    (a : Spec A ⟶ pullback (toSpec R M k) (toSpec R N l)) :
    Spec A ⟶ scheme R (M × N) (k + l) :=
  letI : Algebra R A := (Spec.preimage (a ≫ pullback.fst _ _ ≫ toSpec R M k)).hom.toAlgebra
  prodPointAux A ‹_› a <| by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]

private lemma prodPoint_lift {A : Type u} [CommRing A] [Algebra R A] (N₁ : G(k, A ⊗[R] M; A))
    (N₂ : G(l, A ⊗[R] N; A)) :
    prodPoint (pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm)) =
      toSchemeHom (prodBaseChange N₁ N₂) := by
  have hφ : (Spec.preimage (pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) ≫
      pullback.fst _ _ ≫ toSpec R M k)).hom = algebraMap R A := by
    rw [pullback.lift_fst_assoc, toSchemeHom_toSpec, Spec.preimage_map, CommRingCat.hom_ofHom]
  have hi : (Spec.preimage (pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) ≫
      pullback.fst _ _ ≫ toSpec R M k)).hom.toAlgebra = ‹Algebra R A› := by
    rw [hφ, toAlgebra_algebraMap]
  unfold prodPoint
  rw [prodPointAux_congr A _ _ hi _ _ (by simp), prodPointAux]
  congr 2
  · exact (Equiv.symm_apply_eq _).2 (Subtype.ext (by simp))
  · exact (Equiv.symm_apply_eq _).2 (Subtype.ext (by simp))

/-- **Induction on affine points of a fibre product of Grassmannians.** Every morphism
`Spec B ⟶ G(k, M) ×_{Spec R} G(l, N)` is the pair of morphisms classifying a point of each
factor over `B`, for the algebra structure of `B` read off from the composite to `Spec R`. -/
private theorem pullbackPoint_induction
    {motive : ∀ {B : CommRingCat.{u}}, (Spec B ⟶ pullback (toSpec R M k) (toSpec R N l)) → Prop}
    (lift : ∀ (A : Type u) [CommRing A] [Algebra R A] (N₁ : G(k, A ⊗[R] M; A))
      (N₂ : G(l, A ⊗[R] N; A)),
      motive (pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
        ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm)))
    {B : CommRingCat.{u}} (a : Spec B ⟶ pullback (toSpec R M k) (toSpec R N l)) : motive a := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ pullback.fst _ _ ≫ toSpec R M k)
  let _ : Algebra R B := φ.hom.toAlgebra
  have ha : a ≫ pullback.fst _ _ ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  obtain ⟨N₁, hN₁⟩ := exists_toSchemeHom_eq (A := B) (a ≫ pullback.fst _ _)
    (by rw [Category.assoc, ha])
  obtain ⟨N₂, hN₂⟩ := exists_toSchemeHom_eq (A := B) (a ≫ pullback.snd _ _)
    (by rw [Category.assoc, ← pullback.condition, ha])
  have : a = pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) :=
    pullback.hom_ext (by rw [pullback.lift_fst, hN₁]) (by rw [pullback.lift_snd, hN₂])
  exact this ▸ lift B N₁ N₂

/-- `prodPoint` is natural in the affine scheme. -/
private lemma prodPoint_comp {B C : CommRingCat.{u}} (ψ : Spec C ⟶ Spec B)
    (a : Spec B ⟶ pullback (toSpec R M k) (toSpec R N l)) :
    prodPoint (ψ ≫ a) = ψ ≫ prodPoint a := by
  induction a using pullbackPoint_induction with
  | lift A N₁ N₂ =>
    -- give `C` the algebra structure over `R` through `ψ`; then `ψ` is `Spec` of an algebra map
    obtain ⟨χ, rfl⟩ := Spec.map_surjective ψ
    let _ : Algebra R C := (χ.hom.comp (algebraMap R A)).toAlgebra
    let χ' : A →ₐ[R] C := { χ.hom with commutes' := fun _ ↦ rfl }
    have hχ : CommRingCat.ofHom (χ' : A →+* C) = χ := CommRingCat.ofHom_hom χ
    have hlift : Spec.map χ ≫ pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) =
        pullback.lift (toSchemeHom (map χ' N₁)) (toSchemeHom (map χ' N₂))
          ((toSchemeHom_toSpec _).trans (toSchemeHom_toSpec _).symm) := by
      apply pullback.hom_ext <;> simp [toSchemeHom_map, hχ]
    rw [hlift, prodPoint_lift, prodPoint_lift, ← map_prodBaseChange, toSchemeHom_map, hχ]

variable (R M N k l) in
/-- **The direct-sum morphism of Grassmannian schemes.** The morphism
`G(k, M) ×_{Spec R} G(l, N) ⟶ G(k + l, M × N)` sending a pair of points `(N₁, N₂)` over an
`R`-algebra `A` to their direct sum `N₁ × N₂ ⊆ A ⊗[R] (M × N)`
(`Module.Grassmannian.lift_toSchemeHom_comp_schemeProdHom`). -/
noncomputable def schemeProdHom :
    pullback (toSpec R M k) (toSpec R N l) ⟶ scheme R (M × N) (k + l) :=
  Scheme.homOfAffinePoints prodPoint prodPoint_comp

/-- **The direct-sum morphism on points.** The pair of morphisms classifying points `N₁` and `N₂`
over an `R`-algebra `A`, followed by `schemeProdHom`, classifies their direct sum. -/
@[reassoc (attr := simp)]
theorem lift_toSchemeHom_comp_schemeProdHom {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k, A ⊗[R] M; A)) (N₂ : G(l, A ⊗[R] N; A)) :
    pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) ≫ schemeProdHom R M N k l =
      toSchemeHom (prodBaseChange N₁ N₂) :=
  (Scheme.comp_homOfAffinePoints _ _ _).trans (prodPoint_lift N₁ N₂)

/-- The direct-sum morphism is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem schemeProdHom_toSpec :
    schemeProdHom R M N k l ≫ toSpec R (M × N) (k + l) = pullback.fst _ _ ≫ toSpec R M k :=
  Scheme.hom_ext_of_forall_spec fun _ a ↦ by
    induction a using pullbackPoint_induction with
    | lift A N₁ N₂ => simp

/-- **The direct-sum morphism is a monomorphism**: a pair of points is determined by its direct
sum. -/
instance mono_schemeProdHom : Mono (schemeProdHom R M N k l) := by
  refine ⟨fun {T} g h hgh ↦ Scheme.hom_ext_of_forall_spec fun B b ↦ ?_⟩
  have hb : (b ≫ h) ≫ schemeProdHom R M N k l = (b ≫ g) ≫ schemeProdHom R M N k l := by
    simp [hgh]
  generalize b ≫ g = a at hb ⊢
  generalize b ≫ h = a' at hb ⊢
  induction a using pullbackPoint_induction with
  | lift A N₁ N₂ =>
    -- `a'` lies over `Spec R` through the same algebra structure, so it is a pair of points too
    have ha' : a' ≫ pullback.fst _ _ ≫ toSpec R M k =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      simpa using congrArg (· ≫ toSpec R (M × N) (k + l)) hb
    obtain ⟨N₁', hN₁'⟩ := exists_toSchemeHom_eq (A := A) (a' ≫ pullback.fst _ _)
      (by rw [Category.assoc, ha'])
    obtain ⟨N₂', hN₂'⟩ := exists_toSchemeHom_eq (A := A) (a' ≫ pullback.snd _ _)
      (by rw [Category.assoc, ← pullback.condition, ha'])
    obtain rfl : a' = pullback.lift (toSchemeHom N₁') (toSchemeHom N₂')
      ((toSchemeHom_toSpec N₁').trans (toSchemeHom_toSpec N₂').symm) :=
      pullback.hom_ext (by rw [pullback.lift_fst, hN₁']) (by rw [pullback.lift_snd, hN₂'])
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
