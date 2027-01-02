/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Langlands.LGroup.DualGroupHom

/-!
# Checks for the functoriality of the L-group

* A homomorphism of maximal tori over the base field that matches the root data gives a homomorphism
  of the Galois forms of the L-groups. For a central isogeny it is surjective on complex points, and
  its kernel is the group of homomorphisms from the cokernel on cocharacters to `ℂˣ`.
* For a torus the homomorphism of L-groups given by the `n`-th power map is `t ↦ tⁿ` on the dual
  torus and the identity on the Galois group.
* The homomorphisms between the L-groups for two absolute root data of the same group are inverse to
  each other.
-/

namespace TauCeti.AbsoluteRootData.DualGroupHomChecks

open CategoryTheory SemidirectProduct SplitMaximalTorus.RootModel

universe v

variable {k : Type v} [Field k] {G G' : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData G' ι' X' Y'}
  {H H' : _root_.CommHopfAlgCat.{0} ℂ} [Algebra.FiniteType ℂ H] [Algebra.FiniteType ℂ H']
  [Algebra.Smooth ℂ H] [Algebra.Smooth ℂ H'] {r r' : ℕ} {p : Pinning ℂ H r} {p' : Pinning ℂ H' r'}
  (N : p.torus.RootModel p.borel D.base.flip) (N' : p'.torus.RootModel p'.borel D'.base.flip)

section Isogeny

variable {f : D.rootDatum.Hom D'.rootDatum}
  {u : CommHopfAlgCat.quotient G.obj D.torus ⟶ CommHopfAlgCat.quotient G'.obj D'.torus}
  (hu : ∀ x, D'.characterEquiv (f.weightMap x) =
    CommHopfAlgCat.additiveCharacterMap u (D.characterEquiv x))

/-- The homomorphism of the Galois forms. The morphism `f` need not match the bases. -/
noncomputable example : D.LGroup N (.id _) ℂ →* D'.LGroup N' (.id _) ℂ :=
  lGroupHom N N' (isGaloisEquivariant_of_additiveCharacterMap hu) _ ℂ

/-- For an isogeny it is surjective. -/
example (hf : Function.Injective f.coweightMap) : Function.Surjective
    (lGroupHom N N' (isGaloisEquivariant_of_additiveCharacterMap hu) (.id _) ℂ) :=
  lGroupHom_surjective N N' _ _ ℂ hf

/-- The kernel for an isogeny. -/
noncomputable example (hf : Function.Injective f.weightMap) :
    (Multiplicative (Y ⧸ f.coweightMap.range) →* ℂˣ) ≃*
      (lGroupHom N N' (isGaloisEquivariant_of_additiveCharacterMap hu) (.id _) ℂ).ker :=
  lGroupHomKerEquiv N N' _ _ ℂ hf

end Isogeny

/-- The `n`-th power map of a torus, which is multiplication by `n` on characters and on
cocharacters, gives the `n`-th power map on the dual torus. -/
example [IsEmpty ι] {n : ℕ} {f : D.rootDatum.Hom D.rootDatum} (hf : f.weightMap = n • .id)
    (hf' : f.coweightMap = n • .id) (t : Multiplicative Y →* ℂˣ) :
    lGroupHom N N (f := f) (isGaloisEquivariant_of_torusGaloisAction fun σ ↦
        RootPairing.Hom.weightMap_injective (by ext; simp [hf])) (.id _) ℂ (inl (N.torusPoints t)) =
      inl (N.torusPoints (t ^ n)) := by
  rw [lGroupHom_inl_torusPoints, basedHom_eq_self isEmptyElim]
  congr 2
  ext y
  simp [hf', -Multiplicative.ofAdd_smul, ofAdd_nsmul]

section Comparison

variable {D₁ : AbsoluteRootData G ι X Y} {D₂ : AbsoluteRootData G ι' X' Y'}
  (N₁ : p.torus.RootModel p.borel D₁.base.flip) (N₂ : p'.torus.RootModel p'.borel D₂.base.flip)

/-- The canonical equivalence of two absolute root data of one group is Galois equivariant. -/
example : D₁.IsGaloisEquivariant D₂ (D₁.comparison D₂ (.refl _)).toHom :=
  isGaloisEquivariant_comparison D₁ D₂ fun σ ↦ ⟨1, by simp⟩

/-- Two absolute root data of one group give L-groups that are identified by inverse homomorphisms.
-/
example (h₁ : D₁.IsGaloisEquivariant D₂ (D₁.comparison D₂ (.refl _)).toHom)
    (h₂ : D₂.IsGaloisEquivariant D₁ (D₂.comparison D₁ (.refl _)).toHom)
    (x : D₁.LGroup N₁ (.id _) ℂ) :
    lGroupHom N₂ N₁ h₂ (.id _) ℂ (lGroupHom N₁ N₂ h₁ (.id _) ℂ x) = x := by
  have hid {f : D₁.rootDatum.Hom D₁.rootDatum} (h : f = .id _) (hf : D₁.IsGaloisEquivariant D₁ f) :
      lGroupHom N₁ N₁ hf (.id _) ℂ = .id _ := by
    subst h
    exact lGroupHom_id N₁ _ ℂ
  rw [← MonoidHom.comp_apply, lGroupHom_comp_lGroupHom, hid, MonoidHom.id_apply]
  rw [← RootPairing.Equiv.toHom_comp, comp_comparison, Iso.refl_trans, comparison_self]
  -- The morphism underlying the identity equivalence is the identity by definition.
  rfl

end Comparison

end TauCeti.AbsoluteRootData.DualGroupHomChecks
