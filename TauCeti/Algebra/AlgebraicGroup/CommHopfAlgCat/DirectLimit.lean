/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import TauCeti.Algebra.HopfAlgebra.DirectLimit

/-!
# Inverse limits of affine groups

Let `(Aᵢ, fᵢⱼ)` be a directed system of commutative Hopf algebras over a commutative ring `R`, the
coordinate rings of an inverse system of affine groups `Gᵢ`. The affine group `G` with coordinate
ring `DirectLimit A f` is the limit of the `Gᵢ`. This file states the universal properties of
`TauCeti.Algebra.Bialgebra.DirectLimit` in the category of commutative Hopf algebras: homomorphisms
into `G` are compatible families of homomorphisms into the `Gᵢ`, and a homomorphism from `G` to a
finitely presented affine group factors through some `Gᵢ`, uniquely up to passing to a higher level.

## Main definitions

* `TauCeti.CommHopfAlgCat.directLimitι`: the coordinate map `Aᵢ ⟶ colim Aᵢ` of the projection
  `G → Gᵢ`.
* `TauCeti.CommHopfAlgCat.directLimitDesc`: the morphism out of `colim Aᵢ` attached to a compatible
  family.

## Main results

* `TauCeti.CommHopfAlgCat.exists_comp_directLimitι_eq`: finite-level factorization.
* `TauCeti.CommHopfAlgCat.exists_comp_ofHom_eq_of_comp_directLimitι_eq`: its uniqueness.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {A : ι → Type v} [∀ i, CommRing (A i)] [∀ i, HopfAlgebra R (A i)]
  (f : ∀ i j, i ≤ j → A i →ₐc[R] A j) [DirectedSystem A (f · · ·)]

/-- The coordinate map `Aᵢ ⟶ colim Aᵢ` of the projection from the inverse limit of a system of
affine groups to its `i`-th term. -/
noncomputable def directLimitι (i : ι) :
    _root_.CommHopfAlgCat.of R (A i) ⟶ _root_.CommHopfAlgCat.of R (DirectLimit A f) :=
  _root_.CommHopfAlgCat.ofHom (DirectLimit.Bialgebra.of A f i)

@[simp]
theorem hom_directLimitι (i : ι) : (directLimitι f i).hom = DirectLimit.Bialgebra.of A f i :=
  (rfl)

/-- The projections from the inverse limit are compatible with the transition maps. -/
@[reassoc (attr := simp)]
theorem ofHom_comp_directLimitι {i j : ι} (h : i ≤ j) :
    _root_.CommHopfAlgCat.ofHom (f i j h) ≫ directLimitι f j = directLimitι f i :=
  _root_.CommHopfAlgCat.hom_ext (DirectLimit.Bialgebra.of_comp f h)

variable {H : _root_.CommHopfAlgCat.{v} R}

variable {f} in
/-- Morphisms out of a directed colimit agree when they agree on every stage. -/
theorem directLimit_hom_ext {φ ψ : _root_.CommHopfAlgCat.of R (DirectLimit A f) ⟶ H}
    (h : ∀ i, directLimitι f i ≫ φ = directLimitι f i ≫ ψ) : φ = ψ :=
  _root_.CommHopfAlgCat.hom_ext <| DirectLimit.Bialgebra.hom_ext _ fun i ↦ by
    simpa using congr(($(h i)).hom)

/-- The morphism out of a directed colimit attached to a compatible family of morphisms out of the
stages. -/
noncomputable def directLimitDesc (g : ∀ i, _root_.CommHopfAlgCat.of R (A i) ⟶ H)
    (hg : ∀ i j h, _root_.CommHopfAlgCat.ofHom (f i j h) ≫ g j = g i) :
    _root_.CommHopfAlgCat.of R (DirectLimit A f) ⟶ H :=
  _root_.CommHopfAlgCat.ofHom <| DirectLimit.Bialgebra.lift f (fun i ↦ (g i).hom)
    fun i j h ↦ congr(($(hg i j h)).hom)

@[reassoc (attr := simp)]
theorem directLimitι_comp_directLimitDesc (g : ∀ i, _root_.CommHopfAlgCat.of R (A i) ⟶ H)
    (hg : ∀ i j h, _root_.CommHopfAlgCat.ofHom (f i j h) ≫ g j = g i) (i : ι) :
    directLimitι f i ≫ directLimitDesc f g hg = g i :=
  _root_.CommHopfAlgCat.hom_ext <| DirectLimit.Bialgebra.lift_comp_of f (fun i ↦ (g i).hom) _ i

variable {f}

/-- **Finite-level factorization.** A homomorphism from an inverse limit of affine groups to a
finitely presented affine group factors through a finite level. -/
theorem exists_comp_directLimitι_eq [Algebra.FinitePresentation R H]
    (φ : H ⟶ _root_.CommHopfAlgCat.of R (DirectLimit A f)) :
    ∃ i, ∃ ψ : H ⟶ _root_.CommHopfAlgCat.of R (A i), ψ ≫ directLimitι f i = φ := by
  obtain ⟨i, ψ, hψ⟩ := DirectLimit.Bialgebra.exists_of_comp_eq φ.hom
  exact ⟨i, _root_.CommHopfAlgCat.ofHom ψ, _root_.CommHopfAlgCat.hom_ext hψ⟩

/-- Two homomorphisms from a finite level to an affine group of finite type that agree on the
inverse limit agree at a higher level. -/
theorem exists_comp_ofHom_eq_of_comp_directLimitι_eq [Algebra.FiniteType R H] {i : ι}
    {ψ₁ ψ₂ : H ⟶ _root_.CommHopfAlgCat.of R (A i)}
    (h : ψ₁ ≫ directLimitι f i = ψ₂ ≫ directLimitι f i) :
    ∃ j, ∃ hij : i ≤ j, ψ₁ ≫ _root_.CommHopfAlgCat.ofHom (f i j hij) =
      ψ₂ ≫ _root_.CommHopfAlgCat.ofHom (f i j hij) := by
  obtain ⟨j, hij, hj⟩ := DirectLimit.Bialgebra.exists_comp_eq_comp (f := f) (ψ₁ := ψ₁.hom)
    (ψ₂ := ψ₂.hom) (by simpa using congr(($h).hom))
  exact ⟨j, hij, _root_.CommHopfAlgCat.hom_ext hj⟩

end TauCeti.CommHopfAlgCat
