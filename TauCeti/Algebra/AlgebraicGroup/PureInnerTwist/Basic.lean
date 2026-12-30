/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RigidInnerTwist.Basic

/-!
# Pure inner twists of an affine group

Let `G` be an affine group over a field `k` and let `L/k` be a field extension, for instance a
separable closure. A **pure inner twist** of `G` split by `L` is a triple `(G', ψ, z)` of an affine
group `G'` over `k`, an isomorphism `ψ : G_L ≅ G'_L`, and a continuous 1-cocycle `z` of `Gal(L/k)`
in the discrete group `G(L)`, such that

`ψ⁻¹ ∘ σ(ψ) = Ad(z(σ))` for every `σ ∈ Gal(L/k)`.

An isomorphism `(G'₁, ψ₁, z₁) ≅ (G'₂, ψ₂, z₂)` is a pair `(f, g)` of an isomorphism `f : G'₁ ≅ G'₂`
over `k` and a point `g ∈ G(L)` with

`f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and `z₂(σ) = g z₁(σ) σ(g)⁻¹`.

Unlike an inner twist `(G', ψ)`, a pure inner twist remembers the cocycle `z` in `G(L)` and not only
its image in the adjoint group. This removes the outer automorphisms of `G'(k)`: if `L/k` is Galois,
the automorphism group of a pure inner twist is `G'(k)`, acting on `G'` by conjugation, which is
what makes a family of representations of the groups `G'(k)` well defined on isomorphism classes.

Affine groups are represented by their coordinate Hopf algebras, so `ψ` and `f` are given by
coordinate maps in the opposite direction. The group `G` is arbitrary; for `G` connected reductive
and `L` a separable closure these are the pure inner twists of the Langlands programme.

## Main definitions

* `TauCeti.PureInnerTwist H L`: the pure inner twists, split by `L`, of the affine group with
  coordinate Hopf algebra `H`.
* `TauCeti.RigidInnerTwist.Hom`: isomorphisms of pure inner twists, with the groupoid structure on
  `TauCeti.PureInnerTwist H L`.
* `TauCeti.PureInnerTwist.homOfPoint`: the isomorphism with a given point `g ∈ G(L)` relating the
  cocycles.
* `TauCeti.RigidInnerTwist.ofPure`: inflation along a continuous homomorphism.
* `TauCeti.PureInnerTwist.trivial`: the trivial pure inner twist `(G, id, 1)`.
* `TauCeti.PureInnerTwist.ofIsCocomm`: the pure inner twist `(G, id, z)` of a commutative `G`.

## Main results

* `TauCeti.RigidInnerTwist.hom_ext`: an isomorphism `(f, g)` is determined by `g`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §1 and §5.1.
* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values, and
  restriction problems in the representation theory of classical groups*, Astérisque 346 (2012), §9.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k]

/-- A **pure inner twist**, split by the extension `L/k`, of the affine group `G` over `k` with
coordinate Hopf algebra `H`: a triple `(G', ψ, z)` of an affine group `G'` over `k`, an isomorphism
`ψ : G_L ≅ G'_L` and a continuous cocycle `z` of `Gal(L/k)` in `G(L)` with `ψ⁻¹ ∘ σ(ψ) = Ad(z(σ))`
for all `σ`. -/
abbrev PureInnerTwist (H : _root_.CommHopfAlgCat.{u} k) (L : Type u) [Field L]
    [Algebra k L] :=
  RigidInnerTwist H (MonoidHom.id (L ≃ₐ[k] L)) ⊥

namespace PureInnerTwist

variable {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L] [Algebra k L]
  {P Q : PureInnerTwist H L}

/-- Construct a pure inner twist from its form, splitting isomorphism and cocycle.
The identity homomorphism has trivial kernel, so no restriction proof is needed. -/
-- Keep the constructor transparent for the dependent iso field of trivial in this file.
@[simps]
noncomputable abbrev mk (form : _root_.CommHopfAlgCat.{u} k)
    (iso : baseChange (K := L) form ≅ baseChange (K := L) H)
    (cocycle : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L))
    (scalarConj_iso : ∀ σ, iso.hom.hom.scalarConj σ = (iso.hom ≫ (conjIso (cocycle σ)).hom).hom) :
    PureInnerTwist H L where
  form := form
  iso := iso
  cocycle := cocycle
  scalarConj_iso := scalarConj_iso
  cocycle_mem n hn := by
    have hn' : n = 1 := hn
    simp [hn']

/-- The Galois conjugate of the splitting isomorphism, with the identity projection evaluated. -/
theorem scalarConj_iso (P : PureInnerTwist H L) (σ : L ≃ₐ[k] L) :
    P.iso.hom.hom.scalarConj σ = (P.iso.hom ≫ (conjIso (P.cocycle σ)).hom).hom :=
  RigidInnerTwist.scalarConj_iso P σ

section Galois

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, a point `g ∈ G(L)`
with `z₂(σ) = g z₁(σ) σ(g)⁻¹` gives the isomorphism `(ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹, g)` of pure inner
twists. -/
noncomputable def homOfPoint (g : GaloisPoints k H L)
    (hg : ∀ σ : L ≃ₐ[k] L, Q.cocycle σ = g * P.cocycle σ * (σ • g)⁻¹) : P ⟶ Q :=
  RigidInnerTwist.homOfPoint Function.surjective_id (fun _ _ ↦ rfl) g hg

/-- The descended isomorphism has point `g`. -/
@[simp]
theorem homOfPoint_point (g : GaloisPoints k H L)
    (hg : ∀ σ : L ≃ₐ[k] L, Q.cocycle σ = g * P.cocycle σ * (σ • g)⁻¹) :
    RigidInnerTwist.Hom.point (homOfPoint g hg) = g :=
  RigidInnerTwist.homOfPoint_point (P := P) (Q := Q) Function.surjective_id (fun _ _ ↦ rfl) g hg

end Galois

/-- The trivial pure inner twist `(G, id, 1)`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def trivial (H : _root_.CommHopfAlgCat.{u} k) (L : Type u) [Field L]
    [Algebra k L] : PureInnerTwist H L :=
  mk H (Iso.refl _) 1 fun _ ↦
    scalarConj_refl_hom_of_conjIso_eq_refl (by rw [NonabelianH1.Cocycle.one_apply, conjIso_one])

/-- The trivial pure inner twist gives a distinguished object. -/
noncomputable instance : Inhabited (PureInnerTwist H L) := ⟨trivial H L⟩

/-- For a commutative affine group `G`, every cocycle `z` with values in `G(L)` gives a pure inner
twist `(G, id, z)`, whose underlying group is `G` itself. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps!]
noncomputable def ofIsCocomm [Coalgebra.IsCocomm k H]
    (z : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) : PureInnerTwist H L :=
  RigidInnerTwist.ofIsCocomm (MonoidHom.id _) ⊥ z fun n hn ↦ by
    have hn' : n = 1 := hn
    simp [hn']

end PureInnerTwist

namespace RigidInnerTwist

variable {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L] [Algebra k L]
  {W : Type*} [Group W] [TopologicalSpace W] [MulDistribMulAction W (GaloisPoints k H L)]

/-- If `π` is continuous and `W` acts through `π`, inflate the cocycle of a pure inner twist
`(G', ψ, z)` to give the rigid inner twist `(G', ψ, z ∘ π)` for each `Z`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofPure (π : W →ₜ* (L ≃ₐ[k] L)) (Z : Subgroup (GaloisPoints k H L))
    (hact : ∀ (w : W) (g : GaloisPoints k H L), w • g = π w • g) (P : PureInnerTwist H L) :
    RigidInnerTwist H (π : W →* (L ≃ₐ[k] L)) Z where
  form := P.form
  iso := P.iso
  cocycle := P.cocycle.map π (.id _) fun w g ↦ by simpa using (hact w g).symm
  scalarConj_iso w := by
    have h : P.cocycle.map π (.id _) (fun w g ↦ by simpa using (hact w g).symm) w =
        P.cocycle (π w) := by simp
    exact (P.scalarConj_iso (π w)).trans (by rw [h])
  cocycle_mem n hn := by
    have h : P.cocycle.map π (.id _) (fun w g ↦ by simpa using (hact w g).symm) n = 1 := by
      have hn' : π n = 1 := hn
      simp [hn']
    rw [h]
    exact one_mem Z

end RigidInnerTwist

end TauCeti
