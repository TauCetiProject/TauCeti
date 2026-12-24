/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Quotient
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Multiplier

/-!
# Factoring homomorphisms with the same pullback of classes

Let `f : A₀ ⟶ A` and `f' : A₀ ⟶ A'` be faithfully flat homomorphisms of abelian schemes over a
locally Noetherian base, for example isogenies, along which line bundle classes `c` on `A` and `c'`
on `A'` have the same pullback, where `A` is commutative and rigidified line bundles for `A₀` have
trivial automorphisms. Let a ring `R` act on `A`, let `s, t ∈ R` be coprime with `t` adjoint to `s`
for the pairing of `c`, and let `τ₀` be an endomorphism of `A₀` with `f ∘ τ₀ = t ∘ f`. Suppose that
`f' ∘ τ₀` factors through `f` and `f ∘ τ₀` through `f'` by a homomorphism, and that for every point
`y` of `A₀` with values in a local Noetherian ring that `f'` kills, `s (f y)` is trivial if it lies
in the kernel of the pairing of `c`. Then `f` factors uniquely through `f'`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_eq_of_isCoprime`
* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.existsUnique_comp_eq_of_isCoprime`

## Attribution

Adapted from `New.Variety.exists_factor_of_conj_pow_smul_factors` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` of the Riemann Hypothesis project of the
Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). There `R` is
the ring of integers of a CM field, `s = (β - b) ^ n` and `t = (conj β - b) ^ n`, and the objects
are those of a theta family over an algebraically closed field.
-/

public section

open CategoryTheory MonoidalCategory MonObj
open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

universe u v

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {A₀ A A' : AbelianScheme S}
  [IsCommMonObj A.toOver] {R : Type v} [CommRing R] {ρ : R →+* End (CommGrp.mk A.toOver)}
  {τ₀ : A₀.toOver ⟶ A₀.toOver}

/-- **Factoring homomorphisms with the same pullback of classes.** Let `f : A₀ ⟶ A` and
`f' : A₀ ⟶ A'` be flat surjective homomorphisms of abelian schemes over a locally Noetherian base,
along which classes `c` on `A` and `c'` on `A'` have the same pullback, where rigidified line
bundles for `A₀` have trivial automorphisms. Let `R` act on `A`, let `s, t ∈ R` be coprime with
`⟨t x, z⟩_c = ⟨x, s z⟩_c`, and let `τ₀` be an endomorphism of `A₀` with `f (τ₀ x) = t (f x)`.
Suppose that `ν (f x) = f' (τ₀ x)` and `ν' (f' x) = f (τ₀ x)` for a morphism `ν` and a homomorphism
`ν'`, and that for each point `y` of `A₀` with values in a local Noetherian ring that `f'` kills,
`s (f y)` is trivial if it is in the kernel of the pairing of `c`. Then `f` factors uniquely
through `f'`. -/
theorem existsUnique_comp_eq_of_isCoprime (f : A₀ ⟶ A) (f' : A₀ ⟶ A')
    [Flat (toOverHom f).left] [Surjective (toOverHom f).left] [Flat (toOverHom f').left]
    [Surjective (toOverHom f').left]
    (hA₀ : HasTrivialRigidifiedAutomorphisms A₀.toOver.hom η[A₀.toOver].left
      (η[A₀.toOver].w.trans Over.tensorUnit_hom))
    {c : LineBundleClass A.toOver.left} {c' : LineBundleClass A'.toOver.left}
    (hc : pullback (toOverHom f).left c = pullback (toOverHom f').left c') {s t : R}
    (hcop : IsCoprime s t)
    (hst : ∀ ⦃T : Over S⦄ (x z : T ⟶ A.toOver), pairing c (x ≫ (ρ t).asHom.hom.hom.hom) z =
      pairing c x (z ≫ (ρ s).asHom.hom.hom.hom))
    (hg : toOverHom f ≫ (ρ t).asHom.hom.hom.hom = τ₀ ≫ toOverHom f)
    {ν : A.toOver ⟶ A'.toOver} (hν : toOverHom f ≫ ν = τ₀ ≫ toOverHom f') {ν' : A' ⟶ A}
    (hν' : toOverHom f' ≫ toOverHom ν' = τ₀ ≫ toOverHom f)
    (hrig : ∀ (B : CommRingCat.{u}) [IsLocalRing B] [IsNoetherianRing B] (σ : Spec B ⟶ S)
      (y : Over.mk σ ⟶ A₀.toOver), y ≫ toOverHom f' = 1 →
      (y ≫ toOverHom f) ≫ (ρ s).asHom.hom.hom.hom ∈ pairingKernel c (Over.mk σ) →
      (y ≫ toOverHom f) ≫ (ρ s).asHom.hom.hom.hom = 1) :
    ∃! h : A' ⟶ A, f' ≫ h = f :=
  (existsUnique_comp_eq_iff_forall_isLocalRing_isNoetherianRing f' f).2 fun B _ _ σ y hy ↦
    comp_eq_one_of_comp_eq_one hA₀ hc hcop hst hg hν hν' hy (hrig B σ y hy)

/-- **Factoring isogenies with the same pullback of classes.** The case of
`existsUnique_comp_eq_of_isCoprime` where `f` and `f'` are isogenies. -/
theorem IsIsogeny.existsUnique_comp_eq_of_isCoprime {f : A₀ ⟶ A} {f' : A₀ ⟶ A'}
    (hf : IsIsogeny f) (hf' : IsIsogeny f')
    (hA₀ : HasTrivialRigidifiedAutomorphisms A₀.toOver.hom η[A₀.toOver].left
      (η[A₀.toOver].w.trans Over.tensorUnit_hom))
    {c : LineBundleClass A.toOver.left} {c' : LineBundleClass A'.toOver.left}
    (hc : pullback (toOverHom f).left c = pullback (toOverHom f').left c') {s t : R}
    (hcop : IsCoprime s t)
    (hst : ∀ ⦃T : Over S⦄ (x z : T ⟶ A.toOver), pairing c (x ≫ (ρ t).asHom.hom.hom.hom) z =
      pairing c x (z ≫ (ρ s).asHom.hom.hom.hom))
    (hg : toOverHom f ≫ (ρ t).asHom.hom.hom.hom = τ₀ ≫ toOverHom f)
    {ν : A.toOver ⟶ A'.toOver} (hν : toOverHom f ≫ ν = τ₀ ≫ toOverHom f') {ν' : A' ⟶ A}
    (hν' : toOverHom f' ≫ toOverHom ν' = τ₀ ≫ toOverHom f)
    (hrig : ∀ (B : CommRingCat.{u}) [IsLocalRing B] [IsNoetherianRing B] (σ : Spec B ⟶ S)
      (y : Over.mk σ ⟶ A₀.toOver), y ≫ toOverHom f' = 1 →
      (y ≫ toOverHom f) ≫ (ρ s).asHom.hom.hom.hom ∈ pairingKernel c (Over.mk σ) →
      (y ≫ toOverHom f) ≫ (ρ s).asHom.hom.hom.hom = 1) :
    ∃! h : A' ⟶ A, f' ≫ h = f := by
  have := hf.flat
  have := hf.surjective
  have := hf'.flat
  have := hf'.surjective
  exact AbelianScheme.existsUnique_comp_eq_of_isCoprime f f' hA₀ hc hcop hst hg hν hν' hrig

end TauCeti.AlgebraicGeometry.AbelianScheme
