/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Quotient
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Multiplier

/-!
# Isogenies with the same multiplier

Let `f : A₀ ⟶ A` and `f' : A₀ ⟶ A'` be isogenies of abelian schemes along which line bundle
classes `c` on `A` and `c'` on `A'` have the same pullback. If a ring `R` acts on `A₀` and `A`,
`s, t ∈ R` are coprime and adjoint for the pairing of `c`, and `t • f` factors through `f'` and
`t • f'` through `f`, then `f` factors through `f'`, provided that rigidity holds for the points
`s • f y` with `y` killed by `f'`.

## Main results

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

variable {S : Scheme.{u}} {A₀ A A' : AbelianScheme S} [IsCommMonObj A₀.toOver]
  [IsCommMonObj A.toOver] {R : Type v} [CommRing R] {ρ₀ : R →+* End (CommGrp.mk A₀.toOver)}
  {ρ : R →+* End (CommGrp.mk A.toOver)}

/-- **Isogenies with the same multiplier.** Let `f : A₀ ⟶ A` and `f' : A₀ ⟶ A'` be isogenies of
abelian schemes along which classes `c` on `A` and `c'` on `A'` have the same pullback, where
rigidified line bundles for `A₀` have trivial automorphisms. Let `R` act on `A₀` and `A`, and let
`s, t ∈ R` be coprime with `⟨t x, z⟩_c = ⟨x, s z⟩_c` and `f (t x) = t (f x)`. Suppose that
`ν (f x) = f' (t x)` and `ν' (f' x) = f (t x)` for a morphism `ν` and a homomorphism `ν'`, and that
for each point `y` of `A₀` with values in a local ring that `f'` kills, `s (f y)` is trivial if it
is in the kernel of the pairing of `c`. Then `f` factors uniquely through `f'`. -/
theorem IsIsogeny.existsUnique_comp_eq_of_isCoprime {f : A₀ ⟶ A} {f' : A₀ ⟶ A'}
    (hf : IsIsogeny f) (hf' : IsIsogeny f')
    (hA₀ : HasTrivialRigidifiedAutomorphisms A₀.toOver.hom η[A₀.toOver].left
      (η[A₀.toOver].w.trans Over.tensorUnit_hom))
    {c : LineBundleClass A.toOver.left} {c' : LineBundleClass A'.toOver.left}
    (hc : pullback (toOverHom f).left c = pullback (toOverHom f').left c') {s t : R}
    (hcop : IsCoprime s t)
    (hst : ∀ ⦃T : Over S⦄ (x z : T ⟶ A.toOver), pairing c (x ≫ (ρ t).asHom.hom.hom.hom) z =
      pairing c x (z ≫ (ρ s).asHom.hom.hom.hom))
    (hg : toOverHom f ≫ (ρ t).asHom.hom.hom.hom = (ρ₀ t).asHom.hom.hom.hom ≫ toOverHom f)
    {ν : A.toOver ⟶ A'.toOver}
    (hν : toOverHom f ≫ ν = (ρ₀ t).asHom.hom.hom.hom ≫ toOverHom f') {ν' : A' ⟶ A}
    (hν' : toOverHom f' ≫ toOverHom ν' = (ρ₀ t).asHom.hom.hom.hom ≫ toOverHom f)
    (hrig : ∀ (B : CommRingCat.{u}) [IsLocalRing B] (σ : Spec B ⟶ S)
      (y : Over.mk σ ⟶ A₀.toOver), y ≫ toOverHom f' = 1 →
      (y ≫ toOverHom f) ≫ (ρ s).asHom.hom.hom.hom ∈ pairingKernel c (Over.mk σ) →
      (y ≫ toOverHom f) ≫ (ρ s).asHom.hom.hom.hom = 1) :
    ∃! h : A' ⟶ A, f' ≫ h = f := by
  have := hf.flat
  have := hf.surjective
  exact (hf'.existsUnique_comp_eq_iff_forall_isLocalRing f).2 fun B _ σ y hy ↦
    comp_eq_one_of_comp_eq_one hA₀ hc hcop hst hg hν hν' hy (hrig B σ y hy)

end TauCeti.AlgebraicGeometry.AbelianScheme
