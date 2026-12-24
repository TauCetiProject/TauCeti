/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.FpqcDescent
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Torsion

/-!
# Points killed by one of two homomorphisms with the same multiplier

Let `R` act on commutative group schemes `G₀` and `G` over `S`, let `g : G₀ ⟶ G` be an `R`-linear
fpqc cover and `g' : G₀ ⟶ G'` a homomorphism, and let `c`, `c'` be line bundle classes on `G`, `G'`
with the same pullback to `G₀`. Suppose that `t ∈ R` is adjoint to `s ∈ R` for the pairing of `c`,
and that `t • g'` factors through `g`. If a point `y` of `G₀` is killed by `g'`, then
`s • g y` is in the kernel of the pairing of `c`. If `s` and `t` are coprime, this gives a criterion
for `g` to kill the kernel of `g'`.

## References

* Adapted from `New.Variety.comp_pow_smul_eq_zero_of_comp_eq_zero` and
  `New.Variety.exists_factor_of_conj_pow_smul_factors` in
  `src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  which descends from https://github.com/lsernau/grh-lean. They are stated there for objects of a
  theta family, `s` and `t` powers of `β - b` and its conjugate.
-/

public section

open CategoryTheory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

universe u v

variable {S : Scheme.{u}} {G₀ G G' : Over S} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj G]
  [IsCommMonObj G] [GrpObj G'] {R : Type v} [CommRing R] {ρ₀ : R →+* End (CommGrp.mk G₀)}
  {ρ : R →+* End (CommGrp.mk G)} {g : G₀ ⟶ G} [IsMonHom g] [IsFpqcCover g.left] {g' : G₀ ⟶ G'}
  [IsMonHom g'] {c : LineBundleClass G.left} {c' : LineBundleClass G'.left} {s t : R}

/-- Let `g : G₀ ⟶ G` and `g' : G₀ ⟶ G'` be homomorphisms of group schemes along which classes `c`
and `c'` have the same pullback, where `g` is an fpqc cover, and rigidified line bundles for `G₀`
have trivial automorphisms. Let `R` act on `G₀` and `G`, and let `s`, `t ∈ R` with
`⟨t x, z⟩_c = ⟨x, s z⟩_c` and `g (t x) = t (g x)`. If `ν (g x) = g' (t x)` for a morphism
`ν : G ⟶ G'`, then `s (g y)` is in the kernel of the pairing of `c` for every point `y` of `G₀` that
is killed by `g'`. -/
theorem comp_mem_pairingKernel_of_comp_eq_one
    (hG₀ : HasTrivialRigidifiedAutomorphisms G₀.hom η[G₀].left
      (η[G₀].w.trans Over.tensorUnit_hom))
    (hc : pullback g.left c = pullback g'.left c')
    (hst : ∀ ⦃T : Over S⦄ (x z : T ⟶ G), pairing c (x ≫ (ρ t).asHom.hom.hom.hom) z =
      pairing c x (z ≫ (ρ s).asHom.hom.hom.hom))
    (hg : g ≫ (ρ t).asHom.hom.hom.hom = (ρ₀ t).asHom.hom.hom.hom ≫ g)
    {ν : G ⟶ G'} (hν : g ≫ ν = (ρ₀ t).asHom.hom.hom.hom ≫ g') {T : Over S} {y : T ⟶ G₀}
    (hy : y ≫ g' = (1 : T ⟶ G')) : (y ≫ g) ≫ (ρ s).asHom.hom.hom.hom ∈ pairingKernel c T := by
  refine mem_pairingKernel_iff_forall.2 fun T' p z ↦ ?_
  -- Move `s` across the pairing, and then pass from `c` to `c'`, where `y` becomes trivial.
  have h := pairing_comp_eq_of_pullback_eq hG₀ g g' hc g hg hν z (p ≫ y)
  rw [hst, Category.assoc p y g', hy, MonObj.comp_one, pairing_one_right] at h
  rw [pairing_comm]
  simpa only [Category.assoc] using h

/-- Let `g : G₀ ⟶ G` and `g' : G₀ ⟶ G'` be homomorphisms of group schemes along which classes `c`
and `c'` have the same pullback, where `g` is an fpqc cover, and rigidified line bundles for `G₀`
have trivial automorphisms. Let `R` act on `G₀` and `G`, and let `s`, `t ∈ R` be coprime with
`⟨t x, z⟩_c = ⟨x, s z⟩_c` and `g (t x) = t (g x)`. Suppose that `ν (g x) = g' (t x)` and
`ν' (g' x) = g (t x)` for a morphism `ν : G ⟶ G'` and a homomorphism `ν' : G' ⟶ G`. Then `g` kills
every point `y` that `g'` kills, if `s (g y)` is trivial whenever it is in the kernel of the pairing
of `c`. -/
theorem comp_eq_one_of_comp_eq_one
    (hG₀ : HasTrivialRigidifiedAutomorphisms G₀.hom η[G₀].left
      (η[G₀].w.trans Over.tensorUnit_hom))
    (hc : pullback g.left c = pullback g'.left c') (hcop : IsCoprime s t)
    (hst : ∀ ⦃T : Over S⦄ (x z : T ⟶ G), pairing c (x ≫ (ρ t).asHom.hom.hom.hom) z =
      pairing c x (z ≫ (ρ s).asHom.hom.hom.hom))
    (hg : g ≫ (ρ t).asHom.hom.hom.hom = (ρ₀ t).asHom.hom.hom.hom ≫ g)
    {ν : G ⟶ G'} (hν : g ≫ ν = (ρ₀ t).asHom.hom.hom.hom ≫ g')
    {ν' : G' ⟶ G} [IsMonHom ν'] (hν' : g' ≫ ν' = (ρ₀ t).asHom.hom.hom.hom ≫ g) {T : Over S}
    {y : T ⟶ G₀} (hy : y ≫ g' = (1 : T ⟶ G'))
    (hrig : (y ≫ g) ≫ (ρ s).asHom.hom.hom.hom ∈ pairingKernel c T →
      (y ≫ g) ≫ (ρ s).asHom.hom.hom.hom = 1) : y ≫ g = 1 := by
  have hs : s ∈ ρ.torsionOf (y ≫ g) :=
    (RingHom.mem_torsionOf_iff ρ _ s).2
      (hrig (comp_mem_pairingKernel_of_comp_eq_one hG₀ hc hst hg hν hy))
  have ht : t ∈ ρ.torsionOf (y ≫ g) := by
    rw [RingHom.mem_torsionOf_iff, Category.assoc, hg, ← hν', ← Category.assoc, hy,
      MonObj.one_comp]
  -- The annihilator of `g y` contains the coprime elements `s` and `t`.
  obtain ⟨a, b, hab⟩ := hcop
  have h : (1 : R) ∈ ρ.torsionOf (y ≫ g) :=
    hab ▸ add_mem (Ideal.mul_mem_left _ a hs) (Ideal.mul_mem_left _ b ht)
  rw [RingHom.mem_torsionOf_iff, map_one] at h
  simpa using h

end TauCeti.AlgebraicGeometry.LineBundleClass
