/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.UnipotentDetection

/-!
# Exceptional classes ramify at protected places

Let `p` be an odd prime, `G` a topological group (for instance the absolute Galois group `G_F` of a
number field) and `ρ : G →* GL₂(k)` a representation whose image is conjugate to `SL(2, 𝔽_p)`. For
`p = 5` the group `H¹(SL(2, 𝔽₅), ad⁰)` is one-dimensional, and its inflation to `G` is a class of
`H¹(G, ad⁰ ρ)` that vanishes on the kernel of `ρ`. It is locally trivial at every place where `ρ` is
unramified and the image of a Frobenius has order prime to five, so Taylor–Wiles places cannot
remove it from a dual Selmer group. A *protected* place does.

Let `K` be a nonarchimedean local field and `φ : G_K → G` a continuous homomorphism, for instance
the map `TauCeti.absoluteGaloisGroupMap` from the absolute Galois group of the completion `F_v` at a
finite place `v` to `G_F` along an embedding of separable closures. Suppose that `ρ ∘ φ` is
protected (`MonoidHom.IsProtectedAt`): inertia has nontrivial image consisting of unipotent
matrices. Let `χ` be an abelian character of `G`, for instance the cyclotomic character modulo
`p ^ N`, so that `ker ρ ∩ ker χ` is the absolute Galois group of `L(μ_{p ^ N})` for `L` the field
cut out by `ρ`. Then a class of `H¹(G, ad⁰ ρ)` that vanishes on `ker ρ ∩ ker χ` and whose
pullback along `φ` is unramified is zero
(`MonoidHom.IsProtectedAt.eq_zero_of_explicitRes1_eq_zero_of_explicitMap1_mem_unramifiedH1`).

The pullback along `φ` is unramified exactly when the class vanishes on the image under `φ` of the
inertia subgroup (`ContinuousMonoidHom.explicitMap1_mem_unramifiedH1_iff`), and on that image `ρ`
is nontrivial and unipotent. So this is the detection theorem
`TauCeti.ContCohomology.eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_range_mapGL`,
read at a protected place.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemma 3.3.
-/

public section

open Matrix TauCeti TauCeti.ContCohomology
open scoped MatrixGroups

namespace MonoidHom.IsProtectedAt

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {k : Type u} [CommRing k]
  {ρ : G →* GL (Fin 2) k}
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {φ : AbsoluteGaloisGroup K →ₜ* G}

/-- **Exceptional classes ramify at protected places.** Let `p` be an odd prime and
`ρ : G →* GL₂(k)` a representation whose image is conjugate to `SL(2, 𝔽_p)` after an injective
change of coefficients `f : k →+* A` to an `𝔽_p`-algebra. Let `φ : G_K → G` be a continuous
homomorphism from the absolute Galois group of a nonarchimedean local field, such that `ρ ∘ φ` is
protected. Let `M` be a topological `G`-module identified with `ad⁰ ρ` by an equivariant additive
isomorphism `ψ`, let `χ` be an abelian character of `G`, and let `g : M → N` be a continuous
bijection onto a `G_K`-module, compatible with `φ`. Then a class of `H¹(G, M)` that restricts to
zero on `ker ρ ∩ ker χ` and whose pullback along `(φ, g)` is unramified is zero. -/
theorem eq_zero_of_explicitRes1_eq_zero_of_explicitMap1_mem_unramifiedH1
    (h : (ρ.comp ((φ : AbsoluteGaloisGroup K →* G).comp
      (absoluteGaloisGroupRestrictEquiv K).toMonoidHom)).IsProtectedAt (inertiaSubgroup K))
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    {f : k →+* A} (hf : Function.Injective f) (Q : GL (Fin 2) A)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL A : SL(2, ZMod p) →* GL (Fin 2) A).range)
    {M : Type v} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]
    (ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hψ : ∀ (σ : G) (m : M), ψ (σ • m) = adZeroRepresentation ρ σ (ψ m))
    {C : Type*} [Group C] [IsMulCommutative C] (χ : G →* C)
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup K) N] [ContinuousSMul (AbsoluteGaloisGroup K) N]
    {g : M →+ N} (hg : Function.Bijective g) (hgc : Continuous g)
    (hequiv : ∀ (σ : AbsoluteGaloisGroup K) (m : M), g (φ σ • m) = σ • g m)
    {x : H1 G M} (hx : explicitRes1 G M (ρ.ker ⊓ χ.ker) x = 0)
    (hxv : explicitMap1 G M (AbsoluteGaloisGroup K) N φ g hgc hequiv x ∈ unramifiedH1 K N) :
    x = 0 := by
  -- Protection of `ρ ∘ φ` is protection of `ρ` on the image `φ(I_K)` of inertia.
  rw [isProtectedAt_comp_iff, ← Subgroup.map_map, ← separableClosureInertiaSubgroup_def] at h
  exact eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_range_mapGL hp2 ρ hf Q hρ ψ hψ χ
    (by rw [Ne, Subgroup.map_eq_bot_iff]; exact h.not_le_ker) h.isNilpotent_sub_one hx
    ((φ.explicitMap1_mem_unramifiedH1_iff hg hgc hequiv).1 hxv)

end MonoidHom.IsProtectedAt
