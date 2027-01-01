/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational

/-!
# Basic classes and tori which are anisotropic modulo the center

Let `E` be a nonarchimedean local field, and let `T → G` be a homomorphism of affine groups over
`E`, with `T` commutative of finite type. This file proves that the image of `B(T) → B(G)` consists
of basic classes if and only if `T → G` is anisotropic modulo the center, that is, if and only if
every cocharacter of `T` over `E` is central in `G` (`BialgHom.IsAnisotropicModCenter`). For the
inclusion of a maximal torus of a reductive group, this characterizes the elliptic tori.

If `T → G` is anisotropic modulo the center, then a class of `B(T)` is basic since `T` is
commutative, so it has a representative `ν : D → T` over `E`, and the composite `D → T → G` is
central. Conversely, a cocharacter `l` of `T` over `E` is a representative of the class of `l(ϖ)`
in `B(T)`, for a uniformizer `ϖ` of `E`; if the image of this class is basic, then `l` is central in
`G`. For instance, for the diagonal torus `T` of `GL₂` the image of `B(T)` contains classes which
are not basic, by `isBasic_mk_diagonal_zpow_iff`.

## Main results

All names are in the namespace `TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

* `IsBasic.mapDomain_of_isAnisotropicModCenter`: a homomorphism `T → G` which is anisotropic modulo
  the center preserves basic classes. Here `T` need not be commutative.
* `isAnisotropicModCenter_of_forall_isBasic_mapDomain`: if the image of `B(T)` consists of basic
  classes, then `T → G` is anisotropic modulo the center. Here `T` need not be commutative or of
  finite type.
* `forall_isBasic_mapDomain_iff_isAnisotropicModCenter`: the equivalence for commutative `T` of
  finite type.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985),
  Proposition 5.3.
* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Lemma 1.1.8.
-/

public section

open ValuativeRel

namespace TauCeti.MaxUnramifiedCompletion.KottwitzSet

variable {E H H' : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H'] [HopfAlgebra E H']

/-- **Homomorphisms which are anisotropic modulo the center preserve basic classes.** Let `T` be an
affine group of finite type over `E`, and let `T → G` be a homomorphism for which every cocharacter
of `T` over `E` becomes central in `G`. Then the image in `B(G)` of a basic class of `B(T)` is
basic. In contrast to `IsBasic.mapDomain`, the homomorphism need not be dominant. -/
theorem IsBasic.mapDomain_of_isAnisotropicModCenter [CommRing H] [HopfAlgebra E H]
    [Algebra.FiniteType E H] {x : KottwitzSet E H} (hx : x.IsBasic) {φ : H' →ₐc[E] H}
    (hφ : φ.IsAnisotropicModCenter) :
    IsBasic (AlgHom.TwistedConjClasses.mapDomain _ φ x : KottwitzSet E H') := by
  obtain ⟨ν, hν, -⟩ := isBasic_iff_exists_isNewtonRepresentative_isCentralPoint.1 hx
  exact (hν.mapDomain φ).isBasic_iff.2 (hφ.isCentralPoint_comp ν)

/-- **If the image of `B(T)` in `B(G)` consists of basic classes, then `T → G` is anisotropic modulo
the center.** The group `T` need not be commutative or of finite type. -/
theorem isAnisotropicModCenter_of_forall_isBasic_mapDomain [Semiring H] [HopfAlgebra E H]
    {φ : H' →ₐc[E] H} (h : ∀ x : KottwitzSet E H,
      IsBasic (AlgHom.TwistedConjClasses.mapDomain _ φ x : KottwitzSet E H')) :
    φ.IsAnisotropicModCenter := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : (Breve E)ˣ, (ϖ : Breve E) = algebraMap E (Breve E) π :=
    ⟨.mk0 _ hπ.algebraMap_breve_ne_zero, rfl⟩
  refine BialgHom.isAnisotropicModCenter_iff.2 fun l ↦ ?_
  -- the class of `l(ϖ)` has the representative `l`
  have hl := ((isNewtonRepresentative_mk_pointsHom hπ hϖ l).mapDomain φ).isBasic_iff.1 (h _)
  rw [BialgHom.comp_assoc] at hl
  exact (SlopeProtorus.isCentralPoint_character_comp_iff _ one_ne_zero).1 hl

/-- **The image of `B(T)` consists of basic classes exactly for tori which are anisotropic modulo
the center.** Let `T → G` be a homomorphism of affine groups over `E`, with `T` commutative of
finite type. All classes in the image of `B(T) → B(G)` are basic if and only if every cocharacter of
`T` over `E` is central in `G`. -/
theorem forall_isBasic_mapDomain_iff_isAnisotropicModCenter [CommRing H] [HopfAlgebra E H]
    [Coalgebra.IsCocomm E H] [Algebra.FiniteType E H] {φ : H' →ₐc[E] H} :
    (∀ x : KottwitzSet E H,
      IsBasic (AlgHom.TwistedConjClasses.mapDomain _ φ x : KottwitzSet E H')) ↔
      φ.IsAnisotropicModCenter :=
  ⟨isAnisotropicModCenter_of_forall_isBasic_mapDomain,
    fun hφ x ↦ (isBasic_of_isCocomm x).mapDomain_of_isAnisotropicModCenter hφ⟩

end TauCeti.MaxUnramifiedCompletion.KottwitzSet
