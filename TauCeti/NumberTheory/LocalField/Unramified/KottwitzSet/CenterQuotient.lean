/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NewtonKernel
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Normal
import TauCeti.Algebra.AlgebraicGroup.Torus.Lifting
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# Basic classes and the quotient by the center

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension `E^{ur}`, and `G` an affine group of finite type over `E` with scheme-theoretic center
`Z(G)`. This file compares the basic classes in Kottwitz's set `B(G)` with the classes of the
quotient `G / Z(G)`, which is the adjoint group if `G` is reductive.

*Quotients by tori.* Let `f : G → G'` be a surjective (that is, faithfully flat) homomorphism whose
scheme-theoretic kernel is a torus. The first Galois cohomology of a torus over `Breve E` vanishes,
by a theorem of Steinberg in characteristic `0`, and of Borel and Springer in general. Therefore
`G(Breve E) → G'(Breve E)` is surjective, and so is `B(G) → B(G')`. Here `G` need not be of finite
type. If `G` is of finite type and geometrically connected and the torus is central, then the image
of the basic classes is the set of basic classes. If `G` is also geometrically reduced, then the
torus is always central, because it is normal.

*The adjoint class.* A class in `B(G)` is basic exactly when its image in `B(G / Z(G))` has trivial
Newton morphism. If `G / Z(G)` is smooth, for instance if `G` is smooth, then such an image comes
from a unique class in `H¹(Gal(E^{ur}/E), (G / Z(G))(E^{ur}))`, which we call the *adjoint class* of
the basic class. If in addition `Z(G)` is a torus, for instance if `G` is reductive and `Z(G)` is
smooth and connected, then every class in this Galois cohomology set is the adjoint class of a basic
class, and two basic classes have the same adjoint class exactly when they have representatives that
differ by an element of `Z(G)(Breve E)`. Smoothness of `Z(G)` matters in characteristic `p`, where
the center `μ_p` of `SL_p` is connected but not a torus.

The hypothesis on the center cannot be dropped: for a uniformizer `π` of `E`, the image of
`!![0, π; 1, 0]` in `PGL₂(Breve E)` represents a basic class of `PGL₂` that is not in the image of
`B(SL₂)`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.IsBasic.adjointClass`: the class in the unramified
  Galois cohomology of `G / Z(G)` attached to a basic class of `G`, if `G / Z(G)` is smooth.

## Main results

The names are in the namespace `TauCeti`.

* `torusCommHopfAlgProperty.mapDomain_breve_surjective`,
  `torusCommHopfAlgProperty.kottwitzSet_mapDomain_surjective`: if `G → G'` is surjective and its
  kernel is a torus, then `G(Breve E) → G'(Breve E)` and `B(G) → B(G')` are surjective.
* `torusCommHopfAlgProperty.kottwitzSet_mapDomain_mk_eq_mapDomain_mk_iff`: the fibres of
  `B(G) → B(G')`.
* `torusCommHopfAlgProperty.image_mapDomain_setOf_isBasic_of_isCentral`,
  `torusCommHopfAlgProperty.image_mapDomain_setOf_isBasic`: the image of the basic classes, for a
  central torus and for a geometrically reduced group.
* `MaxUnramifiedCompletion.KottwitzSet.isBasic_iff_mapDomain_centerQuotientι_mem_newtonKernel`: the
  characterization of basic classes by their image in `B(G / Z(G))`.
* `torusCommHopfAlgProperty.exists_isBasic_adjointClass_eq`: **if `Z(G)` is a torus and `G / Z(G)`
  is smooth, every class is the adjoint class of a basic class**.
* `torusCommHopfAlgProperty.adjointClass_eq_adjointClass_iff`: the basic classes with the same
  adjoint class, if `Z(G)` is a torus and `G / Z(G)` is smooth.
* `torusCommHopfAlgProperty.isBasic_centerQuotient_iff`: if `G` is geometrically connected and
  `Z(G)` is a torus, then the basic classes of `G / Z(G)` are the classes with trivial Newton
  morphism. If `G / Z(G)` is also smooth, these are the classes from Galois cohomology.

## References

* R. Kottwitz, *`B(G)` for all local and global fields*, arXiv:1401.5728, Proposition 10.4.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9, for perfect fields.
* A. Borel and T. A. Springer, *Rationality properties of linear algebraic groups II*, Tôhoku
  Math. J. 20 (1968), 443–497, §8.6, for general fields.
-/

public section

open AlgHom CategoryTheory TauCeti.CommHopfAlgCat TauCeti.MaxUnramifiedCompletion ValuativeRel
  WithConv

namespace TauCeti

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### Quotients by tori -/

section Torus

variable {G G' : _root_.CommHopfAlgCat.{u} E} {f : G' ⟶ G}
  [Algebra.FiniteType E (CommHopfAlgCat.quotient G (kernelHopfIdeal f))]
  (hT : torusCommHopfAlgProperty E (.of E (CommHopfAlgCat.quotient G (kernelHopfIdeal f))))
  (hf : Function.Injective f.hom)

include hT hf

/-- If `G → G'` is a surjective homomorphism of affine groups over `E` whose kernel is a torus, then
`G(Breve E) → G'(Breve E)` is surjective. -/
theorem torusCommHopfAlgProperty.mapDomain_breve_surjective :
    Function.Surjective (BialgHom.mapDomain (A := Breve E) f.hom) :=
  have := breveHenselianLocalRing E
  hT.mapDomain_surjective_of_isAlgClosed_residueField 𝒪[Breve E] hf

/-- **`B(G) → B(G')` is surjective for a quotient by a torus.** Here `G → G'` is a surjective
homomorphism of affine groups over `E` whose kernel is a torus. -/
theorem torusCommHopfAlgProperty.kottwitzSet_mapDomain_surjective :
    Function.Surjective
      (TwistedConjClasses.mapDomain _ f.hom : KottwitzSet E G → KottwitzSet E G') :=
  TwistedConjClasses.mapDomain_surjective (hT.mapDomain_breve_surjective hf)

/-- **The fibres of `B(G) → B(G')` for a quotient by a torus `T`.** The classes of `b` and `c` have
the same image exactly when `b` is `σ`-conjugate to `z * c` for an element `z` of `T(Breve E)`. -/
theorem torusCommHopfAlgProperty.kottwitzSet_mapDomain_mk_eq_mapDomain_mk_iff
    {b c : WithConv (G →ₐ[E] Breve E)} :
    TwistedConjClasses.mapDomain _ f.hom (.mk _ b : KottwitzSet E G) =
        TwistedConjClasses.mapDomain _ f.hom (.mk _ c : KottwitzSet E G) ↔
      ∃ z : WithConv (G →ₐ[E] Breve E), BialgHom.mapDomain f.hom z = 1 ∧
        (.mk _ b : KottwitzSet E G) = .mk _ (z * c) :=
  TwistedConjClasses.mapDomain_mk_eq_mapDomain_mk_iff (hT.mapDomain_breve_surjective hf)

end Torus

variable {G : FiniteTypeCommHopfAlgCat.{u, u} E}

/-- **Basic classes lift along a quotient by a central torus.** Let `G` be geometrically connected
and of finite type, and let `G → G'` be a surjective homomorphism whose kernel is a central torus.
The image in `B(G')` of the set of basic classes of `G` is the set of basic classes of `G'`. -/
theorem torusCommHopfAlgProperty.image_mapDomain_setOf_isBasic_of_isCentral
    {G' : _root_.CommHopfAlgCat.{u} E} {f : G' ⟶ G.obj}
    (hT : torusCommHopfAlgProperty E (.quotient G (kernelHopfIdeal f)))
    (hf : Function.Injective f.hom) (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    (hc : (kernelHopfIdeal f).IsCentral) :
    TwistedConjClasses.mapDomain _ f.hom '' {x : KottwitzSet E G | x.IsBasic} =
      {x : KottwitzSet E G' | x.IsBasic} := by
  refine Eq.trans (congrArg _ (Set.ext fun x ↦ ?_)) <|
    Set.image_preimage_eq _ (hT.kottwitzSet_mapDomain_surjective hf)
  exact (KottwitzSet.isBasic_mapDomain_iff hG hf hc).symm

/-- **Basic classes lift along a quotient by a torus.** Let `G` be geometrically connected,
geometrically reduced and of finite type, and let `G → G'` be a surjective homomorphism whose kernel
is a torus. The image in `B(G')` of the set of basic classes of `G` is the set of basic classes of
`G'`. The torus is central, because it is normal and `G` is connected and reduced
(`TauCeti.HopfIdeal.IsNormal.isCentral_of_multiplicativeType`). -/
theorem torusCommHopfAlgProperty.image_mapDomain_setOf_isBasic [Algebra.IsGeometricallyReduced E G]
    {G' : _root_.CommHopfAlgCat.{u} E} {f : G' ⟶ G.obj}
    (hT : torusCommHopfAlgProperty E (.quotient G (kernelHopfIdeal f)))
    (hf : Function.Injective f.hom) (hG : geometricallyConnectedCommHopfAlgProperty E G.obj) :
    TwistedConjClasses.mapDomain _ f.hom '' {x : KottwitzSet E G | x.IsBasic} =
      {x : KottwitzSet E G' | x.IsBasic} :=
  hT.image_mapDomain_setOf_isBasic_of_isCentral hf hG <|
    HopfIdeal.IsNormal.isCentral_of_multiplicativeType (isNormal_kernelHopfIdeal f) hG
      (hT.multiplicativeType E _)

/-! ### The adjoint class of a basic class -/

namespace MaxUnramifiedCompletion.KottwitzSet

/-- **A class in `B(G)` is basic exactly when its image in `B(G / Z(G))` has trivial Newton
morphism.** The group `G` need not be connected or smooth. -/
theorem isBasic_iff_mapDomain_centerQuotientι_mem_newtonKernel {x : KottwitzSet E G} :
    x.IsBasic ↔
      TwistedConjClasses.mapDomain _ G.centerQuotientι.hom x ∈ newtonKernel E G.centerQuotient :=
  isBasic_iff_mapDomain_mem_newtonKernel G.kernelHopfIdeal_centerQuotientι_eq

variable [Algebra.Smooth E G.centerQuotient]

/-- **The adjoint class of a basic class.** Let `G` be an affine group of finite type over `E` such
that `G / Z(G)` is smooth, for instance a smooth group, and let `x` be a basic class in `B(G)`. The
image of `x` in `B(G / Z(G))` has trivial Newton morphism, so it is the image of a unique class in
`H¹(Gal(E^{ur}/E), (G / Z(G))(E^{ur}))`. -/
noncomputable def IsBasic.adjointClass {x : KottwitzSet E G} (hx : x.IsBasic) :
    NonabelianH1 Gal(Unramified E/E) (GaloisPoints E G.centerQuotient (Unramified E)) :=
  (nonabelianH1EquivNewtonKernel E G.centerQuotient).symm
    ⟨_, isBasic_iff_mapDomain_centerQuotientι_mem_newtonKernel.1 hx⟩

/-- The defining property of the adjoint class of `x`: its image in `B(G / Z(G))` is the image of
`x`. -/
@[simp]
theorem IsBasic.nonabelianH1ToKottwitzSet_adjointClass {x : KottwitzSet E G} (hx : x.IsBasic) :
    nonabelianH1ToKottwitzSet E G.centerQuotient hx.adjointClass =
      TwistedConjClasses.mapDomain _ G.centerQuotientι.hom x :=
  nonabelianH1ToKottwitzSet_nonabelianH1EquivNewtonKernel_symm (H := G.centerQuotient) _

/-- The adjoint class of `x` is the only class with the same image in `B(G / Z(G))` as `x`. -/
theorem IsBasic.adjointClass_eq_iff {x : KottwitzSet E G} (hx : x.IsBasic)
    {y : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E G.centerQuotient (Unramified E))} :
    hx.adjointClass = y ↔ TwistedConjClasses.mapDomain _ G.centerQuotientι.hom x =
      nonabelianH1ToKottwitzSet E G.centerQuotient y := by
  rw [← hx.nonabelianH1ToKottwitzSet_adjointClass,
    (nonabelianH1ToKottwitzSet_injective E G.centerQuotient).eq_iff]

variable (G) in
/-- The adjoint class of the class of `1` is the base point. -/
@[simp]
theorem adjointClass_isBasic_mk_one : (isBasic_mk_one E G).adjointClass = 1 := by
  rw [IsBasic.adjointClass_eq_iff, TwistedConjClasses.mapDomain_mk, map_one,
    nonabelianH1ToKottwitzSet_one]

end MaxUnramifiedCompletion.KottwitzSet

/-! ### Groups whose center is a torus -/

section Center

variable (hZ : torusCommHopfAlgProperty E (.quotient G (centerDefiningIdeal G.obj)))

include hZ

/-- **Every class in the unramified cohomology of `G / Z(G)` is the adjoint class of a basic
class**, if `G / Z(G)` is smooth and the scheme-theoretic center `Z(G)` is a torus, for instance if
`G` is reductive and `Z(G)` is smooth and connected. -/
theorem torusCommHopfAlgProperty.exists_isBasic_adjointClass_eq
    [Algebra.Smooth E G.centerQuotient]
    (y : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E G.centerQuotient (Unramified E))) :
    ∃ (x : KottwitzSet E G) (hx : KottwitzSet.IsBasic x), hx.adjointClass = y := by
  rw [← G.kernelHopfIdeal_centerQuotientι_eq] at hZ
  obtain ⟨x, hx⟩ := hZ.kottwitzSet_mapDomain_surjective G.faithfullyFlat_centerQuotientι.injective
    (nonabelianH1ToKottwitzSet E G.centerQuotient y)
  have hb : KottwitzSet.IsBasic x :=
    KottwitzSet.isBasic_iff_mapDomain_centerQuotientι_mem_newtonKernel.2
      (hx ▸ nonabelianH1ToKottwitzSet_mem_newtonKernel y)
  exact ⟨x, hb, hb.adjointClass_eq_iff.2 hx⟩

/-- **The basic classes with a given adjoint class**, for a group `G` whose scheme-theoretic
center `Z(G)` is a torus and whose center quotient is smooth. The basic classes of `b` and `c` have
the same adjoint class exactly when `b` is `σ`-conjugate to `z * c` for an element `z` of
`Z(G)(Breve E)`. -/
theorem torusCommHopfAlgProperty.adjointClass_eq_adjointClass_iff
    [Algebra.Smooth E G.centerQuotient]
    {b c : WithConv (G →ₐ[E] Breve E)} (hb : KottwitzSet.IsBasic (.mk _ b : KottwitzSet E G))
    (hc : KottwitzSet.IsBasic (.mk _ c : KottwitzSet E G)) :
    hb.adjointClass = hc.adjointClass ↔ ∃ z : WithConv (G →ₐ[E] Breve E),
      HopfAlgebra.IsCentralPoint z ∧ (.mk _ b : KottwitzSet E G) = .mk _ (z * c) := by
  rw [← G.kernelHopfIdeal_centerQuotientι_eq] at hZ
  rw [hb.adjointClass_eq_iff, hc.nonabelianH1ToKottwitzSet_adjointClass,
    hZ.kottwitzSet_mapDomain_mk_eq_mapDomain_mk_iff G.faithfullyFlat_centerQuotientι.injective]
  simp only [G.mapDomain_centerQuotientι_eq_one_iff]

/-- **The basic classes of `G / Z(G)`**, for a geometrically connected group `G` whose center is a
torus. They are the classes with trivial Newton morphism, although no finiteness of the center of
`G / Z(G)` is assumed. If `G / Z(G)` is smooth, these are the classes from Galois cohomology, by
`MaxUnramifiedCompletion.range_nonabelianH1ToKottwitzSet`. -/
theorem torusCommHopfAlgProperty.isBasic_centerQuotient_iff
    (hG : geometricallyConnectedCommHopfAlgProperty E G.obj) {y : KottwitzSet E G.centerQuotient} :
    y.IsBasic ↔ y ∈ KottwitzSet.newtonKernel E G.centerQuotient := by
  rw [← G.kernelHopfIdeal_centerQuotientι_eq] at hZ
  have hinj := G.faithfullyFlat_centerQuotientι.injective
  obtain ⟨x, rfl⟩ := hZ.kottwitzSet_mapDomain_surjective hinj y
  exact (KottwitzSet.isBasic_mapDomain_iff hG hinj
    G.isCentral_kernelHopfIdeal_centerQuotientι).trans
    KottwitzSet.isBasic_iff_mapDomain_centerQuotientι_mem_newtonKernel

end Center

end TauCeti
