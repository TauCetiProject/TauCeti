/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Kummer
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.RingTheory.LaurentSeries.PowerClass
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.CentralExtension
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.Reductive.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.Torus.GaloisCohomology
import TauCeti.RingTheory.LaurentSeries.Puiseux.CohomologicalDimension
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.PowerSeries.ResidueField

/-!
# Galois cohomology of affine groups over `K⸨X⸩`

Let `K` be an algebraically closed field. This file computes some Galois cohomology sets of affine
groups over `K⸨X⸩`.

For `n` nonzero in `K`, Kummer theory identifies `H¹(K⸨X⸩, μₙ)` with the `n`-th power classes of
`K⸨X⸩`, and the order identifies these with `ℤ/n`. So the group is cyclic, and the Kummer class of
`X` is a generator. This only uses that every element of `K` is an `n`-th power, so it also holds
for `K` separably closed.

If `K` has characteristic zero, the absolute Galois group of `K⸨X⸩` has cohomological dimension one.
So `H²(K⸨X⸩, N)` is trivial for every finite commutative `N`, for instance for `μₙ`, and triviality
of `H¹` passes along central isogenies `G → Q` with `G` of finite type. For example
`H¹(K⸨X⸩, PGLₙ)` is trivial. As tori have trivial `H¹` too, `H¹(K⸨X⸩, G)` is trivial for a reductive
group `G` as soon as it is trivial for some central cover of the derived subgroup of `G`.

In coordinate Hopf algebras arrows reverse: a homomorphism `G → Q` is a morphism `f : Q ⟶ G`.

## Main definitions

* `TauCeti.LaurentSeries.galoisH1RootsOfUnityEquiv`: the isomorphism `H¹(K⸨X⸩, μₙ) ≃* ℤ/n`.

## Main results

* `TauCeti.torusCommHopfAlgProperty.subsingleton_galoisH1_laurentSeries`: `H¹(K⸨X⸩, T)` is trivial
  for every torus `T`.
* `TauCeti.LaurentSeries.subsingleton_H2_of_moduleFinite`: `H²(K⸨X⸩, N)` is trivial for every finite
  commutative group scheme `N`.
* `TauCeti.CommHopfAlgCat.IsCentralIsogeny.subsingleton_galoisH1_laurentSeries`: triviality of `H¹`
  passes along a central isogeny `G → Q` over `K⸨X⸩` if the Galois action on the points of `G` over
  a separable closure is continuous, for instance if `G` is of finite type.
* `TauCeti.ProjectiveGeneralLinear.subsingleton_galoisH1_laurentSeries`: `H¹(K⸨X⸩, PGLₙ)` is
  trivial.
* `TauCeti.reductiveCommHopfAlgProperty.subsingleton_galoisH1_laurentSeries`: a reductive group over
  `K⸨X⸩` has trivial `H¹` if a central cover of its derived subgroup does.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9 and §10.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.3.3 and III.2.
-/

public section

open CategoryTheory
open scoped LaurentSeries PowerSeries

namespace TauCeti

universe u

section Kummer

open GaloisPoints

variable {K : Type*} [Field K] {n : ℕ} (hpow : Function.Surjective fun a : K ↦ a ^ n)
  (hn : (n : K) ≠ 0)

namespace LaurentSeries

/-- **`H¹(K⸨X⸩, μₙ)` is `ℤ/n`** if `n` is nonzero in `K` and every element of `K` is an `n`-th
power: the class of the Kummer cocycle `σ ↦ σ(α)/α` with `αⁿ = a` goes to the order of `a` modulo
`n`. For `K` separably closed the hypothesis on `n`-th powers is `IsSepClosed.exists_pow_nat_eq`. -/
noncomputable def galoisH1RootsOfUnityEquiv :
    GaloisH1 K⸨X⸩ (MonoidAlgebra K⸨X⸩ (Multiplicative (ZMod n))) ≃* Multiplicative (ZMod n) :=
  (absoluteKummerEquiv K⸨X⸩ n (by simpa using (algebraMap K K⸨X⸩).injective.ne hn)).symm.trans
    (powerClassEquivZMod hpow hn)

/-- The isomorphism `galoisH1RootsOfUnityEquiv` sends the Kummer class of a unit of `K⸨X⸩` to its
order modulo `n`. -/
@[simp]
theorem galoisH1RootsOfUnityEquiv_absoluteKummerEquiv_mk (a : K⸨X⸩ˣ) :
    galoisH1RootsOfUnityEquiv hpow hn (absoluteKummerEquiv K⸨X⸩ n
        (by simpa using (algebraMap K K⸨X⸩).injective.ne hn) (QuotientGroup.mk a)) =
      .ofAdd ((a : K⸨X⸩).order : ZMod n) := by
  rw [galoisH1RootsOfUnityEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    powerClassEquivZMod_mk]

/-- The class of `m` modulo `n` corresponds to the Kummer class of `X ^ m`. In particular the Kummer
class of `X` generates `H¹(K⸨X⸩, μₙ)`. -/
@[simp]
theorem galoisH1RootsOfUnityEquiv_symm_ofAdd_intCast (m : ℤ) :
    (galoisH1RootsOfUnityEquiv hpow hn).symm (.ofAdd (m : ZMod n)) =
      absoluteKummerEquiv K⸨X⸩ n (by simpa using (algebraMap K K⸨X⸩).injective.ne hn)
        (QuotientGroup.mk (unitX ^ m)) := by
  rw [galoisH1RootsOfUnityEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    powerClassEquivZMod_symm_ofAdd_intCast]

/-- The isomorphism `galoisH1RootsOfUnityEquiv` sends the class of the Kummer cocycle `σ ↦ σ(α)/α`,
with `αⁿ = a`, to the order of `a` modulo `n`. -/
@[simp]
theorem galoisH1RootsOfUnityEquiv_mk_kummerCocycle {α : (SeparableClosure K⸨X⸩)ˣ} {a : K⸨X⸩ˣ}
    (hα : α ^ n = Units.map (algebraMap K⸨X⸩ (SeparableClosure K⸨X⸩)).toMonoidHom a) :
    galoisH1RootsOfUnityEquiv hpow hn
        (.mk (kummerCocycle hα fun _ ↦ Algebra.IsIntegral.isIntegral _)) =
      .ofAdd ((a : K⸨X⸩).order : ZMod n) := by
  rw [galoisH1RootsOfUnityEquiv, MulEquiv.trans_apply, absoluteKummerEquiv_symm_apply,
    toPowerClass_mk_kummerCocycle, powerClassHom_apply, powerClassEquivZMod_mk]

end LaurentSeries

end Kummer

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **`H¹(K⸨X⸩, T)` is trivial for every torus `T`**, for `K` algebraically closed of any
characteristic. -/
theorem torusCommHopfAlgProperty.subsingleton_galoisH1_laurentSeries
    {T : FiniteTypeCommHopfAlgCat.{u, u} K⸨X⸩} (hT : torusCommHopfAlgProperty K⸨X⸩ T) :
    Subsingleton (GaloisH1 K⸨X⸩ T) :=
  hT.subsingleton_nonabelianH1_of_isAlgClosed_residueField K⟦X⟧ _

variable [CharZero K]

/-- **`H²(K⸨X⸩, N)` is trivial for every finite commutative group scheme `N`**, for instance for
`μₙ`, if `K` is algebraically closed of characteristic zero. -/
theorem LaurentSeries.subsingleton_H2_of_moduleFinite (N : Type u) [CommRing N]
    [_root_.HopfAlgebra K⸨X⸩ N] [Coalgebra.IsCocomm K⸨X⸩ N] [Module.Finite K⸨X⸩ N] :
    Subsingleton (ContCohomology.H2 (AbsoluteGaloisGroup K⸨X⸩)
      (Additive (GaloisPoints K⸨X⸩ N (SeparableClosure K⸨X⸩)))) :=
  GaloisPoints.subsingleton_H2_of_moduleFinite
    (LaurentSeries.cohomologicalDimension_absoluteGaloisGroup K).le N

/-- **Triviality of `H¹` passes along central isogenies over `K⸨X⸩`**, for `K` algebraically closed
of characteristic zero: if `G → Q` is a central isogeny, the Galois action on the points of `G` over
a separable closure is continuous, for instance because `G` is of finite type, and `H¹(K⸨X⸩, G)` is
trivial, then so is `H¹(K⸨X⸩, Q)`. -/
theorem CommHopfAlgCat.IsCentralIsogeny.subsingleton_galoisH1_laurentSeries
    {Q G : _root_.CommHopfAlgCat.{u} K⸨X⸩} {f : Q ⟶ G} (hf : IsCentralIsogeny f)
    [ContinuousSMul (AbsoluteGaloisGroup K⸨X⸩) (GaloisPoints K⸨X⸩ G (SeparableClosure K⸨X⸩))]
    [Subsingleton (GaloisH1 K⸨X⸩ G)] :
    Subsingleton (GaloisH1 K⸨X⸩ Q) :=
  have : CharZero K⸨X⸩ := HahnSeries.charZero
  have := hf.isIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  hf.subsingleton_galoisH1 (LaurentSeries.cohomologicalDimension_absoluteGaloisGroup K).le

/-- **`H¹(K⸨X⸩, PGLₙ)` is trivial** for `K` algebraically closed of characteristic zero. -/
instance ProjectiveGeneralLinear.subsingleton_galoisH1_laurentSeries (n : ℕ) :
    Subsingleton (GaloisH1 K⸨X⸩ (coordinateHopfAlgebra n K⸨X⸩)) :=
  have : CharZero K⸨X⸩ := HahnSeries.charZero
  subsingleton_galoisH1 Nat.cast_ne_zero.2
    (LaurentSeries.cohomologicalDimension_absoluteGaloisGroup K).le

/-- **Reductive groups over `K⸨X⸩`.** Let `K` be algebraically closed of characteristic zero, and
let `S → G_der` be a central isogeny onto the derived subgroup of a reductive group `G` over `K⸨X⸩`.
If `H¹(K⸨X⸩, S)` is trivial, then so is `H¹(K⸨X⸩, G)`. -/
theorem reductiveCommHopfAlgProperty.subsingleton_galoisH1_laurentSeries
    {G : FiniteTypeCommHopfAlgCat.{u, u} K⸨X⸩} (hG : reductiveCommHopfAlgProperty K⸨X⸩ G)
    {S : _root_.CommHopfAlgCat.{u} K⸨X⸩}
    {f : CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.derivedDefiningIdeal G.obj) ⟶ S}
    (hf : CommHopfAlgCat.IsCentralIsogeny f) [Subsingleton (GaloisH1 K⸨X⸩ S)] :
    Subsingleton (GaloisH1 K⸨X⸩ G) :=
  have : CharZero K⸨X⸩ := HahnSeries.charZero
  hG.subsingleton_galoisH1_of_isCentralIsogeny
    (fun _ hT ↦ hT.subsingleton_galoisH1_laurentSeries)
    (LaurentSeries.cohomologicalDimension_absoluteGaloisGroup K).le hf

end TauCeti
