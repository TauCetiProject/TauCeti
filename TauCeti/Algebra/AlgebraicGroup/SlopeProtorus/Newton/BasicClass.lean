/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Central
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Existence
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TwistedConj

/-!
# Basic classes in Kottwitz's set

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its arithmetic Frobenius, and `G` an affine group over `E`. A class in Kottwitz's
set `B(G)` is *basic* if the Newton morphism `ν_b : D → G_{Breve E}` of an element `b` of the class
is central, that is, if it factors through the center of `G`. This does not depend on `b`, and for a
basic class neither does `ν_b`.

For `G` smooth and geometrically connected, `b` is basic exactly when the isocrystal attached to `b`
and the adjoint representation has slope `0`. For `G = GL_n` it is basic exactly when the isocrystal
of rank `n` attached to `b` has only one slope.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.IsBasic`: the basic classes in `B(G)`.

## Main results

All names are in the namespace `TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

* `isBasic_mk_iff`, `isBasic_mk_iff_forall_mem_centerDefiningIdeal`: the class of `b` is basic if
  and only if `ν_b` is central, or equivalently factors through the center.
* `IsBasic.newtonHom_eq`: elements of one basic class have the same Newton morphism.
* `isBasic_mk_one`, `isBasic_of_isCocomm`: the class of `1` is basic, and if `G` is commutative,
  then every class is basic.
* `isBasic_mk_iff_slopeSpace_adjoint_eq_top`: the criterion in terms of the adjoint representation.
* `IsBasic.mapDomain`, `IsBasic.of_mapDomain`: basic classes under a homomorphism `G → G'` which is
  dominant, respectively has central kernel.
* `isBasic_mk_of_slopeSpace_eq_top`, `isBasic_mk_iff_exists_slopeSpace_standardComodule_eq_top`:
  `b` is basic if it has only one slope on a faithful representation, and for `GL_n` this is an
  equivalence for the standard representation.
* `isBasic_mk_iff_forall_eq_of_hasNewtonSlopes`: the class of an invertible matrix `b` is basic if
  and only if all Newton slopes of `x ↦ b σ(x)` are equal.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
-/

public section

open CategoryTheory TauCeti.SlopeProtorus ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion.KottwitzSet

universe u w

section Definition

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]

/-- **Basic classes.** A class in Kottwitz's set `B(G)` is *basic* if the Newton morphism
`ν_b : D → G_{Breve E}` of its elements `b` is central, that is, if it factors through the
scheme-theoretic center of `G`. -/
def IsBasic (x : KottwitzSet E H) : Prop :=
  MonoidHom.TwistedConjClasses.lift
    (fun b ↦ IsCentral (E := E) (L := Breve E) (H := H) (newtonHom b))
    (fun g b ↦ by
      rw [newtonHom_mul_mul_mapValue_inv, isCentral_comp_pointConjugationBialgEquiv_iff]) x

/-- The class of `b` is basic exactly when `ν_b` is central. -/
theorem isBasic_mk_iff {b : WithConv (H →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E H) ↔
      IsCentral (E := E) (L := Breve E) (H := H) (newtonHom b) :=
  iff_of_eq (MonoidHom.TwistedConjClasses.lift_mk ..)

/-- **The class of `b` is basic exactly when `ν_b` factors through the center of `G`**: it kills the
functions on `G` that vanish on the center. -/
theorem isBasic_mk_iff_forall_mem_centerDefiningIdeal {b : WithConv (H →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E H) ↔
      ∀ x ∈ CommHopfAlgCat.centerDefiningIdeal (.of E H), newtonHom b (1 ⊗ₜ x) = 0 :=
  isBasic_mk_iff.trans isCentral_iff_forall_mem_centerDefiningIdeal

/-- **For a basic class the Newton morphism is an invariant of the class**, and not only its
conjugacy class. -/
theorem IsBasic.newtonHom_eq {b b' : WithConv (H →ₐ[E] Breve E)}
    (hb : IsBasic (.mk _ b : KottwitzSet E H))
    (h : (.mk _ b : KottwitzSet E H) = .mk _ b') : newtonHom b = newtonHom b' := by
  obtain ⟨g, rfl⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mp h.symm
  rw [newtonHom_mul_mul_mapValue_inv, (isBasic_mk_iff.mp hb).comp_pointConjugationBialgEquiv]

variable (E H) in
/-- The class of the unit element is basic. -/
@[simp]
theorem isBasic_mk_one : IsBasic (.mk _ 1 : KottwitzSet E H) := by
  rw [isBasic_mk_iff, newtonHom_one]
  exact isCentral_unitBialgHom_comp_counitBialgHom E (Breve E) H

/-- **Every class is basic if `G` is commutative**, for instance if `G` is a torus. -/
theorem isBasic_of_isCocomm [Coalgebra.IsCocomm E H] (x : KottwitzSet E H) : x.IsBasic := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  exact isBasic_mk_iff.mpr (isCentral_of_isCocomm _)

end Definition

/-- **Dominant homomorphisms preserve basic classes.** Let `f` be the coordinate map of a
homomorphism `G → G'`. If `f` is injective, then `B(G) → B(G')` sends basic classes to basic
classes. -/
theorem IsBasic.mapDomain {E : Type*} {H H' : Type w} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
    [CommRing H'] [HopfAlgebra E H'] {f : H' →ₐc[E] H} (hf : Function.Injective f)
    {x : KottwitzSet E H} (hx : x.IsBasic) :
    IsBasic (AlgHom.TwistedConjClasses.mapDomain _ f x) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, isBasic_mk_iff, ← newtonHom_comp_map]
  exact (isBasic_mk_iff.mp hx).comp_map hf

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]}

/-- **A class with only one slope on a faithful representation is basic.** -/
theorem isBasic_mk_of_slopeSpace_eq_top {H V : Type u} [CommRing H] [HopfAlgebra E H]
    [AddCommMonoid V] [Module E V] [Comodule E H V]
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hπ : Irreducible π)
    {b : WithConv (H →ₐ[E] Breve E)} {q : ℚ}
    (hq : (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q = ⊤) :
    IsBasic (.mk _ b : KottwitzSet E H) :=
  isBasic_mk_iff.mpr <|
    isCentral_of_weightSpace_eq_top hV ((weightSpace_newtonHom b hπ V q).trans hq)

section Smooth

variable {G : FiniteTypeCommHopfAlgCat.{u, u} E} [Algebra.Smooth E G]

attribute [local instance] Derivation.adjointComodule

/-- **The adjoint criterion for basic classes.** Let `G` be a smooth geometrically connected affine
group of finite type over `E`. The class of `b` is basic if and only if the isocrystal attached to
`b` and the adjoint representation `Lie G` has slope `0`. -/
theorem isBasic_mk_iff_slopeSpace_adjoint_eq_top
    (hG : geometricallyConnectedCommHopfAlgProperty E G.obj) (hπ : Irreducible π)
    {b : WithConv (G →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E G) ↔
      (Comodule.semilinearEndOfPoint (Module.Dual E (Bialgebra.CotangentSpace E G))
        (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace (algebraMap E (Breve E) π) 0 = ⊤ := by
  rw [← weightSpace_newtonHom b hπ, isBasic_mk_iff, isCentral_iff_weightSpace_adjoint_eq_top hG]

/-- **Basic classes can be tested modulo a central subgroup.** Let `G` be a smooth geometrically
connected affine group of finite type over `E`, and let `f` be the coordinate map of a homomorphism
`G → G'` with central kernel, for instance `G → G / Z(G)`. A class in `B(G)` with basic image in
`B(G')` is basic. -/
theorem IsBasic.of_mapDomain (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    {K : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E K] {f : K ⟶ G.obj}
    (hf : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral) {x : KottwitzSet E G}
    (hx : IsBasic (AlgHom.TwistedConjClasses.mapDomain _ f.hom x)) : x.IsBasic := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, isBasic_mk_iff, ← newtonHom_comp_map] at hx
  exact isBasic_mk_iff.mpr (hx.of_comp_map hG hf)

end Smooth

section GeneralLinear

variable {n : ℕ} {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}

attribute [local instance] GeneralLinear.standardComodule

/-- **Basic classes of `GL_n`.** The class of `b ∈ GL_n(Breve E)` is basic if and only if the
isocrystal of rank `n` attached to `b` has only one slope. For `n = 0` every rational number is such
a slope. -/
theorem isBasic_mk_iff_exists_slopeSpace_standardComodule_eq_top (hπ : Irreducible π) :
    IsBasic (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) ↔
      ∃ q, (Comodule.semilinearEndOfPoint (Fin n → E) (frobenius E : Breve E →ₐ[E] Breve E)
        b).slopeSpace (algebraMap E (Breve E) π) q = ⊤ := by
  simp only [← weightSpace_newtonHom b hπ, isBasic_mk_iff,
    isCentral_iff_exists_weightSpace_standardComodule_eq_top]

/-- **Basic classes of `GL_n` in terms of Newton slopes.** If the `σ`-semilinear map `x ↦ b σ(x)` of
an invertible matrix `b` over `Breve E` has the Newton slopes `s`, then the class of `b` is basic if
and only if all these slopes are equal. -/
theorem isBasic_mk_iff_forall_eq_of_hasNewtonSlopes (hπ : Irreducible π) {ι : Type*} {s : ι → ℚ}
    (hs : (Matrix.mulVecSemilinear (frobenius E : Breve E →+* Breve E)
      (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) (Breve E))).HasNewtonSlopes
        (algebraMap E (Breve E) π) s) :
    IsBasic (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) ↔
      ∃ q, ∀ i, s i = q := by
  -- The coercions of `frobenius E` to a ring homomorphism, directly and as an algebra homomorphism,
  -- agree by definition.
  have hs₁ : (Matrix.mulVecSemilinear ((frobenius E : Breve E →ₐ[E] Breve E) : Breve E →+* Breve E)
      (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) (Breve E))).HasNewtonSlopes
        (algebraMap E (Breve E) π) s := hs
  have hs₂ : (Comodule.semilinearEndOfPoint (Fin n → E) (frobenius E : Breve E →ₐ[E] Breve E)
      b).HasNewtonSlopes (algebraMap E (Breve E) π) s := by
    refine hs₁.of_linearEquiv (TensorProduct.piScalarRight E (Breve E) (Breve E) (Fin n)).symm
      fun x ↦ ?_
    rw [LinearEquiv.symm_apply_eq, GeneralLinear.piScalarRight_semilinearEndOfPoint,
      LinearEquiv.apply_symm_apply]
  rw [isBasic_mk_iff_exists_slopeSpace_standardComodule_eq_top hπ]
  exact exists_congr fun q ↦ hs₂.slopeSpace_eq_top_iff (frobenius_valuation_eq (E := E))
    hπ.algebraMap_breve_ne_zero hπ.valuation_algebraMap_breve_lt_one.ne

end GeneralLinear

end TauCeti.MaxUnramifiedCompletion.KottwitzSet
