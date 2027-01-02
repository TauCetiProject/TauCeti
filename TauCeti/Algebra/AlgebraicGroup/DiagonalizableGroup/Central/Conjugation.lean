/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.Center.Conjugation
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Basic

/-!
# Conjugation by characters of a diagonalizable subgroup modulo a central subgroup

Let `G → Q` be a faithfully flat homomorphism of affine groups over a commutative ring `R` with
central kernel. Then `Q` acts on `G` by conjugation
(`TauCeti.CommHopfAlgCat.centralQuotientAut`). Let `D(Y) → Q` be a homomorphism from a
diagonalizable group. Its rational points are the characters `χ : Y → Rˣ`, and this file studies
their action on `G`.

Let `D(X) → G` be a homomorphism such that `D(X) → G → Q` is the composite of `D(X) → D(Y)`, given
by `p : Y → X`, with `D(Y) → Q`. The main example is a torus `T = D(X)` of `G`, with a subgroup
`Z ⊆ T` central in `G`, and the quotient `D(Y) = T / Z ⊆ G / Z = Q`. If `χ` extends to a character
of `X`, then it acts by an inner automorphism. In general `χ` does not extend. But `D(X) → D(Y)` is
faithfully flat if `p` is injective, so `χ` extends to a point `t` of `D(X)` over a faithfully flat
extension (`TauCeti.DiagonalizableGroup.exists_faithfullyFlat_forall_ofConv_single_eq`), and `χ`
acts as conjugation by `t`. It follows that the action of `χ` is the identity on
`D(X)`, and that it scales a homomorphism `𝔾ₐ → G` which `D(X)` normalizes through the character
`p β` by `χ(β)⁻¹`.

Homomorphisms are written contravariantly on coordinate Hopf algebras. As for
`CommHopfAlgCat.innerAut`, the automorphism of the coordinate Hopf algebra given by a point `t` acts
on the points of `G` as `g ↦ t⁻¹ g t`.

## Main declarations

* `TauCeti.CommHopfAlgCat.centralQuotientCharacterAut`: the action of the characters `Y → Rˣ` on
  `G`.
* `TauCeti.CommHopfAlgCat.mapValue_mapDomain_centralQuotientCharacterAut`: its effect on points.
* `TauCeti.CommHopfAlgCat.centralQuotientCharacterAut_comp`: characters which extend to `X` act by
  inner automorphisms. After base change to an extension over which `χ` lifts, the action is inner
  (`TauCeti.CommHopfAlgCat.baseChangeAction_centralQuotientCharacterAut`).
* `TauCeti.CommHopfAlgCat.comp_centralQuotientCharacterAut`: the action is the identity on `D(X)`.
* `BialgHom.HasConjugationWeight.comp_centralQuotientCharacterAut`: the action on a homomorphism
  `𝔾ₐ → G` normalized by `D(X)`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §3.3 and Theorem 6.1.17.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u v w

namespace CommHopfAlgCat

open DiagonalizableGroup

variable {R : Type u} [CommRing R] {Q H : _root_.CommHopfAlgCat.{u} R} {f : Q ⟶ H}
  (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) (hker : (kernelHopfIdeal f).IsCentral)
  {X Y : Type v} [CommGroup X] [CommGroup Y] (τ : Q →ₐc[R] MonoidAlgebra R Y)

/-- **The action of the characters of a diagonalizable group over a central quotient.** Let
`f : Q ⟶ H` be the coordinate map of a faithfully flat homomorphism of affine groups with central
kernel, and `τ` that of a homomorphism from the diagonalizable group `D(Y)` to the quotient
`Spec Q`. A character `χ : Y → Rˣ` is a rational point of `D(Y)`, and it acts on `Spec H` through
the conjugation action of `Spec Q`. -/
noncomputable def centralQuotientCharacterAut : (Y →* Rˣ) →* Aut H :=
  (centralQuotientAut hf hker).comp
    (τ.mapDomain.comp (pointsMulEquiv (R := R)).symm.toMonoidHom)

/-- The character `χ` acts as the image in the central quotient of the point `χ` of `D(Y)`. -/
theorem centralQuotientCharacterAut_apply (χ : Y →* Rˣ) :
    centralQuotientCharacterAut hf hker τ χ =
      centralQuotientAut hf hker (τ.mapDomain ((pointsMulEquiv (R := R)).symm χ)) :=
  (rfl)

variable {τ} {π : H →ₐc[R] MonoidAlgebra R X} {p : Y →* X}
  (h : (MonoidAlgebra.mapDomainBialgHom R p).comp τ = π.comp f.hom)

include h in
/-- If a point `t` of `D(X)` extends `χ`, then the image of `t` in the central quotient is the image
of the point `χ` of `D(Y)`. -/
private theorem mapDomain_mapDomain_eq {B : Type w} [CommRing B] [Algebra R B] {χ : Y →* Rˣ}
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (ht : ∀ y, t.ofConv (.single (p y) 1) = algebraMap R B (χ y)) :
    BialgHom.mapDomain f.hom (π.mapDomain t) =
      AlgHom.mapValue (Algebra.ofId R B) (τ.mapDomain ((pointsMulEquiv (R := R)).symm χ)) := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← h, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← BialgHom.mapDomain_mapValue_apply]
  congr 1
  refine (pointsMulEquiv (R := R)).injective (MonoidHom.ext fun y ↦ Units.ext ?_)
  simp [ht]

include h in
/-- **The action of a character on points.** If `t` is a point of `D(X)` over an extension `B` of
`A` which extends `χ`, then `χ` maps `g ∈ G(A)` to `t⁻¹ g t`, as points over `B`. -/
theorem mapValue_mapDomain_centralQuotientCharacterAut {A : Type*} {B : Type w} [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (i : A →ₐ[R] B) {χ : Y →* Rˣ}
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (ht : ∀ y, t.ofConv (.single (p y) 1) = algebraMap R B (χ y)) (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue i
        (BialgHom.mapDomain (centralQuotientCharacterAut hf hker τ χ).asIso.hom.hom g) =
      (π.mapDomain t)⁻¹ * AlgHom.mapValue i g * π.mapDomain t := by
  rw [centralQuotientCharacterAut_apply, mapDomain_centralQuotientAut,
    mapValue_centralQuotientConj_of_mapDomain_eq (a := (π.mapDomain t)⁻¹), inv_inv]
  rw [map_inv, AlgHom.mapValue_mapValue_ofId, map_inv, mapDomain_mapDomain_eq h ht]

include h in
/-- If `χ` extends to a point `t` of `D(X)` over `S`, then the base change to `S` of the
automorphism given by `χ` is the inner automorphism given by `t`. -/
theorem baseChangeAction_centralQuotientCharacterAut {S : Type u} [CommRing S] [Algebra R S]
    {χ : Y →* Rˣ} {t : WithConv (MonoidAlgebra R X →ₐ[R] S)}
    (ht : ∀ y, t.ofConv (.single (p y) 1) = algebraMap R S (χ y)) :
    baseChangeAction S (centralQuotientCharacterAut hf hker τ) χ =
      (baseChange (K := S) H).innerAut (AlgHom.baseChangePointsMulEquiv (π.mapDomain t)) :=
  baseChangeAction_centralQuotientAut hf hker (mapDomain_mapDomain_eq h ht)

include h in
/-- The restriction along `p` of a character `ψ` of `X` acts as the inner automorphism given by the
rational point `ψ` of `D(X)`. -/
theorem centralQuotientCharacterAut_comp (ψ : X →* Rˣ) :
    centralQuotientCharacterAut hf hker τ (ψ.comp p) =
      H.innerAut (π.mapDomain ((pointsMulEquiv (R := R)).symm ψ)) := by
  rw [centralQuotientCharacterAut_apply, ← centralQuotientAut_mapDomain hf hker,
    mapDomain_mapDomain_eq h (χ := ψ.comp p) fun y ↦ by simp]
  rw [Subsingleton.elim (Algebra.ofId R R) (.id R R), AlgHom.mapValue_id, MonoidHom.id_apply]

/-- Points of an affine monoid over `A` are equal if they become equal over every extension of `A`
over which the character `χ` of `Y` extends to a point of `D(X)`. -/
private theorem point_eq_of_forall_lift (hp : Function.Injective p) (χ : Y →* Rˣ) {K : Type*}
    [Semiring K] [Bialgebra R K] {A : Type w} [CommRing A] [Algebra R A]
    {g g' : WithConv (K →ₐ[R] A)}
    (hg : ∀ (B : Type max u v w) [CommRing B] [Algebra R B] (i : A →ₐ[R] B)
      (t : WithConv (MonoidAlgebra R X →ₐ[R] B)),
      (∀ y, t.ofConv (.single (p y) 1) = algebraMap R B (χ y)) →
        AlgHom.mapValue i g = AlgHom.mapValue i g') : g = g' := by
  obtain ⟨B, _, _, i, t, hi, ht⟩ := exists_faithfullyFlat_forall_ofConv_single_eq hp χ A
  exact AlgHom.mapValue_injective hi.injective (hg B i t ht)

include h in
/-- The characters of `Y` act by automorphisms which are the identity on `D(X)`. -/
theorem comp_centralQuotientCharacterAut (hp : Function.Injective p) (χ : Y →* Rˣ) :
    π.comp (centralQuotientCharacterAut hf hker τ χ).asIso.hom.hom = π := by
  -- Compare the images of the universal point `s` of `D(X)`.
  let s : WithConv (MonoidAlgebra R X →ₐ[R] MonoidAlgebra R X) := toConv (.id R _)
  have key : (π.comp (centralQuotientCharacterAut hf hker τ χ).asIso.hom.hom).mapDomain s =
      π.mapDomain s := by
    refine point_eq_of_forall_lift hp χ fun B _ _ i t ht ↦ ?_
    -- The points `s` and `t` of `D(X)` commute.
    have hst : Commute (π.mapDomain t) (AlgHom.mapValue i (π.mapDomain s)) := by
      rw [← BialgHom.mapDomain_mapValue_apply]
      exact (Commute.all t _).map π.mapDomain
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      mapValue_mapDomain_centralQuotientCharacterAut hf hker h i ht, hst.inv_mul_cancel]
  exact BialgHom.ext fun a ↦ by simpa [s] using congr(($key).ofConv a)

include h in
/-- If `D(X)` normalizes `x : 𝔾ₐ → G` through the character `p β`, then the automorphism given by
the character `χ` of `Y` preserves `x`, and scales its parameter by `χ(β)⁻¹`. -/
theorem _root_.BialgHom.HasConjugationWeight.comp_centralQuotientCharacterAut
    (hp : Function.Injective p) (χ : Y →* Rˣ) {x : H →ₐc[R] SymmetricAlgebra R R} {β : Y}
    (hx : x.HasConjugationWeight π (p β)) :
    x.comp (centralQuotientCharacterAut hf hker τ χ).asIso.hom.hom =
      (AdditiveGroup.scaleBialgHom (↑(χ β)⁻¹ : R)).comp x := by
  refine BialgHom.eq_of_mapDomain_gaPointsMulEquiv_symm_X_eq ?_
  refine point_eq_of_forall_lift hp χ fun B _ _ i t ht ↦ ?_
  -- The value of `β` at `t` cancels the scalar `χ(β)⁻¹`.
  have hβ : t.ofConv (.single (p β) 1) * i (algebraMap R _ ↑(χ β)⁻¹ * Polynomial.X) =
      i Polynomial.X := by
    rw [ht, map_mul i, AlgHom.commutes, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  -- So `x(i X) t = t x(χ(β)⁻¹ i X)`.
  have hcomm := hx.mapDomain_mul_mapDomain t (i (algebraMap R _ ↑(χ β)⁻¹ * Polynomial.X))
  rw [hβ] at hcomm
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    mapValue_mapDomain_centralQuotientCharacterAut hf hker h i ht,
    AdditiveGroup.mapDomain_scaleBialgHom_comp, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, mul_assoc, inv_mul_eq_iff_eq_mul, hcomm]

end CommHopfAlgCat

end TauCeti
