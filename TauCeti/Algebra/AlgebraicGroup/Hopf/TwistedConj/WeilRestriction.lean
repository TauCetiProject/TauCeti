/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Shapiro
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.Etale.Torsor.GaloisMap

/-!
# Twisted conjugacy on the points of a Weil restriction

Let `S` be a finite étale torsor over `R` under a cyclic group with generator `γ` of order `d`, for
instance a cyclic Galois extension of fields of degree `d`. Let `G₀` be an affine group over `S`
with coordinate ring `H`, and let `Res G₀` be its Weil restriction to `R`, with coordinate ring
`WeilRestriction R S H`.

Let `A` be an `R`-algebra with an automorphism `σ`, and let `A'` be an `S`-algebra with an
endomorphism `φ` over `S`. Let `ψ : A ≃ₐ[R] A'` be an isomorphism which carries `σ ^ d` to `φ` and
under which `σ` acts on the image of `S` in `A'` as `γ`. For instance, `S / R` is an unramified
extension of local fields, `A` and `A'` are the completed maximal unramified extensions of `R`
and `S`, and `σ` and `φ` are their Frobenius automorphisms.

A point of `Res G₀` over `A` is a point of `G₀` over `S ⊗[R] A`, and the `S`-algebra homomorphism
`S ⊗[R] A → A'`, `s ⊗ a ↦ s * ψ a`, sends it to a point of `G₀` over `A'`. This defines a
homomorphism `e : (Res G₀)(A) → G₀(A')`. The maps `s ⊗ a ↦ s * ψ (σ ^ i a)` for `0 ≤ i < d` identify
`S ⊗[R] A` with a power of `A'`. So the group `(Res G₀)(A)` with `σ` is coinduced from the group
`G₀(A')` with `φ`, and Shapiro's lemma for twisted conjugacy
(`TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Shapiro`) applies:

* the norm `b ↦ e (b * σ b * ⋯ * σ ^ (d - 1) b)` induces a bijection from the `σ`-conjugacy classes
  of `(Res G₀)(A)` to the `φ`-conjugacy classes of `G₀(A')`;
* `e` restricts to an isomorphism from the twisted centralizer of `b` to that of its norm.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.evalPoints H ψ`: the homomorphism `e`.
* `TauCeti.Algebra.WeilRestriction.twistedConjClassesEquiv`: the bijection on twisted conjugacy
  classes.
* `TauCeti.Algebra.WeilRestriction.fixedSubgroupConjCompEquiv`: the isomorphism of twisted
  centralizers.

## Main results

* `TauCeti.Algebra.WeilRestriction.bijective_evalPoints_iterate_mapValue`: `(Res G₀)(A)` with `σ` is
  coinduced from `G₀(A')`.
* `TauCeti.Algebra.WeilRestriction.mapDomain_twistedConjClassesEquiv`: naturality in `G₀`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

open WithConv
open AlgHom (mapValue mapValue_mapValue)
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {R S H A A' : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S] [CommRing H] [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
  [Algebra S A'] [IsScalarTower R S A']

section Bialgebra

variable [Bialgebra S H]

variable (H) in
/-- **Evaluation of the points of a Weil restriction.** Let `ψ : A → A'` be a homomorphism over `R`
from an `R`-algebra to an `S`-algebra. A point of `Res G₀` over `A` is a point of `G₀` over
`S ⊗[R] A`, and `evalPoints H ψ` sends it to its image under `S ⊗[R] A → A'`, `s ⊗ a ↦ s * ψ a`. -/
noncomputable def evalPoints (ψ : A →ₐ[R] A') :
    WithConv (WeilRestriction R S H →ₐ[R] A) →* WithConv (H →ₐ[S] A') :=
  (mapValue (_root_.Algebra.TensorProduct.productLeftAlgHom (_root_.Algebra.ofId S A') ψ)).comp
    (pointsMulEquiv R S H A : _ →* _)

/-- The evaluation is the map on points along `s ⊗ a ↦ s * ψ a`, after the universal bijection of
the Weil restriction. -/
theorem evalPoints_apply (ψ : A →ₐ[R] A') (f : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    evalPoints H ψ f = mapValue
      (_root_.Algebra.TensorProduct.productLeftAlgHom (_root_.Algebra.ofId S A') ψ)
      (pointsMulEquiv R S H A f) :=
  (rfl)

/-- The evaluation is natural in the source of `ψ`. -/
theorem evalPoints_mapValue {B : Type*} [CommRing B] [Algebra R B] (ψ : B →ₐ[R] A')
    (φ : A →ₐ[R] B) (f : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    evalPoints H ψ (mapValue φ f) = evalPoints H (ψ.comp φ) f := by
  have h' : (_root_.Algebra.TensorProduct.productLeftAlgHom (_root_.Algebra.ofId S A') ψ).comp
      (_root_.Algebra.TensorProduct.lTensor (S := S) S φ) =
      _root_.Algebra.TensorProduct.productLeftAlgHom (_root_.Algebra.ofId S A') (ψ.comp φ) := by
    ext; simp
  rw [evalPoints_apply, evalPoints_apply, ← h', ← mapValue_mapValue]
  refine congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_))
  rw [pointsMulEquiv_mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-- The evaluation is natural in the target of `ψ`. -/
theorem mapValue_evalPoints {B' : Type*} [CommRing B'] [Algebra R B'] [Algebra S B']
    [IsScalarTower R S B'] (φ : A' →ₐ[S] B') (ψ : A →ₐ[R] A')
    (f : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    mapValue φ (evalPoints H ψ f) = evalPoints H ((φ.restrictScalars R).comp ψ) f := by
  rw [evalPoints_apply, evalPoints_apply, AlgHom.mapValue_mapValue]
  congr 2
  ext; simp

/-- The evaluation is natural in the group `G₀`. -/
theorem evalPoints_mapDomain_mapBialgHom {H' : Type*} [CommRing H'] [Bialgebra S H']
    (φ : H →ₐc[S] H') (ψ : A →ₐ[R] A') (f : WithConv (WeilRestriction R S H' →ₐ[R] A)) :
    evalPoints H ψ (BialgHom.mapDomain (mapBialgHom R S φ) f) =
      BialgHom.mapDomain φ (evalPoints H' ψ f) := by
  rw [evalPoints_apply, evalPoints_apply, pointsMulEquiv_mapDomain_mapBialgHom,
    BialgHom.mapDomain_mapValue_apply]

/-- If `ψ` carries `σ ^ n` to an endomorphism `φ` over `S`, the evaluation intertwines the `n`-th
iterate of the action of `σ` on points with the action of `φ`. -/
theorem evalPoints_iterate_mapValue {ψ : A →ₐ[R] A'} {σ : A →ₐ[R] A} {φ : A' →ₐ[S] A'} {n : ℕ}
    (hφ : ∀ a, φ (ψ a) = ψ ((⇑σ)^[n] a)) (f : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    evalPoints H ψ ((⇑(mapValue σ))^[n] f) = mapValue φ (evalPoints H ψ f) := by
  rw [AlgHom.iterate_mapValue, evalPoints_mapValue, mapValue_evalPoints]
  refine congrArg (evalPoints H · f) (AlgHom.ext fun a ↦ ?_)
  simpa using (hφ a).symm

end Bialgebra

section Torsor

variable {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G R S]
  [IsFiniteEtaleTorsor G R S] {γ : G} (hγ : ∀ g, g ∈ Subgroup.zpowers γ)
  {d : ℕ} (hd : orderOf γ = d) (ψ : A ≃ₐ[R] A') {σ : A ≃ₐ[R] A}
  (hσ : ∀ s, ψ (σ (ψ.symm (algebraMap S A' s))) = algebraMap S A' (γ • s))

include hγ hd hσ in
/-- **The points of a Weil restriction along a cyclic torsor are coinduced.** A point `f` of
`Res G₀` over `A` is the same as the family of the evaluations in `G₀(A')` of the points
`f, σ f, …, σ ^ (d - 1) f`, and this family is arbitrary. -/
theorem bijective_evalPoints_iterate_mapValue [Bialgebra S H] :
    Function.Bijective fun (f : WithConv (WeilRestriction R S H →ₐ[R] A)) (i : Fin d) ↦
      evalPoints H (ψ : A →ₐ[R] A') ((⇑(mapValue (σ : A →ₐ[R] A)))^[i] f) := by
  subst hd
  let τ : A' ≃ₐ[R] A' := ψ.autCongr σ
  have hτ (i : ℕ) (a : A) : ψ ((⇑σ)^[i] a) = (⇑τ)^[i] (ψ a) :=
    Function.Semiconj.iterate_right (fun a ↦ by simp [τ]) i a
  let E : S ⊗[R] A →ₐ[S] Fin (orderOf γ) → A' := AlgHom.pi fun i ↦
    _root_.Algebra.TensorProduct.productLeftAlgHom (_root_.Algebra.ofId S A')
      ((ψ : A →ₐ[R] A').comp ((σ ^ (i : ℕ) : A ≃ₐ[R] A) : A →ₐ[R] A))
  have hE : Function.Bijective E := by
    convert (IsFiniteEtaleTorsor.bijective_productLeftAlgHom_pow A' hγ τ hσ).comp
      (_root_.Algebra.TensorProduct.congr (.refl : S ≃ₐ[S] S) ψ).bijective using 1
    ext x i
    induction x using TensorProduct.inductionOn with
    | tmul s a => simp [E, hτ]
    | add x y hx hy => simp_all
  convert ((AlgEquiv.ofBijective E hE).mapValueMulEquiv (H := H)).trans
    AlgHom.piValueMulEquiv |>.bijective.comp (pointsMulEquiv R S H A).bijective using 1
  ext f i h
  rw [AlgEquiv.iterate_mapValue, evalPoints_mapValue, evalPoints_apply, Function.comp_apply,
    MulEquiv.trans_apply, AlgHom.piValueMulEquiv_apply]
  simp [E]

variable [HopfAlgebra S H] {φ : A' →ₐ[S] A'}
  (hφ : ∀ a, φ (ψ a) = ψ ((⇑σ)^[d] a))

variable (H)

/-- **Twisted conjugacy classes of a Weil restriction.** For a cyclic torsor `S / R` of degree `d`,
the bijection from the `σ`-conjugacy classes of `(Res G₀)(A)` to the `φ`-conjugacy classes of
`G₀(A')` which sends the class of `b` to the class of the evaluation of its norm
`b * σ b * ⋯ * σ ^ (d - 1) b`. -/
noncomputable def twistedConjClassesEquiv :
    (σ : A →ₐ[R] A).TwistedConjClasses (WeilRestriction R S H) ≃ φ.TwistedConjClasses H :=
  MonoidHom.TwistedConjClasses.normEquiv (e := evalPoints H (ψ : A →ₐ[R] A'))
    (hd ▸ (orderOf_pos γ).ne') (evalPoints_iterate_mapValue hφ)
    (bijective_evalPoints_iterate_mapValue hγ hd ψ hσ)

/-- The bijection sends the class of `b` to the class of the evaluation of
`b * σ b * ⋯ * σ ^ (d - 1) b`. -/
@[simp]
theorem twistedConjClassesEquiv_mk (b : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    twistedConjClassesEquiv H hγ hd ψ hσ hφ (.mk _ b) =
      .mk (mapValue φ) (evalPoints H (ψ : A →ₐ[R] A')
        ((mapValue (σ : A →ₐ[R] A)).twistedNorm d b)) := by
  rw [twistedConjClassesEquiv, MonoidHom.TwistedConjClasses.normEquiv_apply,
    MonoidHom.TwistedConjClasses.norm_mk]

variable {H}

/-- **Twisted centralizers in a Weil restriction.** For a cyclic torsor `S / R` of degree `d` and a
point `b` of `Res G₀` over `A`, the evaluation restricts to an isomorphism from the fixed points of
`x ↦ b * σ x * b⁻¹` in `(Res G₀)(A)` to the fixed points of `y ↦ c * φ y * c⁻¹` in `G₀(A')`, where
`c` is the evaluation of the norm `b * σ b * ⋯ * σ ^ (d - 1) b`. -/
noncomputable def fixedSubgroupConjCompEquiv (b : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    ↥(fixedSubgroup ((MulAut.conj b : WithConv (WeilRestriction R S H →ₐ[R] A) →* _).comp
      (mapValue (σ : A →ₐ[R] A)))) ≃*
      ↥(fixedSubgroup ((MulAut.conj (evalPoints H (ψ : A →ₐ[R] A')
        ((mapValue (σ : A →ₐ[R] A)).twistedNorm d b)) :
          WithConv (H →ₐ[S] A') →* _).comp (mapValue φ))) :=
  MonoidHom.fixedSubgroupConjCompEquiv (G := WithConv (WeilRestriction R S H →ₐ[R] A))
    (Q := WithConv (H →ₐ[S] A')) (F := mapValue (σ : A →ₐ[R] A)) (τ := mapValue φ)
    (e := evalPoints H (ψ : A →ₐ[R] A')) (hd ▸ (orderOf_pos γ).ne')
    (evalPoints_iterate_mapValue hφ) (bijective_evalPoints_iterate_mapValue hγ hd ψ hσ) b

/-- The isomorphism of twisted centralizers is the restriction of the evaluation. -/
@[simp]
theorem coe_fixedSubgroupConjCompEquiv_apply (b : WithConv (WeilRestriction R S H →ₐ[R] A))
    (g : fixedSubgroup ((MulAut.conj b : WithConv (WeilRestriction R S H →ₐ[R] A) →* _).comp
      (mapValue (σ : A →ₐ[R] A)))) :
    (fixedSubgroupConjCompEquiv hγ hd ψ hσ hφ b g : WithConv (H →ₐ[S] A')) =
      evalPoints H (ψ : A →ₐ[R] A') g := by
  rw [fixedSubgroupConjCompEquiv, MonoidHom.coe_fixedSubgroupConjCompEquiv_apply]

/-- **Naturality in the group.** For a morphism `κ : H →ₐc[S] H'` of coordinate rings, that is, a
homomorphism of affine groups over `S`, the bijections commute with the maps on classes induced
by `κ` and by its Weil restriction. -/
theorem mapDomain_twistedConjClassesEquiv {H' : Type*} [CommRing H'] [HopfAlgebra S H']
    (κ : H →ₐc[S] H') (c : (σ : A →ₐ[R] A).TwistedConjClasses (WeilRestriction R S H')) :
    AlgHom.TwistedConjClasses.mapDomain φ κ (twistedConjClassesEquiv H' hγ hd ψ hσ hφ c) =
      twistedConjClassesEquiv H hγ hd ψ hσ hφ
        (AlgHom.TwistedConjClasses.mapDomain _ (mapBialgHom R S κ) c) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [twistedConjClassesEquiv_mk, AlgHom.TwistedConjClasses.mapDomain_mk,
    AlgHom.TwistedConjClasses.mapDomain_mk, twistedConjClassesEquiv_mk,
    ← evalPoints_mapDomain_mapBialgHom, MonoidHom.map_twistedNorm (BialgHom.mapDomain _)
      (BialgHom.mapDomain_mapValue_apply _ (σ : A →ₐ[R] A))]

end Torsor

end TauCeti.Algebra.WeilRestriction
