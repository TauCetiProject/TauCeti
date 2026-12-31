/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Shapiro
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.Etale.Torsor.GaloisMap
public import TauCeti.RingTheory.TensorProduct.BaseChange.ScalarTower
import TauCeti.RingTheory.TensorProduct.Maps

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
homomorphism `e : (Res G₀)(A) → G₀(A')`, which is `TauCeti.Algebra.WeilRestriction.evalPoints H ψ`.
The maps `s ⊗ a ↦ s * ψ (σ ^ i a)` for `0 ≤ i < d` identify `S ⊗[R] A` with a power of `A'`. So the
group `(Res G₀)(A)` with `σ` is coinduced from the group `G₀(A')` with `φ`, and Shapiro's lemma for
twisted conjugacy (`TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Shapiro`) applies:

* the norm `b ↦ e (b * σ b * ⋯ * σ ^ (d - 1) b)` induces a bijection from the `σ`-conjugacy classes
  of `(Res G₀)(A)` to the `φ`-conjugacy classes of `G₀(A')`;
* `e` restricts to an isomorphism from the twisted centralizer of `b` to that of its norm.

The second statement also holds with coefficients in any `R`-algebra `B`: apply it to `B ⊗[R] A`
with `id ⊗ σ` and to `(S ⊗[R] B) ⊗[S] A'` with `id ⊗ φ`. It then identifies the twisted centralizer
of `b` with coefficients in `B` with that of its norm with coefficients in `S ⊗[R] B`. In this way
the functor `J_b` is the Weil restriction of the functor `J_c`, where `c` is the norm of `b`.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.twistedConjClassesEquiv`: the bijection on twisted conjugacy
  classes.
* `TauCeti.Algebra.WeilRestriction.twistedCentralizerEquiv`: the isomorphism of twisted
  centralizers.
* `TauCeti.Algebra.WeilRestriction.twistedCentralizerBaseChangeEquiv`: the isomorphism of twisted
  centralizers with coefficients in an `R`-algebra.

## Main results

* `TauCeti.Algebra.WeilRestriction.bijective_evalPoints_iterate_mapValue`: `(Res G₀)(A)` with `σ` is
  coinduced from `G₀(A')`.
* `TauCeti.Algebra.WeilRestriction.mapDomain_twistedConjClassesEquiv`: naturality in `G₀`.
* `twistedCentralizerBaseChangeEquiv_twistedCentralizerBaseChangeMap` in the same namespace:
  naturality of the isomorphism of twisted centralizers in the coefficients.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

open WithConv
open AlgHom (mapValue)
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {R S H A A' : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S] [CommRing H] [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
  [Algebra S A'] [IsScalarTower R S A']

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

variable {H} in
/-- The inverse of the bijection sends the class of `a` to the class of any `b` such that the
evaluation of `b` is `a` and the evaluations of `σ b, …, σ ^ (d - 1) b` are trivial. -/
theorem twistedConjClassesEquiv_symm_mk {a : WithConv (H →ₐ[S] A')}
    {b : WithConv (WeilRestriction R S H →ₐ[R] A)} (hb : evalPoints H (ψ : A →ₐ[R] A') b = a)
    (hb' : ∀ i, 0 < i → i < d →
      evalPoints H (ψ : A →ₐ[R] A') ((⇑(mapValue (σ : A →ₐ[R] A)))^[i] b) = 1) :
    (twistedConjClassesEquiv H hγ hd ψ hσ hφ).symm (.mk _ a) = .mk _ b := by
  rw [twistedConjClassesEquiv, MonoidHom.TwistedConjClasses.normEquiv_symm_mk _ _ _ hb hb']

variable {H}

/-- **Twisted centralizers in a Weil restriction.** For a cyclic torsor `S / R` of degree `d` and a
point `b` of `Res G₀` over `A`, the evaluation restricts to an isomorphism from the twisted
centralizer `{x | x * b = b * σ x}` of `b` in `(Res G₀)(A)` to the twisted centralizer
`{y | y * c = c * φ y}` of `c` in `G₀(A')`, where `c` is the evaluation of the norm
`b * σ b * ⋯ * σ ^ (d - 1) b`. -/
noncomputable def twistedCentralizerEquiv (b : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    ↥(AlgHom.twistedCentralizer (σ : A →ₐ[R] A) b) ≃*
      ↥(AlgHom.twistedCentralizer φ (evalPoints H (ψ : A →ₐ[R] A')
        ((mapValue (σ : A →ₐ[R] A)).twistedNorm d b))) :=
  (MulEquiv.subgroupCongr (AlgHom.twistedCentralizer_eq_fixedSubgroup ..)).trans <|
    (MonoidHom.fixedSubgroupConjCompEquiv (G := WithConv (WeilRestriction R S H →ₐ[R] A))
      (Q := WithConv (H →ₐ[S] A')) (F := mapValue (σ : A →ₐ[R] A)) (τ := mapValue φ)
      (e := evalPoints H (ψ : A →ₐ[R] A')) (hd ▸ (orderOf_pos γ).ne')
      (evalPoints_iterate_mapValue hφ)
      (bijective_evalPoints_iterate_mapValue hγ hd ψ hσ) b).trans <|
      MulEquiv.subgroupCongr (AlgHom.twistedCentralizer_eq_fixedSubgroup ..).symm

/-- The isomorphism of twisted centralizers is the restriction of the evaluation. -/
@[simp]
theorem coe_twistedCentralizerEquiv_apply (b : WithConv (WeilRestriction R S H →ₐ[R] A))
    (g : AlgHom.twistedCentralizer (σ : A →ₐ[R] A) b) :
    (twistedCentralizerEquiv hγ hd ψ hσ hφ b g : WithConv (H →ₐ[S] A')) =
      evalPoints H (ψ : A →ₐ[R] A') g := by
  rw [twistedCentralizerEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.coe_fixedSubgroupConjCompEquiv_apply,
    MulEquiv.subgroupCongr_apply]

/-- The evaluations of the iterates under `σ` of the point that corresponds to `h`: the `i`-th one
is the conjugate of `h` by the inverse of the evaluation of `b * σ b * ⋯ * σ ^ (i - 1) b`. By
`bijective_evalPoints_iterate_mapValue`, these evaluations for `i < d` determine the point. -/
theorem evalPoints_iterate_twistedCentralizerEquiv_symm_apply
    (b : WithConv (WeilRestriction R S H →ₐ[R] A))
    (h : AlgHom.twistedCentralizer φ (evalPoints H (ψ : A →ₐ[R] A')
      ((mapValue (σ : A →ₐ[R] A)).twistedNorm d b))) (i : ℕ) :
    evalPoints H (ψ : A →ₐ[R] A') ((⇑(mapValue (σ : A →ₐ[R] A)))^[i]
        ((twistedCentralizerEquiv hγ hd ψ hσ hφ b).symm h :
          WithConv (WeilRestriction R S H →ₐ[R] A))) =
      (evalPoints H (ψ : A →ₐ[R] A') ((mapValue (σ : A →ₐ[R] A)).twistedNorm i b))⁻¹ *
        (h : WithConv (H →ₐ[S] A')) *
        evalPoints H (ψ : A →ₐ[R] A') ((mapValue (σ : A →ₐ[R] A)).twistedNorm i b) := by
  rw [twistedCentralizerEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
    MulEquiv.subgroupCongr_symm_apply,
    MonoidHom.apply_iterate_fixedSubgroupConjCompEquiv_symm_apply,
    MulEquiv.subgroupCongr_symm_apply]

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

section BaseChange

open _root_.Algebra.TensorProduct (congrInsertBaseChangeLeft congrInsertBaseChangeLeft_tmul
  congrInsertBaseChangeLeft_symm_tmul includeRight includeRight_apply)

variable (B : Type*) [CommRing B] [Algebra R B]

/-- Extension of coefficients to an `R`-algebra `B` commutes with the evaluation of points, for the
isomorphism `B ⊗[R] A ≃ (S ⊗[R] B) ⊗[S] A'`, `b ⊗ a ↦ (1 ⊗ b) ⊗ ψ a`. -/
theorem evalPoints_congrInsertBaseChangeLeft_mapValue_includeRight [Bialgebra S H]
    (ψ : A ≃ₐ[R] A') (f : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    evalPoints H (congrInsertBaseChangeLeft S B ψ :
        B ⊗[R] A →ₐ[R] (S ⊗[R] B) ⊗[S] A')
        (mapValue (includeRight : A →ₐ[R] B ⊗[R] A) f) =
      mapValue (includeRight : A' →ₐ[S] (S ⊗[R] B) ⊗[S] A')
        (evalPoints H (ψ : A →ₐ[R] A') f) := by
  rw [evalPoints_mapValue, mapValue_evalPoints]
  refine congrArg (evalPoints H · f) (AlgHom.ext fun a ↦ ?_)
  simp [_root_.Algebra.TensorProduct.one_def]

variable {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G R S]
  [IsFiniteEtaleTorsor G R S] {γ : G} (hγ : ∀ g, g ∈ Subgroup.zpowers γ)
  {d : ℕ} (hd : orderOf γ = d) (ψ : A ≃ₐ[R] A') {σ : A ≃ₐ[R] A}
  (hσ : ∀ s, ψ (σ (ψ.symm (algebraMap S A' s))) = algebraMap S A' (γ • s))
  [HopfAlgebra S H] {φ : A' →ₐ[S] A'} (hφ : ∀ a, φ (ψ a) = ψ ((⇑σ)^[d] a))

omit [Module.Finite R S] [Module.Projective R S] [Finite G] [SMulCommClass G R S]
  [IsFiniteEtaleTorsor G R S] in
include hσ in
/-- The automorphism `id ⊗ σ` of `B ⊗[R] A` acts on the image of `S` as `γ`. -/
private theorem congrInsertBaseChangeLeft_congr_symm_algebraMap (s : S) :
    congrInsertBaseChangeLeft S B ψ
        (_root_.Algebra.TensorProduct.congr (.refl : B ≃ₐ[R] B) σ
          ((congrInsertBaseChangeLeft S B ψ).symm
            (algebraMap S _ s))) =
      algebraMap S ((S ⊗[R] B) ⊗[S] A') (γ • s) := by
  rw [← includeRight.commutes (γ • s),
    ← includeRight.commutes s,
    includeRight_apply,
    includeRight_apply, _root_.Algebra.TensorProduct.one_def,
    congrInsertBaseChangeLeft_symm_tmul, one_smul,
    _root_.Algebra.TensorProduct.congr_apply, _root_.Algebra.TensorProduct.map_tmul,
    congrInsertBaseChangeLeft_tmul]
  simp [hσ]

omit [Module.Finite R S] [Module.Projective R S] in
include hφ in
/-- The isomorphism `B ⊗[R] A ≃ (S ⊗[R] B) ⊗[S] A'` carries `(id ⊗ σ) ^ d` to `id ⊗ φ`. -/
private theorem map_congrInsertBaseChangeLeft_eq_iterate (z : B ⊗[R] A) :
    _root_.Algebra.TensorProduct.map (.id S (S ⊗[R] B)) φ
        (congrInsertBaseChangeLeft S B ψ z) =
      congrInsertBaseChangeLeft S B ψ
        ((⇑(_root_.Algebra.TensorProduct.congr (.refl : B ≃ₐ[R] B) σ))^[d] z) := by
  rw [← AlgEquiv.coe_pow, _root_.Algebra.TensorProduct.congr_pow]
  induction z using TensorProduct.inductionOn with
  | tmul b a => simp [hφ]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The twisted centralizer with coefficients in `B`, for the automorphism `id ⊗ σ`. -/
private theorem twistedCentralizerBaseChange_eq_twistedCentralizer_congr (σ : A ≃ₐ[R] A)
    [HopfAlgebra R H] (b : WithConv (H →ₐ[R] A)) :
    AlgHom.twistedCentralizerBaseChange (σ : A →ₐ[R] A) B b =
      AlgHom.twistedCentralizer (_root_.Algebra.TensorProduct.congr (.refl : B ≃ₐ[R] B) σ :
        B ⊗[R] A →ₐ[R] B ⊗[R] A)
        (mapValue (includeRight : A →ₐ[R] B ⊗[R] A) b) := by
  rw [AlgHom.twistedCentralizerBaseChange_def]
  exact congrArg (AlgHom.twistedCentralizer · _) (AlgHom.ext fun x ↦
    (_root_.Algebra.TensorProduct.congr_apply (.refl : B ≃ₐ[R] B) σ x).symm)

/-- Extension of coefficients to `B` commutes with the evaluation of the norm, so the twisted
centralizers of the two results agree. -/
private theorem twistedCentralizer_evalPoints_twistedNorm_includeRight (φ : A' →ₐ[S] A')
    (σ : A ≃ₐ[R] A) (d : ℕ) (b : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    AlgHom.twistedCentralizer (_root_.Algebra.TensorProduct.map (.id S (S ⊗[R] B)) φ)
        (evalPoints H (congrInsertBaseChangeLeft S B ψ :
            B ⊗[R] A →ₐ[R] (S ⊗[R] B) ⊗[S] A')
          ((mapValue (_root_.Algebra.TensorProduct.congr (.refl : B ≃ₐ[R] B) σ :
              B ⊗[R] A →ₐ[R] B ⊗[R] A)).twistedNorm d
            (mapValue (includeRight : A →ₐ[R] B ⊗[R] A) b))) =
      AlgHom.twistedCentralizerBaseChange φ (S ⊗[R] B) (evalPoints H (ψ : A →ₐ[R] A')
        ((mapValue (σ : A →ₐ[R] A)).twistedNorm d b)) := by
  rw [AlgHom.twistedCentralizerBaseChange_def,
    ← evalPoints_congrInsertBaseChangeLeft_mapValue_includeRight,
    MonoidHom.map_twistedNorm (mapValue includeRight)
      (τ' := mapValue (_root_.Algebra.TensorProduct.congr (.refl : B ≃ₐ[R] B) σ :
        B ⊗[R] A →ₐ[R] B ⊗[R] A)) fun x ↦ ?_]
  rw [AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue]
  refine congrArg (mapValue · x) (AlgHom.ext fun a ↦ ?_)
  simp

/-- **Twisted centralizers in a Weil restriction, with coefficients.** Let `S / R` be a cyclic
torsor of degree `d`, let `b` be a point of `Res G₀` over `A`, and let `c` be the evaluation of the
norm `b * σ b * ⋯ * σ ^ (d - 1) b`. For every `R`-algebra `B`, the evaluation along
`B ⊗[R] A ≃ (S ⊗[R] B) ⊗[S] A'` restricts to an isomorphism from the twisted centralizer of `b`
with coefficients in `B` to the twisted centralizer of `c` with coefficients in `S ⊗[R] B`.

So the functor of the twisted centralizers of `b` is the Weil restriction of that of `c`. -/
noncomputable def twistedCentralizerBaseChangeEquiv
    (b : WithConv (WeilRestriction R S H →ₐ[R] A)) :
    ↥(AlgHom.twistedCentralizerBaseChange (σ : A →ₐ[R] A) B b) ≃*
      ↥(AlgHom.twistedCentralizerBaseChange φ (S ⊗[R] B) (evalPoints H (ψ : A →ₐ[R] A')
        ((mapValue (σ : A →ₐ[R] A)).twistedNorm d b))) :=
  (MulEquiv.subgroupCongr (twistedCentralizerBaseChange_eq_twistedCentralizer_congr B σ b)).trans <|
    (twistedCentralizerEquiv (σ := _root_.Algebra.TensorProduct.congr (.refl : B ≃ₐ[R] B) σ) hγ hd
      (congrInsertBaseChangeLeft S B ψ)
      (congrInsertBaseChangeLeft_congr_symm_algebraMap B ψ hσ)
      (map_congrInsertBaseChangeLeft_eq_iterate B ψ hφ)
      (mapValue (includeRight : A →ₐ[R] B ⊗[R] A) b)).trans <|
      MulEquiv.subgroupCongr (twistedCentralizer_evalPoints_twistedNorm_includeRight B ψ φ σ d b)

/-- The isomorphism of twisted centralizers with coefficients is the restriction of the
evaluation. -/
@[simp]
theorem coe_twistedCentralizerBaseChangeEquiv_apply
    (b : WithConv (WeilRestriction R S H →ₐ[R] A))
    (g : AlgHom.twistedCentralizerBaseChange (σ : A →ₐ[R] A) B b) :
    (twistedCentralizerBaseChangeEquiv B hγ hd ψ hσ hφ b g :
        WithConv (H →ₐ[S] (S ⊗[R] B) ⊗[S] A')) =
      evalPoints H (congrInsertBaseChangeLeft S B ψ :
        B ⊗[R] A →ₐ[R] (S ⊗[R] B) ⊗[S] A') g := by
  rw [twistedCentralizerBaseChangeEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, coe_twistedCentralizerEquiv_apply, MulEquiv.subgroupCongr_apply]

variable {B}

/-- **Naturality in the coefficients.** The isomorphisms of twisted centralizers commute with the
maps induced by a homomorphism `f : B → C` of `R`-algebras and by `id ⊗ f`. -/
theorem twistedCentralizerBaseChangeEquiv_twistedCentralizerBaseChangeMap {C : Type*} [CommRing C]
    [Algebra R C] (f : B →ₐ[R] C) (b : WithConv (WeilRestriction R S H →ₐ[R] A))
    (g : AlgHom.twistedCentralizerBaseChange (σ : A →ₐ[R] A) B b) :
    twistedCentralizerBaseChangeEquiv C hγ hd ψ hσ hφ b
        (AlgHom.twistedCentralizerBaseChangeMap _ b f g) =
      AlgHom.twistedCentralizerBaseChangeMap φ _
        (_root_.Algebra.TensorProduct.map (.id S S) f)
        (twistedCentralizerBaseChangeEquiv B hγ hd ψ hσ hφ b g) := by
  refine Subtype.ext ?_
  rw [coe_twistedCentralizerBaseChangeEquiv_apply, AlgHom.coe_twistedCentralizerBaseChangeMap_apply,
    AlgHom.coe_twistedCentralizerBaseChangeMap_apply, coe_twistedCentralizerBaseChangeEquiv_apply,
    evalPoints_mapValue, mapValue_evalPoints]
  refine congrArg (evalPoints H · g.val) (_root_.Algebra.TensorProduct.ext' fun x a ↦ ?_)
  simp

end BaseChange

end TauCeti.Algebra.WeilRestriction
