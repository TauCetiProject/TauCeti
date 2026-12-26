/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj.WeilRestriction
public import TauCeti.NumberTheory.LocalField.Unramified.Completion.Tower
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet

/-!
# Kottwitz's set of an unramified Weil restriction

Let `E'/E` be an unramified extension of nonarchimedean local fields of degree `d`, let `G₀` be an
affine group over `E'` with coordinate ring `H`, and let `Res G₀` be its Weil restriction to `E`.
This file proves that

`B(Res G₀) ≃ B(G₀)`,

where the left side is formed over `E` and the right side over `E'`.

Let `σ` be the Frobenius of `Breve E`. The bijection depends on the choice of a continuous
isomorphism `ψ : Breve E ≃ₐ[E] Breve E'`, for instance
`TauCeti.MaxUnramifiedCompletion.breveTowerEquiv E E'`. The class of a point `b` of `Res G₀` over
`Breve E` goes to the class of the image in `G₀(Breve E')` of the norm
`b * σ b * ⋯ * σ ^ (d - 1) b`, under the evaluation
`TauCeti.Algebra.WeilRestriction.evalPoints H ψ : (Res G₀)(Breve E) → G₀(Breve E')`. The evaluation
restricts to an isomorphism of the groups `J_b(E)` and `J_c(E')`, for the image `c` of the norm
of `b`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.kottwitzSetWeilRestrictionEquiv`: the bijection
  `B(Res G₀) ≃ B(G₀)`.
* `TauCeti.MaxUnramifiedCompletion.fixedSubgroupWeilRestrictionEquiv`: the isomorphism
  `J_b(E) ≃* J_c(E')`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.mapDomain_kottwitzSetWeilRestrictionEquiv`: naturality in `G₀`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

open AlgHom (mapValue)
open TauCeti.Algebra (WeilRestriction)
open WithConv

namespace TauCeti.MaxUnramifiedCompletion

variable {E E' : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field E'] [ValuativeRel E'] [TopologicalSpace E']
  [IsNonarchimedeanLocalField E'] [Algebra E E'] [ValuativeExtension E E'] [IsUnramified E E']
  [Module.Finite E E'] (H : Type*) [CommRing H] [HopfAlgebra E' H]
  {ψ : Breve E ≃ₐ[E] Breve E'} (hψ : Continuous ψ)

attribute [local instance] IsUnramified.isGalois

omit [Module.Finite E E'] [IsUnramified E E'] in
include hψ in
private theorem frobenius_apply_eq_iterate (x : Breve E) :
    (frobenius E' : Breve E' →ₐ[E'] Breve E') (ψ x) =
      ψ ((⇑(frobenius E))^[inertiaDegree E E'] x) := by
  rw [← AlgEquiv.coe_pow]
  exact (map_frobenius_pow_inertiaDegree (ψ := (ψ : Breve E →ₐ[E] Breve E')) hψ x).symm

/-- **Kottwitz's set of an unramified Weil restriction.** For an unramified extension `E'/E` of
nonarchimedean local fields and an affine group `G₀` over `E'` with coordinate ring `H`, the
bijection `B(Res G₀) ≃ B(G₀)` given by the norm along the Frobenius of `Breve E` and a continuous
isomorphism `ψ : Breve E ≃ₐ[E] Breve E'`. -/
noncomputable def kottwitzSetWeilRestrictionEquiv :
    KottwitzSet E (WeilRestriction E E' H) ≃ KottwitzSet E' H :=
  Algebra.WeilRestriction.twistedConjClassesEquiv H
    (γ := frobeniusAlgEquiv (K := E) (L := E')) (d := inertiaDegree E E') (σ := frobenius E)
    (φ := (frobenius E' : Breve E' →ₐ[E'] Breve E')) (mem_zpowers_frobeniusAlgEquiv E E')
    orderOf_frobeniusAlgEquiv ψ (map_frobenius_symm_algebraMap ψ) (frobenius_apply_eq_iterate hψ)

/-- The bijection sends the class of `b` to the class of the evaluation of the norm
`b * σ b * ⋯ * σ ^ (d - 1) b`, where `d` is the residue degree of `E'/E`, which is its degree. -/
@[simp]
theorem kottwitzSetWeilRestrictionEquiv_mk
    (b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E)) :
    kottwitzSetWeilRestrictionEquiv H hψ (.mk _ b) =
      .mk _ (Algebra.WeilRestriction.evalPoints H (ψ : Breve E →ₐ[E] Breve E')
        ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm (inertiaDegree E E') b)) := by
  rw [kottwitzSetWeilRestrictionEquiv, Algebra.WeilRestriction.twistedConjClassesEquiv_mk]

variable {H} in
/-- The inverse of the bijection sends the class of `a` to the class of any `b` such that the
evaluation of `b` is `a` and the evaluations of `σ b, …, σ ^ (d - 1) b` are trivial. -/
theorem kottwitzSetWeilRestrictionEquiv_symm_mk {a : WithConv (H →ₐ[E'] Breve E')}
    {b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E)}
    (hb : Algebra.WeilRestriction.evalPoints H (ψ : Breve E →ₐ[E] Breve E') b = a)
    (hb' : ∀ i, 0 < i → i < inertiaDegree E E' →
      Algebra.WeilRestriction.evalPoints H (ψ : Breve E →ₐ[E] Breve E')
        ((⇑(mapValue (frobenius E : Breve E →ₐ[E] Breve E)))^[i] b) = 1) :
    (kottwitzSetWeilRestrictionEquiv H hψ).symm (.mk _ a) = .mk _ b := by
  rw [kottwitzSetWeilRestrictionEquiv,
    Algebra.WeilRestriction.twistedConjClassesEquiv_symm_mk _ _ _ _ _ hb hb']

/-- **Naturality in the group.** For a morphism `κ : H →ₐc[E'] H'` of coordinate rings, that is, a
homomorphism of affine groups over `E'`, the bijections commute with the maps on Kottwitz's sets
induced by `κ` and by its Weil restriction. -/
theorem mapDomain_kottwitzSetWeilRestrictionEquiv {H' : Type*} [CommRing H'] [HopfAlgebra E' H']
    (κ : H →ₐc[E'] H') (c : KottwitzSet E (WeilRestriction E E' H')) :
    AlgHom.TwistedConjClasses.mapDomain (frobenius E' : Breve E' →ₐ[E'] Breve E') κ
        (kottwitzSetWeilRestrictionEquiv H' hψ c) =
      kottwitzSetWeilRestrictionEquiv H hψ
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E)
          (Algebra.WeilRestriction.mapBialgHom E E' κ) c) := by
  rw [kottwitzSetWeilRestrictionEquiv, kottwitzSetWeilRestrictionEquiv,
    Algebra.WeilRestriction.mapDomain_twistedConjClassesEquiv]

variable {H}

/-- **The groups `J_b` of an unramified Weil restriction**, on rational points. For a point `b` of
`Res G₀` over `Breve E`, the evaluation restricts to an isomorphism from the group `J_b(E)` of the
`x` with `b * σ x * b⁻¹ = x` to the group `J_c(E')`, where `c` is the evaluation of the norm
`b * σ b * ⋯ * σ ^ (d - 1) b`. -/
noncomputable def fixedSubgroupWeilRestrictionEquiv
    (b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E)) :
    ↥(fixedSubgroup ((MulAut.conj b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E) →* _).comp
      (mapValue (frobenius E : Breve E →ₐ[E] Breve E)))) ≃*
      ↥(fixedSubgroup ((MulAut.conj (Algebra.WeilRestriction.evalPoints H
        (ψ : Breve E →ₐ[E] Breve E')
        ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm (inertiaDegree E E') b)) :
          WithConv (H →ₐ[E'] Breve E') →* _).comp
        (mapValue (frobenius E' : Breve E' →ₐ[E'] Breve E')))) :=
  Algebra.WeilRestriction.fixedSubgroupConjCompEquiv
    (γ := frobeniusAlgEquiv (K := E) (L := E')) (d := inertiaDegree E E') (σ := frobenius E)
    (φ := (frobenius E' : Breve E' →ₐ[E'] Breve E')) (mem_zpowers_frobeniusAlgEquiv E E')
    orderOf_frobeniusAlgEquiv ψ (map_frobenius_symm_algebraMap ψ) (frobenius_apply_eq_iterate hψ) b

/-- The isomorphism `J_b(E) ≃* J_c(E')` is the restriction of the evaluation. -/
@[simp]
theorem coe_fixedSubgroupWeilRestrictionEquiv_apply
    (b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E))
    (x : fixedSubgroup
      ((MulAut.conj b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E) →* _).comp
        (mapValue (frobenius E : Breve E →ₐ[E] Breve E)))) :
    (fixedSubgroupWeilRestrictionEquiv hψ b x : WithConv (H →ₐ[E'] Breve E')) =
      Algebra.WeilRestriction.evalPoints H (ψ : Breve E →ₐ[E] Breve E') x := by
  rw [fixedSubgroupWeilRestrictionEquiv,
    Algebra.WeilRestriction.coe_fixedSubgroupConjCompEquiv_apply]

/-- The evaluations of the iterates under `σ` of the element of `J_b(E)` that corresponds to `y`:
the `i`-th one is the conjugate of `y` by the inverse of the evaluation of
`b * σ b * ⋯ * σ ^ (i - 1) b`. -/
theorem evalPoints_iterate_fixedSubgroupWeilRestrictionEquiv_symm_apply
    (b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E))
    (y : fixedSubgroup ((MulAut.conj (Algebra.WeilRestriction.evalPoints H
      (ψ : Breve E →ₐ[E] Breve E')
      ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm (inertiaDegree E E') b)) :
        WithConv (H →ₐ[E'] Breve E') →* _).comp
      (mapValue (frobenius E' : Breve E' →ₐ[E'] Breve E')))) (i : ℕ) :
    Algebra.WeilRestriction.evalPoints H (ψ : Breve E →ₐ[E] Breve E')
        ((⇑(mapValue (frobenius E : Breve E →ₐ[E] Breve E)))^[i]
          ((fixedSubgroupWeilRestrictionEquiv hψ b).symm y :
            WithConv (WeilRestriction E E' H →ₐ[E] Breve E))) =
      (Algebra.WeilRestriction.evalPoints H (ψ : Breve E →ₐ[E] Breve E')
          ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm i b))⁻¹ *
        (y : WithConv (H →ₐ[E'] Breve E')) *
        Algebra.WeilRestriction.evalPoints H (ψ : Breve E →ₐ[E] Breve E')
          ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm i b) := by
  rw [fixedSubgroupWeilRestrictionEquiv,
    Algebra.WeilRestriction.evalPoints_iterate_fixedSubgroupConjCompEquiv_symm_apply]

end TauCeti.MaxUnramifiedCompletion
