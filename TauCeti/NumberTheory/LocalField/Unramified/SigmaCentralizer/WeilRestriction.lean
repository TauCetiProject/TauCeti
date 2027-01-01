/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.WeilRestriction
public import TauCeti.NumberTheory.LocalField.Unramified.Completion.Tower
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Basic

/-!
# The algebraic `σ`-centralizer of a point of an unramified Weil restriction

Let `E'/E` be an unramified extension of nonarchimedean local fields of degree `d`, let `G₀` be an
affine group over `E'` with coordinate ring `H`, and let `Res G₀` be its Weil restriction to `E`.
Let `σ` be the Frobenius of `Breve E` and let `ψ : Breve E ≃ₐ[E] Breve E'` be a continuous
isomorphism, for instance `TauCeti.MaxUnramifiedCompletion.breveTowerEquiv E E'`.

For a point `b` of `Res G₀` over `Breve E` let `c` be the image in `G₀(Breve E')` of the norm
`b * σ b * ⋯ * σ ^ (d - 1) b`. This file proves that

`J_b ≅ Res J_c`

as affine groups over `E`. On points over an `E`-algebra `A` this identifies `J_b(A)` with
`J_c(E' ⊗[E] A)`. For `A = E` it is the isomorphism `J_b(E) ≃* J_c(E')` of
`TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.WeilRestriction`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerWeilRestrictionIso`: the isomorphism
  `J_b ≅ Res J_c`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.evalPoints_mapDomain_sigmaCentralizerWeilRestrictionIso_hom` and
  `TauCeti.MaxUnramifiedCompletion.pointsMulEquiv_mapDomain_sigmaCentralizerWeilRestrictionIso_inv`:
  the isomorphism and its inverse on points.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

open CategoryTheory WithConv
open AlgHom (mapValue)
open TauCeti.Algebra (WeilRestriction)
open TauCeti.Algebra.WeilRestriction (evalPoints pointsMulEquiv)
open scoped TensorProduct

universe u

namespace TauCeti.MaxUnramifiedCompletion

variable {E E' H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field E'] [ValuativeRel E'] [TopologicalSpace E']
  [IsNonarchimedeanLocalField E'] [Algebra E E'] [ValuativeExtension E E'] [IsUnramified E E']
  [Module.Finite E E'] [CommRing H] [HopfAlgebra E' H]
  {ψ : Breve E ≃ₐ[E] Breve E'} (hψ : Continuous ψ)
  (b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E))

attribute [local instance] IsUnramified.isGalois

/-- **The groups `J_b` of an unramified Weil restriction.** Let `E'/E` be an unramified extension of
nonarchimedean local fields of degree `d`. For a point `b` of `Res G₀` over `Breve E`, the algebraic
`σ`-centralizer of `b` is the Weil restriction of the algebraic `σ`-centralizer of the point `c` of
`G₀` over `Breve E'`, where `c` is the evaluation of the norm `b * σ b * ⋯ * σ ^ (d - 1) b`. -/
noncomputable def sigmaCentralizerWeilRestrictionIso :
    sigmaCentralizer b ≅ _root_.CommHopfAlgCat.of E (WeilRestriction E E' (sigmaCentralizer
      (evalPoints H (ψ : Breve E →ₐ[E] Breve E')
        ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm (inertiaDegree E E') b)))) :=
  CommHopfAlgCat.twistedCentralizerWeilRestrictionIso
    (γ := frobeniusAlgEquiv (K := E) (L := E')) (d := inertiaDegree E E') (σ := frobenius E)
    (φ := (frobenius E' : Breve E' →ₐ[E'] Breve E')) (mem_zpowers_frobeniusAlgEquiv E E')
    orderOf_frobeniusAlgEquiv ψ (map_frobenius_symm_algebraMap ψ) (frobenius_map_eq_map_iterate hψ)
    (fun _ ↦ frobenius_eq_self_iff.1) (fun _ ↦ frobenius_eq_self_iff.1) b

variable {A : Type u} [CommRing A] [Algebra E A]

/-- **The isomorphism `J_b ≅ Res J_c` on points.** Let `x` be a point of `Res J_c` over `A`. The
evaluation in `G₀((E' ⊗[E] A) ⊗[E'] Breve E')` of the corresponding point of `J_b` is the point of
`J_c` over `E' ⊗[E] A` that is given by `x`. -/
theorem evalPoints_mapDomain_sigmaCentralizerWeilRestrictionIso_hom
    (x : WithConv (WeilRestriction E E' (sigmaCentralizer
      (evalPoints H (ψ : Breve E →ₐ[E] Breve E')
        ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm (inertiaDegree E E') b)))
          →ₐ[E] A)) :
    evalPoints H (Algebra.TensorProduct.congrInsertBaseChangeLeft E' A ψ).toAlgHom
        (sigmaCentralizerPointsMulEquiv b A (BialgHom.mapDomain
          (sigmaCentralizerWeilRestrictionIso hψ b).hom.hom x)) =
      (sigmaCentralizerPointsMulEquiv _ (E' ⊗[E] A) (pointsMulEquiv E E' _ A x) :
        WithConv (H →ₐ[E'] (E' ⊗[E] A) ⊗[E'] Breve E')) := by
  rw [sigmaCentralizerPointsMulEquiv_def, sigmaCentralizerPointsMulEquiv_def,
    sigmaCentralizerWeilRestrictionIso]
  exact CommHopfAlgCat.evalPoints_mapDomain_twistedCentralizerWeilRestrictionIso_hom
    _ _ _ _ _ _ _ _ x

/-- **The inverse of the isomorphism `J_b ≅ Res J_c` on points.** A point `y` of `J_b` over `A` goes
to the point of `Res J_c` that is given by the evaluation of `y` in
`G₀((E' ⊗[E] A) ⊗[E'] Breve E')`. -/
theorem pointsMulEquiv_mapDomain_sigmaCentralizerWeilRestrictionIso_inv
    (y : WithConv (sigmaCentralizer b →ₐ[E] A)) :
    (sigmaCentralizerPointsMulEquiv _ (E' ⊗[E] A) (pointsMulEquiv E E' _ A
        (BialgHom.mapDomain (sigmaCentralizerWeilRestrictionIso hψ b).inv.hom y)) :
        WithConv (H →ₐ[E'] (E' ⊗[E] A) ⊗[E'] Breve E')) =
      evalPoints H (Algebra.TensorProduct.congrInsertBaseChangeLeft E' A ψ).toAlgHom
        (sigmaCentralizerPointsMulEquiv b A y) := by
  rw [sigmaCentralizerPointsMulEquiv_def, sigmaCentralizerPointsMulEquiv_def,
    sigmaCentralizerWeilRestrictionIso]
  exact CommHopfAlgCat.pointsMulEquiv_mapDomain_twistedCentralizerWeilRestrictionIso_inv
    _ _ _ _ _ _ _ _ y

end TauCeti.MaxUnramifiedCompletion
