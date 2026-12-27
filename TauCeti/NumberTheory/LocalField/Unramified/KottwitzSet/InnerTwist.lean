/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.InnerTwist
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint

/-!
# Kottwitz's set of an inner twist

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` its arithmetic Frobenius. Let `G` and `G'` be affine groups over `E`. An
isomorphism `ψ : G_{Breve E} ≅ G'_{Breve E}` and an element `b ∈ G(Breve E)` with

`σ(ψ) = ψ ∘ Ad(b)`

define the bijection `[c] ↦ [ψ⁻¹(c) b]` from `B(G')` to `B(G)`
(`AlgHom.TwistedConjClasses.innerTwistEquiv`). This file compares the Newton morphisms on the two
sides. The formula is

`ν_{ψ⁻¹(c) b} = ν_b · ψ⁻¹(ν_c)`,

and `ν_b` is central. So the bijection translates the Newton morphism by a central homomorphism, and
it matches the basic classes of `B(G')` with those of `B(G)`. The class of `1` goes to the class of
`b`, which is therefore basic. So an element `b` whose class is not basic satisfies
`σ(ψ) = ψ ∘ Ad(b)` for no `G'` and `ψ`.

For `G' = G` and `ψ = id` the condition says that `b` is central. In this case the formula is
`ν_{b c} = ν_b ν_c`. If `G` is commutative, for instance a torus, it holds for all `b` and `c`.

As usual, `ψ` is given by its coordinate map `e`, in the opposite direction.

## Main results

* `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_innerTwist`: the formula for the Newton
  morphism.
* `TauCeti.MaxUnramifiedCompletion.isCentralPoint_newtonHom_of_scalarConj_eq`,
  `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_of_scalarConj_eq`: `ν_b` is central, and
  the class of `b` is basic.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_innerTwistEquiv_iff`: a class in `B(G')` is
  basic if and only if its image in `B(G)` is basic.
* `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_mul_of_isCentralPoint`,
  `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_mul`: the Newton morphism of a product `b c`,
  for central `b` and for commutative `G`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.4.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat TauCeti.GaloisPoints
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

section InnerTwist

variable {H H' : _root_.CommHopfAlgCat.{u} E}
  {e : baseChange (K := Breve E) H' ≅ baseChange (K := Breve E) H}
  {b : WithConv (H →ₐ[E] Breve E)}
  (h : e.hom.hom.scalarConj (frobenius E) =
    (e.hom ≫ (conjIso (equiv E H (Breve E) b)).hom).hom)

include h in
/-- The relation `σ(ψ) = ψ ∘ Ad(b)` in the form `ψ⁻¹ = Ad(b) ∘ σ(ψ⁻¹)`. -/
private theorem scalarConj_inv_comp :
    (e.inv.hom.scalarConj (frobenius E)).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) b)).toBialgHom = e.inv.hom := by
  have hinv := congrArg _root_.CommHopfAlgCat.Hom.hom (conjIso_hom_comp_scalarConj_inv h)
  rwa [_root_.CommHopfAlgCat.hom_comp, conjIso_def, CommHopfAlgCat.innerConjugationIso_hom_hom,
    baseChangeEquiv_apply, MulEquiv.symm_apply_apply] at hinv

include h in
/-- If `σ(ψ) = ψ ∘ Ad(b)` for an isomorphism `ψ : G_{Breve E} ≅ G'_{Breve E}`, then the Newton
morphism `ν_b` is central. -/
theorem isCentralPoint_newtonHom_of_scalarConj_eq :
    HopfAlgebra.IsCentralPoint (R := Breve E) (H := Breve E ⊗[E] H)
      (toConv (newtonHom b).toAlgHom) :=
  isCentralPoint_newtonHom_of_injective (scalarConj_inv_comp h)
    (_root_.CommHopfAlgCat.ofIso e.symm).injective

include h in
/-- **The Newton morphism under an inner twist.** If `σ(ψ) = ψ ∘ Ad(b)` for an isomorphism
`ψ : G_{Breve E} ≅ G'_{Breve E}`, then `ν_{ψ⁻¹(c) b} = ν_b ψ⁻¹(ν_c)` for `c ∈ G'(Breve E)`. -/
theorem toConv_newtonHom_innerTwist (c : WithConv (H' →ₐ[E] Breve E)) :
    toConv (newtonHom ((equiv E H (Breve E)).symm (mapOver e.inv (equiv E H' (Breve E) c)) *
        b)).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv ((newtonHom c).comp
        (e.inv.hom : Breve E ⊗[E] H →ₐc[Breve E] Breve E ⊗[E] H')).toAlgHom :=
  toConv_newtonHom_eq_mul (scalarConj_inv_comp h) <| by
    have hc := baseChangeEquiv_mapOver e.inv (equiv E H' (Breve E) c)
    rw [baseChangeEquiv_apply, baseChangeEquiv_apply, MulEquiv.symm_apply_apply] at hc
    rw [map_mul, hc]

namespace KottwitzSet

include h in
/-- If `σ(ψ) = ψ ∘ Ad(b)` for an isomorphism `ψ : G_{Breve E} ≅ G'_{Breve E}`, then the class of `b`
is basic. -/
theorem isBasic_mk_of_scalarConj_eq : IsBasic (.mk _ b : KottwitzSet E H) :=
  isBasic_mk_iff.mpr (isCentralPoint_newtonHom_of_scalarConj_eq h)

/-- **Inner twists match the basic classes**: a class in `B(G')` is basic if and only if its image
under the bijection `[c] ↦ [ψ⁻¹(c) b]` to `B(G)` is basic. -/
theorem isBasic_innerTwistEquiv_iff {x : KottwitzSet E H'} :
    IsBasic (AlgHom.TwistedConjClasses.innerTwistEquiv e b h x : KottwitzSet E H) ↔
      x.IsBasic := by
  obtain ⟨c, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.innerTwistEquiv_mk, isBasic_mk_iff, isBasic_mk_iff,
    toConv_newtonHom_innerTwist h]
  refine ((isCentralPoint_newtonHom_of_scalarConj_eq h).isCentralPoint_mul_iff_right).trans ?_
  have hc := HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff
    (_root_.CommHopfAlgCat.ofIso e.symm) (toConv (newtonHom c).toAlgHom)
  rwa [BialgHom.mapDomain_toConv_toAlgHom, coe_ofIso] at hc

end KottwitzSet

end InnerTwist

section Central

variable {H : Type u} [CommRing H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] Breve E)}

/-- A central point `b` satisfies `σ(id) = id ∘ Ad(b)`. -/
private theorem scalarConj_refl (hb : HopfAlgebra.IsCentralPoint b) :
    (Iso.refl (baseChange (K := Breve E) (.of E H))).hom.hom.scalarConj (frobenius E) =
      ((Iso.refl (baseChange (K := Breve E) (.of E H))).hom ≫
        (conjIso (equiv E H (Breve E) b)).hom).hom := by
  have hconj : conjIso (H := .of E H) (equiv E H (Breve E) b) = Iso.refl _ := by
    rwa [conjIso_def, CommHopfAlgCat.innerConjugationIso_eq_refl_iff, baseChangeEquiv_apply,
      ← HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  rw [hconj, Iso.refl_hom, Category.comp_id, hom_id_eq_bialgHom_id,
    AlgEquiv.scalarConj_bialgHom_id]

/-- **Translation by a central point**: if `b` is central, then `ν_{b c} = ν_b ν_c`. -/
theorem toConv_newtonHom_mul_of_isCentralPoint (hb : HopfAlgebra.IsCentralPoint b)
    (c : WithConv (H →ₐ[E] Breve E)) :
    toConv (newtonHom (b * c)).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv (newtonHom c).toAlgHom := by
  have h := toConv_newtonHom_innerTwist (scalarConj_refl hb) c
  rw [Iso.refl_inv, mapOver_id, MonoidHom.id_apply, MulEquiv.symm_apply_apply,
    ← (hb.commute c).eq] at h
  exact h

/-- For a commutative group `G`, for instance a torus, `b ↦ ν_b` is multiplicative. -/
theorem toConv_newtonHom_mul [Coalgebra.IsCocomm E H] (b c : WithConv (H →ₐ[E] Breve E)) :
    toConv (newtonHom (b * c)).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv (newtonHom c).toAlgHom :=
  toConv_newtonHom_mul_of_isCentralPoint (HopfAlgebra.isCentralPoint_of_isCocomm b) c

/-- Translation by a central point preserves the basic classes and the non-basic classes. -/
theorem KottwitzSet.isBasic_mk_mul_iff_of_isCentralPoint (hb : HopfAlgebra.IsCentralPoint b)
    (c : WithConv (H →ₐ[E] Breve E)) :
    IsBasic (.mk _ (b * c) : KottwitzSet E H) ↔ IsBasic (.mk _ c : KottwitzSet E H) := by
  have h := isBasic_innerTwistEquiv_iff (scalarConj_refl hb) (x := .mk _ c)
  rwa [AlgHom.TwistedConjClasses.innerTwistEquiv_mk, Iso.refl_inv, mapOver_id, MonoidHom.id_apply,
    MulEquiv.symm_apply_apply, ← (hb.commute c).eq] at h

end Central

end TauCeti.MaxUnramifiedCompletion
