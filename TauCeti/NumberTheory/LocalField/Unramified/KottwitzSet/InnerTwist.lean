/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.InnerTwist

/-!
# Kottwitz's set of an inner twist

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` its arithmetic Frobenius. Let `G` and `G'` be affine groups over `E`. An
isomorphism `ψ : G_{Breve E} ≅ G'_{Breve E}` and an element `b ∈ G(Breve E)` with

`σ(ψ) = ψ ∘ Ad(b)`

define the bijection `[c] ↦ [ψ⁻¹(c) b]` from `B(G')` to `B(G)`
(`AlgHom.TwistedConjClasses.innerTwistEquiv`). This file shows that it matches the basic classes.
The Newton morphisms on the two sides are related by the formula

`ν_{ψ⁻¹(c) b} = ν_b · ψ⁻¹(ν_c)`,

and `ν_b` is central (`TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_innerTwist`,
`TauCeti.MaxUnramifiedCompletion.isCentralPoint_newtonHom_of_scalarConj_eq`). So the bijection
translates the Newton morphism by a central homomorphism, and it matches the basic classes of
`B(G')` with those of `B(G)`. The class of `1` goes to the class of `b`, which is therefore basic.
So an element `b` whose class is not basic satisfies `σ(ψ) = ψ ∘ Ad(b)` for no `G'` and `ψ`.

For `G' = G` and `ψ = id` the condition says that `b` is central, and the bijection is translation
by `b`.

As usual, `ψ` is given by its coordinate map `e`, in the opposite direction.

## Main results

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_of_scalarConj_eq`: the class of `b` is
  basic.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_innerTwistEquiv_iff`: a class in `B(G')` is
  basic if and only if its image in `B(G)` is basic.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_mul_iff_of_isCentralPoint`: translation by
  a central point preserves the basic and the non-basic classes.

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

namespace KottwitzSet

include h in
/-- If `σ(ψ) = ψ ∘ Ad(b)` for an isomorphism `ψ : G_{Breve E} ≅ G'_{Breve E}`, then the class of `b`
is basic. -/
theorem isBasic_mk_of_scalarConj_eq : IsBasic (.mk _ b : KottwitzSet E H) :=
  isBasic_mk_iff.mpr (isCentralPoint_newtonHom_of_scalarConj_eq h)

/-- **Inner twists match the basic classes**: a class in `B(G')` is basic if and only if its image
under the bijection `[c] ↦ [ψ⁻¹(c) b]` to `B(G)` is basic. -/
@[simp]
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

/-- Translation by a central point preserves the basic classes and the non-basic classes. -/
theorem KottwitzSet.isBasic_mk_mul_iff_of_isCentralPoint (hb : HopfAlgebra.IsCentralPoint b)
    (c : WithConv (H →ₐ[E] Breve E)) :
    IsBasic (.mk _ (b * c) : KottwitzSet E H) ↔ IsBasic (.mk _ c : KottwitzSet E H) := by
  have h := isBasic_innerTwistEquiv_iff (scalarConj_refl_hom_of_isCentralPoint (H := .of E H) hb)
    (x := .mk _ c)
  rwa [AlgHom.TwistedConjClasses.innerTwistEquiv_mk, Iso.refl_inv, mapOver_id, MonoidHom.id_apply,
    MulEquiv.symm_apply_apply, ← (hb.commute c).eq] at h

end Central

end TauCeti.MaxUnramifiedCompletion
