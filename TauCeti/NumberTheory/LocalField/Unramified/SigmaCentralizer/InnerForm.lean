/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.InnerForm
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.InnerTwist
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Newton

/-!
# The `σ`-centralizer of a basic element is an inner form

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius, `G` an affine group over `E` and `b ∈ G(Breve E)`. The `σ`-centralizer
`J_b` (`TauCeti.MaxUnramifiedCompletion.sigmaCentralizer`) has a closed embedding
`i : (J_b)_{Breve E} → G_{Breve E}`. This file shows that `i` is an isomorphism if and only if the
class of `b` in Kottwitz's set `B(G)` is basic. In this case the inverse `ψ` of `i` satisfies

`σ(ψ) = ψ ∘ Ad(b)`,

so `J_b` is the inner twist of `G` by `b`. Conversely, `b` is basic if this equation has a solution
`ψ : G_{Breve E} ≅ G'_{Breve E}` for some affine group `G'` over `E`. So the basic elements are
exactly the elements by which `G` can be twisted.

For basic `b` this gives the bijection `B(J_b) ≃ B(G)`, `[c] ↦ [i(c) b]`. It sends the class of `1`
to the class of `b`, and it matches the basic classes. It reduces questions about a basic class of
`G` to questions about the class of `1` of an inner form.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerBaseChangeIsoOfIsBasic`: for basic `b`, the
  isomorphism between `J_b` and `G` over `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.sigmaCentralizerEquiv`: for basic `b`, the bijection
  `B(J_b) ≃ B(G)`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.isIso_toBaseChangeTwistedCentralizer_iff_isBasic`: `i` is an
  isomorphism if and only if `b` is basic. In this case
  `TauCeti.MaxUnramifiedCompletion.KottwitzSet.IsBasic.toBaseChangeTwistedCentralizer_injective`
  gives the injectivity of its coordinate map.
* `TauCeti.MaxUnramifiedCompletion.scalarConj_sigmaCentralizerBaseChangeIsoOfIsBasic_hom`:
  `σ(ψ) = ψ ∘ Ad(b)`.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.sigmaCentralizerEquiv_def`: the bijection
  `B(J_b) ≃ B(G)` is the general bijection `AlgHom.TwistedConjClasses.innerTwistEquiv` for `ψ`.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.sigmaCentralizerEquiv_mk`,
  `TauCeti.MaxUnramifiedCompletion.KottwitzSet.sigmaCentralizerEquiv_symm_mk`,
  `TauCeti.MaxUnramifiedCompletion.KottwitzSet.sigmaCentralizerEquiv_mk_one`,
  `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_sigmaCentralizerEquiv_iff`: the values of
  the bijection `B(J_b) ≃ B(G)`, and its effect on basic classes.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_iff_exists_scalarConj_eq`: `b` is basic if
  and only if `G` has an inner twist by `b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.4.
-/

public section

open CategoryTheory ValuativeRel WithConv
open TauCeti.CommHopfAlgCat TauCeti.GaloisPoints
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] Breve E)}

/-- **The embedding `(J_b)_{Breve E} → G_{Breve E}` is an isomorphism if and only if `b` is basic.**
Here `G` is any affine group over `E`. If `G` is of finite type, then `b` is already basic when
there is any isomorphism `(J_b)_{Breve E} ≅ G_{Breve E}`
(`TauCeti.MaxUnramifiedCompletion.nonempty_baseChange_sigmaCentralizer_iso_iff_isBasic`). -/
theorem isIso_toBaseChangeTwistedCentralizer_iff_isBasic :
    IsIso (toBaseChangeTwistedCentralizer
      (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b) ↔
      KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H) := by
  rw [KottwitzSet.isBasic_mk_iff_centralizerHopfIdeal_eq_bot,
    ← kerOfSurjective_toBaseChangeTwistedCentralizer, HopfIdeal.kerOfSurjective_eq_bot_iff]
  exact (ConcreteCategory.isIso_iff_bijective _).trans
    (and_iff_left (toBaseChangeTwistedCentralizer_surjective _ b))

namespace KottwitzSet

/-- For basic `b` the coordinate map of the closed embedding `(J_b)_{Breve E} → G_{Breve E}` is
injective, so the image of the embedding is all of `G_{Breve E}`. -/
theorem IsBasic.toBaseChangeTwistedCentralizer_injective
    (hb : IsBasic (.mk _ b : KottwitzSet E H)) :
    Function.Injective (toBaseChangeTwistedCentralizer
      (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b).hom :=
  have := isIso_toBaseChangeTwistedCentralizer_iff_isBasic.2 hb
  (ConcreteCategory.bijective_of_isIso (toBaseChangeTwistedCentralizer
    (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b)).1

end KottwitzSet

variable (hb : KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H))

/-- For basic `b`, the isomorphism `ψ : G_{Breve E} ≅ (J_b)_{Breve E}`, as an isomorphism of
coordinate rings in the opposite direction. Its inverse is the closed embedding
`(J_b)_{Breve E} → G_{Breve E}`. -/
noncomputable def sigmaCentralizerBaseChangeIsoOfIsBasic :
    baseChange (K := Breve E) (sigmaCentralizer b) ≅
      baseChange (K := Breve E) (_root_.CommHopfAlgCat.of E H) :=
  haveI := isIso_toBaseChangeTwistedCentralizer_iff_isBasic.2 hb
  (asIso (toBaseChangeTwistedCentralizer
      (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b)).symm

/-- The inverse of `sigmaCentralizerBaseChangeIsoOfIsBasic hb` is the coordinate map of the closed
embedding `(J_b)_{Breve E} → G_{Breve E}`. This is not a `simp` lemma, because it would prevent the
cancellation of `(sigmaCentralizerBaseChangeIsoOfIsBasic hb).hom` with its inverse. -/
theorem sigmaCentralizerBaseChangeIsoOfIsBasic_inv :
    (sigmaCentralizerBaseChangeIsoOfIsBasic hb).inv = toBaseChangeTwistedCentralizer
      (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b :=
  (rfl)

/-- **For basic `b`, the group `J_b` is the inner twist of `G` by `b`**: the isomorphism
`ψ : G_{Breve E} ≅ (J_b)_{Breve E}` satisfies `σ(ψ) = ψ ∘ Ad(b)`. -/
theorem scalarConj_sigmaCentralizerBaseChangeIsoOfIsBasic_hom :
    (sigmaCentralizerBaseChangeIsoOfIsBasic hb).hom.hom.scalarConj (frobenius E) =
      ((sigmaCentralizerBaseChangeIsoOfIsBasic hb).hom ≫
        (conjIso (equiv E (_root_.CommHopfAlgCat.of E H) (Breve E) b)).hom).hom :=
  scalarConj_hom_of_inv_eq_toBaseChangeTwistedCentralizer (L := Breve E)
    (sigmaCentralizerBaseChangeIsoOfIsBasic_inv hb)

namespace KottwitzSet

/-- **The bijection `B(J_b) ≃ B(G)` for basic `b`**, given by `[c] ↦ [i(c) b]` for the homomorphism
`i : J_b(Breve E) → G(Breve E)` (`sigmaCentralizerEquiv_mk`). -/
noncomputable def sigmaCentralizerEquiv : KottwitzSet E (sigmaCentralizer b) ≃ KottwitzSet E H :=
  AlgHom.TwistedConjClasses.innerTwistEquiv (sigmaCentralizerBaseChangeIsoOfIsBasic hb) b
    (scalarConj_sigmaCentralizerBaseChangeIsoOfIsBasic_hom hb)

/-- The bijection `sigmaCentralizerEquiv` is the general bijection
`AlgHom.TwistedConjClasses.innerTwistEquiv` for the isomorphism `ψ : G_{Breve E} ≅ (J_b)_{Breve E}`
given by `sigmaCentralizerBaseChangeIsoOfIsBasic`. -/
theorem sigmaCentralizerEquiv_def : sigmaCentralizerEquiv hb =
    AlgHom.TwistedConjClasses.innerTwistEquiv (sigmaCentralizerBaseChangeIsoOfIsBasic hb) b
      (scalarConj_sigmaCentralizerBaseChangeIsoOfIsBasic_hom hb) :=
  (rfl)

/-- The bijection sends the class of `c ∈ J_b(Breve E) ⊆ G(Breve E ⊗[E] Breve E)` to the class of
`c' b`, where `c' ∈ G(Breve E)` is the image of `c` under the multiplication
`Breve E ⊗[E] Breve E → Breve E`. -/
@[simp]
theorem sigmaCentralizerEquiv_mk (c : WithConv (sigmaCentralizer b →ₐ[E] Breve E)) :
    sigmaCentralizerEquiv hb (.mk _ c) =
      .mk _ (AlgHom.mapValue (Algebra.TensorProduct.lmul' E)
        (sigmaCentralizerPointsMulEquiv b (Breve E) c : WithConv (H →ₐ[E] _)) * b) := by
  rw [sigmaCentralizerEquiv_def, AlgHom.TwistedConjClasses.innerTwistEquiv_mk,
    sigmaCentralizerBaseChangeIsoOfIsBasic_inv, sigmaCentralizerPointsMulEquiv_def]
  exact congrArg (fun x ↦ MonoidHom.TwistedConjClasses.mk _ (x * b))
    (equiv_symm_mapOver_toBaseChangeTwistedCentralizer (L := Breve E) _ b c)

/-- The inverse bijection sends the class of `d` to the class of `ψ(d b⁻¹)`, for the isomorphism
`ψ : G_{Breve E} ≅ (J_b)_{Breve E}` given by `sigmaCentralizerBaseChangeIsoOfIsBasic`. -/
@[simp]
theorem sigmaCentralizerEquiv_symm_mk (d : WithConv (H →ₐ[E] Breve E)) :
    (sigmaCentralizerEquiv hb).symm (.mk _ d) =
      .mk _ ((equiv E (sigmaCentralizer b) (Breve E)).symm
        (mapOver (sigmaCentralizerBaseChangeIsoOfIsBasic hb).hom
          (equiv E (_root_.CommHopfAlgCat.of E H) (Breve E) (d * b⁻¹)))) := by
  rw [sigmaCentralizerEquiv_def]
  exact AlgHom.TwistedConjClasses.innerTwistEquiv_symm_mk
    (sigmaCentralizerBaseChangeIsoOfIsBasic hb) b _ d

/-- The bijection `B(J_b) ≃ B(G)` sends the class of `1` to the class of `b`. -/
theorem sigmaCentralizerEquiv_mk_one :
    sigmaCentralizerEquiv hb (.mk _ 1) = .mk _ b := by
  rw [sigmaCentralizerEquiv_mk, map_one, Subgroup.coe_one, map_one]
  exact congrArg (MonoidHom.TwistedConjClasses.mk _) (one_mul b)

/-- A class in `B(J_b)` is basic if and only if its image in `B(G)` is basic. -/
@[simp]
theorem isBasic_sigmaCentralizerEquiv_iff {x : KottwitzSet E (sigmaCentralizer b)} :
    IsBasic (sigmaCentralizerEquiv hb x) ↔ x.IsBasic := by
  rw [sigmaCentralizerEquiv_def]
  exact isBasic_innerTwistEquiv_iff _

/-- **The basic elements are the elements by which `G` can be twisted.** The class of `b` is basic
if and only if there are an affine group `G'` over `E` and an isomorphism
`ψ : G_{Breve E} ≅ G'_{Breve E}` with `σ(ψ) = ψ ∘ Ad(b)`. If it is, then `G'` can be taken to be
`J_b`. -/
theorem isBasic_mk_iff_exists_scalarConj_eq : IsBasic (.mk _ b : KottwitzSet E H) ↔
    ∃ (H' : _root_.CommHopfAlgCat.{u} E)
      (e : baseChange (K := Breve E) H' ≅ baseChange (K := Breve E) (_root_.CommHopfAlgCat.of E H)),
      e.hom.hom.scalarConj (frobenius E) =
        (e.hom ≫ (conjIso (equiv E (_root_.CommHopfAlgCat.of E H) (Breve E) b)).hom).hom :=
  ⟨fun hb ↦ ⟨_, _, scalarConj_sigmaCentralizerBaseChangeIsoOfIsBasic_hom hb⟩,
    fun ⟨_, _, h⟩ ↦ isBasic_mk_of_scalarConj_eq h⟩

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
