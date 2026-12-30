/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.MorphismCentralizer
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Newton
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange

/-!
# The algebraic `σ`-centralizer over `Breve E`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius, `G = Spec H` an affine group over `E` and `b ∈ G(Breve E)`. The
`σ`-centralizer `J_b` is the affine group over `E` with

`J_b(A) = {g ∈ G(A ⊗[E] Breve E) | g b = b σ(g)}`

(`TauCeti.MaxUnramifiedCompletion.sigmaCentralizer`), and `(J_b)_{Breve E}` is a closed subgroup of
`G_{Breve E}` (`TauCeti.CommHopfAlgCat.toBaseChangeTwistedCentralizer`). This file shows that it is
the centralizer of the Newton morphism `ν_b`, for every affine group `G` and every `b`. It is not
assumed that `b` is decent or that `G` is of finite type.

It follows that `J_b` is smooth if `G` is. For `G` of finite type it also follows that `J_b` and `G`
become isomorphic over `Breve E` if and only if the class of `b` is basic.

## Main definitions and results

* `TauCeti.MaxUnramifiedCompletion.kerOfSurjective_toBaseChangeTwistedCentralizer`: as closed
  subgroups of `G_{Breve E}`, the group `(J_b)_{Breve E}` is the centralizer of `ν_b`.
* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerBaseChangeIso`: the resulting isomorphism from
  `(J_b)_{Breve E}` to the centralizer of `ν_b`.
* `TauCeti.MaxUnramifiedCompletion.smooth_sigmaCentralizer`: `J_b` is smooth if `G` is.
* `TauCeti.MaxUnramifiedCompletion.nonempty_baseChange_sigmaCentralizer_iso_iff_isBasic`: `J_b` is a
  form of `G` if and only if `b` is basic.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), 1.12–1.16, for decent `b`.
-/

public section

open CategoryTheory ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] (b : WithConv (H →ₐ[E] Breve E))

/-- **Over `Breve E`, the `σ`-centralizer is the centralizer of the Newton morphism**, as a closed
subgroup of `G_{Breve E}`, for every `b ∈ G(Breve E)`. The left side is the ideal of the closed
embedding `(J_b)_{Breve E} → G_{Breve E}`. -/
theorem kerOfSurjective_toBaseChangeTwistedCentralizer :
    HopfIdeal.kerOfSurjective
        (CommHopfAlgCat.toBaseChangeTwistedCentralizer
          (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b).hom
        (CommHopfAlgCat.toBaseChangeTwistedCentralizer_surjective _ b) =
      BialgHom.centralizerHopfIdeal (R := Breve E) (H := Breve E ⊗[E] H) (newtonHom b) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hπ]
  exact CommHopfAlgCat.kerOfSurjective_toBaseChangeTwistedCentralizer (L := Breve E) _ b _ _ _
    fun _ ↦ exists_minimalPeriod_frobenius_eq E

/-- The isomorphism from the base change of `J_b` to `Breve E` to the centralizer of the Newton
morphism `ν_b`. It is compatible with the closed embeddings of both groups into `G_{Breve E}`
(`mkQuotient_comp_sigmaCentralizerBaseChangeIso_inv`). -/
noncomputable def sigmaCentralizerBaseChangeIso :
    CommHopfAlgCat.baseChange (K := Breve E) (sigmaCentralizer b) ≅ newtonHomCentralizer b :=
  (_root_.CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq _ _
    (kerOfSurjective_toBaseChangeTwistedCentralizer b)).symm

/-- The isomorphism `sigmaCentralizerBaseChangeIso b` is compatible with the closed embeddings of
`(J_b)_{Breve E}` and of the centralizer of `ν_b` into `G_{Breve E}`. This determines the
isomorphism, because the coordinate map `mkQuotient` of the second embedding is surjective. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_sigmaCentralizerBaseChangeIso_inv :
    _root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _ ≫
        (sigmaCentralizerBaseChangeIso b).inv =
      CommHopfAlgCat.toBaseChangeTwistedCentralizer
        (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b :=
  _root_.CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom _ _
    (kerOfSurjective_toBaseChangeTwistedCentralizer b)

/-- The coordinate map of `(J_b)_{Breve E} → G_{Breve E}`, followed by
`(sigmaCentralizerBaseChangeIso b).hom`, is the coordinate map of the embedding of the centralizer
of `ν_b`. -/
@[simp]
theorem toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIso_hom :
    CommHopfAlgCat.toBaseChangeTwistedCentralizer
        (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b ≫
          (sigmaCentralizerBaseChangeIso b).hom =
      _root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _ :=
  ((Iso.eq_comp_inv _).1 (mkQuotient_comp_sigmaCentralizerBaseChangeIso_inv b).symm)

-- `@[reassoc]` leaves the left side as `(i ≫ e.hom) ≫ h`: the codomain of `i` and the domain of
-- `e.hom` agree only after unfolding `sigmaCentralizer`, which `simp` does not do for
-- `Category.assoc`. So the reassociated form is stated by hand.
/-- The reassociated form of
`toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIso_hom`, for a composite with a
further homomorphism `h`. -/
@[simp]
theorem toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIso_hom_assoc
    {Z : _root_.CommHopfAlgCat (Breve E)} (h : newtonHomCentralizer b ⟶ Z) :
    CommHopfAlgCat.toBaseChangeTwistedCentralizer
        (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b ≫
          (sigmaCentralizerBaseChangeIso b).hom ≫ h =
      _root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _ ≫ h :=
  (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ h) <|
    toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIso_hom b

/-- **The `σ`-centralizer of a point of a smooth group is smooth**, in every characteristic. -/
instance smooth_sigmaCentralizer [Algebra.Smooth E H] : Algebra.Smooth E (sigmaCentralizer b) := by
  have hc := BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal
    (H := .of (Breve E) (Breve E ⊗[E] H)) (newtonHom b)
  rw [smoothCommHopfAlgProperty_iff] at hc
  refine (CommHopfAlgCat.smooth_baseChange_iff (K := Breve E)).1 ?_
  have : Algebra.Smooth (Breve E) (newtonHomCentralizer b) := hc
  exact Algebra.Smooth.of_equiv
    (_root_.CommHopfAlgCat.ofIso (sigmaCentralizerBaseChangeIso b).symm).toAlgEquiv

/-- **`J_b` is a form of `G` exactly when `b` is basic.** Let `G` be of finite type. Then `J_b` and
`G` become isomorphic over `Breve E` if and only if the class of `b` is basic. -/
theorem nonempty_baseChange_sigmaCentralizer_iso_iff_isBasic [Algebra.FiniteType E H] :
    Nonempty (CommHopfAlgCat.baseChange (K := Breve E) (sigmaCentralizer b) ≅
        CommHopfAlgCat.baseChange (K := Breve E) (.of E H)) ↔
      KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H) := by
  have : IsNoetherianRing (Breve E ⊗[E] H) :=
    Algebra.FiniteType.isNoetherianRing (Breve E) (Breve E ⊗[E] H)
  calc _ ↔ _ := (sigmaCentralizerBaseChangeIso b).isoCongrLeft.nonempty_congr
    _ ↔ _ := _root_.CommHopfAlgCat.nonempty_quotient_iso_iff (H := .of (Breve E) (Breve E ⊗[E] H))
    _ ↔ _ := KottwitzSet.isBasic_mk_iff_centralizerHopfIdeal_eq_bot.symm

end TauCeti.MaxUnramifiedCompletion
