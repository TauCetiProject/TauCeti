/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Decent
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# The algebraic `σ`-centralizer of a decent point over `Breve E`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius, `E_r ⊆ Breve E` the unramified extension of `E` of degree `r`, and `ϖ`
a unit of `E` whose valuation is not `1`, for instance a uniformizer. Let `G = Spec H` be an affine
group over `E` and let `b ∈ G(Breve E)` be decent of period `r` for `ϖ`. Then `b` is the image of a
decent point `b₀` of `G(E_r)`, and the functor

`J_b : A ↦ {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}`

of `E`-algebras `A` is represented by an affine group over `E`, the `σ`-centralizer of `b₀`. It is
of finite type if `G` is.

## Main definitions and results

* `TauCeti.MaxUnramifiedCompletion.exists_isDecentPoint_mapValue_eq`: decent points of period `r`
  come from points of `G(E_r)` that are decent of period `r`, with a cocharacter over `E_r`.
* `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizer`: the `σ`-centralizer of a point `b₀` of
  `G(E_r)`, as an affine group over `E`.
* `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizerPointsMulEquiv`: if the image `b` of `b₀` is
  decent of period `r` for `ϖ`, then this affine group represents the functor `J_b` above.
  `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizerPointsIso` is the isomorphism of functors.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), 1.12–1.16.
-/

public section

open CategoryTheory IntermediateField ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u v w

/-- The unramified extension `E_r` of `E` of degree `r`. -/
local notation "unr[" E ", " r "]" => unramifiedExtension E (AlgebraicClosure E) r

attribute [local instance] isUnramified_unramifiedExtension

section Descent

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Semiring H] [Bialgebra E H] {r : ℕ} {ϖ : Eˣ}
  [ValuativeRel unr[E, r]] [TopologicalSpace unr[E, r]] [IsNonarchimedeanLocalField unr[E, r]]
  [ValuativeExtension E unr[E, r]]

/-- Let `ϖ` be a unit of `E` whose valuation is not `1`. A decent point of `G(Breve E)` of period
`r` for `ϖ` is the image of a point of `G(E_r)` that is decent of period `r` for `ϖ`, with a
cocharacter over `E_r`. -/
theorem exists_isDecentPoint_mapValue_eq {b : WithConv (H →ₐ[E] Breve E)}
    {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (h : IsDecentPoint (frobenius E) (Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ) b r l)
    (hϖ : valuation E ϖ ≠ 1) :
    ∃ (b₀ : WithConv (H →ₐ[E] unr[E, r]))
      (l₀ : unr[E, r] ⊗[E] H →ₐc[unr[E, r]] LaurentPolynomial unr[E, r]),
      AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀ = b ∧
        IsDecentPoint (frobeniusAlgEquiv (K := E))
          (Units.map (algebraMap E unr[E, r] : E →* unr[E, r]) ϖ) b₀ r l₀ :=
  h.exists_isDecentPoint_mapValue_eq (ι := unramifiedExtensionEmbedding E r) (by simp)
    (eq_zero_of_frobenius_pow_eq_zpow_mul hϖ r) (unramifiedExtensionEmbedding E r).injective
    (fixedPoints_frobenius_pow h.pos.ne') frobenius_unramifiedExtensionEmbedding
    (by ext; simp)

end Descent

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] {r : ℕ} {ϖ : Eˣ}
  [ValuativeRel unr[E, r]] [TopologicalSpace unr[E, r]] [IsNonarchimedeanLocalField unr[E, r]]
  [ValuativeExtension E unr[E, r]]

/-- **The algebraic `σ`-centralizer.** The affine group over `E` attached to a point `b₀` of
`G(E_r)`, whose points over an `E`-algebra `A` are the `g ∈ G(A ⊗[E] E_r)` with `b₀ σ(g) = g b₀`,
for the Frobenius `σ` of `E_r`. If the image of `b₀` in `G(Breve E)` is decent of period `r` for a
unit of `E` whose valuation is not `1`, then this is the algebraic `σ`-centralizer of the image
(`frobeniusCentralizerPointsMulEquiv`). -/
-- The body is exposed because `coe_frobeniusCentralizerPointsMulEquiv` applies
-- `CommHopfAlgCat.sigmaCentralizerPointsMulEquiv` to points of this group. This is not an `abbrev`,
-- because instance search then does not find the multiplication on the points over the field `E`.
@[expose] noncomputable def frobeniusCentralizer (b₀ : WithConv (H →ₐ[E] unr[E, r])) :
    _root_.CommHopfAlgCat.{u} E :=
  CommHopfAlgCat.sigmaCentralizer
    ((frobeniusAlgEquiv (K := E) (L := unr[E, r]) : _ ≃ₐ[E] _) : _ →ₐ[E] _) b₀

/-- The affine group `frobeniusCentralizer b₀` is the general construction
`TauCeti.CommHopfAlgCat.sigmaCentralizer` for the Frobenius of `E_r / E` and the point `b₀`. -/
theorem frobeniusCentralizer_def (b₀ : WithConv (H →ₐ[E] unr[E, r])) :
    frobeniusCentralizer b₀ = CommHopfAlgCat.sigmaCentralizer
      ((frobeniusAlgEquiv (K := E) (L := unr[E, r]) : _ ≃ₐ[E] _) : _ →ₐ[E] _) b₀ := (rfl)

variable {b₀ : WithConv (H →ₐ[E] unr[E, r])}

/-- The `σ`-centralizer is of finite type if `G` is. -/
instance finiteType_frobeniusCentralizer [Algebra.FiniteType E H] :
    Algebra.FiniteType E (frobeniusCentralizer b₀) :=
  CommHopfAlgCat.finiteType_sigmaCentralizer _ b₀

section Points

variable {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
  (h : IsDecentPoint (frobenius E) (Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ)
    (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) r l) (hϖ : valuation E ϖ ≠ 1)

/-- **The `σ`-centralizer of a decent point of `G(Breve E)` is representable.** Let `ϖ` be a unit of
`E` whose valuation is not `1`, and let the image `b` of `b₀` in `G(Breve E)` be decent of period
`r` for `ϖ`. The affine group `frobeniusCentralizer b₀` over `E` represents the functor that sends
an `E`-algebra `A` to the group of all `g ∈ G(A ⊗[E] Breve E)` with `b σ(g) = g b`. -/
noncomputable def frobeniusCentralizerPointsMulEquiv (A : Type w) [CommRing A] [Algebra E A] :
    WithConv (frobeniusCentralizer b₀ →ₐ[E] A) ≃*
      ↥(fixedSubgroup ((frobenius E : Breve E →ₐ[E] Breve E).innerTwist A
        (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀))) :=
  h.sigmaCentralizerPointsMulEquiv (eq_zero_of_frobenius_pow_eq_zpow_mul hϖ r)
    (unramifiedExtensionEmbedding E r).injective (fixedPoints_frobenius_pow h.pos.ne')
    unramifiedExtensionEmbedding_comp_frobeniusAlgEquiv A

/-- The point of `G(A ⊗[E] Breve E)` that corresponds to a point `x` of `frobeniusCentralizer b₀` is
the image of the point of `G(A ⊗[E] E_r)` that corresponds to `x`. -/
@[simp]
theorem coe_frobeniusCentralizerPointsMulEquiv {A : Type w} [CommRing A] [Algebra E A]
    (x : WithConv (frobeniusCentralizer b₀ →ₐ[E] A)) :
    (frobeniusCentralizerPointsMulEquiv h hϖ A x : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      AlgHom.mapValue (Algebra.TensorProduct.map (.id E A) (unramifiedExtensionEmbedding E r))
        (CommHopfAlgCat.sigmaCentralizerPointsMulEquiv _ b₀ A x) := by
  rw [frobeniusCentralizerPointsMulEquiv]
  exact h.coe_sigmaCentralizerPointsMulEquiv _ _ _ _ x

/-- The point of `frobeniusCentralizer b₀` that corresponds to a point `g` of the `σ`-centralizer
over `Breve E` corresponds to the point of `G(A ⊗[E] E_r)` with image `g` in
`G(A ⊗[E] Breve E)`. -/
theorem mapValue_map_frobeniusCentralizerPointsMulEquiv_symm {A : Type w} [CommRing A] [Algebra E A]
    (g : fixedSubgroup ((frobenius E : Breve E →ₐ[E] Breve E).innerTwist A
      (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀))) :
    AlgHom.mapValue (Algebra.TensorProduct.map (.id E A) (unramifiedExtensionEmbedding E r))
      (CommHopfAlgCat.sigmaCentralizerPointsMulEquiv _ b₀ A
        ((frobeniusCentralizerPointsMulEquiv h hϖ A).symm g) :
          WithConv (H →ₐ[E] A ⊗[E] unr[E, r])) = g := by
  rw [frobeniusCentralizerPointsMulEquiv]
  exact h.mapValue_map_sigmaCentralizerPointsMulEquiv_symm _ _ _ _ g

/-- The identification `frobeniusCentralizerPointsMulEquiv` is natural in the `E`-algebra `A`. -/
theorem mapValue_frobeniusCentralizerPointsMulEquiv {A : Type v} {B : Type w} [CommRing A]
    [Algebra E A] [CommRing B] [Algebra E B] (φ : A →ₐ[E] B)
    (x : WithConv (frobeniusCentralizer b₀ →ₐ[E] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id E (Breve E)))
        (frobeniusCentralizerPointsMulEquiv h hϖ A x : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      frobeniusCentralizerPointsMulEquiv h hϖ B (AlgHom.mapValue φ x) := by
  rw [frobeniusCentralizerPointsMulEquiv, frobeniusCentralizerPointsMulEquiv]
  exact h.mapValue_sigmaCentralizerPointsMulEquiv _ _ _ _ φ x

/-- **The affine group `frobeniusCentralizer b₀` represents the functor `J_b`**, for the image `b`
of `b₀` in `G(Breve E)`: the identifications `frobeniusCentralizerPointsMulEquiv`, as an isomorphism
of group-valued functors on commutative `E`-algebras. -/
noncomputable def frobeniusCentralizerPointsIso :
    HopfAlgebra.pointsFunctor (R := E) (H := frobeniusCentralizer b₀) ≅
      AlgHom.twistedCentralizerFunctor.{u, u, w} (frobenius E : Breve E →ₐ[E] Breve E)
        (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) :=
  NatIso.ofComponents
    (fun A ↦ ((frobeniusCentralizerPointsMulEquiv h hϖ A).trans <| MulEquiv.subgroupCongr
      (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup _ _).symm).toGrpIso) <| by
    intro A B φ
    refine GrpCat.ext fun x ↦ Subtype.ext ?_
    -- `GrpCat.comp_apply` does not rewrite here, because the values of the two functors are groups
    -- of points only after unfolding the functors. `refine` and `exact` unfold them.
    refine (mapValue_frobeniusCentralizerPointsMulEquiv h hϖ φ.hom x).symm.trans ?_
    exact (AlgHom.coe_twistedCentralizerFunctor_map_apply _ _ φ
      (MulEquiv.subgroupCongr (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup _ _).symm
        (frobeniusCentralizerPointsMulEquiv h hϖ A x))).symm

/-- The component of `frobeniusCentralizerPointsIso` at `A` is
`frobeniusCentralizerPointsMulEquiv`. -/
@[simp]
theorem frobeniusCentralizerPointsIso_hom_app (A : CommAlgCat.{w} E) :
    (frobeniusCentralizerPointsIso h hϖ).hom.app A =
      GrpCat.ofHom ((frobeniusCentralizerPointsMulEquiv h hϖ A).trans <| MulEquiv.subgroupCongr
        (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup _ _).symm).toMonoidHom :=
  (rfl)

/-- The component of the inverse of `frobeniusCentralizerPointsIso` at `A` is the inverse of
`frobeniusCentralizerPointsMulEquiv`. -/
@[simp]
theorem frobeniusCentralizerPointsIso_inv_app (A : CommAlgCat.{w} E) :
    (frobeniusCentralizerPointsIso h hϖ).inv.app A =
      GrpCat.ofHom ((frobeniusCentralizerPointsMulEquiv h hϖ A).trans <| MulEquiv.subgroupCongr
        (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup _ _).symm).symm.toMonoidHom :=
  (rfl)

/-- On points, `frobeniusCentralizerPointsIso` is `frobeniusCentralizerPointsMulEquiv`.

This is not a `simp` lemma, because `frobeniusCentralizerPointsIso_hom_app` already rewrites its
left side. -/
theorem coe_frobeniusCentralizerPointsIso_hom_app_apply (A : CommAlgCat.{w} E)
    (x : WithConv (frobeniusCentralizer b₀ →ₐ[E] A)) :
    Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange (frobenius E) A
        (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀))
      ((frobeniusCentralizerPointsIso h hϖ).hom.app A x) =
        frobeniusCentralizerPointsMulEquiv h hϖ A x :=
  (rfl)

/-- On points, the inverse of `frobeniusCentralizerPointsIso` is the inverse of
`frobeniusCentralizerPointsMulEquiv`.

This is not a `simp` lemma, because `frobeniusCentralizerPointsIso_inv_app` already rewrites its
left side. -/
theorem frobeniusCentralizerPointsIso_inv_app_apply (A : CommAlgCat.{w} E)
    (y : AlgHom.twistedCentralizerBaseChange (frobenius E : Breve E →ₐ[E] Breve E) A
      (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀)) :
    (frobeniusCentralizerPointsIso h hϖ).inv.app A y =
      (frobeniusCentralizerPointsMulEquiv h hϖ A).symm
        (MulEquiv.subgroupCongr (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup _ _) y) :=
  (rfl)

end Points

end TauCeti.MaxUnramifiedCompletion
