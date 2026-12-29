/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Morphism
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Decent
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.MorphismCentralizer
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The algebraic `σ`-centralizer of a point over `Breve E`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the Frobenius. Let `G = Spec H` be an affine group over `E` and let
`b ∈ G(Breve E)`. The functor

`J_b : A ↦ {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}`

of `E`-algebras `A` is represented by an affine group over `E`, the algebraic `σ`-centralizer of
`b`. It is of finite type if `G` is. This holds for every `b`, because the field fixed by `σ` is `E`
(`TauCeti.CommHopfAlgCat.twistedCentralizer`).

For decent `b` there is a description over a finite extension. Let `E_r ⊆ Breve E` be the unramified
extension of `E` of degree `r` and `ϖ` a unit of `E` whose valuation is not `1`, for instance a
uniformizer. If `b` is decent of period `r` for `ϖ`, then `b` is the image of a decent point `b₀` of
`G(E_r)`, and `J_b` is the `σ`-centralizer of `b₀` for the finite extension `E_r / E`.
In this case `J_b` is smooth if `G` is.

If `b` is decent for a uniformizer `ϖ`, then over `Breve E` the affine group `J_b` becomes
isomorphic to the centralizer of the Newton morphism `ν_b` in `G_{Breve E}`. So, for `G` of finite
type, `J_b` and `G` become isomorphic over `Breve E` if and only if `b` is basic.

## Main definitions and results

* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizer`: the `σ`-centralizer of a point `b` of
  `G(Breve E)`, as an affine group over `E`.
* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerPointsMulEquiv`: it represents the functor `J_b`.
* `TauCeti.MaxUnramifiedCompletion.exists_isDecentPoint_mapValue_eq`: decent points of period `r`
  come from points of `G(E_r)` that are decent of period `r`, with a cocharacter over `E_r`.
* `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizer`: the `σ`-centralizer of a point `b₀` of
  `G(E_r)`, as an affine group over `E`.
* `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizerPointsMulEquiv`: if the image `b` of `b₀` is
  decent of period `r` for `ϖ`, then this affine group represents the functor `J_b` above.
  `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizerPointsIso` is the isomorphism of functors.
* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerIsoFrobeniusCentralizer`: in this case it is
  isomorphic to the `σ`-centralizer of `b`.
* `TauCeti.MaxUnramifiedCompletion.smooth_frobeniusCentralizer`: smoothness.
* `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizerBaseChangeIso`: the isomorphism over
  `Breve E` of `J_b` with the centralizer of `ν_b`, described on points by
  `mapDomain_mkQuotient_comp_frobeniusCentralizerBaseChangeIso_inv` and, in the other direction, by
  `mapValue_productMap_frobeniusCentralizerPointsMulEquiv_mapDomain_hom` in the same namespace.
* `TauCeti.MaxUnramifiedCompletion.exists_baseChange_sigmaCentralizer_iso_mkQuotient_comp_inv_eq`:
  the same for `sigmaCentralizer b`, compatibly with the closed embeddings of both groups into
  `G_{Breve E}`.
* `TauCeti.MaxUnramifiedCompletion.nonempty_baseChange_frobeniusCentralizer_iso_iff_isBasic`: `J_b`
  and `G` are isomorphic over `Breve E` if and only if the class of `b` is basic.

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

section Representability

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Ring H] [HopfAlgebra E H] (b : WithConv (H →ₐ[E] Breve E))

/-- **The algebraic `σ`-centralizer of a point of `G(Breve E)`.** For an affine group `G = Spec H`
over a nonarchimedean local field `E` and any `b ∈ G(Breve E)`, this is the affine group over `E`
whose points over an `E`-algebra `A` are the `g ∈ G(A ⊗[E] Breve E)` with `g b = b σ(g)`
(`sigmaCentralizerPointsMulEquiv`). -/
-- The body is exposed so that the results on `CommHopfAlgCat.twistedCentralizer`, such as the
-- closed embedding of its base change, apply to this group.
@[expose] noncomputable def sigmaCentralizer : _root_.CommHopfAlgCat.{u} E :=
  CommHopfAlgCat.twistedCentralizer (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1) b

/-- The affine group `sigmaCentralizer b` is the general construction
`TauCeti.CommHopfAlgCat.twistedCentralizer` for the Frobenius of `Breve E` and the point `b`. -/
theorem sigmaCentralizer_def : sigmaCentralizer b =
    CommHopfAlgCat.twistedCentralizer (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1) b := (rfl)

/-- The `σ`-centralizer of `b` is of finite type if `G` is. -/
instance finiteType_sigmaCentralizer [Algebra.FiniteType E H] :
    Algebra.FiniteType E (sigmaCentralizer b) :=
  CommHopfAlgCat.finiteType_twistedCentralizer _ b

/-- **The `σ`-centralizer of every point of `G(Breve E)` is representable.** The points of
`sigmaCentralizer b` over an `E`-algebra `A` are the `g ∈ G(A ⊗[E] Breve E)` with
`g b = b σ(g)`. -/
noncomputable def sigmaCentralizerPointsMulEquiv (A : Type u) [CommRing A] [Algebra E A] :
    WithConv (sigmaCentralizer b →ₐ[E] A) ≃*
      AlgHom.twistedCentralizerBaseChange (frobenius E : Breve E →ₐ[E] Breve E) A b :=
  CommHopfAlgCat.twistedCentralizerPointsMulEquiv _ b A

variable (A : Type u) [CommRing A] [Algebra E A] in
/-- The identification `sigmaCentralizerPointsMulEquiv` is the general identification
`TauCeti.CommHopfAlgCat.twistedCentralizerPointsMulEquiv` for the Frobenius of `Breve E` and the
point `b`. -/
theorem sigmaCentralizerPointsMulEquiv_def : sigmaCentralizerPointsMulEquiv b A =
    CommHopfAlgCat.twistedCentralizerPointsMulEquiv
      (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b A := (rfl)

/-- The point of `G(A ⊗[E] Breve E)` that corresponds to a point `x` of `sigmaCentralizer b` is the
image under `x ⊗ id` of the universal point `TauCeti.CommHopfAlgCat.twistedCentralizerPoint`. -/
theorem coe_sigmaCentralizerPointsMulEquiv {A : Type u} [CommRing A] [Algebra E A]
    (x : WithConv (sigmaCentralizer b →ₐ[E] A)) :
    (sigmaCentralizerPointsMulEquiv b A x : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      AlgHom.mapValue (Algebra.TensorProduct.map x.ofConv (.id E (Breve E)))
        (CommHopfAlgCat.twistedCentralizerPoint _ b) :=
  CommHopfAlgCat.coe_twistedCentralizerPointsMulEquiv _ b x

/-- The identification `sigmaCentralizerPointsMulEquiv` is natural in the `E`-algebra `A`. -/
theorem mapValue_sigmaCentralizerPointsMulEquiv {A B : Type u} [CommRing A] [Algebra E A]
    [CommRing B] [Algebra E B] (φ : A →ₐ[E] B) (x : WithConv (sigmaCentralizer b →ₐ[E] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id E (Breve E)))
        (sigmaCentralizerPointsMulEquiv b A x : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      sigmaCentralizerPointsMulEquiv b B (AlgHom.mapValue φ x) :=
  CommHopfAlgCat.mapValue_twistedCentralizerPointsMulEquiv _ b φ x

end Representability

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
  let e (A : CommAlgCat.{w} E) := (frobeniusCentralizerPointsMulEquiv h hϖ A).trans <|
    MulEquiv.subgroupCongr (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup _ _).symm
  NatIso.ofComponents (fun A ↦ (e A).toGrpIso) <| by
    intro A B φ
    exact AlgHom.twistedCentralizerFunctor_naturality
      (F := HopfAlgebra.pointsFunctor (R := E) (H := frobeniusCentralizer b₀))
      (frobenius E : Breve E →ₐ[E] Breve E) φ (e A).toMonoidHom (e B).toMonoidHom fun x ↦
        (mapValue_frobeniusCentralizerPointsMulEquiv h hϖ φ.hom x).symm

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

/-- The points of `frobeniusCentralizer b₀` as elements of the twisted centralizer of the image of
`b₀` in `G(Breve E)`. -/
private noncomputable def frobeniusCentralizerEquiv (A : CommAlgCat.{u} E) :
    HopfAlgebra.points (R := E) (H := frobeniusCentralizer b₀) A ≃*
      AlgHom.twistedCentralizerBaseChange (frobenius E : Breve E →ₐ[E] Breve E) A
        (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) :=
  (frobeniusCentralizerPointsMulEquiv h hϖ A).trans
    (.subgroupCongr (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup _ _).symm)

/-- If `b₀` is a point of `G(E_r)` whose image `b` in `G(Breve E)` is decent of period `r` for a
unit of `E` whose valuation is not `1`, then the `σ`-centralizer of `b` is isomorphic to the
`σ`-centralizer of `b₀` for the finite extension `E_r / E`. The isomorphism matches the points that
correspond to the same `g ∈ G(A ⊗[E] Breve E)`
(`sigmaCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoFrobeniusCentralizer_hom`). -/
noncomputable def sigmaCentralizerIsoFrobeniusCentralizer :
    sigmaCentralizer (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) ≅
      frobeniusCentralizer b₀ :=
  CommHopfAlgCat.twistedCentralizerIsoOfPoints _ _ _ (frobeniusCentralizerEquiv h hϖ)
    fun φ x ↦ mapValue_frobeniusCentralizerPointsMulEquiv h hϖ φ.hom x

variable {A : Type u} [CommRing A] [Algebra E A]

/-- Precomposition with `sigmaCentralizerIsoFrobeniusCentralizer` sends a point of
`frobeniusCentralizer b₀` to the point of the `σ`-centralizer of `b` that corresponds to the same
`g ∈ G(A ⊗[E] Breve E)`. -/
theorem sigmaCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoFrobeniusCentralizer_hom
    (x : WithConv (frobeniusCentralizer b₀ →ₐ[E] A)) :
    (sigmaCentralizerPointsMulEquiv (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) A
      (toConv (x.ofConv.comp ((sigmaCentralizerIsoFrobeniusCentralizer h hϖ).hom.hom :
        sigmaCentralizer (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) →ₐ[E]
          frobeniusCentralizer b₀))) : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      frobeniusCentralizerPointsMulEquiv h hϖ A x := by
  unfold sigmaCentralizerIsoFrobeniusCentralizer
  exact congrArg Subtype.val
    (CommHopfAlgCat.twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom _ _ _
      (frobeniusCentralizerEquiv h hϖ)
      (fun φ x ↦ mapValue_frobeniusCentralizerPointsMulEquiv h hϖ φ.hom x) (.of E A) x)

/-- Precomposition with the inverse of `sigmaCentralizerIsoFrobeniusCentralizer` sends a point of
the `σ`-centralizer of `b` to the point of `frobeniusCentralizer b₀` that corresponds to the same
`g ∈ G(A ⊗[E] Breve E)`. -/
theorem frobeniusCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoFrobeniusCentralizer_inv
    (y : WithConv
      (sigmaCentralizer (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) →ₐ[E] A)) :
    (frobeniusCentralizerPointsMulEquiv h hϖ A
      (toConv (y.ofConv.comp ((sigmaCentralizerIsoFrobeniusCentralizer h hϖ).inv.hom :
        frobeniusCentralizer b₀ →ₐ[E]
          sigmaCentralizer (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀)))) :
        WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      sigmaCentralizerPointsMulEquiv (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) A
        y := by
  unfold sigmaCentralizerIsoFrobeniusCentralizer
  exact congrArg Subtype.val
    (CommHopfAlgCat.apply_comp_twistedCentralizerIsoOfPoints_inv _ _ _
      (frobeniusCentralizerEquiv h hϖ)
      (fun φ x ↦ mapValue_frobeniusCentralizerPointsMulEquiv h hϖ φ.hom x) (.of E A) y)

end Points

section BaseChange

variable {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}

/-- If the image of `b₀` is decent of period `r` with cocharacter `l`, for a unit `π`, then the norm
of `b₀` is `l(π)`. The number of factors is written as the order of the Frobenius of `E_r`. -/
private theorem twistedNorm_orderOf_eq {π : (Breve E)ˣ}
    (h : IsDecentPoint (frobenius E) π
      (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) r l) :
    AlgHom.baseChangePointsMulEquiv (k := E) (K := Breve E)
      (AlgHom.mapValue (unramifiedExtensionEmbedding E r) ((AlgHom.mapValue
        ((frobeniusAlgEquiv (K := E) (L := unr[E, r]) : _ ≃ₐ[E] _) : _ →ₐ[E] _)).twistedNorm
          (orderOf (frobeniusAlgEquiv (K := E) (L := unr[E, r]))) b₀)) =
      Cocharacter.pointsHom (Breve E) l π := by
  rw [AlgHom.mapValue_twistedNorm unramifiedExtensionEmbedding_comp_frobeniusAlgEquiv,
    orderOf_frobeniusAlgEquiv, IsUnramified.inertiaDegree_eq_finrank,
    finrank_unramifiedExtension h.pos.ne', h.twistedNorm_eq]

/-- **The `σ`-centralizer of a decent point of a smooth group is smooth.** Here the image of `b₀` in
`G(Breve E)` is decent of period `r`, for any unit `π` of `Breve E`. -/
theorem smooth_frobeniusCentralizer [Algebra.Smooth E H] {π : (Breve E)ˣ}
    (h : IsDecentPoint (frobenius E) π
      (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) r l) :
    Algebra.Smooth E (frobeniusCentralizer b₀) := by
  -- Over `Breve E` the group becomes the centralizer of the point `l(π)`.
  let i := CommHopfAlgCat.sigmaCentralizerBaseChangeIso (T := Breve E)
    (unramifiedExtensionEmbedding E r) (fun _ ↦ by simp) (mem_zpowers_frobeniusAlgEquiv _ _) b₀
    (congrArg (fun x ↦ HopfIdeal.pointCentralizer {x}) (twistedNorm_orderOf_eq h))
  have := Cocharacter.smooth_quotient_pointCentralizer_singleton_pointsHom (K := Breve E)
    (H := Breve E ⊗[E] H) l π
  exact (CommHopfAlgCat.smooth_baseChange_iff (K := Breve E)).1 <|
    Algebra.Smooth.of_equiv (_root_.CommHopfAlgCat.ofIso i.symm).toAlgEquiv

section Newton

variable {π : 𝒪[E]} (hπ : Irreducible π) (hϖ : (ϖ : E) = π)
  (h : IsDecentPoint (frobenius E) (Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ)
    (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) r l)

include hπ hϖ h in
/-- The centralizer in `G_{Breve E}` of the norm of `b₀` is the centralizer of `ν_b`. -/
private theorem pointCentralizer_twistedNorm_eq :
    HopfIdeal.pointCentralizer {(AlgHom.baseChangePointsMulEquiv (k := E) (K := Breve E)
      (AlgHom.mapValue (unramifiedExtensionEmbedding E r) ((AlgHom.mapValue
        ((frobeniusAlgEquiv (K := E) (L := unr[E, r]) : _ ≃ₐ[E] _) : _ →ₐ[E] _)).twistedNorm
          (orderOf (frobeniusAlgEquiv (K := E) (L := unr[E, r]))) b₀)))} =
      BialgHom.centralizerHopfIdeal (R := Breve E) (H := Breve E ⊗[E] H)
        (newtonHom (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀)) := by
  have hunit (n : ℤ) (hn : n ≠ 0) :
      IsUnit (1 - ((Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ ^ n : (Breve E)ˣ) :
        Breve E)) := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ one_ne_zero (α := Breve E) ?_
    exact eq_zero_of_frobenius_pow_eq_zpow_mul (hϖ ▸ hπ.isUniformizer_valuation.val_lt_one.ne) 1 n
      hn 1 (by simpa using sub_eq_zero.1 h0)
  rw [twistedNorm_orderOf_eq h]
  exact (Cocharacter.pointCentralizer_singleton_pointsHom (R := Breve E) (H := Breve E ⊗[E] H) l
    hunit).trans <|
      h.leviDefiningHopfIdeal_eq_centralizerHopfIdeal_maxUnramifiedCompletion_newtonHom hπ
        (by rw [Units.coe_map, MonoidHom.coe_ofClass, hϖ])

/-- **Over `Breve E`, the `σ`-centralizer is the centralizer of the Newton morphism.** Let `ϖ` be a
uniformizer of `E`, and let the image `b` of `b₀` in `G(Breve E)` be decent of period `r` for `ϖ`.
The base change to `Breve E` of the affine group `J_b` over `E` is isomorphic to the centralizer in
`G_{Breve E}` of the Newton morphism `ν_b`. -/
noncomputable def frobeniusCentralizerBaseChangeIso :
    CommHopfAlgCat.baseChange (K := Breve E) (frobeniusCentralizer b₀) ≅
      newtonHomCentralizer (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) :=
  CommHopfAlgCat.sigmaCentralizerBaseChangeIso (T := Breve E) (unramifiedExtensionEmbedding E r)
    (fun _ ↦ by simp) (mem_zpowers_frobeniusAlgEquiv _ _) b₀
    (pointCentralizer_twistedNorm_eq hπ hϖ h)

/-- On points, the isomorphism `frobeniusCentralizerBaseChangeIso`, followed by the inclusion of the
centralizer of `ν_b` into `G_{Breve E}`, sends `g ∈ G(A ⊗[E] Breve E)` with `b σ(g) = g b` to its
image in `G(A)` under the multiplication `A ⊗[E] Breve E → A`, for every `Breve E`-algebra `A`. -/
theorem mapDomain_mkQuotient_comp_frobeniusCentralizerBaseChangeIso_inv {A : Type w} [CommRing A]
    [Algebra E A] [Algebra (Breve E) A] [IsScalarTower E (Breve E) A]
    (y : WithConv (CommHopfAlgCat.baseChange (K := Breve E) (frobeniusCentralizer b₀)
      →ₐ[Breve E] A)) :
    BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _ ≫
        (frobeniusCentralizerBaseChangeIso hπ hϖ h).inv).hom y =
      AlgHom.baseChangePointsMulEquiv (k := E) (K := Breve E)
        (AlgHom.mapValue (Algebra.TensorProduct.productMap (.id E A)
            (IsScalarTower.toAlgHom E (Breve E) A))
          (frobeniusCentralizerPointsMulEquiv h (hϖ ▸ hπ.isUniformizer_valuation.val_lt_one.ne) A
            ((AlgHom.baseChangePointsMulEquiv (k := E)).symm y))) := by
  rw [coe_frobeniusCentralizerPointsMulEquiv, AlgHom.mapValue_mapValue,
    AlgHom.productMap_comp_lTensor]
  unfold frobeniusCentralizerBaseChangeIso
  exact (CommHopfAlgCat.mapDomain_mkQuotient_comp_sigmaCentralizerBaseChangeIso_inv
    (T := Breve E) ..).trans (CommHopfAlgCat.coe_sigmaCentralizerBaseChangePointsMulEquiv ..)

/-- On points, `frobeniusCentralizerBaseChangeIso` sends a point `x` of the centralizer of `ν_b`
over a `Breve E`-algebra `A` to the point `g ∈ G(A ⊗[E] Breve E)` of `J_b` whose image in `G(A)`
under the multiplication `A ⊗[E] Breve E → A` is `x`. -/
theorem mapValue_productMap_frobeniusCentralizerPointsMulEquiv_mapDomain_hom {A : Type w}
    [CommRing A] [Algebra E A] [Algebra (Breve E) A] [IsScalarTower E (Breve E) A]
    (x : WithConv (newtonHomCentralizer (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀)
      →ₐ[Breve E] A)) :
    AlgHom.baseChangePointsMulEquiv (k := E) (K := Breve E)
        (AlgHom.mapValue (Algebra.TensorProduct.productMap (.id E A)
            (IsScalarTower.toAlgHom E (Breve E) A))
          (frobeniusCentralizerPointsMulEquiv h (hϖ ▸ hπ.isUniformizer_valuation.val_lt_one.ne) A
            ((AlgHom.baseChangePointsMulEquiv (k := E)).symm
              (BialgHom.mapDomain (frobeniusCentralizerBaseChangeIso hπ hϖ h).hom.hom x)))) =
      BialgHom.mapDomain
        (_root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _).hom x := by
  rw [coe_frobeniusCentralizerPointsMulEquiv, AlgHom.mapValue_mapValue,
    AlgHom.productMap_comp_lTensor]
  unfold frobeniusCentralizerBaseChangeIso
  exact (CommHopfAlgCat.coe_sigmaCentralizerBaseChangePointsMulEquiv ..).symm.trans
    (CommHopfAlgCat.coe_sigmaCentralizerBaseChangePointsMulEquiv_mapDomain_hom (T := Breve E) ..)

omit [ValuativeRel unr[E, r]] [TopologicalSpace unr[E, r]] [IsNonarchimedeanLocalField unr[E, r]]
  [ValuativeExtension E unr[E, r]] in
include hπ hϖ in
/-- **Over `Breve E`, the `σ`-centralizer of a decent point is the centralizer of the Newton
morphism, as a closed subgroup of `G_{Breve E}`.** Let `ϖ` be a uniformizer of `E`, and let
`b ∈ G(Breve E)` be decent for `ϖ`. There is an isomorphism `e` from the base change to `Breve E` of
the `σ`-centralizer of `b` to the centralizer of `ν_b` that is compatible with the closed embeddings
of both groups into `G_{Breve E}`. The embedding of the `σ`-centralizer is
`TauCeti.CommHopfAlgCat.toBaseChangeTwistedCentralizer`. The compatibility determines `e`, because
the coordinate map of the other embedding is surjective. -/
theorem exists_baseChange_sigmaCentralizer_iso_mkQuotient_comp_inv_eq
    {b : WithConv (H →ₐ[E] Breve E)}
    (h : IsDecentPoint (frobenius E) (Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ) b r l) :
    ∃ e : CommHopfAlgCat.baseChange (K := Breve E) (sigmaCentralizer b) ≅ newtonHomCentralizer b,
      _root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _ ≫ e.inv =
        CommHopfAlgCat.toBaseChangeTwistedCentralizer
          (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b := by
  have hv : valuation E ϖ ≠ 1 := hϖ ▸ hπ.isUniformizer_valuation.val_lt_one.ne
  have : NeZero r := ⟨h.pos.ne'⟩
  let := finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) unr[E, r]
  let := finiteIntermediateFieldTopology E (AlgebraicClosure E) unr[E, r]
  have := finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) unr[E, r]
  have := finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) unr[E, r]
  obtain ⟨b₀, -, rfl, -⟩ := exists_isDecentPoint_mapValue_eq h hv
  let i := sigmaCentralizerIsoFrobeniusCentralizer h hv
  let e := (CommHopfAlgCat.baseChangeFunctor (K := Breve E)).mapIso i ≪≫
    frobeniusCentralizerBaseChangeIso hπ hϖ h
  -- On points, the left side is the embedding of the `σ`-centralizer into `G_{Breve E}`.
  have key {A : Type u} [CommRing A] [Algebra E A] [Algebra (Breve E) A]
      [IsScalarTower E (Breve E) A] (y : WithConv (CommHopfAlgCat.baseChange (K := Breve E)
        (sigmaCentralizer (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀)) →ₐ[Breve E] A)) :
      BialgHom.mapDomain
          (_root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _ ≫ e.inv).hom y =
        AlgHom.baseChangePointsMulEquiv (k := E) (K := Breve E)
          (AlgHom.mapValue (Algebra.TensorProduct.productMap (.id E A)
              (IsScalarTower.toAlgHom E (Breve E) A))
            (sigmaCentralizerPointsMulEquiv _ A
              ((AlgHom.baseChangePointsMulEquiv (k := E)).symm y))) := by
    -- The points of the two groups over `E` that correspond to `y` give the same `g`.
    have hy : (frobeniusCentralizerPointsMulEquiv h hv A
        ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (BialgHom.mapDomain
          (CommHopfAlgCat.baseChangeMap (K := Breve E) i.inv).hom y)) :
            WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
        sigmaCentralizerPointsMulEquiv _ A ((AlgHom.baseChangePointsMulEquiv (k := E)).symm y) := by
      rw [CommHopfAlgCat.hom_baseChangeMap, BialgHom.baseChangePointsMulEquiv_symm_mapDomain,
        BialgHom.mapDomain_apply]
      exact frobeniusCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoFrobeniusCentralizer_inv ..
    calc
      _ = BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient (.of (Breve E) (Breve E ⊗[E] H)) _ ≫
              (frobeniusCentralizerBaseChangeIso hπ hϖ h).inv).hom
            (BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap (K := Breve E) i.inv).hom y) := by
        simp only [e, Iso.trans_inv, Functor.mapIso_inv, _root_.CommHopfAlgCat.hom_comp,
          BialgHom.mapDomain_comp, MonoidHom.comp_apply]
      _ = _ := mapDomain_mkQuotient_comp_frobeniusCentralizerBaseChangeIso_inv hπ hϖ h _
      _ = _ := by rw [hy]
  refine ⟨e, _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ ?_⟩
  -- Evaluate at the universal point of the `σ`-centralizer over `Breve E`.
  have huniv := key (toConv (.id (Breve E) _))
  rw [sigmaCentralizerPointsMulEquiv_def] at huniv
  replace huniv :=
    huniv.trans (CommHopfAlgCat.mapDomain_toBaseChangeTwistedCentralizer _ _ _).symm
  exact (BialgHom.mapDomain_apply_apply ..).symm.trans <|
    congr(($huniv).ofConv x).trans (BialgHom.mapDomain_apply_apply ..)

include hπ hϖ h in
/-- **`J_b` is a form of `G` exactly when `b` is basic.** Let `G` be of finite type, let `ϖ` be a
uniformizer of `E`, and let the image `b` of `b₀` in `G(Breve E)` be decent of period `r` for `ϖ`.
Then `J_b` and `G` become isomorphic over `Breve E` if and only if the class of `b` is basic. -/
theorem nonempty_baseChange_frobeniusCentralizer_iso_iff_isBasic [Algebra.FiniteType E H] :
    Nonempty (CommHopfAlgCat.baseChange (K := Breve E) (frobeniusCentralizer b₀) ≅
        CommHopfAlgCat.baseChange (K := Breve E) (.of E H)) ↔
      KottwitzSet.IsBasic
        (.mk _ (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) : KottwitzSet E H) := by
  have : IsNoetherianRing (Breve E ⊗[E] H) :=
    Algebra.FiniteType.isNoetherianRing (Breve E) (Breve E ⊗[E] H)
  let i := frobeniusCentralizerBaseChangeIso hπ hϖ h
  calc _ ↔ _ := i.isoCongrLeft.nonempty_congr
    _ ↔ _ := _root_.CommHopfAlgCat.nonempty_quotient_iso_iff (H := .of (Breve E) (Breve E ⊗[E] H))
    _ ↔ _ := KottwitzSet.isBasic_mk_iff_centralizerHopfIdeal_eq_bot.symm

end Newton

end BaseChange

end TauCeti.MaxUnramifiedCompletion
