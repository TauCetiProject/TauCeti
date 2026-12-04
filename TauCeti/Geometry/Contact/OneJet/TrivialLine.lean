/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.OneJet.Connection
public import TauCeti.Geometry.Contact.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Splitting
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The Cartan form of the first jets of the trivial line bundle

Let `M × ℝ → M` be the trivial real line bundle over a manifold `M`, with first-jet bundle
`J¹(M × ℝ)` and its Cartan form (`TauCeti.FirstJetBundle.cartanForm`), which reads `dz - A dq` in
the charts of `J¹(M × ℝ)`. A first jet over `q` is a pair `(z, A)` of a value and a derivative
`A ∈ T*_q M`. Give the bundle the connection `∇ = d + a` of a smooth one-form `a`. Its connection
splitting (`TauCeti.FirstJetBundle.connectionDiffeomorph`) sends a first jet to its value `z` and
its covariant derivative `p = A + z a_q`. Ordering the two components as a covector and a number
gives the diffeomorphism

`Φ_a : J¹(M × ℝ) ≃ T*M × ℝ`, `(q, z, A) ↦ (q, A + z a_q, z)`

(`TauCeti.FirstJetBundle.trivialLineDiffeomorph a`). It sends the first jet of a function `σ` to
its covariant one-jet `(q, dσ + σ a, σ)` (`TauCeti.FirstJetBundle.trivialLineDiffeomorph_jet`).

On `T*M × ℝ` the connection gives the one-form `θ_a = ∇z - p = dz + z a - λ`
(`TauCeti.CotangentBundle.connectionOneJetForm a`). This file shows that `Φ_a` identifies the two
models of the contact structure of the one-jet space: it pulls `θ_a` back to the Cartan form
(`TauCeti.FirstJetBundle.mpullback_trivialLineDiffeomorph_connectionOneJetForm_apply`), since

`dz + z a(dq) - (A + z a)(dq) = dz - A dq`.

So its differential carries the Cartan distribution onto `ker θ_a`
(`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_kerDistribution_connectionOneJetForm`). For
the flat connection `a = 0` the model form is `dz - λ`, which is `dz - Σ pᵢ dqᵢ` in coordinates
(`TauCeti.FirstJetBundle.mpullback_trivialLineDiffeomorph_zero_contactization_apply`).

Changing the connection from `d + a` to `d + b` changes the splitting by the fibre shift
`(q, p, z) ↦ (q, p - z (a - b)_q, z)` of `T*M × ℝ`
(`TauCeti.FirstJetBundle.trivialLineDiffeomorph_symm_trans`, with
`TauCeti.CotangentBundle.connectionShift`). This is the trivial-line case of the
difference-of-connections law of the splittings
(`TauCeti.FirstJetBundle.connectionDiffeomorph_symm_trans_apply`). The shift pulls `θ_b` back to
`θ_a` (`TauCeti.CotangentBundle.mpullback_connectionShift_connectionOneJetForm`), so the models of
two connections are strictly contactomorphic.

## Main definitions

* `TauCeti.FirstJetBundle.trivialLineDiffeomorph a`: the diffeomorphism `J¹(M × ℝ) ≃ T*M × ℝ`
  of the connection `d + a`.

## Main results

* `TauCeti.FirstJetBundle.trivialLineDiffeomorph_apply`: `Φ_a` sends `(q, z, A)` to
  `(q, A + z a_q, z)`.
* `TauCeti.FirstJetBundle.trivialLineDiffeomorph_apply_eq_connectionEquiv`: `Φ_a` is the
  connection splitting of `d + a`.
* `TauCeti.FirstJetBundle.mpullback_trivialLineDiffeomorph_connectionOneJetForm_apply`: `Φ_a`
  pulls `θ_a = dz + z a - λ` back to the Cartan form.
* `TauCeti.FirstJetBundle.cartanDistribution_eq_comap_kerDistribution_connectionOneJetForm`: the
  differential of `Φ_a` identifies the Cartan distribution with `ker θ_a`.
* `TauCeti.FirstJetBundle.trivialLineDiffeomorph_symm_trans`: a change of connection is the fibre
  shift by the difference of the connection forms.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  Springer (1993), §17 (connections and first jets).
* D. J. Saunders, *The Geometry of Jet Bundles*, London Math. Soc. Lecture Note Series 142,
  Chapter 4 (first-order jet bundles and their contact structure).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

namespace FirstJetBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The splitting of the flat connection -/

/-- The direct sum `(M × ℝ) ⊕ T*M`, with the trivial line first, is diffeomorphic to
`T*M × ℝ` by exchanging the two components. -/
private def trivialLineProdDiffeomorph :
    TotalSpace (ℝ × (E →L[ℝ] ℝ)) (Trivial M ℝ ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)
      ≃ₘ⟮I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)), (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)⟯
      CotangentBundle I M × ℝ where
  toFun w := (⟨w.proj, w.snd.2⟩, w.snd.1)
  invFun w := ⟨w.1.proj, (w.2, w.1.snd)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    Bundle.Prod.contMDiff_snd.prodMk (Trivial.contMDiff_mk_iff.1 Bundle.Prod.contMDiff_fst).2
  contMDiff_invFun := fun w ↦ Bundle.contMDiffAt_totalSpace_prod_iff.2
    ⟨Trivial.contMDiffAt_mk_iff.2
      ⟨(contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).comp contMDiff_fst w,
        contMDiff_snd w⟩, contMDiff_fst w⟩

omit [FiniteDimensional ℝ E] in
private theorem trivialLineProdDiffeomorph_apply
    (w : TotalSpace (ℝ × (E →L[ℝ] ℝ))
      (Trivial M ℝ ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    trivialLineProdDiffeomorph w = (⟨w.proj, w.snd.2⟩, w.snd.1) :=
  rfl

/-- The splitting `J¹(M × ℝ) ≃ T*M × ℝ`, `(q, z, A) ↦ (q, A, z)`, of the flat connection `d`. -/
private def trivialLineFlatDiffeomorph :
    TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ))
      ≃ₘ⟮I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)), (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)⟯
      CotangentBundle I M × ℝ :=
  (connectionDiffeomorph (n := ∞) (CovariantDerivative.trivial ℝ).isCovariantDerivativeOn fun x ↦
      CovariantDerivative.contMDiffCovariantDerivativeOn_trivial
        (trivializationAt ℝ (Trivial M ℝ) x).open_baseSet).trans
    trivialLineProdDiffeomorph

private theorem trivialLineFlatDiffeomorph_apply
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ))) :
    trivialLineFlatDiffeomorph j =
      (⟨j.proj, (Prod.snd j.snd : TangentSpace I j.proj →L[ℝ] ℝ)⟩, j.snd.1) := by
  simp only [trivialLineFlatDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    connectionDiffeomorph_apply, value_trivial,
    covariantDerivative_trivial (CovariantDerivative.trivial ℝ).isCovariantDerivativeOn
      (mem_univ _), trivialLineProdDiffeomorph_apply]

/-! ### The splitting of the connection `d + a` -/

variable (I) in
/-- **The connection splitting of the first jets of the trivial line bundle.** For the connection
`d + a` of a smooth one-form `a` on the trivial line bundle `M × ℝ`, the diffeomorphism
`J¹(M × ℝ) ≃ T*M × ℝ` which sends a first jet over `q` with value `z` and derivative `A` to its
covariant derivative `A + z a_q`, a covector at `q`, and its value `z`. It is the connection
splitting of `d + a` (`TauCeti.FirstJetBundle.trivialLineDiffeomorph_apply_eq_connectionEquiv`),
and it pulls the one-jet form `θ_a = dz + z a - λ` back to the Cartan form
(`TauCeti.FirstJetBundle.mpullback_trivialLineDiffeomorph_connectionOneJetForm_apply`). -/
def trivialLineDiffeomorph (a : SmoothForm I M ℝ 1) :
    TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ))
      ≃ₘ⟮I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)), (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)⟯
      CotangentBundle I M × ℝ :=
  trivialLineFlatDiffeomorph.trans (CotangentBundle.connectionShift I (-a))

/-- The splitting of `d + a` sends a first jet `(q, z, A)` to `(q, A + z a_q, z)`. -/
@[simp]
theorem trivialLineDiffeomorph_apply (a : SmoothForm I M ℝ 1)
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ))) :
    trivialLineDiffeomorph I a j =
      (⟨j.proj, (Prod.snd j.snd : TangentSpace I j.proj →L[ℝ] ℝ) +
        j.snd.1 • SmoothForm.degreeOneEquiv a j.proj⟩, j.snd.1) := by
  rw [trivialLineDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    trivialLineFlatDiffeomorph_apply, CotangentBundle.connectionShift_apply]
  simp only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, smul_neg, sub_neg_eq_add]

/-- The inverse of the splitting of `d + a` sends `(q, p, z)` to the first jet over `q` with value
`z` and derivative `p - z a_q`. -/
@[simp]
theorem trivialLineDiffeomorph_symm_apply (a : SmoothForm I M ℝ 1) (w : CotangentBundle I M × ℝ) :
    (trivialLineDiffeomorph I a).symm w =
      ⟨w.1.proj, (w.2, w.1.snd - w.2 • SmoothForm.degreeOneEquiv a w.1.proj)⟩ := by
  refine (congrArg (trivialLineDiffeomorph I a).symm ?_).trans
    ((trivialLineDiffeomorph I a).symm_apply_apply _)
  rw [trivialLineDiffeomorph_apply]
  exact Prod.ext (CotangentBundle.ext rfl fun v ↦ by simp) rfl

/-- **`Φ_a` is the connection splitting of `d + a`.** The splitting of the connection `d + a`, for
the endomorphism-valued form `A_x v = v a_x` of `a`, sends a first jet to its value and its
covariant derivative; `trivialLineDiffeomorph` records them as the number and the covector. -/
theorem trivialLineDiffeomorph_apply_eq_connectionEquiv (a : SmoothForm I M ℝ 1)
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ))) :
    trivialLineDiffeomorph I a j =
      (⟨j.proj, (connectionEquiv
          (((CovariantDerivative.trivial ℝ).isCovariantDerivativeOn (s := univ)).add_one_form
            fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (SmoothForm.degreeOneEquiv a x))
          j.proj j.snd).2⟩,
        (connectionEquiv
          (((CovariantDerivative.trivial ℝ).isCovariantDerivativeOn (s := univ)).add_one_form
            fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (SmoothForm.degreeOneEquiv a x))
          j.proj j.snd).1) := by
  rw [connectionEquiv_add_one_form_trivial_apply
    (CovariantDerivative.trivial ℝ).isCovariantDerivativeOn (mem_univ _),
    trivialLineDiffeomorph_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]

/-- **First jets of functions go to covariant one-jets.** The splitting of `d + a` sends the
first jet at `q` of a function `σ` to `(q, dσ_q + σ q a_q, σ q)`. -/
theorem trivialLineDiffeomorph_jet (a : SmoothForm I M ℝ 1) (σ : M → ℝ) (q : M) :
    trivialLineDiffeomorph I a ⟨q, jet I ℝ (σ : Π y, Trivial M ℝ y) q⟩ =
      (⟨q, mvfderiv I σ q + σ q • SmoothForm.degreeOneEquiv a q⟩, σ q) := by
  rw [trivialLineDiffeomorph_apply, jet_trivial]

/-- **Change of connection.** Passing from the splitting of `d + a` to that of `d + b` is the
fibre shift `(q, p, z) ↦ (q, p - z (a - b)_q, z)` by the difference of the connection forms. -/
@[simp]
theorem trivialLineDiffeomorph_symm_trans (a b : SmoothForm I M ℝ 1) :
    (trivialLineDiffeomorph I a).symm.trans (trivialLineDiffeomorph I b) =
      CotangentBundle.connectionShift I (a - b) := by
  rw [trivialLineDiffeomorph, trivialLineDiffeomorph, Diffeomorph.symm_trans']
  refine Diffeomorph.ext fun w ↦ ?_
  simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.apply_symm_apply]
  rw [CotangentBundle.connectionShift_symm, neg_neg,
    ← Function.comp_apply (f := CotangentBundle.connectionShift I (-b)), ← Diffeomorph.coe_trans,
    CotangentBundle.connectionShift_trans, sub_eq_add_neg]

/-! ### The Cartan form -/

omit [FiniteDimensional ℝ E] in
/-- On the first jets of the trivial line bundle, the value of a first jet has as derivative the
value component of a tangent vector read in the chart at that jet. -/
private theorem mvfderiv_snd_fst_apply
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)))
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j) :
    mvfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (fun z : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)) ↦ z.snd.1) j v =
        v.2.1 := by
  -- The value coordinate of a first jet in the trivialization of `J¹(M × ℝ)` at `j.proj` is the
  -- coordinate change of `M × ℝ` applied to its value, and that coordinate change is the identity.
  have hval : (fun z : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)) ↦
      z.snd.1) = fun z ↦
        (trivializationAt (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)) j.proj z).2.1 :=
    funext fun z ↦ ((congrArg Prod.fst (trivializationAt_apply_snd I ℝ j.proj z)).trans
      ((congrArg Prod.fst (coordChange_apply I ℝ (Trivial M ℝ) z.proj j.proj z.proj z.snd)).trans
        (DFunLike.congr_fun (Trivial.trivialization.coordChangeL M ℝ z.proj) z.snd.1))).symm
  rw [hval, mvfderiv_trivializationAt_snd_fst_apply (mem_baseSet_self ℝ (Trivial M ℝ) j.proj) v]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization.coordChangeL,
    ContinuousLinearEquiv.refl_apply, mvfderiv_const]
  -- The derivative of the constant coordinate change is the zero map, whose value is `0`.
  exact add_zero _

/-- **The flat splitting pulls `dz - λ` back to the Cartan form.** -/
private theorem mpullback_trivialLineFlatDiffeomorph_apply
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)))
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j) :
    (SmoothForm.mpullback trivialLineFlatDiffeomorph trivialLineFlatDiffeomorph.contMDiff
        (CotangentBundle.liouvilleForm I M).contactization).val j ![v] =
      cartanForm I ℝ (Trivial M ℝ) j v := by
  set Φ := (trivialLineFlatDiffeomorph :
    TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ))
      ≃ₘ⟮I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)), (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)⟯
      CotangentBundle I M × ℝ)
  have hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ))
      Φ j :=
    Φ.mdifferentiable (by simp) j
  -- The base point of `Φ z` is that of `z`, and its number is the value of `z`.
  have hproj : (fun z ↦ (Φ z).1.proj) =
      π (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)) := by
    funext z
    rw [trivialLineFlatDiffeomorph_apply]
  have hval : (fun z ↦ (Φ z).2) =
      fun z : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)) ↦ z.snd.1 := by
    funext z
    rw [trivialLineFlatDiffeomorph_apply]
  -- The two components of the differential of `Φ`, by the chain rule for the projections.
  have h₁ : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (π (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) (Φ j).1
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) Φ j v).1 =
      v.1 := by
    have hc := mfderiv_comp_apply (Φ j) (mdifferentiable_proj _ _) mdifferentiableAt_fst
      (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) Φ j v)
    rw [mfderiv_fst] at hc
    refine hc.symm.trans ((mfderiv_comp_apply j ((mdifferentiable_proj _ _).comp _
      mdifferentiableAt_fst) hΦ v).symm.trans ?_)
    simp only [Function.comp_def]
    rw [hproj]
    exact Bundle.mfderiv_proj_apply j v
  have h₂ : (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ))
      Φ j v).2 = v.2.1 := by
    have hc := mfderiv_comp_apply j mdifferentiableAt_snd hΦ v
    rw [mfderiv_snd] at hc
    refine hc.symm.trans ?_
    rw [Function.comp_def, hval, ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_snd_fst_apply]
  rw [SmoothForm.mpullback_apply_one, SmoothForm.contactization_apply,
    CotangentBundle.liouvilleForm_apply, cartanForm_trivial_apply]
  simp only [Manifold.tangentSpaceProdEquiv_apply, Matrix.cons_val_fin_one,
    NormedSpace.fromTangentSpace_apply]
  rw [h₁, h₂, trivialLineFlatDiffeomorph_apply]
  -- The covector of `Φ j` is the derivative `j.snd.2` of `j`. The two sides then differ only in
  -- the type of the covector: `CotangentBundle I M` stores it as a map on `TangentSpace I j.proj`,
  -- the first-jet bundle as a map on `E`, and `TangentSpace I j.proj` is `E` by definition.
  rfl

/-- The splitting of `d + a` and the one-jet form `θ_a` give the same form on `J¹(M × ℝ)` for
every connection: `Φ_a^* θ_a = Φ_0^* (dz - λ)`. -/
private theorem mpullback_trivialLineDiffeomorph_connectionOneJetForm (a : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback (trivialLineDiffeomorph I a) (trivialLineDiffeomorph I a).contMDiff
        (CotangentBundle.connectionOneJetForm a) =
      SmoothForm.mpullback trivialLineFlatDiffeomorph trivialLineFlatDiffeomorph.contMDiff
        (CotangentBundle.liouvilleForm I M).contactization := by
  rw [trivialLineDiffeomorph, SmoothForm.mpullback_trans,
    CotangentBundle.mpullback_connectionShift_connectionOneJetForm, add_neg_cancel,
    CotangentBundle.connectionOneJetForm_zero]

/-- **The Cartan form is the one-jet form of a connection.** For the connection `d + a` on the
trivial line bundle, the splitting `Φ_a : J¹(M × ℝ) ≃ T*M × ℝ` pulls the one-jet form
`θ_a = dz + z a - λ` back to the Cartan form of `J¹(M × ℝ)`: at a first jet with derivative `A`,
`dz + z a(dq) - (A + z a)(dq) = dz - A dq`. -/
theorem mpullback_trivialLineDiffeomorph_connectionOneJetForm_apply (a : SmoothForm I M ℝ 1)
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)))
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j) :
    (SmoothForm.mpullback (trivialLineDiffeomorph I a) (trivialLineDiffeomorph I a).contMDiff
        (CotangentBundle.connectionOneJetForm a)).val j ![v] =
      cartanForm I ℝ (Trivial M ℝ) j v := by
  rw [mpullback_trivialLineDiffeomorph_connectionOneJetForm,
    mpullback_trivialLineFlatDiffeomorph_apply]

/-- **The flat model.** The splitting of the flat connection `d`,
`(q, z, A) ↦ (q, A, z)`, pulls the standard contact form `dz - λ` of the one-jet space `T*M × ℝ`,
which is `dz - Σ pᵢ dqᵢ` in coordinates, back to the Cartan form. -/
theorem mpullback_trivialLineDiffeomorph_zero_contactization_apply
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ)))
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j) :
    (SmoothForm.mpullback (trivialLineDiffeomorph I 0) (trivialLineDiffeomorph I 0).contMDiff
        (CotangentBundle.liouvilleForm I M).contactization).val j ![v] =
      cartanForm I ℝ (Trivial M ℝ) j v := by
  rw [← CotangentBundle.connectionOneJetForm_zero,
    mpullback_trivialLineDiffeomorph_connectionOneJetForm_apply]

/-- **The Cartan distribution is the kernel of the one-jet form of a connection.** The
differential of the splitting `Φ_a` of the connection `d + a` identifies the Cartan distribution
of `J¹(M × ℝ)` at `j` with the kernel of `θ_a = dz + z a - λ` at `Φ_a j`. -/
theorem cartanDistribution_eq_comap_kerDistribution_connectionOneJetForm
    (a : SmoothForm I M ℝ 1)
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ (Trivial M ℝ))) :
    cartanDistribution I ℝ (Trivial M ℝ) j =
      ((CotangentBundle.connectionOneJetForm a).kerDistribution
          (trivialLineDiffeomorph I a j)).comap
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ))
          (trivialLineDiffeomorph I a) j).toLinearMap := by
  rw [← SmoothForm.kerDistribution_mpullback _ (trivialLineDiffeomorph I a).contMDiff]
  ext v
  rw [mem_cartanDistribution_iff, SmoothForm.mem_kerDistribution,
    mpullback_trivialLineDiffeomorph_connectionOneJetForm_apply, cartanForm_trivial_apply,
    sub_eq_zero]

end FirstJetBundle

end TauCeti
