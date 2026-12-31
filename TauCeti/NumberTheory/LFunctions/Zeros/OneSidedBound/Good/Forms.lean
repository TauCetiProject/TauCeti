/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GoodForms.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate

/-!
# Good forms of admissible data

For admissible data `D`, the good forms on a framed hermitian space `V` are the image of the
good idempotent `e₀` of `ℂ[∏_w GL_n(𝔽_w)]`, over the chosen auxiliary places `w` of `D`, acting
on the forms of principal level at these places. The places are grouped by the rational prime
below them (`p₀` or `p₁`), and the labels are those allowed for `q₂(22 e)`.

The good idempotent cuts out, inside the forms of principal level, the forms whose components
at the chosen places are of good type. On a suitable space these are the target forms of the
theta-lift argument, which compares an upper and a lower bound for the covolume of a lattice of
their theta lifts.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.goodIdempotent`: the good idempotent `e₀` of `D`.
* `TauCeti.OneSidedBound.AdmissibleData.goodForms`: the good forms `e₀ · 𝒜(V)` of `D` on `V`.
* `TauCeti.OneSidedBound.AdmissibleData.goodProjTranslate`: the scaled projection
  `|G₀| · e₀ · s` from principal-level forms to good forms.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.residuePi_auxiliaryPrimePlaces_surjective`: reduction
  at the chosen auxiliary places is surjective onto `∏_w GL_n(𝔽_w)`.
* `TauCeti.OneSidedBound.AdmissibleData.goodIdempotent_mem_center`: the good idempotent is
  central.
* `TauCeti.OneSidedBound.AdmissibleData.isIdempotentElem_goodIdempotent`: for characters
  injective on the relevant roots of unity, the good idempotent is idempotent.
* `TauCeti.OneSidedBound.AdmissibleData.principalRep_apply_mem_goodForms`: the good forms are
  stable under `∏_w GL_n(𝔽_w)`.
* `TauCeti.OneSidedBound.AdmissibleData.mem_goodForms_iff`: for characters injective on the
  relevant roots of unity, a form is good exactly when `e₀` fixes it.
* `TauCeti.OneSidedBound.AdmissibleData.goodProjTranslate_surjective`:
  `goodProjTranslate` is surjective onto `D.goodForms`, for arbitrary characters.
* `TauCeti.OneSidedBound.AdmissibleData.isIntegral_natCard_mul_goodIdempotent_coeff`: the
  coefficients `|G₀| · e₀(g)` are algebraic integers, for arbitrary characters.
* `TauCeti.OneSidedBound.AdmissibleData.piTensor_mul_goodIdempotent_eq_zero`: for `T w` injective
  on the relevant roots of unity, a pure tensor one of whose factors is a hyperplane character sum
  `∑_h χ⁻¹(det h) h` with `χ ^ q₂(22 e) = 1` multiplies `e₀` to zero.
* `TauCeti.OneSidedBound.AdmissibleData.asAlgebraHom_piTensor_apply_eq_zero_of_mem_goodForms`:
  under the same hypotheses, such a pure tensor annihilates the good forms.

## Attribution

Adapted from `New.Data.principalForms`,
`New.Data.principalRep`, `New.Data.goodForms`, `New.Data.e₀` and `New.Data.hyperplaneSum_mul_e₀`
in `src/New/UpperBound/Objects/Rows.lean` and
`src/New/UpperBound/Objects/LabelsAndIndexTypes.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
which descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the index type is
the row index of `Y₀` and the space is one of the spaces of the data; here both are arbitrary.

`TauCeti.OneSidedBound.AdmissibleData.goodProjTranslate`, with `coe_goodProjTranslate_apply` and
`goodProjTranslate_surjective`, is adapted from `New.Data.goodProjTranslate` in
`grh/src/New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain IsLocalRing MeasureTheory NumberField TauCeti.integralAdelicUnitaryGroup

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- The **good idempotent** `e₀` of `D` in `ℂ[∏_w GL_n(𝔽_w)]`, over the chosen auxiliary places
`w`: the sum of the tuple idempotents `⊗_w e_{c_w}` over the tuples `c` of degree `|ι|` such that,
for each of `p₀` and `p₁`, the `c_w` at the places above it form a good tuple for `q₂(22 e)`. The
label idempotents are those of the characters `T w` of the algebraic closures of the residue
fields. -/
def goodIdempotent
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MonoidAlgebra ℂ (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) :=
  SecondMoment.goodIdempotent T ι (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e))

/-- Unfolding lemma for `goodIdempotent`. -/
theorem goodIdempotent_def
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    D.goodIdempotent T ι =
      SecondMoment.goodIdempotent T ι (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e)) :=
  (rfl)

/-- The good idempotent of `D` is central. -/
theorem goodIdempotent_mem_center
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    D.goodIdempotent T ι ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E)))) :=
  SecondMoment.goodIdempotent_mem_center T ι _ _

/-- Multiplying any coefficient of the good idempotent of `D` by the order of `∏_w GL_n(𝔽_w)` gives
an algebraic integer, for every choice of characters `T w`. -/
theorem isIntegral_natCard_mul_goodIdempotent_coeff
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) :
    IsIntegral ℤ ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
        (D.goodIdempotent T ι).coeff g) :=
  SecondMoment.isIntegral_natCard_mul_goodIdempotent_coeff T _ _ g

/-- The good idempotent of `D` is idempotent when each `T w` is injective on the
`(|𝔽_w| ^ deg Q - 1)`-th roots of unity for irreducible `Q` of degree at most `|ι|`. -/
theorem isIdempotentElem_goodIdempotent
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card ι →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1}) :
    IsIdempotentElem (D.goodIdempotent T ι) :=
  SecondMoment.isIdempotentElem_goodIdempotent T hT _ _

/-- Reduction of integral points at the chosen auxiliary places of `D` is surjective onto
`∏_w GL_n(𝔽_w)`: the places are distinct and none is the conjugate of another. -/
theorem residuePi_auxiliaryPrimePlaces_surjective (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Surjective
      (residuePi E ι (fun w : D.auxiliaryPrimePlaces ↦ (w : HeightOneSpectrum (𝓞 E)))) :=
  residuePi_surjective Subtype.val_injective fun i j hij ↦
    D.conjPlace_notMem_auxiliaryPrimePlaces i.property (hij ▸ j.property)

/-- **Hyperplane sums kill the good idempotent of `D`.** Let `w` be a chosen auxiliary place of
`D` and let `T w` be injective on the `(|𝔽_w| ^ deg Q - 1)`-th roots of unity for irreducible
`Q` of degree at most `|ι|`. If the factor `y w` of a pure tensor `⊗_v y v` is the hyperplane
character sum `∑_h χ⁻¹(det h) h` over the invertible `h = 1 + u lᵀ` (`l ≠ 0`), with
`χ ^ q₂(22 e) = 1`, then `(⊗_v y v) · e₀ = 0`: the label at `w` of each good tuple is allowed
for `q₂(22 e)`. -/
theorem piTensor_mul_goodIdempotent_eq_zero
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w : D.auxiliaryPrimePlaces}
    (hT : ∀ Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E)), Irreducible Q →
      Q.natDegree ≤ Fintype.card ι →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {χ : MulChar (ResidueField (w.val.adicCompletionIntegers E)) ℂ}
    (hχ : χ ^ P.q₂ (22 * D.e) = 1)
    {l : ι → ResidueField (w.val.adicCompletionIntegers E)} (hl : l ≠ 0)
    [Fintype (TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l)]
    {y : ∀ v : D.auxiliaryPrimePlaces,
      MonoidAlgebra ℂ (GL ι (ResidueField (v.val.adicCompletionIntegers E)))}
    (hy : y w = TauCeti.subgroupCharSum
        ((χ⁻¹ : MulChar (ResidueField (w.val.adicCompletionIntegers E)) ℂ).toMonoidHom.comp
          ((Units.coeHom (ResidueField (w.val.adicCompletionIntegers E))).comp
            _root_.Matrix.GeneralLinearGroup.det))
        (TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l)) :
    MonoidAlgebra.piTensor y * D.goodIdempotent T ι = 0 := by
  rw [goodIdempotent_def]
  exact SecondMoment.piTensor_mul_goodIdempotent_eq_zero T hT _ hχ hl hy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace (P.hostField (22 * D.e)) s)
  [MeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  (μ : Measure (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s))
  (e : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s → ℂ)

/-- The **good forms** `e₀ · 𝒜(V)` of `D` on `V`: the image of the forms of type `e` and
principal level at the chosen auxiliary places under the good idempotent `D.goodIdempotent T ι`,
acting through integral lifts. -/
def goodForms
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    Submodule ℂ (V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :=
  V.goodForms μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) T
    (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e))

/-- The good forms of `D` are the range of its good idempotent acting on the forms of principal
level. -/
theorem goodForms_def
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    D.goodForms V μ e T = LinearMap.range
      ((V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)).asAlgebraHom
        (D.goodIdempotent T ι)) :=
  FramedHermitianSpace.goodForms_def (D.residuePi_auxiliaryPrimePlaces_surjective ι) T
    (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e))

/-- When each `T w` is injective on the relevant roots of unity, a form of principal level is
good exactly when the good idempotent fixes it. -/
theorem mem_goodForms_iff
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card ι →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {F : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)} :
    F ∈ D.goodForms V μ e T ↔
      (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)).asAlgebraHom
        (D.goodIdempotent T ι) F = F :=
  FramedHermitianSpace.mem_goodForms_iff (D.residuePi_auxiliaryPrimePlaces_surjective ι)
    (D.isIdempotentElem_goodIdempotent hT)

/-- The good forms of `D` are stable under the action of `∏_w GL_n(𝔽_w)` through integral
lifts. -/
theorem principalRep_apply_mem_goodForms
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (y : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E)))
    {F : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)}
    (hF : F ∈ D.goodForms V μ e T) :
    V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) y F ∈
      D.goodForms V μ e T :=
  FramedHermitianSpace.principalRep_apply_mem_goodForms _ T _ _ y hF

/-- **Hyperplane sums annihilate the good forms of `D`.** Under the hypotheses of
`TauCeti.OneSidedBound.AdmissibleData.piTensor_mul_goodIdempotent_eq_zero`, a pure tensor `⊗_v y v`
one of whose factors is a hyperplane character sum acts as zero on every good form. -/
theorem asAlgebraHom_piTensor_apply_eq_zero_of_mem_goodForms
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    {w : D.auxiliaryPrimePlaces}
    (hT : ∀ Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E)), Irreducible Q →
      Q.natDegree ≤ Fintype.card ι →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {χ : MulChar (ResidueField (w.val.adicCompletionIntegers E)) ℂ}
    (hχ : χ ^ P.q₂ (22 * D.e) = 1)
    {l : ι → ResidueField (w.val.adicCompletionIntegers E)} (hl : l ≠ 0)
    [Fintype (TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l)]
    {y : ∀ v : D.auxiliaryPrimePlaces,
      MonoidAlgebra ℂ (GL ι (ResidueField (v.val.adicCompletionIntegers E)))}
    (hy : y w = TauCeti.subgroupCharSum
        ((χ⁻¹ : MulChar (ResidueField (w.val.adicCompletionIntegers E)) ℂ).toMonoidHom.comp
          ((Units.coeHom (ResidueField (w.val.adicCompletionIntegers E))).comp
            _root_.Matrix.GeneralLinearGroup.det))
        (TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l))
    {F : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)}
    (hF : F ∈ D.goodForms V μ e T) :
    (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)).asAlgebraHom
      (MonoidAlgebra.piTensor y) F = 0 :=
  FramedHermitianSpace.asAlgebraHom_piTensor_apply_eq_zero_of_mem_goodForms (V := V) (μ := μ)
    (e := e) (w := fun w : D.auxiliaryPrimePlaces ↦ w.val)
    (hsurj := D.residuePi_auxiliaryPrimePlaces_surjective ι) hT hχ hl hy hF

/-- The **scaled good projection translate** `|G₀| · e₀ · s` from forms of principal level at the
chosen auxiliary places on `V` to the good forms `D.goodForms V μ e T`. -/
def goodProjTranslate
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (s₀ : ∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) :
    V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      D.goodForms V μ e T :=
  (LinearEquiv.ofEq _ _ (D.goodForms_def V μ e T).symm).toLinearMap ∘ₗ
    (Representation.IntertwiningMap.centralAlgebraMul
      (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι))
      (D.goodIdempotent_mem_center T ι)).normalizedProjectedTranslate LinearMap.id
        (Nat.card (∀ w : D.auxiliaryPrimePlaces,
          GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) s₀

/-- The underlying principal-level form of `D.goodProjTranslate V μ e T s₀ z` is
`|G₀| • e₀ (s₀ · z)`. -/
@[simp] theorem coe_goodProjTranslate_apply
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (s₀ : ∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E)))
    (z : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (D.goodProjTranslate V μ e T s₀ z :
        V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) =
      (Nat.card (∀ w : D.auxiliaryPrimePlaces,
        GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) •
        (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)).asAlgebraHom
          (D.goodIdempotent T ι)
          (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) s₀ z) :=
  Representation.IntertwiningMap.coe_normalizedProjectedTranslate_apply
    (Representation.IntertwiningMap.centralAlgebraMul
      (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι))
      (D.goodIdempotent_mem_center T ι)) LinearMap.id _ s₀ z

/-- The scaled good projection translate `|G₀| · e₀ · s₀` is surjective onto `D.goodForms V μ e T`,
for every choice of characters `T w`. -/
theorem goodProjTranslate_surjective
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (s₀ : ∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) :
    Function.Surjective (D.goodProjTranslate V μ e T s₀) := by
  have hcard : (Nat.card (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := (D.goodForms_def V μ e T).le hy
  refine ⟨(Nat.card (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ)⁻¹ •
      V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) s₀⁻¹ z, ?_⟩
  apply Subtype.ext
  rw [coe_goodProjTranslate_apply, map_smul, map_smul, Representation.self_inv_apply,
    smul_smul, mul_inv_cancel₀ hcard, one_smul]

end TauCeti.OneSidedBound.AdmissibleData
