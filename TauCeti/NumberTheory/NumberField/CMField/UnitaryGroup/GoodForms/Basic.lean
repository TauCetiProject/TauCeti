/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Representation
public import TauCeti.NumberTheory.SecondMoment.GoodIdempotent
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.Decay
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FiniteDimensional

/-!
# Forms of principal level and good forms

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, let `e` be a
kernel on the archimedean group `G_∞(s)` and let `w` be a family of finite places of `E`. This
file defines the space `𝒜(V)` of forms of type `e` fixed by the principal residue level
`J_M = K(w, 1)` (`TauCeti.residueLevel E ι w ⊥`), the action on it of the product
`G = ∏ᵢ GL_n(k_{wᵢ})` of residue general linear groups by right translation by integral lifts,
and the *good forms* `e₀ · 𝒜(V)` cut out by the good idempotent
`TauCeti.SecondMoment.goodIdempotent`.

## Main definitions

* `TauCeti.FramedHermitianSpace.principalForms V μ e w`: the forms of type `e` fixed by
  `residueLevel E ι w ⊥`, as a submodule of the forms of type `e`;
  `TauCeti.FramedHermitianSpace.principalFormsEquiv` identifies it with the forms of type `e`
  and level `residueLevel E ι w ⊥`.
* `TauCeti.FramedHermitianSpace.principalRep V μ e hsurj`: the action of `G` on these forms,
  through integral lifts, when the reduction at the places `w` is surjective.
* `TauCeti.FramedHermitianSpace.goodForms V μ e hsurj T π M`: the image `e₀ · 𝒜(V)` of the
  good idempotent.

## Main results

* `TauCeti.FramedHermitianSpace.mem_goodForms_iff`: when the good idempotent is idempotent, a form
  is good exactly when `e₀` fixes it.
* `TauCeti.FramedHermitianSpace.principalRep_apply_mem_goodForms`: the good forms are stable under
  `G`, since `e₀` is central.
* `TauCeti.FramedHermitianSpace.asAlgebraHom_piTensor_apply_eq_zero_of_mem_goodForms`: for `T i`
  injective on the relevant roots of unity, a pure tensor whose factor at `i` is a hyperplane
  character sum `∑_h χ⁻¹(det h) h` with `χ ^ M = 1` annihilates the good forms.
* `TauCeti.FramedHermitianSpace.range_tupleIdempotent_le_goodForms`: the image of the tuple
  element of a good tuple consists of good forms.
* `TauCeti.FramedHermitianSpace.finiteDimensional_principalForms_iff`: `𝒜(V)` is
  finite-dimensional iff the forms of type `e` and level `residueLevel E ι w ⊥` are
  finite-dimensional.
* `TauCeti.FramedHermitianSpace.finiteDimensional_principalForms_of_isCuspKernel`: for a cusp
  kernel `e` and finitely many places `w`, `𝒜(V)` is finite-dimensional.
* `TauCeti.FramedHermitianSpace.finiteDimensional_principalForms_of_forall_eq`: over a definite
  space, for an integrable kernel `e` and finitely many places `w`, `𝒜(V)` is finite-dimensional.

Specializing the good forms to the space `Y₀` gives the target forms, from which the chains of
theta lifts `Y₀ → ⋯ → Y_m` start.

## Attribution

Adapted from `New.Data.principalForms`, `New.Data.principalRep` and `New.Data.goodForms` in
`src/New/UpperBound/Objects/Rows.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There `𝒜(V)` is built for the specific spaces of the
admissible data; here `V`, the kernel `e` and the places `w` are arbitrary, and the action is
`Representation.residueLevelRepresentation`. The target forms `New.Data.targetForms` and their
dimension `New.Data.targetDim` are the good forms of the specific space `Y_0`, not defined here.

The finiteness theorems `finiteDimensional_principalForms_of_isCuspKernel` and
`finiteDimensional_principalForms_of_forall_eq` adapt the finite-dimensionality of the forms of
principal level `𝒜(V)` (`New.Data.principalForms`) in `src/New/UpperBound/Objects/Rows.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC, where finiteness follows from
`New.Space.finite_levelSpace` in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean`); here `V` is
any space (with a cusp kernel `e`, or definite signs with an integrable kernel `e`) rather than
the admissible data's specific spaces.

`range_tupleIdempotent_le_goodForms` is adapted from `New.Data.range_tupleIdem_le` in
`src/New/Determinant/Chain/NormOfChain.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing Matrix MeasureTheory NumberField Representation
open TauCeti.integralAdelicUnitaryGroup
open scoped Polynomial

namespace TauCeti.FramedHermitianSpace

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)

/-! ### Forms of principal level -/

/-- The space `𝒜(V)` of **forms of principal level**: the forms of type `e` fixed by right
translation by the principal residue level `residueLevel E ι w ⊥` at the places `w`, as a
submodule of the forms of type `e`. -/
@[expose] def principalForms (w : σ → HeightOneSpectrum (𝓞 E)) :
    Submodule ℂ (V.formsOfType μ e).toSubmodule :=
  invariants (V := (V.formsOfType μ e).toSubmodule)
    ((V.formsOfType μ e).toRepresentation.comp (residueLevel E ι w ⊥).subtype)

/-- Unfolding lemma for `principalForms`. -/
theorem principalForms_def (w : σ → HeightOneSpectrum (𝓞 E)) :
    V.principalForms μ e w = invariants (V := (V.formsOfType μ e).toSubmodule)
      ((V.formsOfType μ e).toRepresentation.comp (residueLevel E ι w ⊥).subtype) :=
  (rfl)

variable (w : σ → HeightOneSpectrum (𝓞 E))

/-- The forms of principal level are the forms of type `e` and level `residueLevel E ι w ⊥`. -/
theorem map_subtype_principalForms :
    (V.principalForms μ e w).map (V.formsOfType μ e).toSubmodule.subtype =
      V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥) := by
  rw [principalForms_def, map_subtype_invariants_toRepresentation_comp]
  ext F
  rw [Submodule.mem_inf, mem_formsOfTypeOfLevel_iff, Subrepresentation.mem_toSubmodule, and_comm]
  simp only [mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.forall,
    BoundedAutomorphicFunction.ext_iff, coe_boundedAutomorphicRepresentation_apply,
    BoundedContinuousFunction.rightRegular_apply]

variable {V μ e w}

/-- A form of type `e` has principal level exactly when it is a bounded automorphic function of
level `residueLevel E ι w ⊥`. -/
@[simp]
theorem mem_principalForms_iff (F : (V.formsOfType μ e).toSubmodule) :
    F ∈ V.principalForms μ e w ↔
      (F : V.BoundedAutomorphicFunction) ∈
        V.boundedAutomorphicFunctionsOfLevel (residueLevel E ι w ⊥) := by
  rw [← Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _)
      (V.principalForms μ e w), map_subtype_principalForms, Submodule.mem_comap,
    Submodule.subtype_apply, mem_formsOfTypeOfLevel_iff, mem_boundedAutomorphicFunctionsOfLevel_iff]
  exact and_iff_right F.property

variable (V μ e w)

/-- The forms of principal level, identified with the forms of type `e` and level
`residueLevel E ι w ⊥`. -/
def principalFormsEquiv :
    V.principalForms μ e w ≃ₗ[ℂ] V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥) :=
  (Submodule.equivMapOfInjective _ Subtype.val_injective _).trans
    (LinearEquiv.ofEq _ _ (map_subtype_principalForms V μ e w))

variable {V μ e w}

/-- `principalFormsEquiv` does not change the underlying function. -/
@[simp]
theorem coe_principalFormsEquiv_apply (F : V.principalForms μ e w) :
    (principalFormsEquiv V μ e w F : V.BoundedAutomorphicFunction) = F := by
  rw [principalFormsEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact Submodule.coe_equivMapOfInjective_apply _ _ _ F

/-- `(principalFormsEquiv V μ e w).symm` does not change the underlying function. -/
@[simp]
theorem coe_principalFormsEquiv_symm_apply
    (F : V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥)) :
    (((principalFormsEquiv V μ e w).symm F : (V.formsOfType μ e).toSubmodule) :
      V.BoundedAutomorphicFunction) = F := by
  rw [← coe_principalFormsEquiv_apply, LinearEquiv.apply_symm_apply]

/-! ### The action of the residue groups -/

variable (V μ e) in
/-- The action of `G = ∏ᵢ GL_n(k_{wᵢ})` on the forms of principal level, when the reduction at
the places `w` is surjective (for instance by
`TauCeti.integralAdelicUnitaryGroup.residuePi_surjective`): an element acts by right translation
by any of its integral lifts. -/
def principalRep (hsurj : Function.Surjective (residuePi E ι w)) :
    Representation ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (V.principalForms μ e w) :=
  ((V.formsOfType μ e).toRepresentation.residueLevelRepresentation (R := ℂ)
    (V := (V.formsOfType μ e).toSubmodule) hsurj :)

variable (hsurj : Function.Surjective (residuePi E ι w))

/-- `principalRep` is `Representation.residueLevelRepresentation` of the forms of type `e`. -/
theorem principalRep_def :
    principalRep V μ e hsurj =
      (V.formsOfType μ e).toRepresentation.residueLevelRepresentation (R := ℂ)
        (V := (V.formsOfType μ e).toSubmodule) hsurj :=
  (rfl)

/-- The reduction of an integral element `g` acts on forms of principal level as right
translation by `g`. -/
@[simp]
theorem coe_principalRep_apply_residuePi (g : integralAdelicUnitaryGroup E ι)
    (F : V.principalForms μ e w) :
    (principalRep V μ e hsurj (residuePi E ι w g) F : (V.formsOfType μ e).toSubmodule) =
      (V.formsOfType μ e).toRepresentation g F :=
  ((V.formsOfType μ e).toRepresentation.coe_residueLevelRepresentation_apply_residuePi
    (R := ℂ) (V := (V.formsOfType μ e).toSubmodule) hsurj g F :)

/-! ### Good forms -/

variable [Fintype σ] {K : σ → Type*} [∀ i, Field (K i)]
  [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (K i)]
  {J : Type*}

variable (V μ e) in
/-- The **good forms** `e₀ · 𝒜(V)`: the image of the forms of principal level under the good
idempotent `e₀ = TauCeti.SecondMoment.goodIdempotent T ι π M` acting through `principalRep`. -/
def goodForms (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ) :
    Submodule ℂ (V.principalForms μ e w) :=
  LinearMap.range ((principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M))

/-- Unfolding lemma for `goodForms`. -/
theorem goodForms_def (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ) :
    V.goodForms μ e hsurj T π M = LinearMap.range
      ((principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M)) :=
  (rfl)

/-- When the good idempotent is idempotent, a form of principal level is good exactly when `e₀`
fixes it. Callers get `he` from `TauCeti.SecondMoment.isIdempotentElem_goodIdempotent`. -/
theorem mem_goodForms_iff {T : ∀ i, MulChar (K i) ℂ} {π : σ → J} {M : ℕ}
    (he : IsIdempotentElem
      (SecondMoment.goodIdempotent (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E))
        T ι π M))
    {F : V.principalForms μ e w} :
    F ∈ V.goodForms μ e hsurj T π M ↔
      (principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M) F = F :=
  LinearMap.IsIdempotentElem.mem_range_iff (he.map _)

/-- The good forms are stable under `G`, since the good idempotent is central. -/
theorem principalRep_apply_mem_goodForms (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (x : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) {F : V.principalForms μ e w}
    (hF : F ∈ V.goodForms μ e hsurj T π M) :
    principalRep V μ e hsurj x F ∈ V.goodForms μ e hsurj T π M :=
  (IntertwiningMap.centralAlgebraMul (principalRep V μ e hsurj)
    (SecondMoment.goodIdempotent_mem_center T ι π M)).range.apply_mem_toSubmodule x hF

/-- **Hyperplane sums annihilate the good forms.** Let `i` be a place with `K i` algebraically
closed and `T i` injective on the `(|k_i| ^ deg P - 1)`-th roots of unity for irreducible `P` of
degree at most `|ι|`. If the factor `y i` of a pure tensor `⊗_j y j` is the hyperplane character
sum `∑_h χ⁻¹(det h) h` over the invertible `h = 1 + u lᵀ` (`l ≠ 0`), with `χ ^ M = 1`, then
`⊗_j y j` acts as zero on every good form, since it already kills the good idempotent. -/
theorem asAlgebraHom_piTensor_apply_eq_zero_of_mem_goodForms {i : σ} [IsAlgClosed (K i)]
    {T : ∀ i, MulChar (K i) ℂ}
    (hT : ∀ P : (ResidueField ((w i).adicCompletionIntegers E))[X], Irreducible P →
      P.natDegree ≤ Fintype.card ι →
      Set.InjOn (T i) {x | x ^ (Nat.card (ResidueField ((w i).adicCompletionIntegers E)) ^
        P.natDegree - 1) = 1})
    {π : σ → J} {M : ℕ} {χ : MulChar (ResidueField ((w i).adicCompletionIntegers E)) ℂ}
    (hχ : χ ^ M = 1)
    {l : ι → ResidueField ((w i).adicCompletionIntegers E)} (hl : l ≠ 0)
    [Fintype (TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l)]
    {y : ∀ j, MonoidAlgebra ℂ (GL ι (ResidueField ((w j).adicCompletionIntegers E)))}
    (hy : y i = TauCeti.subgroupCharSum
        ((χ⁻¹ : MulChar (ResidueField ((w i).adicCompletionIntegers E)) ℂ).toMonoidHom.comp
          ((Units.coeHom (ResidueField ((w i).adicCompletionIntegers E))).comp
            _root_.Matrix.GeneralLinearGroup.det))
        (TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l))
    {F : V.principalForms μ e w}
    (hF : F ∈ V.goodForms μ e hsurj T π M) :
    (principalRep V μ e hsurj).asAlgebraHom (MonoidAlgebra.piTensor y) F = 0 := by
  rw [goodForms_def] at hF
  obtain ⟨F', rfl⟩ := hF
  rw [← mul_apply_eq_comp, ← map_mul,
    SecondMoment.piTensor_mul_goodIdempotent_eq_zero T hT π hχ hl hy, map_zero,
    LinearMap.zero_apply]

/-- Let each `K i` be algebraically closed and each `T i` injective on the relevant roots of unity
(as in `TauCeti.SecondMoment.isIdempotentElem_goodIdempotent`). The forms of principal level in
the range of the tuple idempotent `e_c` of a good tuple `c` are good forms. -/
theorem range_tupleIdempotent_le_goodForms [∀ i, IsAlgClosed (K i)] (T : ∀ i, MulChar (K i) ℂ)
    (hT : ∀ i (P : (ResidueField ((w i).adicCompletionIntegers E))[X]), Irreducible P →
      P.natDegree ≤ Fintype.card ι →
      Set.InjOn (T i) {x | x ^ (Nat.card (ResidueField ((w i).adicCompletionIntegers E)) ^
        P.natDegree - 1) = 1})
    {π : σ → J} {M : ℕ} {c : ∀ i, (ResidueField ((w i).adicCompletionIntegers E))[X]}
    (hc : ∀ i, SecondMoment.IsGoodTuple M fun v : {v // π v = π i} ↦ c v) :
    LinearMap.range ((principalRep V μ e hsurj).asAlgebraHom (HallAlgebra.tupleIdempotent T ι c)) ≤
      V.goodForms μ e hsurj T π M := by
  rw [goodForms_def]
  exact SecondMoment.range_tupleIdempotent_le_range_goodIdempotent T hT hc _

/-! ### Finite-dimensionality -/

section FiniteDimensional

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- The forms of principal level `𝒜(V)` are finite-dimensional exactly when the forms of type `e`
and level `residueLevel E ι w ⊥` are finite-dimensional. -/
theorem finiteDimensional_principalForms_iff
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (V : FramedHermitianSpace E s) (μ : Measure (infiniteAdelicUnitaryGroup E s))
    (e : infiniteAdelicUnitaryGroup E s → ℂ) (w : σ → HeightOneSpectrum (𝓞 E)) :
    Module.Finite ℂ (V.principalForms μ e w) ↔
      Module.Finite ℂ (V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥)) :=
  Module.Finite.equiv_iff (V.principalFormsEquiv μ e w)

/-- **Forms of principal level for a cusp kernel make up a finite-dimensional space.** For a cusp
kernel `e` and finitely many finite places `w`, the forms `𝒜(V)` of type `e` and principal level
at `w` are finite-dimensional. -/
theorem finiteDimensional_principalForms_of_isCuspKernel {E : Type} {ι σ : Type*} [Field E]
    [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι] [Finite σ] {s : ι → ℤˣ}
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} [μ.IsHaarMeasure]
    (V : FramedHermitianSpace E s) {B : ℕ} {e : infiniteAdelicUnitaryGroup E s → ℂ}
    (he : IsCuspKernel μ B e) (w : σ → HeightOneSpectrum (𝓞 E)) :
    Module.Finite ℂ (V.principalForms μ e w) :=
  (V.finiteDimensional_principalForms_iff μ e w).2 <|
    V.finiteDimensional_formsOfTypeOfLevel_of_isCuspKernel he
      ⟨residueLevel E ι w ⊥, (isUnitaryLevel_residueLevel (Set.finite_range _)).isOpen⟩

variable [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  {μ : Measure (infiniteAdelicUnitaryGroup E s)} [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
  {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **Forms of principal level on a definite space make up a finite-dimensional space.** For a
space whose signs are all equal, that is `(1, …, 1)` or `(-1, …, -1)`, an integrable kernel `e`
and finitely many finite places `w`, the forms `𝒜(V)` of type `e` and principal level at `w` are
finite-dimensional. For a general (possibly indefinite) space,
`finiteDimensional_principalForms_of_isCuspKernel` gives finite-dimensionality when `e` is a cusp
kernel. -/
theorem finiteDimensional_principalForms_of_forall_eq [Finite σ] (V : FramedHermitianSpace E s)
    {u : ℤˣ} (hs : ∀ i, s i = u) (he : Integrable e μ) (w : σ → HeightOneSpectrum (𝓞 E)) :
    Module.Finite ℂ (V.principalForms μ e w) :=
  (V.finiteDimensional_principalForms_iff μ e w).2 <|
    V.finiteDimensional_formsOfTypeOfLevel_of_forall_eq hs he
      ⟨residueLevel E ι w ⊥, (isUnitaryLevel_residueLevel (Set.finite_range _)).isOpen⟩

end FiniteDimensional

end TauCeti.FramedHermitianSpace
