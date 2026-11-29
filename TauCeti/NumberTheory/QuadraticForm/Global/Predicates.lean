/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Representation
public import TauCeti.NumberTheory.QuadraticForm.Global.Operations
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Local properties of quadratic forms over number fields

This file defines isotropy, representation, scalar representation, and equivalence at every
finite and real place of a number field.  The predicates always use the canonical scalar
extensions of the global forms, so their witnesses compare actual localizations rather than an
independently chosen family of local quadratic spaces.

Global witnesses base-change to local witnesses.  The resulting API also records invariance
under global equivalence, invariance of `IsLocallyIsotropic` under nonzero scalar multiplication,
the `c⁻¹`-shift law for `LocallyRepresentsScalar` under nonzero scalar multiplication, and the
rank constraints imposed by local equivalence and local representation; a form locally represented
by a form on a finite-dimensional space is itself finite-dimensional.  These are the common
hypotheses used in local-to-global statements for quadratic forms.

Complex places do not occur in the definitions: over `ℂ`, isotropy is automatic in dimension
at least two, representation of regular forms is controlled only by dimension, and regular forms
of equal dimension are equivalent.  `TauCeti.NumberTheory.QuadraticForm.Global.ComplexPlaces`
makes this omission explicit.

If a form locally represents a scalar `a`, adjoining `⟨-a⟩` makes it locally isotropic. Adjoining a
zero orthogonal summand does not change which scalars a form locally represents, nor which regular
forms it locally represents.

-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped TensorProduct

universe u v w

namespace QuadraticForm

variable {K : Type u} [Field K] [NumberField K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {W : Type w} [AddCommGroup W] [Module K W]

/-- A quadratic form over a number field is locally isotropic if it is isotropic at every finite
and real place. -/
def IsLocallyIsotropic (Q : _root_.QuadraticForm K V) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), ¬ (Q.atFinitePlace v).Anisotropic) ∧
    ∀ w : {w : InfinitePlace K // w.IsReal}, ¬ (Q.atRealPlace w).Anisotropic

/-- Local isotropy is the conjunction of its finite-place and real-place clauses. -/
@[simp]
theorem isLocallyIsotropic_iff (Q : _root_.QuadraticForm K V) :
    Q.IsLocallyIsotropic ↔
      (∀ v : HeightOneSpectrum (𝓞 K), ¬ (Q.atFinitePlace v).Anisotropic) ∧
        ∀ w : {w : InfinitePlace K // w.IsReal}, ¬ (Q.atRealPlace w).Anisotropic :=
  Iff.rfl

/-- Local representation of one quadratic form by another: `Q.LocallyRepresents R` holds when
every finite and real localization of `Q` admits an injective isometry into the corresponding
localization of `R`. -/
def LocallyRepresents (Q : _root_.QuadraticForm K V) (R : _root_.QuadraticForm K W) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K),
      (Q.atFinitePlace v).IsRepresentedBy (R.atFinitePlace v)) ∧
    ∀ w : {w : InfinitePlace K // w.IsReal},
      (Q.atRealPlace w).IsRepresentedBy (R.atRealPlace w)

/-- Local representation is the conjunction of its finite-place and real-place clauses. -/
@[simp]
theorem locallyRepresents_iff (Q : _root_.QuadraticForm K V)
    (R : _root_.QuadraticForm K W) :
    Q.LocallyRepresents R ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
          (Q.atFinitePlace v).IsRepresentedBy (R.atFinitePlace v)) ∧
        ∀ w : {w : InfinitePlace K // w.IsReal},
          (Q.atRealPlace w).IsRepresentedBy (R.atRealPlace w) :=
  Iff.rfl

/-- A quadratic form locally represents a scalar if each finite and real localization represents
the image of that scalar. -/
def LocallyRepresentsScalar (Q : _root_.QuadraticForm K V) (a : K) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K),
      QuadraticMap.Represents (Q.atFinitePlace v)
        (algebraMap K (v.adicCompletion K) a)) ∧
    ∀ w : {w : InfinitePlace K // w.IsReal},
      QuadraticMap.Represents (Q.atRealPlace w) (embedding_of_isReal w.property a)

/-- Local scalar representation is the conjunction of its finite-place and real-place clauses. -/
@[simp]
theorem locallyRepresentsScalar_iff (Q : _root_.QuadraticForm K V) (a : K) :
    Q.LocallyRepresentsScalar a ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
          QuadraticMap.Represents (Q.atFinitePlace v)
            (algebraMap K (v.adicCompletion K) a)) ∧
        ∀ w : {w : InfinitePlace K // w.IsReal},
          QuadraticMap.Represents (Q.atRealPlace w) (embedding_of_isReal w.property a) :=
  Iff.rfl

/-- If a quadratic form represents a scalar at every finite and real place, then its
orthogonal sum with the corresponding one-dimensional negative form is locally isotropic. -/
theorem LocallyRepresentsScalar.isLocallyIsotropic_smul_sq_prod
    {W : _root_.QuadraticForm K W} {a : K} (h : W.LocallyRepresentsScalar a) :
    IsLocallyIsotropic (((-a) • (QuadraticMap.sq : _root_.QuadraticForm K K)).prod W) := by
  by_cases ha : a = 0
  · subst a
    refine (isLocallyIsotropic_iff _).mpr ⟨fun v => ?_, fun w => ?_⟩
    · rw [QuadraticMap.Equivalent.anisotropic_iff ⟨atFinitePlaceProd _ W v⟩]
      intro hani
      have hleft := (QuadraticMap.anisotropic_of_prod hani).1
      apply ((QuadraticMap.not_anisotropic_iff_exists _).mpr ?_) hleft
      refine ⟨1 ⊗ₜ 1, ?_, by simp⟩
      intro hz
      have h := congrArg (TensorProduct.AlgebraTensorModule.rid K (v.adicCompletion K)
        (v.adicCompletion K)) hz
      simp at h
    · let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
      rw [QuadraticMap.Equivalent.anisotropic_iff ⟨atRealPlaceProd _ W w⟩]
      intro hani
      have hleft := (QuadraticMap.anisotropic_of_prod hani).1
      apply ((QuadraticMap.not_anisotropic_iff_exists _).mpr ?_) hleft
      refine ⟨1 ⊗ₜ 1, ?_, by simp⟩
      intro hz
      have h := congrArg (TensorProduct.AlgebraTensorModule.rid K ℝ ℝ) hz
      simp at h
  rw [locallyRepresentsScalar_iff] at h
  refine (isLocallyIsotropic_iff _).mpr ⟨fun v => ?_, fun w => ?_⟩
  · rw [QuadraticMap.Equivalent.anisotropic_iff ⟨atFinitePlaceProd _ W v⟩]
    refine QuadraticMap.not_anisotropic_prod_of_represents_neg
      (a := -algebraMap K (v.adicCompletion K) a)
      ((QuadraticMap.represents_iff _ _).mpr ⟨1 ⊗ₜ 1, ?_⟩) (by rw [neg_neg]; exact h.1 v)
      (by simpa using ha)
    simp
  · let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
    rw [QuadraticMap.Equivalent.anisotropic_iff ⟨atRealPlaceProd _ W w⟩]
    refine QuadraticMap.not_anisotropic_prod_of_represents_neg
      (a := -embedding_of_isReal w.property a)
      ((QuadraticMap.represents_iff _ _).mpr ⟨1 ⊗ₜ 1, ?_⟩) (by rw [neg_neg]; exact h.2 w)
      (by simpa using ha)
    simp

/-- Two quadratic forms over a number field are locally equivalent if their localizations are
equivalent at every finite and real place. -/
def LocallyEquivalent (Q : _root_.QuadraticForm K V) (R : _root_.QuadraticForm K W) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K),
      (Q.atFinitePlace v).Equivalent (R.atFinitePlace v)) ∧
    ∀ w : {w : InfinitePlace K // w.IsReal},
      (Q.atRealPlace w).Equivalent (R.atRealPlace w)

/-- Local equivalence is the conjunction of its finite-place and real-place clauses. -/
@[simp]
theorem locallyEquivalent_iff (Q : _root_.QuadraticForm K V) (R : _root_.QuadraticForm K W) :
    Q.LocallyEquivalent R ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
          (Q.atFinitePlace v).Equivalent (R.atFinitePlace v)) ∧
        ∀ w : {w : InfinitePlace K // w.IsReal},
          (Q.atRealPlace w).Equivalent (R.atRealPlace w) :=
  Iff.rfl

/-- A globally isotropic quadratic form is locally isotropic. -/
theorem isLocallyIsotropic_of_not_anisotropic (Q : _root_.QuadraticForm K V)
    (hQ : ¬ Q.Anisotropic) : Q.IsLocallyIsotropic := by
  constructor
  · intro v
    rw [QuadraticForm.atFinitePlace_def]
    exact QuadraticForm.not_anisotropic_baseChange (A := v.adicCompletion K) hQ
  · intro w
    let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
    rw [QuadraticForm.atRealPlace_def]
    exact QuadraticForm.not_anisotropic_baseChange (A := ℝ) hQ

/-- A global representation of one quadratic form by another induces a representation at every
finite and real place. -/
theorem LocallyRepresents.of_isRepresentedBy {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.IsRepresentedBy R) : Q.LocallyRepresents R := by
  constructor
  · intro v
    rw [QuadraticForm.atFinitePlace_def, QuadraticForm.atFinitePlace_def]
    exact h.baseChange (A := v.adicCompletion K)
  · intro w
    let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
    rw [QuadraticForm.atRealPlace_def, QuadraticForm.atRealPlace_def]
    exact h.baseChange (A := ℝ)

private noncomputable def tensorULiftEquiv {X : Type*} [AddCommGroup X] [Module K X]
    [Algebra K ℝ] :
    (ℝ ⊗[K] X) ≃ₗ[ℝ] (ULift.{u} ℝ ⊗[K] X) :=
  let e : (ℝ ⊗[K] X) ≃ₗ[K] (ULift.{u} ℝ ⊗[K] X) :=
    TensorProduct.congr (ULift.moduleEquiv (R := K) (M := ℝ)).symm (.refl K X)
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' r x := by
      refine TensorProduct.inductionOn x (fun a v ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [RingHom.id_apply, TensorProduct.smul_tmul']
        dsimp only [e]
        simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, ULift.moduleEquiv_symm_apply,
          TensorProduct.smul_tmul']
        rw [← ULift.moduleEquiv_symm_apply (R := ℝ) (r • a), map_smul, ULift.moduleEquiv_symm_apply]
      · simp [map_add, smul_add, hx, hy] }

omit [NumberField K] in
@[simp]
private theorem tensorULiftEquiv_tmul {X : Type*} [AddCommGroup X] [Module K X] [Algebra K ℝ]
    (a : ℝ) (v : X) :
    tensorULiftEquiv (a ⊗ₜ[K] v) = ULift.up a ⊗ₜ[K] v :=
  rfl

omit [NumberField K] in
@[simp]
private theorem tensorULiftEquiv_symm_tmul {X : Type*} [AddCommGroup X] [Module K X]
    [Algebra K ℝ] (a : ULift.{u} ℝ) (v : X) :
    tensorULiftEquiv.symm (a ⊗ₜ[K] v) = a.down ⊗ₜ[K] v :=
  rfl

private theorem down_baseChange_ulift [Algebra K ℝ]
    (Q : _root_.QuadraticForm K V) (x : ℝ ⊗[K] V) :
    ((Q.baseChange (ULift.{u} ℝ)) (tensorULiftEquiv x)).down = Q.baseChange ℝ x := by
  let Q₁ : _root_.QuadraticForm ℝ (ℝ ⊗[K] V) :=
    ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).toLinearMap.compQuadraticMap
      ((Q.baseChange (ULift.{u} ℝ)).restrictScalars (S := ℝ))).comp tensorULiftEquiv.toLinearMap
  have h : Q₁ = Q.baseChange ℝ := by
    apply _root_.baseChange_ext
    intro v
    dsimp only [Q₁]
    rw [QuadraticMap.comp_apply, LinearMap.compQuadraticMap_apply,
      QuadraticMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, tensorULiftEquiv_tmul, ULift.moduleEquiv_apply,
      ULift.down_injective (ULift.one_down.symm : (1 : ℝ) = (1 : ULift.{u} ℝ).down),
      QuadraticForm.baseChange_one_tmul, QuadraticForm.baseChange_one_tmul, ULift.down_algebraMap]
  exact DFunLike.congr_fun h x

omit [NumberField K] in
private theorem tensor_smul_algebraMap {L X : Type*} [CommRing L] [Algebra ℝ L]
    [AddCommGroup X] [Module K X] [Algebra K L] [SMulCommClass K ℝ L]
    (c : ℝ) (z : L ⊗[K] X) :
    (algebraMap ℝ L c) • z = c • z := by
  refine TensorProduct.inductionOn z (fun a v ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
  · rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def,
      Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def]
  · rw [smul_add, smul_add, h₁, h₂]

private theorem isRepresentedBy_baseChange_real_of_ulift [Algebra K ℝ]
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    {Q' : _root_.QuadraticForm K V'} {R' : _root_.QuadraticForm K W'}
    (hw : (Q.baseChange ℝ).IsRepresentedBy (R.baseChange ℝ))
    (hstep : ∀ (L : Type u) [Field L] [Algebra K L],
      (Q.baseChange L).IsRepresentedBy (R.baseChange L) →
      (Q'.baseChange L).IsRepresentedBy (R'.baseChange L)) :
    (Q'.baseChange ℝ).IsRepresentedBy (R'.baseChange ℝ) := by
  obtain ⟨g, hg, hgQ⟩ := (QuadraticMap.isRepresentedBy_iff _ _).mp hw
  let g0 : (ULift.{u} ℝ ⊗[K] V) →ₗ[ℝ] (ULift.{u} ℝ ⊗[K] W) :=
    (tensorULiftEquiv (X := W)).toLinearMap.comp
      (g.comp (tensorULiftEquiv (X := V)).symm.toLinearMap)
  have hg0_apply (x : ULift.{u} ℝ ⊗[K] V) :
      g0 x = tensorULiftEquiv (g (tensorULiftEquiv.symm x)) := by
    simp only [g0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hup : (Q.baseChange (ULift.{u} ℝ)).IsRepresentedBy (R.baseChange (ULift.{u} ℝ)) := by
    refine (QuadraticMap.isRepresentedBy_iff _ _).mpr
      ⟨{ toFun := g0
         map_add' := g0.map_add
         map_smul' r x := by
           have hr : r = algebraMap ℝ (ULift.{u} ℝ) r.down := ULift.ext rfl
           rw [RingHom.id_apply, hr, tensor_smul_algebraMap, tensor_smul_algebraMap]
           exact g0.map_smul r.down x },
        tensorULiftEquiv.injective.comp (hg.comp tensorULiftEquiv.symm.injective), fun x ↦ ?_⟩
    apply ULift.down_injective
    rw [LinearMap.coe_mk, AddHom.coe_mk, hg0_apply, down_baseChange_ulift, hgQ,
      ← down_baseChange_ulift Q (tensorULiftEquiv.symm x), LinearEquiv.apply_symm_apply]
  obtain ⟨f, hf, hfQ⟩ := (QuadraticMap.isRepresentedBy_iff _ _).mp (hstep (ULift.{u} ℝ) hup)
  let f' : (ℝ ⊗[K] V') →ₗ[ℝ] (ℝ ⊗[K] W') :=
    (tensorULiftEquiv (X := W')).symm.toLinearMap.comp
      ((f.restrictScalars ℝ).comp (tensorULiftEquiv (X := V')).toLinearMap)
  have hf'_apply (x : ℝ ⊗[K] V') :
      f' x = tensorULiftEquiv.symm (f (tensorULiftEquiv x)) := by
    simp only [f', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.coe_restrictScalars]
  refine (QuadraticMap.isRepresentedBy_iff _ _).mpr
    ⟨f', tensorULiftEquiv.symm.injective.comp (hf.comp tensorULiftEquiv.injective), fun x ↦ ?_⟩
  rw [hf'_apply, ← down_baseChange_ulift Q' x, ← down_baseChange_ulift R',
    LinearEquiv.apply_symm_apply, hfQ]

/-- If every field extension `L : Type u` of `K` carries an `IsRepresentedBy` witness for
`Q` by `R` to one for `Q'` by `R'`, then `Q.LocallyRepresents R` implies
`Q'.LocallyRepresents R'`. -/
theorem LocallyRepresents.of_baseChange
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    {Q' : _root_.QuadraticForm K V'} {R' : _root_.QuadraticForm K W'}
    (h : Q.LocallyRepresents R)
    (hstep : ∀ (L : Type u) [Field L] [Algebra K L],
      (Q.baseChange L).IsRepresentedBy (R.baseChange L) →
      (Q'.baseChange L).IsRepresentedBy (R'.baseChange L)) :
    Q'.LocallyRepresents R' := by
  refine (locallyRepresents_iff Q' R').mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [atFinitePlace_def, atFinitePlace_def]
    exact hstep (v.adicCompletion K)
      (by simpa only [atFinitePlace_def] using ((locallyRepresents_iff Q R).mp h).1 v)
  · let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
    rw [atRealPlace_def, atRealPlace_def]
    exact isRepresentedBy_baseChange_real_of_ulift
      (by simpa only [atRealPlace_def] using ((locallyRepresents_iff Q R).mp h).2 w) hstep

/-- A globally represented scalar is represented at every finite and real place. -/
theorem LocallyRepresentsScalar.of_represents {Q : _root_.QuadraticForm K V} {a : K}
    (h : QuadraticMap.Represents Q a) : Q.LocallyRepresentsScalar a := by
  constructor
  · intro v
    rw [QuadraticForm.atFinitePlace_def]
    exact h.baseChange (A := v.adicCompletion K)
  · intro w
    let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
    rw [QuadraticForm.atRealPlace_def]
    simpa only [RingHom.algebraMap_toAlgebra] using h.baseChange (A := ℝ)

/-- Adjoining a zero orthogonal summand does not change local scalar representation: a form
whose orthogonal sum with a zero form locally represents `a` already locally represents `a`. -/
theorem LocallyRepresentsScalar.of_prod_zero {Q : _root_.QuadraticForm K V} {a : K}
    (h : LocallyRepresentsScalar (Q.prod (0 : _root_.QuadraticForm K W)) a) :
    Q.LocallyRepresentsScalar a := by
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (QuadraticMap.represents_iff _ _).mp
      (((atFinitePlaceProd Q 0 v).represents_iff _).mp (h.1 v))
    exact (QuadraticMap.represents_iff _ _).mpr ⟨x.1, by simpa using hx⟩
  · obtain ⟨x, hx⟩ := (QuadraticMap.represents_iff _ _).mp
      (((atRealPlaceProd Q 0 w).represents_iff _).mp (h.2 w))
    exact (QuadraticMap.represents_iff _ _).mpr ⟨x.1, by simpa using hx⟩

/-- Adjoining a zero orthogonal summand does not change local representation of a regular form: a
regular form locally represented by the orthogonal sum of `R` with a zero form is already locally
represented by `R`. -/
theorem LocallyRepresents.of_prod_zero {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} {X : Type*} [AddCommGroup X] [Module K X]
    (hQ : Q.Nondegenerate) (h : Q.LocallyRepresents (R.prod (0 : _root_.QuadraticForm K X))) :
    Q.LocallyRepresents R := by
  rw [locallyRepresents_iff] at h ⊢
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · have hv := (h.1 v).trans (QuadraticMap.Equivalent.isRepresentedBy ⟨atFinitePlaceProd R 0 v⟩)
    rw [atFinitePlace_zero] at hv
    exact hv.of_prod_zero (Nondegenerate.atFinitePlace hQ v).radical_eq_bot
  · have hw := (h.2 w).trans (QuadraticMap.Equivalent.isRepresentedBy ⟨atRealPlaceProd R 0 w⟩)
    rw [atRealPlace_zero] at hw
    exact hw.of_prod_zero (Nondegenerate.atRealPlace hQ w).radical_eq_bot

/-- Globally equivalent quadratic forms are locally equivalent. -/
theorem LocallyEquivalent.of_equivalent {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.Equivalent R) : Q.LocallyEquivalent R := by
  constructor
  · exact fun v ↦ h.atFinitePlace v
  · exact fun w ↦ h.atRealPlace w

/-- Local equivalence is reflexive. -/
@[refl]
theorem LocallyEquivalent.refl (Q : _root_.QuadraticForm K V) : Q.LocallyEquivalent Q := by
  constructor <;> intro place <;> exact QuadraticMap.Equivalent.refl _

/-- Local equivalence is symmetric. -/
@[symm]
theorem LocallyEquivalent.symm {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.LocallyEquivalent R) : R.LocallyEquivalent Q := by
  exact ⟨fun place ↦ (h.1 place).symm, fun place ↦ (h.2 place).symm⟩

/-- Local equivalence is transitive. -/
@[trans]
theorem LocallyEquivalent.trans {X : Type*} [AddCommGroup X] [Module K X]
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    {S : _root_.QuadraticForm K X} (hQR : Q.LocallyEquivalent R)
    (hRS : R.LocallyEquivalent S) : Q.LocallyEquivalent S := by
  exact ⟨fun place ↦ (hQR.1 place).trans (hRS.1 place),
    fun place ↦ (hQR.2 place).trans (hRS.2 place)⟩

/-- Local representation is reflexive. -/
@[refl]
theorem LocallyRepresents.refl (Q : _root_.QuadraticForm K V) :
    Q.LocallyRepresents Q := by
  constructor <;> intro place <;> exact QuadraticMap.IsRepresentedBy.refl _

/-- Local representation is transitive. -/
@[trans]
theorem LocallyRepresents.trans {X : Type*} [AddCommGroup X] [Module K X]
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    {S : _root_.QuadraticForm K X} (hQR : Q.LocallyRepresents R)
    (hRS : R.LocallyRepresents S) : Q.LocallyRepresents S := by
  exact ⟨fun place ↦ (hQR.1 place).trans (hRS.1 place),
    fun place ↦ (hQR.2 place).trans (hRS.2 place)⟩

/-- Local equivalence implies local representation. -/
theorem LocallyEquivalent.locallyRepresents {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.LocallyEquivalent R) : Q.LocallyRepresents R :=
  ⟨fun place ↦ (h.1 place).isRepresentedBy,
    fun place ↦ (h.2 place).isRepresentedBy⟩

/-- Local representation carries local isotropy from the represented form to the ambient form. -/
theorem LocallyRepresents.isLocallyIsotropic {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (hQR : Q.LocallyRepresents R)
    (hQ : Q.IsLocallyIsotropic) : R.IsLocallyIsotropic :=
  ⟨fun place ↦ (hQR.1 place).not_anisotropic (hQ.1 place),
    fun place ↦ (hQR.2 place).not_anisotropic (hQ.2 place)⟩

/-- Local representation carries represented scalars from the represented form to the ambient
form. -/
theorem LocallyRepresents.locallyRepresentsScalar {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (hQR : Q.LocallyRepresents R) {a : K}
    (hQa : Q.LocallyRepresentsScalar a) : R.LocallyRepresentsScalar a :=
  ⟨fun place ↦ (hQR.1 place).represents (hQa.1 place),
    fun place ↦ (hQR.2 place).represents (hQa.2 place)⟩

/-- Locally equivalent forms are locally isotropic simultaneously. -/
theorem LocallyEquivalent.isLocallyIsotropic_iff {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.LocallyEquivalent R) :
    Q.IsLocallyIsotropic ↔ R.IsLocallyIsotropic :=
  ⟨h.locallyRepresents.isLocallyIsotropic, h.symm.locallyRepresents.isLocallyIsotropic⟩

/-- Locally equivalent forms locally represent the same scalars. -/
theorem LocallyEquivalent.locallyRepresentsScalar_iff {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.LocallyEquivalent R) (a : K) :
    Q.LocallyRepresentsScalar a ↔ R.LocallyRepresentsScalar a :=
  ⟨h.locallyRepresents.locallyRepresentsScalar,
    h.symm.locallyRepresents.locallyRepresentsScalar⟩

/-- Global equivalence preserves local isotropy. -/
theorem QuadraticMap.Equivalent.isLocallyIsotropic_iff
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    (h : Q.Equivalent R) : Q.IsLocallyIsotropic ↔ R.IsLocallyIsotropic :=
  (LocallyEquivalent.of_equivalent h).isLocallyIsotropic_iff

/-- Global equivalence preserves local scalar representation. -/
theorem QuadraticMap.Equivalent.locallyRepresentsScalar_iff
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    (h : Q.Equivalent R) (a : K) :
    Q.LocallyRepresentsScalar a ↔ R.LocallyRepresentsScalar a :=
  (LocallyEquivalent.of_equivalent h).locallyRepresentsScalar_iff a

/-- Scaling a quadratic form by a nonzero global scalar does not change local isotropy. -/
theorem isLocallyIsotropic_smul_iff {c : K} (hc : c ≠ 0) (Q : _root_.QuadraticForm K V) :
    (c • Q).IsLocallyIsotropic ↔ Q.IsLocallyIsotropic := by
  rw [isLocallyIsotropic_iff, isLocallyIsotropic_iff]
  refine and_congr (forall_congr' fun v => not_congr ?_) (forall_congr' fun w => not_congr ?_)
  · rw [atFinitePlace_smul]
    exact QuadraticMap.anisotropic_smul_iff (hc.isUnit.map _) _
  · rw [atRealPlace_smul]
    exact QuadraticMap.anisotropic_smul_iff (hc.isUnit.map _) _

/-- Scaling a quadratic form by a nonzero global scalar `c` locally represents `a` if and only if
the unscaled form locally represents `c⁻¹ * a`. -/
theorem locallyRepresentsScalar_smul_iff {c : K} (hc : c ≠ 0)
    (Q : _root_.QuadraticForm K V) (a : K) :
    (c • Q).LocallyRepresentsScalar a ↔ Q.LocallyRepresentsScalar (c⁻¹ * a) := by
  rw [locallyRepresentsScalar_iff, locallyRepresentsScalar_iff]
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun w => ?_)
  · rw [atFinitePlace_smul,
      QuadraticMap.represents_smul_iff ((map_ne_zero _).mpr hc), map_mul, map_inv₀]
  · rw [atRealPlace_smul,
      QuadraticMap.represents_smul_iff ((map_ne_zero _).mpr hc), map_mul, map_inv₀]

/-- Replacing both global forms by equivalent forms preserves local representation. -/
theorem QuadraticMap.Equivalent.locallyRepresents_congr
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {Q : _root_.QuadraticForm K V} {Q' : _root_.QuadraticForm K V'}
    {R : _root_.QuadraticForm K W} {R' : _root_.QuadraticForm K W'}
    (hQ : Q.Equivalent Q') (hR : R.Equivalent R') :
    Q.LocallyRepresents R ↔ Q'.LocallyRepresents R' := by
  have hQlocal := LocallyEquivalent.of_equivalent hQ
  have hRlocal := LocallyEquivalent.of_equivalent hR
  constructor
  · intro h
    exact ⟨fun place ↦ ((hQlocal.1 place).isRepresentedBy_congr
        (hRlocal.1 place)).mp (h.1 place),
      fun place ↦ ((hQlocal.2 place).isRepresentedBy_congr
        (hRlocal.2 place)).mp (h.2 place)⟩
  · intro h
    exact ⟨fun place ↦ ((hQlocal.1 place).isRepresentedBy_congr
        (hRlocal.1 place)).mpr (h.1 place),
      fun place ↦ ((hQlocal.2 place).isRepresentedBy_congr
        (hRlocal.2 place)).mpr (h.2 place)⟩

/-- Locally equivalent quadratic forms have the same global rank. -/
theorem LocallyEquivalent.finrank_eq
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    (h : Q.LocallyEquivalent R) : Module.finrank K V = Module.finrank K W := by
  obtain ⟨e⟩ := h.1 (Classical.arbitrary _)
  simpa only [Module.finrank_baseChange] using LinearEquiv.finrank_eq e.toLinearEquiv

/-- Local representation of a form by a form on a finite-dimensional space forces the expected
inequality between their global dimensions. -/
theorem LocallyRepresents.finrank_le [FiniteDimensional K W]
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    (h : Q.LocallyRepresents R) : Module.finrank K V ≤ Module.finrank K W := by
  have hp := h.1 (Classical.arbitrary _)
  rw [QuadraticMap.isRepresentedBy_iff] at hp
  obtain ⟨f, hf, -⟩ := hp
  simpa only [Module.finrank_baseChange] using
    LinearMap.finrank_le_finrank_of_injective hf

/-- A form locally represented by a form on a finite-dimensional space lives on a finite-dimensional
space. -/
theorem LocallyRepresents.finiteDimensional [FiniteDimensional K W]
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W}
    (h : Q.LocallyRepresents R) : FiniteDimensional K V := by
  let v := Classical.arbitrary (HeightOneSpectrum (𝓞 K))
  obtain ⟨f, hf, -⟩ := (QuadraticMap.isRepresentedBy_iff _ _).mp (h.1 v)
  have : Module.Finite (v.adicCompletion K) (v.adicCompletion K ⊗[K] V) :=
    Module.Finite.of_injective f hf
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (v.adicCompletion K)

end QuadraticForm
