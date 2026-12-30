/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Completion
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
public import TauCeti.FieldTheory.Galois.AxSen
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Huber.Normed
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.FieldTheory.IsAlgClosed.ULift

/-!
# Comparing a completed algebraic closure with the p-adic complex numbers

Fix a normed embedding of a complete ultrametric field `K` into `ℂ_[p]`. Its relative
algebraic closure is dense since it contains the algebraic numbers. A choice of
identification of an algebraic closure `E` with this relative closure therefore gives
an isometric comparison on completions, using `AlgHom.completionAlgEquiv`. This works
even when the embedded field has infinite degree over the p-adic rationals.

We compare the Galois actions by extending the conjugate automorphism of the relative
closure, and restrict the comparison to the rings of integers. Transporting the Ax–Sen–Tate
theorem from `TauCeti.FieldTheory.Galois.AxSen` identifies the invariant subfields.
-/

public section

noncomputable section

open UniformSpace TauCeti.Huber

variable {p : ℕ} [Fact p.Prime]

namespace AlgEquiv

variable {K E : Type*} [NormedField K] [CompleteSpace K]
  [NormedAlgebra K ℂ_[p]] [NormedField E] [NormedAlgebra K E]
  (e : E ≃ₐ[K] _root_.algebraicClosure K ℂ_[p])

/-- The isometric identification of the completed algebraic closure with `ℂ_[p]`
extending the chosen identification on algebraic elements. -/
def padicComplexEquiv : Completion E ≃A[K] ℂ_[p] :=
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra' ℂ_[p]
  have : Algebra.IsAlgebraic K E := .of_injective e.toAlgHom e.injective
  let f := (_root_.algebraicClosure K ℂ_[p]).val.comp e.toAlgHom
  have hd : DenseRange f :=
    (TauCeti.PadicComplex.denseRange_algebraicClosure (p := p) K).comp e.surjective.denseRange
      continuous_subtypeVal
  let g := f.completionAlgEquiv f.isometry hd
  have hg : Isometry g := f.isometry_completionAlgEquiv _ _
  { toAlgEquiv := g
    continuous_toFun := hg.continuous
    continuous_invFun := (hg.right_inv g.apply_symm_apply).continuous }

@[simp]
theorem padicComplexEquiv_coe (x : E) :
    e.padicComplexEquiv (x : Completion E) = e x :=
  AlgHom.completionAlgEquiv_coe _ _ _ x

@[simp]
theorem padicComplexEquiv_symm_apply (x : _root_.algebraicClosure K ℂ_[p]) :
    e.padicComplexEquiv.symm x = (e.symm x : Completion E) := by
  rw [ContinuousAlgEquiv.symm_apply_eq, padicComplexEquiv_coe, apply_symm_apply]

/-- The comparison is the unique continuous extension of the chosen embedding. -/
theorem eq_padicComplexEquiv_of_continuous {f : Completion E → ℂ_[p]} (hf : Continuous f)
    (h : ∀ x : E, f x = e x) : f = e.padicComplexEquiv :=
  Completion.ext hf e.padicComplexEquiv.continuous fun x ↦ by rw [h, padicComplexEquiv_coe]

/-- The comparison preserves distances. -/
theorem isometry_padicComplexEquiv : Isometry e.padicComplexEquiv :=
  AlgHom.isometry_completionAlgEquiv _ _ _

@[simp]
theorem norm_padicComplexEquiv (x : Completion E) : ‖e.padicComplexEquiv x‖ = ‖x‖ :=
  e.isometry_padicComplexEquiv.norm_map_of_map_zero (map_zero _) x

/-- The comparison identifies the power-bounded elements with Mathlib's ring of integers. -/
def padicComplexIntEquiv [IsUltrametricDist E] :
    powerBoundedSubring (Completion E) ≃+* 𝓞_ℂ_[p] :=
  e.padicComplexEquiv.toAlgEquiv.toRingEquiv.restrict _ _ fun _ ↦
    mem_powerBoundedSubring.trans (e.padicComplexEquiv.isPowerBounded_apply_iff.symm.trans
      (isPowerBounded_iff_norm_le_one.trans PadicComplexInt.mem_iff_norm_le_one.symm))

@[simp]
theorem coe_padicComplexIntEquiv [IsUltrametricDist E]
    (x : powerBoundedSubring (Completion E)) :
    (e.padicComplexIntEquiv x : ℂ_[p]) = e.padicComplexEquiv x :=
  RingEquiv.restrict_apply_coe _ _ _ _ x

@[simp]
theorem coe_padicComplexIntEquiv_symm [IsUltrametricDist E] (x : 𝓞_ℂ_[p]) :
    (e.padicComplexIntEquiv.symm x : Completion E) = e.padicComplexEquiv.symm x := by
  rw [ContinuousAlgEquiv.eq_symm_apply, ← coe_padicComplexIntEquiv,
    RingEquiv.apply_symm_apply]

/-- The integer-ring comparison preserves the subspace metrics. -/
theorem isometry_padicComplexIntEquiv [IsUltrametricDist E] : Isometry e.padicComplexIntEquiv :=
  fun x y ↦ by
    rw [← isometry_subtypeVal.edist_eq (e.padicComplexIntEquiv x) (e.padicComplexIntEquiv y),
      coe_padicComplexIntEquiv, coe_padicComplexIntEquiv, e.isometry_padicComplexEquiv.edist_eq,
      isometry_subtypeVal.edist_eq]

/-- The action on `ℂ_[p]` obtained by transporting the completed Galois action.
It depends on the chosen identification `e`, so it is given explicitly. -/
def padicComplexAction : Gal(E/K) →* (ℂ_[p] ≃ₐ[K] ℂ_[p]) :=
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra' ℂ_[p]
  have : Algebra.IsAlgebraic K E := .of_injective e.toAlgHom e.injective
  e.padicComplexEquiv.toAlgEquiv.autCongr.toMonoidHom.comp
    (MulSemiringAction.toAlgAut Gal(E/K) K (Completion E))

theorem padicComplexAction_def (σ : Gal(E/K)) (x : ℂ_[p]) :
    e.padicComplexAction σ x = e.padicComplexEquiv (σ • e.padicComplexEquiv.symm x) := by
  simp only [padicComplexAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    autCongr_apply, trans_apply, MulSemiringAction.toAlgAut_apply,
    MulSemiringAction.toAlgEquiv_apply, ← ContinuousAlgEquiv.symm_toAlgEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv]

/-- The comparison intertwines the two actions. -/
@[simp]
theorem padicComplexAction_apply (σ : Gal(E/K)) (x : Completion E) :
    e.padicComplexAction σ (e.padicComplexEquiv x) = e.padicComplexEquiv (σ • x) := by
  rw [padicComplexAction_def, ContinuousAlgEquiv.symm_apply_apply]

/-- On the relative algebraic closure the action is conjugation through `e`. -/
@[simp]
theorem padicComplexAction_algebraicClosure (σ : Gal(E/K))
    (x : _root_.algebraicClosure K ℂ_[p]) :
    e.padicComplexAction σ x = e.autCongr σ x := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra' ℂ_[p]
  have : Algebra.IsAlgebraic K E := .of_injective e.toAlgHom e.injective
  have h := e.padicComplexAction_apply σ (e.symm x)
  simpa only [padicComplexEquiv_coe, apply_symm_apply, Completion.algEquiv_smul_coe,
    autCongr_apply, trans_apply] using h

/-- Each transported automorphism preserves the metric of the p-adic complex numbers. -/
theorem isometry_padicComplexAction (σ : Gal(E/K)) : Isometry (e.padicComplexAction σ) := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra' ℂ_[p]
  have : Algebra.IsAlgebraic K E := .of_injective e.toAlgHom e.injective
  rw [funext (e.padicComplexAction_def σ)]
  exact e.isometry_padicComplexEquiv.comp ((isometry_smul (Completion E) σ).comp
    (e.isometry_padicComplexEquiv.right_inv e.padicComplexEquiv.apply_symm_apply))

/-- The transported action is jointly continuous for the Krull and norm topologies. -/
theorem continuous_padicComplexAction :
    Continuous fun z : Gal(E/K) × ℂ_[p] ↦ e.padicComplexAction z.1 z.2 := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra' ℂ_[p]
  have : Algebra.IsAlgebraic K E := .of_injective e.toAlgHom e.injective
  have h : Continuous fun z : Gal(E/K) × ℂ_[p] ↦ z.1 • e.padicComplexEquiv.symm z.2 :=
    continuous_smul.comp (continuous_fst.prodMk (e.padicComplexEquiv.symm.continuous.comp
      continuous_snd))
  simpa only [Function.comp_def, ← padicComplexAction_apply, ContinuousAlgEquiv.apply_symm_apply]
    using e.padicComplexEquiv.continuous.comp h

/-- The action is the unique continuous extension of the action on the relative closure. -/
theorem eq_padicComplexAction_of_continuous (σ : Gal(E/K)) {f : ℂ_[p] → ℂ_[p]}
    (hf : Continuous f) (h : ∀ x : _root_.algebraicClosure K ℂ_[p], f x = e.autCongr σ x) :
    f = e.padicComplexAction σ := by
  refine (TauCeti.PadicComplex.denseRange_algebraicClosure K).equalizer hf
    (e.isometry_padicComplexAction σ).continuous (funext fun x ↦ ?_)
  exact (h x).trans (e.padicComplexAction_algebraicClosure σ x).symm

/-- The elements fixed by a subgroup in this presentation are precisely the closure
of the image of its algebraic fixed field. The subgroup need not be closed. -/
theorem fixed_padicComplexAction_eq_closure (H : Subgroup Gal(E/K)) :
    {x : ℂ_[p] | ∀ σ ∈ H, e.padicComplexAction σ x = x} =
      closure (Set.range fun a : IntermediateField.fixedField H ↦ (e (a : E) : ℂ_[p])) := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra' ℂ_[p]
  have : Algebra.IsAlgebraic K E := .of_injective e.toAlgHom e.injective
  have : IsAlgClosed (_root_.algebraicClosure K ℂ_[p]) := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed E := .of_ringEquiv' e.symm.toRingEquiv
  let f := (_root_.algebraicClosure K ℂ_[p]).val.comp e.toAlgHom
  have : CharZero E := f.toRingHom.charZero
  have : IsUltrametricDist E := .of_normedAlgebra K
  have hp : ‖(p : E)‖ < 1 := by
    rw [← f.isometry.norm_map_of_map_zero (map_zero f), map_natCast]
    exact PadicComplex.norm_p_lt_one p
  calc
    _ = e.padicComplexEquiv '' MulAction.fixedPoints H (Completion E) := by
      ext x
      obtain ⟨y, rfl⟩ := e.padicComplexEquiv.surjective x
      rw [Set.mem_image_iff_of_inverse e.padicComplexEquiv.symm_apply_apply
        e.padicComplexEquiv.apply_symm_apply, ContinuousAlgEquiv.symm_apply_apply]
      simp only [Set.mem_ofPred, padicComplexAction_apply, EmbeddingLike.apply_eq_iff_eq]
      exact ⟨fun h σ ↦ h σ σ.property, fun h σ hσ ↦ h ⟨σ, hσ⟩⟩
    _ = _ := by
      rw [TauCeti.fixedPoints_completion_eq_closure_fixedField (Fact.out : p.Prime) hp,
        ContinuousAlgEquiv.image_closure, ← Set.range_comp]
      simp only [Function.comp_def, padicComplexEquiv_coe]

/-- For the full Galois group the fixed field is the specified copy of the base. -/
theorem fixed_padicComplexAction_eq_range :
    {x : ℂ_[p] | ∀ σ, e.padicComplexAction σ x = x} = Set.range (algebraMap K ℂ_[p]) := by
  have : CharZero K := (algebraMap K ℂ_[p]).charZero
  have : IsAlgClosed (_root_.algebraicClosure K ℂ_[p]) := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure K E := ⟨.of_ringEquiv' e.symm.toRingEquiv,
    .of_injective e.toAlgHom e.injective⟩
  have h := e.fixed_padicComplexAction_eq_closure ⊤
  simp only [Subgroup.mem_top, forall_const] at h
  rw [InfiniteGalois.fixedField_bot] at h
  rw [h, ← (algebraMap_isometry K ℂ_[p]).isClosedEmbedding.isClosed_range.closure_eq]
  congr 1
  let f := (_root_.algebraicClosure K ℂ_[p]).val.comp e.toAlgHom
  have hbot : ((f.comp (⊥ : IntermediateField K E).val).fieldRange : Set ℂ_[p]) =
      Set.range (algebraMap K ℂ_[p]) := by
    rw [IntermediateField.fieldRange_comp_val, IntermediateField.map_bot, IntermediateField.coe_bot]
  simpa only [AlgHom.coe_fieldRange, AlgHom.coe_comp, Function.comp_def, f,
    IntermediateField.coe_val, AlgEquiv.coe_toAlgHom] using hbot

end AlgEquiv
