/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Conjugation
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Subgroup.Center

/-!
# Transport of reductive Cartan data by conjugation

A topological group isomorphism transports a Cartan involution and its matrix cover.
In finite dimensions its Lie algebra isomorphism intertwines the two differentials.

Conjugating a Cartan involution by `g` transports its compact subgroup by conjugation
and its negative eigenspace by `Ad g`. The new datum uses the old matrix group with
the covering pulled back along conjugation by `g⁻¹`. For a reductive Cartan datum the
compatible form is unchanged by its invariance under the whole group.

Conjugacy of involutions need not identify independently chosen models or forms.
Nevertheless, conjugacy under the identity component forces equality of the split
central parts of the two Cartan decompositions.

See A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Chapters VI §2
and VII §2 for Cartan involutions and reductive groups.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace CartanInvolution

variable (C : CartanInvolution I G)

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  (e : G ≃ₜ* G')

/-- Transport a Cartan involution and its chosen model along a topological group isomorphism. -/
def congr : CartanInvolution I' G' where
  θ := (e.symm.trans C.θ).trans e
  model := C.model.congr e
  map_θ x := by
    simp only [FiniteCartanMatrixModel.congr_π_apply, ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.symm_apply_apply]
    exact C.map_θ _
  θ_of_mem x hx := by
    rw [FiniteCartanMatrixModel.mem_congr_compactSubgroup] at hx
    simp only [ContinuousMulEquiv.trans_apply, C.θ_of_mem _ hx, ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem congr_model : (C.congr I' e).model = C.model.congr e :=
  (rfl)

@[simp]
theorem congr_θ_apply (x : G') : (C.congr I' e).θ x = e (C.θ (e.symm x)) :=
  (rfl)

@[simp]
theorem congr_refl : C.congr I (ContinuousMulEquiv.refl G) = C :=
  ext C.model.congr_refl

/-- Transport along a composite agrees with successive transports. -/
theorem congr_trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] (I'' : ModelWithCorners ℝ E'' H'')
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G''] [LieGroup I'' ∞ G'']
    (e' : G' ≃ₜ* G'') :
    C.congr I'' (e.trans e') = (C.congr I' e).congr I'' e' :=
  ext (C.model.congr_trans e e')

/-- Transport carries the fixed subgroup onto the new fixed subgroup. -/
@[simp]
theorem congr_fixedSubgroup :
    (C.congr I' e).fixedSubgroup = C.fixedSubgroup.map e := by
  rw [fixedSubgroup_def, fixedSubgroup_def]
  refine (TauCeti.map_fixedSubgroup_eq e.toMulEquiv ?_).symm
  ext x
  simp [congr_θ_apply]

/-- The differential of the transported involution is conjugate by the induced Lie equivalence. -/
@[simp]
theorem congr_differential [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] :
    (C.congr I' e).differential = (e.lieEquiv I I').conj C.differential := by
  rw [differential, congr, ContinuousMulEquiv.lieEquiv_trans (I' := I),
    ContinuousMulEquiv.lieEquiv_trans (I' := I), ← ContinuousMulEquiv.lieEquiv_symm]
  exact LieEquiv.ext fun X ↦ (LieEquiv.conj_apply _ _ X).symm

end Transport

/-- Transport a Cartan involution and its chosen global model by conjugation by `g`. -/
def conj (g : G) : CartanInvolution I G :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  C.congr I (ContinuousAut.conj g)

@[simp]
theorem conj_model (g : G) :
    have := topologicalGroup_of_lieGroup (G := G) I ∞
    (C.conj g).model = C.model.conj g :=
  (rfl)

@[simp]
theorem conj_θ_apply (g x : G) :
    (C.conj g).θ x = g * C.θ (g⁻¹ * x * g) * g⁻¹ := by
  simp only [conj, congr_θ_apply, ContinuousAut.conj_apply,
    ContinuousAut.conj_symm_apply]

@[simp]
theorem conj_one : C.conj 1 = C := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  apply ext
  rw [conj_model, FiniteCartanMatrixModel.conj_one]

/-- Conjugating twice transports the chosen cover by the product. -/
theorem conj_conj (g h : G) : (C.conj h).conj g = C.conj (g * h) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  apply ext
  rw [conj_model, conj_model, conj_model, FiniteCartanMatrixModel.conj_conj]

/-- The compact subgroup of the transported datum is `g K g⁻¹`. -/
@[simp]
theorem conj_fixedSubgroup (g : G) :
    (C.conj g).fixedSubgroup = C.fixedSubgroup.map (MulAut.conj g) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [conj, congr_fixedSubgroup, ← ContinuousAut.toMulEquiv_conj]
  rfl

variable [FiniteDimensional ℝ E]

/-- Conjugation of a Cartan involution differentiates to conjugation by `Ad g`. -/
@[simp]
theorem conj_differential (g : G) :
    (C.conj g).differential = (Ad (I := I) g).conj C.differential := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := I.t2Space_of_lieGroup (G := G) ∞
  rw [conj, congr_differential]
  suffices (ContinuousAut.conj g).lieEquiv I I = Ad (I := I) g by rw [this]
  refine LieEquiv.ext fun X ↦ ?_
  rw [ContinuousMulEquiv.lieEquiv_apply]
  exact ContinuousMonoidHom.lieMap_apply_eq_of_lieExp _
    (Ad (I := I) g).toLinearEquiv.toLinearMap (fun Y ↦ by simp) X

/-- Involutions conjugate by an element of the identity component have the same
split central part. Only the involutions are compared, independently of their covers. -/
theorem cartanP_inf_center_eq_of_conj [IsTopologicalGroup G] {C' : CartanInvolution I G}
    {g : G} (hg : g ∈ Subgroup.connectedComponentOfOne G) (h : C'.θ = (C.conj g).θ) :
    C'.differential.cartanP ⊓ (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule =
      C.differential.cartanP ⊓ (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have hd : C'.differential = (C.conj g).differential :=
    congrArg (fun θ : G ≃ₜ* G ↦ θ.lieEquiv I I) h
  rw [hd, conj_differential]
  ext X
  rw [Submodule.mem_inf, Submodule.mem_inf]
  refine and_congr_left fun hX ↦ ?_
  have hfix := Ad_apply_eq_self_of_mem_connectedComponentOfOne (I := I) hg (Y := X) hX
  rw [LieEquiv.mem_cartanP, LieEquiv.mem_cartanP, LieEquiv.conj_apply,
    (LieEquiv.symm_apply_eq _).2 hfix.symm, ← LieEquiv.eq_symm_apply, map_neg,
    (LieEquiv.symm_apply_eq _).2 hfix.symm]

end CartanInvolution

namespace ReductiveCartanDatum

variable [FiniteDimensional ℝ E] (D : ReductiveCartanDatum I G)

/-- Transport the full reductive Cartan datum by conjugation. The pullback of the
form by `Ad (g⁻¹)` is the original form, by `ReductiveCartanDatum.form_Ad`. -/
def conj (g : G) : ReductiveCartanDatum I G where
  toCartanInvolution := D.toCartanInvolution.conj g
  form := D.form
  isSymm_form := D.isSymm_form
  form_Ad := D.form_Ad
  form_differential X Y := by
    obtain ⟨X, rfl⟩ := EquivLike.surjective (Ad (I := I) g) X
    obtain ⟨Y, rfl⟩ := EquivLike.surjective (Ad (I := I) g) Y
    simp [LieEquiv.conj_apply]
  form_apply_self_neg_of_mem_fixedSubalgebra {X} hX h0 := by
    obtain ⟨Y, rfl⟩ := EquivLike.surjective (Ad (I := I) g) X
    rw [D.form_Ad]
    apply D.form_apply_self_neg_of_mem_fixedSubalgebra _ (by simpa using h0)
    simpa [LieHom.mem_fixedSubalgebra, LieEquiv.conj_apply] using hX
  form_apply_self_pos_of_mem_cartanP {X} hX h0 := by
    obtain ⟨Y, rfl⟩ := EquivLike.surjective (Ad (I := I) g) X
    rw [D.form_Ad]
    apply D.form_apply_self_pos_of_mem_cartanP _ (by simpa using h0)
    rw [CartanInvolution.conj_differential, LieEquiv.mem_cartanP, LieEquiv.conj_apply,
      LieEquiv.symm_apply_apply, ← map_neg] at hX
    exact LieEquiv.mem_cartanP.mpr ((Ad (I := I) g).injective hX)

@[simp]
theorem conj_toCartanInvolution (g : G) :
    (D.conj g).toCartanInvolution = D.toCartanInvolution.conj g :=
  (rfl)

@[simp]
theorem conj_form (g : G) : (D.conj g).form = D.form :=
  (rfl)

@[simp]
theorem conj_one : D.conj 1 = D := by
  apply ext <;> simp

/-- Two successive conjugations act by their product on the full datum. -/
theorem conj_conj (g h : G) : (D.conj h).conj g = D.conj (g * h) := by
  apply ext <;> simp [CartanInvolution.conj_conj]

/-- The adjoint map identifies the inner products associated to the two data. -/
@[simp high]
theorem conj_innerForm_Ad (g : G) (X Y : LeftInvariantDerivation I G) :
    (D.conj g).innerForm (Ad (I := I) g X) (Ad (I := I) g Y) = D.innerForm X Y := by
  rw [innerForm_eq_twistedForm, innerForm_eq_twistedForm, conj_form, conj_toCartanInvolution,
    CartanInvolution.conj_differential]
  exact LieEquiv.twistedForm_map_map_of_intertwine _ (D.form_Ad g) (by simp) X Y

end ReductiveCartanDatum

end TauCeti.Lie
