/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Units.TraceForm
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.Lie.Faithful
import TauCeti.Geometry.Lie.Adjoint.Units.StarInverse
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

/-!
# The trace form of a Cartan involution

Let `θ` be the involution of a Cartan involution datum of a real Lie group `G`, and let
`f : G → GL m ℝ` be a continuous homomorphism with `f (θ g) = (f gᵀ)⁻¹` whose differential
`df : 𝔤 → Matrix m m ℝ` is injective. Then the trace form `B (X, Y) = tr (df X * df Y)`
(`ContinuousMonoidHom.traceForm`) is a compatible form, so it completes the datum to a reductive
Cartan datum (`TauCeti.Lie.ReductiveCartanDatum.ofTraceForm`). Its inner product is
`tr (df X * (df Y)ᵀ)`.

The covering homomorphism of the model of a datum satisfies these conditions. So every Cartan
involution datum has a compatible form (`TauCeti.Lie.CartanInvolution.reductiveCartanDatum`), and a
Lie group is real reductive exactly when it has a reductive Cartan datum
(`TauCeti.Lie.isRealReductive_iff_nonempty_reductiveCartanDatum`). This form is the trace form of a
Lie module for the tangent space at the identity
(`TauCeti.Lie.CartanInvolution.exists_traceForm_eq_congr_form_reductiveCartanDatum`).
-/

public section

noncomputable section

open Matrix

open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace ReductiveCartanDatum

variable {m : Type*} [Fintype m] [DecidableEq m]

variable (D : CartanInvolution I G) (f : G →ₜ* GL m ℝ)
  (hf : Function.Injective (f.unitsLieMap I)) (hθ : ∀ g, f (D.θ g) = (star (f g))⁻¹)

/-- **The trace form as a compatible form.** Let `f : G → GL m ℝ` carry the involution of `D` to the
transpose-inverse, with injective differential `df`. Then `D` with the form
`B (X, Y) = tr (df X * df Y)` is a reductive Cartan datum. -/
def ofTraceForm : ReductiveCartanDatum I G where
  toCartanInvolution := D
  form := f.traceForm I
  isSymm_form := f.isSymm_traceForm
  form_Ad := f.traceForm_Ad
  form_differential X Y := by
    rw [ContinuousMonoidHom.traceForm_apply, ContinuousMonoidHom.traceForm_apply,
      ContinuousMonoidHom.unitsLieMap_lieEquiv hθ, ContinuousMonoidHom.unitsLieMap_lieEquiv hθ,
      neg_mul_neg, ← star_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      trace_transpose, trace_mul_comm]
  form_apply_self_neg_of_mem_fixedSubalgebra {X} hX h0 := by
    have h := (ContinuousMonoidHom.mem_fixedSubalgebra_lieEquiv_iff hθ hf).1 hX
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    rw [ContinuousMonoidHom.traceForm_apply]
    exact trace_mul_self_neg_of_transpose_eq_neg h ((map_ne_zero_iff _ hf).2 h0)
  form_apply_self_pos_of_mem_cartanP {X} hX h0 := by
    have h := (ContinuousMonoidHom.mem_cartanP_lieEquiv_iff hθ hf).1 hX
    rw [← isHermitian_iff_isSelfAdjoint, isHermitian_iff_isSymm] at h
    rw [ContinuousMonoidHom.traceForm_apply]
    exact h.trace_mul_self_pos ((map_ne_zero_iff _ hf).2 h0)

/-- Forgetting the trace form gives the Cartan involution datum. -/
@[simp]
theorem toCartanInvolution_ofTraceForm : (ofTraceForm D f hf hθ).toCartanInvolution = D :=
  (rfl)

/-- The form of `ofTraceForm` is `B (X, Y) = tr (df X * df Y)`. -/
@[simp]
theorem form_ofTraceForm_apply (X Y : LeftInvariantDerivation I G) :
    (ofTraceForm D f hf hθ).form X Y = (f.unitsLieMap I X * f.unitsLieMap I Y).trace :=
  f.traceForm_apply X Y

-- High priority, so that `simp` tries this before unfolding `B_θ` with `innerForm_apply`.
/-- The inner product of `ofTraceForm` is `⟪X, Y⟫ = tr (df X * (df Y)ᵀ)`. -/
@[simp high]
theorem innerForm_ofTraceForm_apply (X Y : LeftInvariantDerivation I G) :
    (ofTraceForm D f hf hθ).innerForm X Y =
      (f.unitsLieMap I X * (f.unitsLieMap I Y)ᵀ).trace := by
  rw [innerForm_apply, form_ofTraceForm_apply, toCartanInvolution_ofTraceForm,
    ContinuousMonoidHom.unitsLieMap_lieEquiv hθ, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, trace_neg, neg_neg]

end ReductiveCartanDatum

namespace CartanInvolution

variable (D : CartanInvolution I G)

/-- **Every Cartan involution datum has a compatible form**: the trace form
`B (X, Y) = tr (dπ X * dπ Y)` of the covering homomorphism `π` of its model. -/
def reductiveCartanDatum : ReductiveCartanDatum I G :=
  .ofTraceForm D D.model.toGL
    (by rw [← FiniteCartanMatrixModel.lieHom_eq_unitsLieMap]; exact D.model.lieHom_injective)
    (FiniteCartanMatrixModel.toGL_apply_eq_inv_star D.map_θ)

/-- Forgetting the form of `reductiveCartanDatum` gives the Cartan involution datum. -/
@[simp]
theorem toCartanInvolution_reductiveCartanDatum :
    D.reductiveCartanDatum.toCartanInvolution = D :=
  ReductiveCartanDatum.toCartanInvolution_ofTraceForm ..

/-- The form of `reductiveCartanDatum` is the trace form in the matrices of the model. -/
@[simp]
theorem form_reductiveCartanDatum_apply (X Y : LeftInvariantDerivation I G) :
    D.reductiveCartanDatum.form X Y = (D.model.lieHom I X * D.model.lieHom I Y).trace := by
  rw [FiniteCartanMatrixModel.lieHom_eq_unitsLieMap]
  exact ReductiveCartanDatum.form_ofTraceForm_apply ..

-- High priority, as for `ReductiveCartanDatum.innerForm_ofTraceForm_apply`.
/-- The inner product of `reductiveCartanDatum` is `⟪X, Y⟫ = tr (dπ X * (dπ Y)ᵀ)`, in the
matrices of the model. -/
@[simp high]
theorem innerForm_reductiveCartanDatum_apply (X Y : LeftInvariantDerivation I G) :
    D.reductiveCartanDatum.innerForm X Y =
      (D.model.lieHom I X * (D.model.lieHom I Y)ᵀ).trace := by
  rw [FiniteCartanMatrixModel.lieHom_eq_unitsLieMap]
  exact ReductiveCartanDatum.innerForm_ofTraceForm_apply ..

/-- **The form of `reductiveCartanDatum` is the trace form of a Lie module.** The Lie algebra acts
on some `ℝᴺ` with this form as its trace form. Here the Lie algebra is the tangent space at the
identity, to which the form is carried from the left-invariant derivations. -/
theorem exists_traceForm_eq_congr_form_reductiveCartanDatum :
    ∃ (N : ℕ) (_ : LieRingModule (GroupLieAlgebra I G) (Fin N → ℝ))
      (_ : LieModule ℝ (GroupLieAlgebra I G) (Fin N → ℝ)),
      LieModule.traceForm ℝ (GroupLieAlgebra I G) (Fin N → ℝ) = LinearMap.BilinForm.congr
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          BoundarylessManifold.isInteriorPoint).toLinearEquiv D.reductiveCartanDatum.form := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let φ : GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End ℝ (Fin D.model.N → ℝ) :=
    (lieEquivMatrix'.symm.toLieHom.comp (D.model.lieHom I)).comp e.symm.toLieHom
  let : LieRingModule (GroupLieAlgebra I G) (Fin D.model.N → ℝ) := .compLieHom _ φ
  let : LieModule ℝ (GroupLieAlgebra I G) (Fin D.model.N → ℝ) := .compLieHom _ φ
  have he (X) : e.toLinearEquiv.symm X = e.symm X := by
    rw [LinearEquiv.symm_apply_eq, LieEquiv.coe_toLinearEquiv, LieEquiv.apply_symm_apply]
  refine ⟨D.model.N, inferInstance, inferInstance, ?_⟩
  ext X Y
  rw [LinearMap.BilinForm.congr_apply, form_reductiveCartanDatum_apply, he, he,
    LieModule.traceForm_apply_apply, LieModule.toEnd_compLieHom_moduleEnd φ,
    ← Matrix.trace_mulVecLin_eq, Matrix.mulVecLin_mul]
  simp only [φ, LieHom.comp_apply, LieEquiv.coe_toLieHom, lieEquivMatrix'_symm_apply]

end CartanInvolution

/-- **A Lie group is real reductive exactly when it has a reductive Cartan datum.** -/
theorem isRealReductive_iff_nonempty_reductiveCartanDatum :
    IsRealReductive I G ↔ Nonempty (ReductiveCartanDatum I G) :=
  isRealReductive_iff_nonempty_cartanInvolution.trans
    ⟨fun ⟨D⟩ ↦ ⟨D.reductiveCartanDatum⟩, fun ⟨D⟩ ↦ ⟨D.toCartanInvolution⟩⟩

end TauCeti.Lie
