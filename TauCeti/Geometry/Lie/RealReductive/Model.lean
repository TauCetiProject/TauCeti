/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.ContinuousMulEquiv
import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Matrix

/-!
# The Lie algebra of a Lie group with a global matrix-cover model

Let `G` be a real Lie group with a global matrix-cover model `M`
(`TauCeti.FiniteCartanMatrixModel`): a finite central covering `π : G → H` of a closed
transpose-stable subgroup `H ≤ GL(N, ℝ)` with finitely many components. No compatibility between
the smooth structure of `G` and the model is assumed, since continuous homomorphisms of Lie groups
are smooth. This file reads the Lie algebra `𝔤` of `G` in `N × N` matrices, through the
differential `dπ` of `G → GL(N, ℝ)`:

* `exp (dπ X) = π (exp X)` (`TauCeti.FiniteCartanMatrixModel.exp_lieHom`), and `dπ` is injective,
  since `π` is a covering map (`TauCeti.FiniteCartanMatrixModel.lieHom_injective`).
* Let `θ` be an automorphism of `G` lifting `h ↦ (hᵀ)⁻¹`. Then `dπ (dθ X) = -(dπ X)ᵀ`
  (`TauCeti.FiniteCartanMatrixModel.lieHom_lieEquiv`), so the image of `dπ` is a Lie algebra of
  matrices closed under transposition, and `dθ` is a reductive Cartan involution of `𝔤`
  (`TauCeti.FiniteCartanMatrixModel.isReductiveCartanInvolution_lieEquiv`).
* `dπ` maps the `-1`-eigenspace `𝔭` of `dθ` isomorphically onto the symmetric part `𝔭_H` of the
  Lie algebra of `H` (`TauCeti.FiniteCartanMatrixModel.cartanPEquiv`), and the lifted exponential
  `exp~ : 𝔭_H → G` of the model becomes the exponential of `G`
  (`TauCeti.FiniteCartanMatrixModel.coverExp_cartanPEquiv`).

Matrices carry the `ℓ²` operator norm, as for the Cartan decomposition of `GL(N, ℝ)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.FiniteCartanMatrixModel

section ToGL

variable {G : Type*} [Group G] [TopologicalSpace G] (M : FiniteCartanMatrixModel G)

/-- The covering homomorphism of a model, as a continuous homomorphism `G → GL(N, ℝ)`. -/
def toGL : G →ₜ* GL (Fin M.N) ℝ where
  __ := M.H.subtype.comp M.π
  continuous_toFun := continuous_subtypeVal.comp M.continuous_π

@[simp]
theorem toGL_apply (g : G) : M.toGL g = M.π g :=
  (rfl)

end ToGL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (M : FiniteCartanMatrixModel G)

variable (I) in
/-- The differential `dπ` of the covering homomorphism of a model, as a homomorphism from the Lie
algebra of `G` to `N × N` matrices. -/
def lieHom : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ Matrix (Fin M.N) (Fin M.N) ℝ :=
  (Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin M.N) (Fin M.N) ℝ)).toLieHom.comp
    (ContinuousMonoidHom.lieMap M.toGL)

section Exponential

variable [T2Space G] [BoundarylessManifold I G]

/-- `exp (dπ X) = π (exp X)` for the matrix exponential and the exponential of `G`. -/
theorem exp_lieHom (X : LeftInvariantDerivation I G) :
    NormedSpace.exp (M.lieHom I X) =
      ((M.π (lieExp X) : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) := by
  have h := congrArg Units.val (ContinuousMonoidHom.map_lieExp
    (I' := 𝓘(ℝ, Matrix (Fin M.N) (Fin M.N) ℝ)) M.toGL X)
  rw [lieExp_eq_expUnit, expUnit_coe, toGL_apply] at h
  rw [h, lieHom, LieHom.comp_apply, LieEquiv.coe_toLieHom, Lie.unitsLieAlgebraLieEquiv_apply]

/-- `exp (t dπ X) = π (exp (t X))`. -/
theorem exp_smul_lieHom (t : ℝ) (X : LeftInvariantDerivation I G) :
    NormedSpace.exp (t • M.lieHom I X) =
      ((M.π (lieExp (t • X)) : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) := by
  rw [← exp_lieHom, map_smul]

/-- Every `Y ∈ 𝔭_H` is `dπ X` for some `X` in the Lie algebra of `G` with
`exp X = exp~ Y`: the lifted line `t ↦ exp~ (t Y)` is a one-parameter subgroup of `G`. -/
theorem exists_lieHom_eq (Y : M.H.hermitianLieSubmodule) :
    ∃ X : LeftInvariantDerivation I G, M.lieHom I X = Y ∧ lieExp X = M.coverExp Y := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  let φ : Multiplicative ℝ →ₜ* G :=
    { toFun t := M.coverExp (t.toAdd • Y)
      map_one' := by simp
      map_mul' s t := by rw [toAdd_mul, coverExp_add_smul]
      continuous_toFun := M.continuous_coverExp.comp
        (continuous_toAdd.smul continuous_const) }
  obtain ⟨X, hX, -⟩ := existsUnique_eq_oneParameterSubgroup (I := I) φ
  have hX' (t : ℝ) : lieExp (t • X) = M.coverExp (t • Y) := by
    rw [← oneParameterSubgroup_apply, ← hX]
    rfl
  refine ⟨X, eq_of_forall_exp_smul_eq fun t ↦ ?_, by simpa using hX' 1⟩
  rw [exp_smul_lieHom, hX', val_map_coverExp, SetLike.val_smul]

end Exponential

/-- `dπ X` lies in the Lie algebra of `H`. -/
theorem lieHom_mem_linearLieSubalgebra (X : LeftInvariantDerivation I G) :
    M.lieHom I X ∈ M.H.linearLieSubalgebra := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  exact (Subgroup.forall_exists_mem_coe_eq_exp_smul_iff_mem_linearLieSubalgebra M.isClosed _).1
    fun t ↦ ⟨M.π (lieExp (t • X)), SetLike.coe_mem _, (M.exp_smul_lieHom t X).symm⟩

/-- **`dπ` is injective**: if `dπ X = 0`, then `t ↦ exp (t X)` lifts a constant path along the
covering map `π`, so it is constant. -/
theorem lieHom_injective : Function.Injective (M.lieHom I) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  refine (injective_iff_map_eq_zero _).2 fun X hX ↦ ?_
  have hc : Continuous fun t : ℝ ↦ lieExp (t • X) :=
    (contMDiff_lieExp (I := I) (G := G)).continuous.comp (continuous_id.smul continuous_const)
  have h := M.isCoveringMap.eq_of_comp_eq hc (continuous_const (y := (1 : G)))
    (funext fun t ↦ Subtype.ext (Units.ext ?_)) 0 (by simp)
  · apply oneParameterSubgroup_injective (I := I) (G := G)
    ext t
    rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, smul_zero,
      lieExp_zero]
    exact congrFun h _
  · simp [← exp_smul_lieHom, hX]

section Involution

variable {M} {θ : G ≃ₜ* G} (hθ : ∀ g, M.π (θ g) = M.H.restrictStarInv M.star_mem (M.π g))
include hθ

/-- If `θ` lifts `h ↦ (hᵀ)⁻¹`, then `dπ (dθ X) = -(dπ X)ᵀ`. -/
theorem lieHom_lieEquiv (X : LeftInvariantDerivation I G) :
    M.lieHom I (θ.lieEquiv I I X) = -(M.lieHom I X)ᴴ := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  rw [exp_smul_lieHom, ← map_smul, ← ContinuousMulEquiv.map_lieExp, hθ,
    Subgroup.coe_restrictStarInv_apply, Matrix.coe_units_inv, Units.coe_star, ← exp_smul_lieHom,
    star_eq_conjTranspose, ← Matrix.exp_conjTranspose, ← Matrix.exp_neg, conjTranspose_smul,
    star_trivial, smul_neg]

/-- **The differential of a lift of `h ↦ (hᵀ)⁻¹` is a reductive Cartan involution** of the Lie
algebra of `G`: through `dπ` it is `X ↦ -Xᵀ` on a Lie algebra of real matrices closed under
transposition. -/
theorem isReductiveCartanInvolution_lieEquiv :
    (θ.lieEquiv I I).IsReductiveCartanInvolution := by
  have hstar : ∀ X ∈ (M.lieHom I).range, Xᴴ ∈ (M.lieHom I).range := by
    rintro _ ⟨X, rfl⟩
    exact ⟨-θ.lieEquiv I I X, by simp [lieHom_lieEquiv hθ]⟩
  refine (LieEquiv.isReductiveCartanInvolution_iff_of_intertwine
    (LieEquiv.ofInjective (M.lieHom I) M.lieHom_injective) fun X ↦ Subtype.ext ?_).1
      ((M.lieHom I).range.isReductiveCartanInvolution_restrictNegConjTranspose hstar)
  rw [LieSubalgebra.coe_restrictNegConjTranspose_apply, LieEquiv.ofInjective_apply,
    LieEquiv.ofInjective_apply, lieHom_lieEquiv hθ]

/-- `X` is in the `-1`-eigenspace `𝔭` of `dθ` exactly when the matrix `dπ X` is symmetric. -/
theorem mem_cartanP_lieEquiv_iff_isSelfAdjoint {X : LeftInvariantDerivation I G} :
    X ∈ (θ.lieEquiv I I).cartanP ↔ IsSelfAdjoint (M.lieHom I X) := by
  rw [LieEquiv.mem_cartanP, ← M.lieHom_injective.eq_iff, lieHom_lieEquiv hθ, map_neg, neg_inj,
    isSelfAdjoint_iff, star_eq_conjTranspose]

/-- `X` is in the `-1`-eigenspace `𝔭` of `dθ` exactly when `dπ X` lies in the symmetric part
`𝔭_H` of the Lie algebra of `H`. -/
theorem mem_cartanP_lieEquiv_iff {X : LeftInvariantDerivation I G} :
    X ∈ (θ.lieEquiv I I).cartanP ↔ M.lieHom I X ∈ M.H.hermitianLieSubmodule := by
  rw [mem_cartanP_lieEquiv_iff_isSelfAdjoint hθ, Subgroup.mem_hermitianLieSubmodule,
    and_iff_left (M.lieHom_mem_linearLieSubalgebra X)]

/-- **`dπ` identifies `𝔭` with `𝔭_H`**: the `-1`-eigenspace of `dθ` in the Lie algebra of `G` with
the symmetric part of the Lie algebra of `H`. -/
def cartanPEquiv : (θ.lieEquiv I I).cartanP ≃ₗ[ℝ] M.H.hermitianLieSubmodule :=
  LinearEquiv.ofBijective
    ((M.lieHom I : LeftInvariantDerivation I G →ₗ[ℝ] Matrix (Fin M.N) (Fin M.N) ℝ).restrict
      fun _ hX ↦ (mem_cartanP_lieEquiv_iff hθ).1 hX)
    ⟨fun _ _ h ↦ Subtype.ext (M.lieHom_injective (congrArg Subtype.val h)), fun Y ↦ by
      have := I.t2Space_of_lieGroup (G := G) ∞
      obtain ⟨X, hX, -⟩ := M.exists_lieHom_eq (I := I) Y
      exact ⟨⟨X, (mem_cartanP_lieEquiv_iff hθ).2 (hX ▸ Y.property)⟩, Subtype.ext hX⟩⟩

@[simp]
theorem coe_cartanPEquiv_apply (X : (θ.lieEquiv I I).cartanP) :
    (cartanPEquiv hθ X : Matrix (Fin M.N) (Fin M.N) ℝ) = M.lieHom I X :=
  (rfl)

/-- **The lifted exponential of the model is the exponential of `G`** on `𝔭`. -/
@[simp]
theorem coverExp_cartanPEquiv [T2Space G] [BoundarylessManifold I G]
    (X : (θ.lieEquiv I I).cartanP) :
    M.coverExp (cartanPEquiv hθ X) = lieExp (X : LeftInvariantDerivation I G) := by
  obtain ⟨X', hX', h⟩ := M.exists_lieHom_eq (I := I) (cartanPEquiv hθ X)
  rw [← h, M.lieHom_injective (hX'.trans (coe_cartanPEquiv_apply hθ X))]

end Involution

end TauCeti.FiniteCartanMatrixModel
