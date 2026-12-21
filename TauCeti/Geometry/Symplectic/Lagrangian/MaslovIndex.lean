/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov.Symplectomorphism
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# The Robbin–Salamon index of a pair of paths of Lagrangian subspaces

Let `(V, ω)` be a finite-dimensional symplectic vector space. A *path of Lagrangian subspaces*
(`TauCeti.SymplecticForm.LagrangianPath`) is a family `t ↦ Λ t`, `t ∈ [0, 1]`, of the form
`Λ t = Φ t L` for a Lagrangian subspace `L` and a continuous path `Φ` of linear maps preserving
`ω`. Graphs of paths of linear symplectic maps are of this form: the graph of `Ψ t` is the image of
the diagonal under `id × Ψ t`.

The **Robbin–Salamon index** `μ(Λ, Λ')` of a pair of such paths
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`) is defined in coordinates. By the linear
Darboux theorem `(V, ω)` is symplectomorphic to `ℂᵐ` with the form `Im ⟪·, ·⟫`
(`TauCeti.SymplecticForm.exists_isSymplectomorphism_euclideanSpace`), and the images of
`Λ` and `Λ'` under a symplectomorphism `e` have continuous unitary frames
(`TauCeti.SymplecticForm.LagrangianPath.exists_path_realImage_eq`). The index is the pair
index `Matrix.UnitaryGroup.pairMaslovIndex` of these frames. It depends neither on the frames nor
on `e`: two symplectomorphisms onto coordinate spaces differ by a linear symplectomorphism between
the coordinate spaces, under which the pair index is natural
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_isSymplectomorphism`). So the index is the pair index of
*any* frames of the images under *any* symplectomorphism onto a coordinate space
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`), which is how it is computed.

The symplectomorphism `e` is required to preserve the symplectic forms, not to reverse them, so the
index is that of Robbin and Salamon for `ω` itself and not for `-ω` (by their sign conventions,
which are not formalized here, the index for `-ω` has the opposite sign). On `ℂⁿ` it is the pair
index whose crossings are counted by the crossing forms of `Im ⟪·, ·⟫`
(`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum`).

The following axioms carry over:

* it vanishes on a pair of equal paths and is antisymmetric
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_self`,
  `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_swap`);
* reversing both paths negates it (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_symm`);
* it is natural under linear symplectomorphisms
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_map`);
* it vanishes when the intersections `Λ t ∩ Λ' t` keep the same dimension, the zero axiom
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_zero_of_finrank_eq`).

The localization axiom is
`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm`, in
`TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex.Localization`. The homotopy, catenation and
product axioms of Robbin–Salamon's Theorem 3.2 are not yet proved for this index.

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath`: paths of Lagrangian subspaces.
* `TauCeti.SymplecticForm.LagrangianPath.graph`: the path of graphs `t ↦ {x + A t x | x ∈ L}` of a
  continuous family of symmetric maps `A t : L → L'`, for transverse Lagrangian subspaces `L` and
  `L'`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`: the Robbin–Salamon index of a pair.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`: it is computed by the pair index of
  the unitary frames of the images under any symplectomorphism onto a coordinate space.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the axioms of the Maslov index for pairs of Lagrangian paths).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (Lagrangian subspaces and the Maslov index).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval

namespace TauCeti.SymplecticForm

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ω : SymplecticForm V)

/-- A **path of Lagrangian subspaces** of a symplectic vector space `(V, ω)`: a family
`t ↦ Λ t` of the form `Λ t = Φ t L`, for a Lagrangian subspace `L` and a continuous path `Φ` of
linear maps preserving `ω`. -/
structure LagrangianPath where
  /-- The subspace at time `t`. -/
  toFun : I → Submodule ℝ V
  /-- The path is the image of a Lagrangian subspace under a continuous path of linear maps
  preserving `ω`. -/
  exists_frame : ∃ L : Submodule ℝ V, ω.IsLagrangian L ∧ ∃ Φ : I → V →L[ℝ] V, Continuous Φ ∧
    (∀ t u v, ω (Φ t u) (Φ t v) = ω u v) ∧ ∀ t, toFun t = L.map (Φ t : V →ₗ[ℝ] V)

namespace LagrangianPath

variable {ω}

attribute [coe] toFun

instance : CoeFun ω.LagrangianPath fun _ ↦ I → Submodule ℝ V := ⟨toFun⟩

@[simp]
theorem coe_mk (f : I → Submodule ℝ V) (h) : ⇑(⟨f, h⟩ : ω.LagrangianPath) = f :=
  rfl

@[ext]
theorem ext {Λ Λ' : ω.LagrangianPath} (h : ∀ t, Λ t = Λ' t) : Λ = Λ' := by
  cases Λ
  cases Λ'
  congr
  exact funext h

variable (ω) in
/-- The constant path at a Lagrangian subspace. -/
def const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) : ω.LagrangianPath where
  toFun _ := L
  exists_frame := ⟨L, hL, fun _ ↦ ContinuousLinearMap.id ℝ V, continuous_const, fun _ _ _ ↦ rfl,
    fun _ ↦ by simp⟩

@[simp]
theorem const_apply {L : Submodule ℝ V} (hL : ω.IsLagrangian L) (t : I) : const ω hL t = L :=
  (rfl)

/-- **The path of graphs** `t ↦ {x + A t x | x ∈ L}` of a family of linear maps `A t : L → L'`,
continuous at each vector, whose forms `(x, y) ↦ ω x (A t y)` are symmetric, for transverse
Lagrangian subspaces `L` and `L'`. It is the image of `L` under the shears `v ↦ v + A t (π v)`,
`π` the projection onto `L` along `L'`, which preserve `ω`. -/
def graph [FiniteDimensional ℝ V] {L L' : Submodule ℝ V} (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L')
    (A : I → L →ₗ[ℝ] L') (hA : ∀ x, Continuous fun t ↦ A t x)
    (hsymm : ∀ t, (ω.graphForm (A t)).IsSymm) : ω.LagrangianPath where
  toFun t := LinearMap.range (L.subtype + L'.subtype ∘ₗ A t)
  exists_frame := by
    refine ⟨L, hL, fun t ↦ LinearMap.toContinuousLinearMap (graphShear h (A t)).toLinearMap,
      continuous_clm_apply.2 fun v ↦ ?_,
      fun t ↦ (isSymplectomorphism_graphShear hL'.isIsotropic h (hsymm t)).apply,
      fun t ↦ (map_graphShear h (A t)).symm⟩
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
      graphShear_apply]
    exact continuous_const.add (continuous_subtypeVal.comp (hA _))

/-- The subspace of the path of graphs at time `t` is the graph of `A t`. -/
@[simp]
theorem graph_apply [FiniteDimensional ℝ V] {L L' : Submodule ℝ V} (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L')
    (A : I → L →ₗ[ℝ] L') (hA : ∀ x, Continuous fun t ↦ A t x)
    (hsymm : ∀ t, (ω.graphForm (A t)).IsSymm) (t : I) :
    graph hL hL' h A hA hsymm t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t) :=
  (rfl)

/-- The reversed path `t ↦ Λ (1 - t)`. -/
def symm (Λ : ω.LagrangianPath) : ω.LagrangianPath where
  toFun t := Λ (σ t)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    exact ⟨L, hL, fun t ↦ Φ (σ t), hc.comp unitInterval.continuous_symm, fun t ↦ hΦ (σ t),
      fun t ↦ h (σ t)⟩

@[simp]
theorem symm_apply (Λ : ω.LagrangianPath) (t : I) : Λ.symm t = Λ (σ t) :=
  (rfl)

@[simp]
theorem symm_symm (Λ : ω.LagrangianPath) : Λ.symm.symm = Λ :=
  ext fun t ↦ by simp

@[simp]
theorem symm_const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) : (const ω hL).symm = const ω hL :=
  ext fun t ↦ by simp

end LagrangianPath

end Path

section Map

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω : SymplecticForm V} {ω' : SymplecticForm W}

namespace LagrangianPath

/-- The image of a path of Lagrangian subspaces under a linear symplectomorphism. -/
def map (Λ : ω.LagrangianPath) (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e) :
    ω'.LagrangianPath where
  toFun t := (Λ t).map (e : V →ₗ[ℝ] W)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    -- Conjugate the frame by `e`.
    let eC := e.toContinuousLinearEquiv
    refine ⟨L.map (e : V →ₗ[ℝ] W), he.isLagrangian_map_iff.2 hL,
      fun t ↦ (eC : V →L[ℝ] W).comp ((Φ t).comp (eC.symm : W →L[ℝ] V)),
      continuous_const.clm_comp (hc.clm_comp continuous_const), fun t u v ↦ ?_, fun t ↦ ?_⟩
    · simpa [eC, he.apply, hΦ] using he.symm.apply u v
    · rw [h t, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      ext u
      simp [eC]

omit [FiniteDimensional ℝ W] in
@[simp]
theorem map_apply (Λ : ω.LagrangianPath) (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e)
    (t : I) : Λ.map e he t = (Λ t).map (e : V →ₗ[ℝ] W) :=
  (rfl)

omit [FiniteDimensional ℝ W] in
@[simp]
theorem map_const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) (e : V ≃ₗ[ℝ] W)
    (he : IsSymplectomorphism ω ω' e) :
    (const ω hL).map e he = const ω' (he.isLagrangian_map_iff.2 hL) :=
  ext fun t ↦ by simp

omit [FiniteDimensional ℝ W] in
@[simp]
theorem map_symm (Λ : ω.LagrangianPath) (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e) :
    Λ.symm.map e he = (Λ.map e he).symm :=
  ext fun t ↦ by simp

/-- Each subspace of a path of Lagrangian subspaces is Lagrangian. -/
theorem isLagrangian (Λ : ω.LagrangianPath) (t : I) : ω.IsLagrangian (Λ t) := by
  obtain ⟨L, hL, Φ, -, hΦ, h⟩ := Λ.exists_frame
  -- A linear map preserving `ω` is injective, hence a symplectomorphism of `V`.
  have hinj : Function.Injective (Φ t) :=
    ω.injective_of_map_eq_mul one_ne_zero fun u v ↦ (hΦ t u v).trans (one_mul _).symm
  let e := LinearEquiv.ofInjectiveEndo (Φ t : V →ₗ[ℝ] V) hinj
  have he : IsSymplectomorphism ω ω e := isSymplectomorphism_iff.2 fun u v ↦ hΦ t u v
  rw [h t]
  exact he.isLagrangian_map_iff.2 hL

end LagrangianPath

end Map

section Index

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

namespace LagrangianPath

/-- The subspaces of a path of Lagrangian subspaces of `ℂⁿ`, for the form `Im ⟪·, ·⟫`, are the
images `γ t ℝⁿ` of `ℝⁿ` under a continuous family `γ` of unitary matrices. -/
private theorem exists_continuous_realImage_eq_of_euclideanSpace {n : Type*} [Fintype n]
    [DecidableEq n] (Λ : (imInnerSymplecticForm (EuclideanSpace ℂ n)).LagrangianPath) :
    ∃ γ : C(I, unitaryGroup n ℂ), ∀ t, (γ t : Matrix n n ℂ).realImage = Λ t := by
  obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
  -- A unitary frame of `L`, moved by the symplectic matrices of `Φ t`.
  obtain ⟨U, hU⟩ := exists_realImage_eq_of_isLagrangian hL
  let B := (EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)
  have hsymp (t : I) : ContinuousLinearMap.toMatrixCLM B (Φ t) ∈ symplecticGroup n ℝ := by
    rw [ContinuousLinearMap.toMatrixCLM_apply]
    exact toMatrix_mem_symplecticGroup_iff_isIsometry.2 (BilinForm.isIsometry_iff.2 (hΦ t))
  let P : I → GLSymplectic n ℝ := fun t ↦
    GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ ⟨_, hsymp t⟩
  have hPc : Continuous P := (GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ).continuous.comp
    (((ContinuousLinearMap.toMatrixCLM B).continuous.comp hc).subtype_mk _)
  have hP (t : I) : realCoordLin ((P t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = Φ t := by
    simp only [P, GLSymplectic.coe_symplecticGroupContinuousMulEquiv,
      GLSymplectic.coe_ofSymplecticGroup, ContinuousLinearMap.toMatrixCLM_apply]
    exact realCoordLin_toMatrix _
  refine ⟨⟨fun t ↦ GLSymplectic.imageUnitaryFrame (P t) U,
    GLSymplectic.continuous_imageUnitaryFrame.comp (hPc.prodMk continuous_const)⟩, fun t ↦ ?_⟩
  rw [ContinuousMap.coe_mk, GLSymplectic.realImage_imageUnitaryFrame, hP, hU, h t]

/-- The images of the subspaces `Λ t` under a symplectomorphism `e` onto `ℂⁿ` are the images
`γ t ℝⁿ` of `ℝⁿ` under a continuous family `γ` of unitary matrices. -/
private theorem exists_continuous_realImage_eq (Λ : ω.LagrangianPath) {n : Type*} [Fintype n]
    [DecidableEq n] (e : V ≃ₗ[ℝ] EuclideanSpace ℂ n)
    (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e) :
    ∃ γ : C(I, unitaryGroup n ℂ),
      ∀ t, (γ t : Matrix n n ℂ).realImage = (Λ t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n) := by
  obtain ⟨γ, hγ⟩ := exists_continuous_realImage_eq_of_euclideanSpace (Λ.map e he)
  exact ⟨γ, fun t ↦ (hγ t).trans (Λ.map_apply e he t)⟩

/-- **A path of Lagrangian subspaces has paths of unitary frames.** The images of the subspaces
`Λ t` under a linear symplectomorphism `e` onto `ℂⁿ` are the images `γ t ℝⁿ` of `ℝⁿ` under a path
`γ` of unitary matrices. -/
theorem exists_path_realImage_eq (Λ : ω.LagrangianPath) {n : Type*} [Fintype n]
    [DecidableEq n] (e : V ≃ₗ[ℝ] EuclideanSpace ℂ n)
    (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e) :
    ∃ (U₀ U₁ : unitaryGroup n ℂ) (γ : Path U₀ U₁),
      ∀ t, (γ t : Matrix n n ℂ).realImage = (Λ t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n) := by
  obtain ⟨γ, hγ⟩ := Λ.exists_continuous_realImage_eq e he
  exact ⟨_, _, ⟨γ, rfl, rfl⟩, hγ⟩

variable (ω) in
/-- The dimension `m` of the Darboux coordinates `ℂᵐ` chosen for `(V, ω)`. -/
private def darbouxDim : ℕ :=
  (exists_isSymplectomorphism_euclideanSpace ω).choose

variable (ω) in
/-- The Darboux coordinates chosen for `(V, ω)`, by
`TauCeti.SymplecticForm.exists_isSymplectomorphism_euclideanSpace`. -/
private def darbouxEquiv : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω)) :=
  (exists_isSymplectomorphism_euclideanSpace ω).choose_spec.choose

variable (ω) in
private theorem isSymplectomorphism_darbouxEquiv :
    IsSymplectomorphism ω (imInnerSymplecticForm _) (darbouxEquiv ω) :=
  (exists_isSymplectomorphism_euclideanSpace ω).choose_spec.choose_spec

/-- The continuous unitary frames of the images of `Λ` in the chosen Darboux coordinates. -/
private def darbouxFrame (Λ : ω.LagrangianPath) : C(I, unitaryGroup (Fin (darbouxDim ω)) ℂ) :=
  (Λ.exists_continuous_realImage_eq _ (isSymplectomorphism_darbouxEquiv ω)).choose

/-- `TauCeti.SymplecticForm.LagrangianPath.darbouxFrame`, as a path. -/
private def darbouxPath (Λ : ω.LagrangianPath) : Path (Λ.darbouxFrame 0) (Λ.darbouxFrame 1) where
  toContinuousMap := Λ.darbouxFrame
  source' := rfl
  target' := rfl

private theorem realImage_darbouxPath (Λ : ω.LagrangianPath) (t : I) :
    (Λ.darbouxPath t : Matrix _ _ ℂ).realImage = (Λ t).map
      (darbouxEquiv ω : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω))) :=
  (Λ.exists_continuous_realImage_eq _ (isSymplectomorphism_darbouxEquiv ω)).choose_spec t

/-- The **Robbin–Salamon index** `μ(Λ, Λ')` of a pair of paths of Lagrangian subspaces of a
finite-dimensional symplectic vector space: the pair index of the continuous unitary frames of
their images under a linear symplectomorphism onto `ℂᵐ` with the form `Im ⟪·, ·⟫`. It does not
depend on the symplectomorphism or the frames
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`). -/
def pairMaslovIndex (Λ Λ' : ω.LagrangianPath) : ℝ :=
  Matrix.UnitaryGroup.pairMaslovIndex Λ.darbouxPath Λ'.darbouxPath

/-- The index is the pair index of the frames in the chosen Darboux coordinates. -/
private theorem pairMaslovIndex_eq_darbouxPath (Λ Λ' : ω.LagrangianPath) :
    Λ.pairMaslovIndex Λ' = Matrix.UnitaryGroup.pairMaslovIndex Λ.darbouxPath Λ'.darbouxPath :=
  (rfl)

/-- **The index in coordinates.** For every linear symplectomorphism `e` of `(V, ω)` onto `ℂⁿ` with
the form `Im ⟪·, ·⟫`, and all paths `γ` and `δ` of unitary frames of the images under `e` of the
paths of Lagrangian subspaces `Λ` and `Λ'`, the Robbin–Salamon index `μ(Λ, Λ')` is the pair index of
`γ` and `δ`. -/
theorem pairMaslovIndex_eq (Λ Λ' : ω.LagrangianPath) {n : Type*} [Fintype n] [DecidableEq n]
    (e : V ≃ₗ[ℝ] EuclideanSpace ℂ n) (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e)
    {U₀ U₁ U₀' U₁' : unitaryGroup n ℂ} (γ : Path U₀ U₁) (δ : Path U₀' U₁')
    (hγ : ∀ t, (γ t : Matrix n n ℂ).realImage = (Λ t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n))
    (hδ : ∀ t, (δ t : Matrix n n ℂ).realImage = (Λ' t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n)) :
    Λ.pairMaslovIndex Λ' = Matrix.UnitaryGroup.pairMaslovIndex γ δ := by
  -- Pass from the chosen Darboux coordinates `e₀ = darbouxEquiv ω` to `e` by the
  -- symplectomorphism `e ∘ e₀⁻¹`, which moves the chosen frames onto `γ` and `δ`.
  exact (pairMaslovIndex_eq_of_isSymplectomorphism ((darbouxEquiv ω).symm.trans e)
    ((isSymplectomorphism_darbouxEquiv ω).symm.trans he) Λ.darbouxPath Λ'.darbouxPath γ δ
    (fun t ↦ by rw [hγ, realImage_darbouxPath, Submodule.map_map_symm_trans])
    fun t ↦ by rw [hδ, realImage_darbouxPath, Submodule.map_map_symm_trans]).symm

/-- **Antisymmetry.** Exchanging the two paths negates the index: `μ(Λ', Λ) = -μ(Λ, Λ')`. -/
theorem pairMaslovIndex_swap (Λ Λ' : ω.LagrangianPath) :
    Λ'.pairMaslovIndex Λ = -Λ.pairMaslovIndex Λ' :=
  Matrix.UnitaryGroup.pairMaslovIndex_swap _ _

/-- The index of a path of Lagrangian subspaces relative to itself vanishes. -/
@[simp]
theorem pairMaslovIndex_self (Λ : ω.LagrangianPath) : Λ.pairMaslovIndex Λ = 0 :=
  Matrix.UnitaryGroup.pairMaslovIndex_self _

/-- **Reversal.** Reversing both paths negates the index. -/
@[simp]
theorem pairMaslovIndex_symm (Λ Λ' : ω.LagrangianPath) :
    Λ.symm.pairMaslovIndex Λ'.symm = -Λ.pairMaslovIndex Λ' := by
  rw [Λ.symm.pairMaslovIndex_eq Λ'.symm _ (isSymplectomorphism_darbouxEquiv ω) Λ.darbouxPath.symm
      Λ'.darbouxPath.symm (fun t ↦ Λ.realImage_darbouxPath (σ t))
      fun t ↦ Λ'.realImage_darbouxPath (σ t),
    Matrix.UnitaryGroup.pairMaslovIndex_symm, Λ.pairMaslovIndex_eq_darbouxPath Λ']

/-- **The zero axiom.** If the intersections `Λ t ∩ Λ' t` keep the same dimension, the index
vanishes. -/
theorem pairMaslovIndex_eq_zero_of_finrank_eq (Λ Λ' : ω.LagrangianPath) {k : ℕ}
    (h : ∀ t, finrank ℝ (Λ t ⊓ Λ' t : Submodule ℝ V) = k) : Λ.pairMaslovIndex Λ' = 0 := by
  rw [Λ.pairMaslovIndex_eq_darbouxPath Λ']
  refine Matrix.UnitaryGroup.pairMaslovIndex_eq_zero_of_finrank_eq _ _ (k := k) fun t ↦ ?_
  rw [realImage_darbouxPath, realImage_darbouxPath,
    ← Submodule.map_inf _ (darbouxEquiv ω).injective, LinearEquiv.finrank_map_eq, h]

end LagrangianPath

end Index

section Naturality

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω : SymplecticForm V} {ω' : SymplecticForm W}

namespace LagrangianPath

/-- **Naturality.** Moving both paths by a linear symplectomorphism does not change the index. -/
@[simp]
theorem pairMaslovIndex_map (Λ Λ' : ω.LagrangianPath) (f : V ≃ₗ[ℝ] W)
    (hf : IsSymplectomorphism ω ω' f) :
    (Λ.map f hf).pairMaslovIndex (Λ'.map f hf) = Λ.pairMaslovIndex Λ' := by
  -- Read the left side in the Darboux coordinates `e₀ ∘ f⁻¹` of `W`, for the chosen `e₀` of `V`.
  rw [(Λ.map f hf).pairMaslovIndex_eq (Λ'.map f hf) _
      (hf.symm.trans (isSymplectomorphism_darbouxEquiv ω)) Λ.darbouxPath Λ'.darbouxPath
      (fun t ↦ by rw [realImage_darbouxPath, map_apply, Submodule.map_map_symm_trans])
      fun t ↦ by rw [realImage_darbouxPath, map_apply, Submodule.map_map_symm_trans],
    Λ.pairMaslovIndex_eq_darbouxPath Λ']

end LagrangianPath

end Naturality

end TauCeti.SymplecticForm
