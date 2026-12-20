/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis

/-!
# The product axiom for the Robbin–Salamon index

Let `(V, ω₁)` and `(W, ω₂)` be finite-dimensional symplectic vector spaces, and give `V × W` the
direct-sum form `ω₁ ⊕ ω₂` (`TauCeti.SymplecticForm.prod`). Paths `Λ₁` of Lagrangian subspaces of
`V` and `Λ₂` of `W` give the path `t ↦ Λ₁ t × Λ₂ t` of Lagrangian subspaces of `V × W`
(`TauCeti.SymplecticForm.LagrangianPath.prod`). The **product axiom** of Robbin and Salamon says
that the index of a pair of such product paths is the sum of the indices of the factors:

`μ(Λ₁ × Λ₂, Λ₁' × Λ₂') = μ(Λ₁, Λ₁') + μ(Λ₂, Λ₂')`

(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_prod`).

The proof computes both sides in coordinates. Darboux coordinates `e₁ : V ≃ ℂᵐ` and
`e₂ : W ≃ ℂᵏ` combine, through the splitting `ℂ^{m ⊕ k} ≃ ℂᵐ × ℂᵏ`, into Darboux coordinates of
`V × W` (`TauCeti.isSymplectomorphism_sumEquivProd`). Under the splitting, block-diagonal unitary
frames frame the products of the subspaces framed by their blocks
(`Matrix.realImage_fromBlocks_diagonal`), and the direct-sum axiom of the matrix pair index
(`Matrix.UnitaryGroup.pairMaslovIndex_sum`) finishes.

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath.prod`: the product of two paths of Lagrangian subspaces.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_prod`: the product axiom.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the product axiom).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval

namespace TauCeti.SymplecticForm.LagrangianPath

section Prod

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W}

/-- The **product** `t ↦ Λ₁ t × Λ₂ t` of paths of Lagrangian subspaces of `(V, ω₁)` and
`(W, ω₂)`, a path of Lagrangian subspaces of `V × W` for the direct-sum form `ω₁ ⊕ ω₂`. -/
def prod (Λ₁ : ω₁.LagrangianPath) (Λ₂ : ω₂.LagrangianPath) : (ω₁.prod ω₂).LagrangianPath where
  toFun t := (Λ₁ t).prod (Λ₂ t)
  exists_frame := by
    obtain ⟨L₁, hL₁, Φ₁, hc₁, hΦ₁, h₁⟩ := Λ₁.exists_frame
    obtain ⟨L₂, hL₂, Φ₂, hc₂, hΦ₂, h₂⟩ := Λ₂.exists_frame
    -- The product of the two frames moves `L₁ × L₂` along the product path.
    refine ⟨L₁.prod L₂, hL₁.prod hL₂, fun t ↦ (Φ₁ t).prodMap (Φ₂ t),
      (ContinuousLinearMap.prodMapL ℝ V V W W).continuous.comp (hc₁.prodMk hc₂),
      fun t u v ↦ by simp [hΦ₁, hΦ₂], fun t ↦ ?_⟩
    rw [h₁ t, h₂ t, ContinuousLinearMap.coe_prodMap, LinearMap.prodMap_map_prod]

@[simp]
theorem prod_apply (Λ₁ : ω₁.LagrangianPath) (Λ₂ : ω₂.LagrangianPath) (t : I) :
    Λ₁.prod Λ₂ t = (Λ₁ t).prod (Λ₂ t) :=
  (rfl)

@[simp]
theorem prod_const {L₁ : Submodule ℝ V} {L₂ : Submodule ℝ W} (hL₁ : ω₁.IsLagrangian L₁)
    (hL₂ : ω₂.IsLagrangian L₂) :
    (const ω₁ hL₁).prod (const ω₂ hL₂) = const (ω₁.prod ω₂) (hL₁.prod hL₂) :=
  ext fun t ↦ by simp

@[simp]
theorem prod_symm (Λ₁ : ω₁.LagrangianPath) (Λ₂ : ω₂.LagrangianPath) :
    Λ₁.symm.prod Λ₂.symm = (Λ₁.prod Λ₂).symm :=
  ext fun t ↦ by simp

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

@[simp]
theorem prod_map {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {ω₁' : SymplecticForm V'} {ω₂' : SymplecticForm W'} (Λ₁ : ω₁.LagrangianPath)
    (Λ₂ : ω₂.LagrangianPath) (e₁ : V ≃ₗ[ℝ] V') (e₂ : W ≃ₗ[ℝ] W')
    (he₁ : IsSymplectomorphism ω₁ ω₁' e₁) (he₂ : IsSymplectomorphism ω₂ ω₂' e₂) :
    (Λ₁.map e₁ he₁).prod (Λ₂.map e₂ he₂) =
      (Λ₁.prod Λ₂).map (e₁.prodCongr e₂) (he₁.prodCongr he₂) :=
  ext fun t ↦ by simp [LinearMap.prodMap_map_prod]

/-- **The product axiom.** The Robbin–Salamon index of a pair of product paths of Lagrangian
subspaces, for the direct-sum form `ω₁ ⊕ ω₂`, is the sum of the indices of the factors:
`μ(Λ₁ × Λ₂, Λ₁' × Λ₂') = μ(Λ₁, Λ₁') + μ(Λ₂, Λ₂')`. -/
@[simp]
theorem pairMaslovIndex_prod (Λ₁ Λ₁' : ω₁.LagrangianPath) (Λ₂ Λ₂' : ω₂.LagrangianPath) :
    (Λ₁.prod Λ₂).pairMaslovIndex (Λ₁'.prod Λ₂') =
      Λ₁.pairMaslovIndex Λ₁' + Λ₂.pairMaslovIndex Λ₂' := by
  obtain ⟨m, e₁, he₁⟩ := exists_isSymplectomorphism_euclideanSpace ω₁
  obtain ⟨k, e₂, he₂⟩ := exists_isSymplectomorphism_euclideanSpace ω₂
  obtain ⟨_, _, γ₁, hγ₁⟩ := Λ₁.exists_path_realImage_eq e₁ he₁
  obtain ⟨_, _, δ₁, hδ₁⟩ := Λ₁'.exists_path_realImage_eq e₁ he₁
  obtain ⟨_, _, γ₂, hγ₂⟩ := Λ₂.exists_path_realImage_eq e₂ he₂
  obtain ⟨_, _, δ₂, hδ₂⟩ := Λ₂'.exists_path_realImage_eq e₂ he₂
  -- Darboux coordinates of `V × W`: those of the factors, followed by `ℂᵐ × ℂᵏ ≃ ℂ^{m ⊕ k}`.
  let s : EuclideanSpace ℂ (Fin m ⊕ Fin k) ≃ₗ[ℝ]
      EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin k) :=
    EuclideanSpace.sumEquivProd.toLinearEquiv.restrictScalars ℝ
  have he : IsSymplectomorphism (ω₁.prod ω₂) (imInnerSymplecticForm _)
      ((e₁.prodCongr e₂).trans s.symm) :=
    (he₁.prodCongr he₂).trans isSymplectomorphism_sumEquivProd.symm
  -- `s.symm` in the form `realImage_fromBlocks_diagonal` uses for the splitting; the two differ
  -- only by the `LinearEquiv.symm`/`restrictScalars` wrappers, so agree pointwise by definition.
  have hs : (s.symm : EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin k) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin m ⊕ Fin k)) =
      ((EuclideanSpace.sumEquivProd (𝕜 := ℂ) (ι := Fin m) (κ := Fin k)).symm.toLinearEquiv :
        EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin k) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin m ⊕ Fin k)).restrictScalars ℝ :=
    LinearMap.ext fun _ ↦ rfl
  -- In these coordinates the block-diagonal frames frame the product paths.
  have hframe {Γ₁ : ω₁.LagrangianPath} {Γ₂ : ω₂.LagrangianPath} {U₀ U₁ : unitaryGroup (Fin m) ℂ}
      {X₀ X₁ : unitaryGroup (Fin k) ℂ} {γ : Path U₀ U₁} {δ : Path X₀ X₁}
      (hγ : ∀ t, (γ t : Matrix _ _ ℂ).realImage =
        (Γ₁ t).map (e₁ : V →ₗ[ℝ] EuclideanSpace ℂ (Fin m)))
      (hδ : ∀ t, (δ t : Matrix _ _ ℂ).realImage =
        (Γ₂ t).map (e₂ : W →ₗ[ℝ] EuclideanSpace ℂ (Fin k))) (t : I) :
      (((γ.prod δ).map continuous_sum) t : Matrix _ _ ℂ).realImage =
        (Γ₁.prod Γ₂ t).map
          ((e₁.prodCongr e₂).trans s.symm : V × W →ₗ[ℝ] EuclideanSpace ℂ (Fin m ⊕ Fin k)) := by
    simp only [Path.map_coe, Function.comp_apply, Path.prod_coe, coe_sum, prod_apply]
    rw [realImage_fromBlocks_diagonal, hγ, hδ]
    simp only [LinearEquiv.coe_trans, Submodule.map_comp, LinearEquiv.coe_prodCongr,
      LinearMap.prodMap_map_prod, hs]
  rw [(Λ₁.prod Λ₂).pairMaslovIndex_eq (Λ₁'.prod Λ₂') _ he _ _ (hframe hγ₁ hγ₂)
      (hframe hδ₁ hδ₂), pairMaslovIndex_sum, Λ₁.pairMaslovIndex_eq Λ₁' e₁ he₁ γ₁ δ₁ hγ₁ hδ₁,
    Λ₂.pairMaslovIndex_eq Λ₂' e₂ he₂ γ₂ δ₂ hγ₂ hδ₂]

end Prod

end TauCeti.SymplecticForm.LagrangianPath
