/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.GraphPair
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Rank
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# The localization axiom for the Robbin–Salamon index of pairs of Lagrangian paths

Let `(V, ω)` be a finite-dimensional symplectic vector space and `L`, `L'` a pair of transverse
Lagrangian subspaces, `V = L ⊕ L'`. The graph

`Gr C = {x + C x | x ∈ L}`

of a linear map `C : L → L'` is Lagrangian exactly when `C` is *symmetric*, in the sense that the
bilinear form `(x, y) ↦ ω x (C y)` on `L` (`TauCeti.SymplecticForm.graphForm`) is symmetric
(`TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm_graphForm`, in
`TauCeti.Geometry.Symplectic.Lagrangian.Constructions`). This file computes the Robbin–Salamon
index `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex` of a pair of paths of such graphs.

**Paths of graphs.** A family `t ↦ A t` of symmetric maps `L → L'`, continuous at every vector,
defines a path of Lagrangian subspaces `t ↦ Gr (A t)`
(`TauCeti.SymplecticForm.LagrangianPath.graph`). It is the image of `L` under the shears
`x + y ↦ x + A t x + y` (`TauCeti.SymplecticForm.graphShear`), which preserve `ω` because `A t` is
symmetric.

**Localization**
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm`). If the
paths `Λ` and `Λ'` are the graphs of continuous families `A` and `B` of maps `L → L'`, then

`μ(Λ, Λ') = (sign Q₁ - sign Q₀) / 2`, where `Q_t x = ω x ((A t - B t) x)`

and `sign Q` is the signature `sigPos Q - sigNeg Q` of a quadratic form on `L`. The proof reads both
paths in Darboux coordinates adapted to `L ⊕ L'` and a basis `b` of `L`
(`TauCeti.SymplecticForm.exists_isSymplectomorphism_euclideanSpace_apply_add`), which send `L` to
`ℝⁿ`, `L'` to `i ℝⁿ`, and the graph of `C` to the graph `{ξ + i M ξ}` of the real matrix
`M i j = ω (b i) (C (b j))`, the Gram matrix of the form of `C`. There this is the localization
axiom for pairs of paths of matrix graphs,
`Matrix.UnitaryGroup.pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley`. The symmetry of `A t`
and `B t` needs no hypothesis: it follows from `Λ t` and `Λ' t` being Lagrangian. Taking `B = 0`,
for which `Λ'` is the constant path at `L`, gives the localization axiom of Robbin and Salamon,
`μ(Gr A, L) = (sign (A 1) - sign (A 0)) / 2`
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_const_eq_sigPos_sub_sigNeg_graphForm`):
the index depends only on the signatures of the forms `x ↦ ω x (A t x)` at the ends.

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath.graph`: the path of graphs of a continuous family of
  symmetric maps `L → L'`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm`: the
  localization axiom for pairs of paths of graphs.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_const_eq_sigPos_sub_sigNeg_graphForm`:
  the localization axiom relative to the constant path `L`.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 2.3 and Theorem 3.2 (the localization axiom).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (Lagrangian subspaces transverse to a given one are graphs of
  symmetric maps).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {L L' : Submodule ℝ V}

namespace LagrangianPath

/-- **The path of graphs** `t ↦ {x + A t x | x ∈ L}` of a family of linear maps `A t : L → L'`,
continuous at each vector, whose forms `(x, y) ↦ ω x (A t y)` are symmetric, for transverse
Lagrangian subspaces `L` and `L'`. It is the image of `L` under the shears `v ↦ v + A t (π v)`,
`π` the projection onto `L` along `L'`, which preserve `ω`. -/
def graph (hL : ω.IsLagrangian L) (hL' : ω.IsLagrangian L') (h : IsCompl L L')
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
theorem graph_apply (hL : ω.IsLagrangian L) (hL' : ω.IsLagrangian L') (h : IsCompl L L')
    (A : I → L →ₗ[ℝ] L') (hA : ∀ x, Continuous fun t ↦ A t x)
    (hsymm : ∀ t, (ω.graphForm (A t)).IsSymm) (t : I) :
    graph hL hL' h A hA hsymm t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t) :=
  (rfl)

/-! ### The localization axiom -/

section Localization

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [FiniteDimensional ℝ V] in
/-- In coordinates adapted to `L ⊕ L'` and a basis `b` of `L`, the graph of `C : L → L'` is the
graph `{ξ + i M ξ}` of the Gram matrix `M` of the form of `C`. -/
private theorem map_range_eq_realImage {e : V ≃ₗ[ℝ] EuclideanSpace ℂ n} (b : Basis n ℝ L)
    (he : ∀ x (hx : x ∈ L), ∀ y ∈ L',
      e (x + y) = WithLp.toLp 2 fun i ↦ ⟨b.repr ⟨x, hx⟩ i, ω (b i) y⟩) (C : L →ₗ[ℝ] L') :
    (LinearMap.range (L.subtype + L'.subtype ∘ₗ C)).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n) =
      (1 + Complex.I •
        (LinearMap.BilinForm.toMatrix b (ω.graphForm C)).map ((↑) : ℝ → ℂ)).realImage := by
  rw [realImage_one_add_I_smul_eq_range_complexFrame, ← LinearMap.range_comp,
    ← LinearEquiv.range_comp b.equivFun]
  congr 1
  refine LinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.subtype_apply,
    LinearEquiv.coe_toLinearMap, he x x.property _ (C x).property, complexFrame_apply, one_mulVec,
    LinearMap.BilinForm.toMatrix_mulVec_equivFun_apply, graphForm_apply]
  simp [Basis.equivFun_apply]

end Localization

/-- **The localization axiom for pairs of paths of graphs.** Let `L` and `L'` be transverse
Lagrangian subspaces of `(V, ω)`, and `Λ`, `Λ'` paths of Lagrangian subspaces which are the graphs
`{x + A t x | x ∈ L}` and `{x + B t x | x ∈ L}` of families of linear maps `A t, B t : L → L'`,
continuous at each vector. Then the Robbin–Salamon index of the pair is half the change of the
signature of the quadratic form `x ↦ ω x ((A t - B t) x)` on `L`. -/
theorem pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L') {A B : I → L →ₗ[ℝ] L'}
    (hA : ∀ x, Continuous fun t ↦ A t x) (hB : ∀ x, Continuous fun t ↦ B t x)
    {Λ Λ' : ω.LagrangianPath}
    (hΛ : ∀ t, Λ t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t))
    (hΛ' : ∀ t, Λ' t = LinearMap.range (L.subtype + L'.subtype ∘ₗ B t)) :
    Λ.pairMaslovIndex Λ' =
      ((sigPos (ω.graphForm (A 1 - B 1)).toQuadraticMap -
          sigNeg (ω.graphForm (A 1 - B 1)).toQuadraticMap : ℤ) -
        (sigPos (ω.graphForm (A 0 - B 0)).toQuadraticMap -
          sigNeg (ω.graphForm (A 0 - B 0)).toQuadraticMap : ℤ) : ℝ) / 2 := by
  let b := Module.finBasis ℝ L
  obtain ⟨e, he, he_apply⟩ := exists_isSymplectomorphism_euclideanSpace_apply_add hL hL' h b
  -- The Gram matrices of the forms of `A t` and `B t`.
  let M (C : I → L →ₗ[ℝ] L') (t : I) := LinearMap.BilinForm.toMatrix b (ω.graphForm (C t))
  have hMc {C : I → L →ₗ[ℝ] L'} (hC : ∀ x, Continuous fun t ↦ C t x) : Continuous (M C) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [M, LinearMap.BilinForm.toMatrix_apply, graphForm_apply]
      exact (LinearMap.continuous_of_finiteDimensional (ω.toBilinForm (b i))).comp
        (continuous_subtypeVal.comp (hC (b j)))
  -- They are symmetric, since the graphs are Lagrangian.
  have hMh {C : I → L →ₗ[ℝ] L'} {Γ : ω.LagrangianPath}
      (hΓ : ∀ t, Γ t = LinearMap.range (L.subtype + L'.subtype ∘ₗ C t)) (t : I) :
      (M C t).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [M, LinearMap.BilinForm.toMatrix_apply, star_trivial]
    exact (isSymm_graphForm_of_isIsotropic hL.isIsotropic hL'.isIsotropic
      ((hΓ t) ▸ (Γ.isLagrangian t).isIsotropic)).eq _ _
  obtain ⟨U₀, U₁, γ, hγ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley (hMc hA) (hMh hΛ)
  obtain ⟨U₀', U₁', δ, hδ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley (hMc hB) (hMh hΛ')
  rw [Λ.pairMaslovIndex_eq Λ' e he γ δ
      (fun t ↦ by rw [(hγ t).1, hΛ, map_range_eq_realImage b he_apply])
      (fun t ↦ by rw [(hδ t).1, hΛ', map_range_eq_realImage b he_apply]),
    pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley γ δ (hMc hA) (hMc hB) (hMh hΛ)
      (hMh hΛ') (fun t ↦ (hγ t).2) fun t ↦ (hδ t).2]
  -- The difference of the Gram matrices is the Gram matrix of the form of `A t - B t`.
  have hsub (t : I) : M A t - M B t = LinearMap.BilinForm.toMatrix b (ω.graphForm (A t - B t)) :=
    Matrix.ext fun i j ↦ by simp [M, LinearMap.BilinForm.toMatrix_apply, map_sub]
  rw [hsub, hsub, LinearMap.BilinForm.signature_toMatrix, LinearMap.BilinForm.signature_toMatrix]

/-- **The localization axiom of Robbin and Salamon.** Let `L` and `L'` be transverse Lagrangian
subspaces of `(V, ω)`, and `Λ` a path of Lagrangian subspaces which are the graphs
`{x + A t x | x ∈ L}` of a family of linear maps `A t : L → L'`, continuous at each vector. Then the
Robbin–Salamon index of `Λ` relative to the constant path `L` is half the change of the signature
of the quadratic form `x ↦ ω x (A t x)` on `L`. -/
theorem pairMaslovIndex_const_eq_sigPos_sub_sigNeg_graphForm (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L') {A : I → L →ₗ[ℝ] L'}
    (hA : ∀ x, Continuous fun t ↦ A t x) {Λ : ω.LagrangianPath}
    (hΛ : ∀ t, Λ t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t)) :
    Λ.pairMaslovIndex (const ω hL) =
      ((sigPos (ω.graphForm (A 1)).toQuadraticMap -
          sigNeg (ω.graphForm (A 1)).toQuadraticMap : ℤ) -
        (sigPos (ω.graphForm (A 0)).toQuadraticMap -
          sigNeg (ω.graphForm (A 0)).toQuadraticMap : ℤ) : ℝ) / 2 := by
  -- The constant path `L` is the graph of the zero map.
  have h₀ (t : I) :
      const ω hL t = LinearMap.range (L.subtype + L'.subtype ∘ₗ (0 : L →ₗ[ℝ] L')) := by
    simp
  simpa using pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm hL hL' h hA (B := fun _ ↦ 0)
    (fun _ ↦ continuous_const) hΛ h₀

end LagrangianPath

end TauCeti.SymplecticForm
