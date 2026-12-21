/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Symplectic.Lagrangian.GraphForm
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.GraphPair
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization
import TauCeti.Geometry.Symplectic.Darboux.Lagrangian
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# The localization axiom for the Robbin–Salamon index of Lagrangian paths

Let `(V, ω)` be a finite-dimensional symplectic vector space and `V = L ⊕ W` a splitting into a
Lagrangian subspace `L` and an isotropic (hence Lagrangian) complement `W`. A linear map
`R : L → W` has the graph `{x + R x | x ∈ L}`, and the bilinear form
`(x, y) ↦ ω(x, R y)` on `L` (`TauCeti.SymplecticForm.graphForm`). The graph is Lagrangian exactly
when this form is symmetric (`TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm`). A
continuous path `t ↦ S t` of such maps with symmetric forms gives a path of Lagrangian subspaces
(`TauCeti.SymplecticForm.LagrangianPath.graph`); its subspaces are the images of `L` under the
shears `v ↦ v + S t (π v)`, for the projection `π` onto `L` along `W`, which preserve `ω`.

**The localization axiom** (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_graph`). For
two such paths `S` and `T`, the Robbin–Salamon index of the pair of their paths of graphs is half
the change of the signature of the difference:

`μ(Gr S, Gr T) = (sign ω(·, (S 1 - T 1) ·) - sign ω(·, (S 0 - T 0) ·)) / 2`,

where `sign` is the signature `sigPos - sigNeg` of the quadratic form `x ↦ ω(x, R x)`. Taking
`T = 0`, whose graph is the constant path at `L`, gives the localization axiom of Robbin and
Salamon relative to a fixed Lagrangian subspace
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_graph_const`):

`μ(Gr S, L) = (sign ω(·, S 1 ·) - sign ω(·, S 0 ·)) / 2`.

**The proof.** Choose a basis `b` of `L`. There are Darboux coordinates `e : V ≃ ℂⁿ` adapted to
the splitting (`TauCeti.SymplecticForm.exists_isSymplectomorphism_apply_add_eq`): `e (x + w)` has
real parts the coordinates of `x` in `b` and imaginary parts the pairings `ω(b j, w)`. In them the
graph of `R` is the graph `{u + i A u}` of the Gram matrix `A` of the form `ω(·, R ·)` in `b`,
which is real symmetric when the form is symmetric. The index is computed in any Darboux coordinates
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`), so it is the pair index of paths of
unitary frames of these matrix graphs, given by the localization axiom for matrices
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley`). The signature of
the Gram matrix is that of the form (`LinearMap.BilinForm.signature_toMatrix`).

## Main definitions

* `TauCeti.SymplecticForm.LagrangianPath.graph`: the path of graphs of a continuous path of maps
  `L → W` with symmetric forms.

## Main results

* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_graph`: the localization axiom for pairs
  of paths of graphs.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_graph_const`: the localization axiom
  relative to the constant path at `L`.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the localization axiom for pairs of Lagrangian paths).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval

namespace TauCeti.SymplecticForm

/-! ### Paths of graphs -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SymplecticForm V}
  {L W : Submodule ℝ V}

namespace LagrangianPath

variable [FiniteDimensional ℝ V]

/-- The shear `v ↦ v + R (π v)` of `V = L ⊕ W` along a linear map `R : L → W`, for the projection
`π` onto `L` along `W`. It sends `L` onto the graph of `R`. -/
private def shear (hLW : IsCompl L W) (R : L →L[ℝ] W) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V +
    W.subtypeL.comp (R.comp (LinearMap.toContinuousLinearMap (L.projectionOnto W hLW)))

private theorem shear_apply (hLW : IsCompl L W) (R : L →L[ℝ] W) (v : V) :
    shear hLW R v = v + R (L.projectionOnto W hLW v) :=
  (rfl)

/-- The shear along a map with symmetric form preserves `ω`. -/
private theorem shear_apply_apply (hW : ω.IsIsotropic W)
    (hLW : IsCompl L W) (R : L →L[ℝ] W) (hR : (ω.graphForm (R : L →ₗ[ℝ] W)).IsSymm)
    (u v : V) : ω (shear hLW R u) (shear hLW R v) = ω u v := by
  -- Split `u = a + c` and `v = a' + c'` along `L ⊕ W`.
  obtain ⟨a, c, rfl⟩ : ∃ (a : L) (c : W), (a : V) + c = u :=
    ⟨_, ⟨_, Submodule.projection_apply_mem hLW.symm u⟩,
      Submodule.projection_add_projection_eq_self hLW u⟩
  obtain ⟨a', c', rfl⟩ : ∃ (a : L) (c : W), (a : V) + c = v :=
    ⟨_, ⟨_, Submodule.projection_apply_mem hLW.symm v⟩,
      Submodule.projection_add_projection_eq_self hLW v⟩
  have hπ (a : L) (c : W) : L.projectionOnto W hLW ((a : V) + c) = a := by simp
  -- The terms of `ω` between vectors of `W` vanish, and the symmetry of the form cancels the
  -- two mixed terms between `L` and `R L`.
  have hsym : ω a (R a') = ω a' (R a) := by simpa using hR.eq a a'
  have h₁ : ω c (R a') = 0 := isIsotropic_iff.1 hW _ c.property _ (R a').property
  have h₂ : ω (R a) c' = 0 := isIsotropic_iff.1 hW _ (R a).property _ c'.property
  have h₃ : ω (R a) (R a') = 0 := isIsotropic_iff.1 hW _ (R a).property _ (R a').property
  have h₄ : ω (R a) a' = -ω a' (R a) := (ω.neg_eq _ _).symm
  rw [shear_apply, shear_apply, hπ, hπ]
  simp only [map_add, LinearMap.add_apply] at hsym h₁ h₂ h₃ h₄ ⊢
  linear_combination h₁ + h₂ + h₃ + h₄ + hsym

/-- **The path of graphs** of a continuous path `t ↦ S t` of linear maps `L → W`, for a
Lagrangian subspace `L` with an isotropic complement `W`, whose forms `ω(·, S t ·)` are symmetric:
the path of Lagrangian subspaces `t ↦ {x + S t x | x ∈ L}`. -/
def graph (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W) (hLW : IsCompl L W)
    (S : I → L →L[ℝ] W) (hSc : Continuous S)
    (hS : ∀ t, (ω.graphForm (S t : L →ₗ[ℝ] W)).IsSymm) : ω.LagrangianPath where
  toFun t := LinearMap.range (L.subtype + W.subtype ∘ₗ (S t : L →ₗ[ℝ] W))
  exists_frame := by
    refine ⟨L, hL, fun t ↦ shear hLW (S t),
      continuous_const.add (continuous_const.clm_comp (hSc.clm_comp continuous_const)),
      fun t u v ↦ shear_apply_apply hW hLW (S t) (hS t) u v, fun t ↦ ?_⟩
    ext v
    simp only [LinearMap.mem_range, LinearMap.add_apply, Submodule.subtype_apply,
      LinearMap.coe_comp, Function.comp_apply, Submodule.mem_map, ContinuousLinearMap.coe_coe,
      shear_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, by simpa using hx⟩, fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, by
      simpa [Submodule.projectionOnto_apply_of_mem_left hLW hx] using h⟩⟩

@[simp]
theorem mem_graph {hL : ω.IsLagrangian L} {hW : ω.IsIsotropic W} {hLW : IsCompl L W}
    {S : I → L →L[ℝ] W} {hSc : Continuous S} {hS : ∀ t, (ω.graphForm (S t : L →ₗ[ℝ] W)).IsSymm}
    {t : I} {v : V} : v ∈ graph hL hW hLW S hSc hS t ↔ ∃ x : L, (x : V) + S t x = v :=
  Iff.rfl

/-- The path of graphs at time `t` is the graph `{x + S t x}` of `S t`. -/
theorem graph_apply (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W) (hLW : IsCompl L W)
    (S : I → L →L[ℝ] W) (hSc : Continuous S) (hS : ∀ t, (ω.graphForm (S t : L →ₗ[ℝ] W)).IsSymm)
    (t : I) :
    graph hL hW hLW S hSc hS t = LinearMap.range (L.subtype + W.subtype ∘ₗ (S t : L →ₗ[ℝ] W)) :=
  (rfl)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ V] in
/-- The Gram matrix `ω(b i, R (b j))` of the form of `R : L → W` in the basis `b`. -/
private theorem mulVec_toMatrix_graphForm (b : Basis ι ℝ L) (R : L →ₗ[ℝ] W) (x : L) (i : ι) :
    (LinearMap.BilinForm.toMatrix b (ω.graphForm R) *ᵥ b.repr x) i = ω (b i) (R x) := by
  calc (LinearMap.BilinForm.toMatrix b (ω.graphForm R) *ᵥ b.repr x) i
      = ∑ j, b.repr x j * ((ω.toBilinForm (b i)) ∘ₗ W.subtype ∘ₗ R) (b j) := by
        simp only [mulVec, dotProduct, LinearMap.BilinForm.toMatrix_apply, graphForm_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    -- The functional `ω.toBilinForm (b i) ∘ₗ W.subtype ∘ₗ R` evaluates to `ω (b i) (R x)`.
    _ = ω (b i) (R x) := b.sum_repr_mul_apply _ _

omit [FiniteDimensional ℝ V] in
/-- In the adapted coordinates the graph of `R : L → W` is the graph `{u + i A u}` of the Gram
matrix `A` of the form of `R`. -/
private theorem map_range_eq_realImage {e : V ≃ₗ[ℝ] EuclideanSpace ℂ ι} (b : Basis ι ℝ L)
    (he : ∀ (x : L) (w : W) (j : ι), e ((x : V) + w) j = ⟨b.repr x j, ω (b j) w⟩)
    (R : L →ₗ[ℝ] W) :
    (LinearMap.range (L.subtype + W.subtype ∘ₗ R)).map (e : V →ₗ[ℝ] EuclideanSpace ℂ ι) =
      (1 + Complex.I • (LinearMap.BilinForm.toMatrix b (ω.graphForm R)).map
        ((↑) : ℝ → ℂ)).realImage := by
  rw [realImage_one_add_I_smul_eq_range_complexFrame, ← LinearMap.range_comp]
  have h : (e : V →ₗ[ℝ] EuclideanSpace ℂ ι) ∘ₗ (L.subtype + W.subtype ∘ₗ R) =
      complexFrame 1 (LinearMap.BilinForm.toMatrix b (ω.graphForm R)) ∘ₗ
        b.equivFun.toLinearMap := by
    ext x : 1
    refine PiLp.ext fun j ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, he, complexFrame_apply, one_mulVec,
      mulVec_toMatrix_graphForm, Basis.equivFun_apply]
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- The Gram matrices of a continuous path of maps `L → W` form a continuous path. -/
private theorem continuous_toMatrix_graphForm (b : Basis ι ℝ L) {S : I → L →L[ℝ] W}
    (hSc : Continuous S) :
    Continuous fun t ↦ LinearMap.BilinForm.toMatrix b (ω.graphForm (S t : L →ₗ[ℝ] W)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [LinearMap.BilinForm.toMatrix_apply, graphForm_apply, ContinuousLinearMap.coe_coe]
  exact (LinearMap.continuous_of_finiteDimensional (ω.toBilinForm (b i))).comp
    (continuous_subtypeVal.comp (hSc.clm_apply continuous_const))

omit [FiniteDimensional ℝ V] in
/-- The Gram matrix of a symmetric form is real symmetric. -/
private theorem isHermitian_toMatrix_graphForm (b : Basis ι ℝ L) {R : L →ₗ[ℝ] W}
    (hR : (ω.graphForm R).IsSymm) : (LinearMap.BilinForm.toMatrix b (ω.graphForm R)).IsHermitian :=
  isHermitian_iff_isSymm.2 ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).2 hR)

/-! ### The localization axiom -/

/-- **The localization axiom for pairs of paths of graphs.** Let `L` be a Lagrangian subspace of
`(V, ω)` with an isotropic complement `W`, and `t ↦ S t`, `t ↦ T t` continuous paths of linear
maps `L → W` whose forms `ω(·, S t ·)` and `ω(·, T t ·)` are symmetric. The Robbin–Salamon index of
the pair of their paths of graphs `{x + S t x}` and `{x + T t x}` is half the change of the
signature of the quadratic form `x ↦ ω(x, (S t - T t) x)`. -/
theorem pairMaslovIndex_graph (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W)
    (hLW : IsCompl L W) {S T : I → L →L[ℝ] W} (hSc : Continuous S) (hTc : Continuous T)
    (hS : ∀ t, (ω.graphForm (S t : L →ₗ[ℝ] W)).IsSymm)
    (hT : ∀ t, (ω.graphForm (T t : L →ₗ[ℝ] W)).IsSymm) :
    (graph hL hW hLW S hSc hS).pairMaslovIndex (graph hL hW hLW T hTc hT) =
      ((((sigPos (ω.graphForm ((S 1 : L →ₗ[ℝ] W) - (T 1 : L →ₗ[ℝ] W))).toQuadraticMap : ℤ) -
          sigNeg (ω.graphForm ((S 1 : L →ₗ[ℝ] W) - (T 1 : L →ₗ[ℝ] W))).toQuadraticMap) -
        ((sigPos (ω.graphForm ((S 0 : L →ₗ[ℝ] W) - (T 0 : L →ₗ[ℝ] W))).toQuadraticMap : ℤ) -
          sigNeg (ω.graphForm ((S 0 : L →ₗ[ℝ] W) - (T 0 : L →ₗ[ℝ] W))).toQuadraticMap) : ℤ) :
        ℝ) / 2 := by
  classical
  -- Read both paths in Darboux coordinates adapted to `L ⊕ W`, where they are paths of graphs
  -- `{u + i A u}` of the Gram matrices of their forms.
  let b := Module.finBasis ℝ L
  obtain ⟨e, he, hec⟩ := exists_isSymplectomorphism_apply_add_eq hL hW hLW b
  obtain ⟨_, _, γ, hγ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley
    (continuous_toMatrix_graphForm b hSc) fun t ↦ isHermitian_toMatrix_graphForm b (hS t)
  obtain ⟨_, _, δ, hδ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley
    (continuous_toMatrix_graphForm b hTc) fun t ↦ isHermitian_toMatrix_graphForm b (hT t)
  rw [pairMaslovIndex_eq _ _ e he γ δ
      (fun t ↦ (hγ t).1.trans (map_range_eq_realImage b hec _).symm)
      (fun t ↦ (hδ t).1.trans (map_range_eq_realImage b hec _).symm),
    pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley γ δ
      (continuous_toMatrix_graphForm b hSc) (continuous_toMatrix_graphForm b hTc)
      (fun t ↦ isHermitian_toMatrix_graphForm b (hS t))
      (fun t ↦ isHermitian_toMatrix_graphForm b (hT t)) (fun t ↦ (hγ t).2) fun t ↦ (hδ t).2]
  -- The difference of the Gram matrices of `S t` and `T t` is the Gram matrix of the form of
  -- `S t - T t`, which has the signature of that form.
  have hsig (t : I) :
      signature (LinearMap.BilinForm.toMatrix b (ω.graphForm (S t : L →ₗ[ℝ] W)) -
          LinearMap.BilinForm.toMatrix b (ω.graphForm (T t : L →ₗ[ℝ] W))) =
        (sigPos (ω.graphForm ((S t : L →ₗ[ℝ] W) - (T t : L →ₗ[ℝ] W))).toQuadraticMap : ℤ) -
          sigNeg (ω.graphForm ((S t : L →ₗ[ℝ] W) - (T t : L →ₗ[ℝ] W))).toQuadraticMap := by
    rw [graphForm_sub, ← LinearMap.BilinForm.signature_toMatrix b,
      map_sub (LinearMap.BilinForm.toMatrix b)]
  rw [hsig, hsig]
  push_cast
  ring

/-- The graph of the zero map is `L`: the path of graphs of the zero path is the constant path at
`L`. -/
@[simp]
theorem graph_zero (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W) (hLW : IsCompl L W)
    (hS : ∀ t, (ω.graphForm ((0 : I → L →L[ℝ] W) t : L →ₗ[ℝ] W)).IsSymm) :
    graph hL hW hLW (0 : I → L →L[ℝ] W) continuous_const hS = const ω hL :=
  ext fun t ↦ by
    ext v
    simp [mem_graph]

/-- **The localization axiom of Robbin and Salamon.** Let `L` be a Lagrangian subspace of
`(V, ω)` with an isotropic complement `W`, and `t ↦ S t` a continuous path of linear maps `L → W`
whose forms `ω(·, S t ·)` are symmetric. The Robbin–Salamon index of the path of graphs
`{x + S t x}` relative to the constant path at `L` is half the change of the signature of the
quadratic form `x ↦ ω(x, S t x)`. -/
theorem pairMaslovIndex_graph_const (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W)
    (hLW : IsCompl L W) {S : I → L →L[ℝ] W} (hSc : Continuous S)
    (hS : ∀ t, (ω.graphForm (S t : L →ₗ[ℝ] W)).IsSymm) :
    (graph hL hW hLW S hSc hS).pairMaslovIndex (const ω hL) =
      ((((sigPos (ω.graphForm (S 1 : L →ₗ[ℝ] W)).toQuadraticMap : ℤ) -
          sigNeg (ω.graphForm (S 1 : L →ₗ[ℝ] W)).toQuadraticMap) -
        ((sigPos (ω.graphForm (S 0 : L →ₗ[ℝ] W)).toQuadraticMap : ℤ) -
          sigNeg (ω.graphForm (S 0 : L →ₗ[ℝ] W)).toQuadraticMap) : ℤ) : ℝ) / 2 := by
  have h0 : ∀ t, (ω.graphForm ((0 : I → L →L[ℝ] W) t : L →ₗ[ℝ] W)).IsSymm := fun _ ↦ by
    simp [LinearMap.BilinForm.isSymm_zero]
  rw [← graph_zero hL hW hLW h0,
    pairMaslovIndex_graph hL hW hLW (T := 0) hSc continuous_const hS h0]
  simp

end LagrangianPath

end TauCeti.SymplecticForm
