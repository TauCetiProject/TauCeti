/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex.Neg
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# The Conley–Zehnder index as the Robbin–Salamon index of the graph

Let `(V, ω)` be a finite-dimensional symplectic vector space. The graphs `{(u, Ψ t u)}` of a path
`Ψ` of linear maps preserving `ω` form a path of Lagrangian subspaces of the twisted product
`(V × V, ω ⊖ ω)` (`TauCeti.SymplecticForm.graphLagrangianPath`), the image of the diagonal
`Δ = {(u, u)}` under `id × Ψ t`. Robbin and Salamon define the Conley–Zehnder index of `Ψ` as the
Maslov index of this path relative to the diagonal; with the sign convention of
`TauCeti.SymplecticForm.conleyZehnderIndex`, in which a small positive rotation of `ℝ²` has index
`-1`, this is

`CZ(Ψ) = -μ(Gr Ψ, Δ)`

(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath`), where
`μ` is the Robbin–Salamon index of pairs of paths of Lagrangian subspaces of `(V × V, ω ⊖ ω)`
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`), here relative to the constant path `Δ`.

The twisted product `ω ⊖ ω` is the form `ω ⊕ (-ω)`, the negative of the form `(-ω) ⊕ ω` used by
Robbin and Salamon. Negating the form negates the index
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_ofNeg`), so in `(-ω) ⊕ ω` the identity
reads `CZ(Ψ) = μ(Gr Ψ, Δ)`, with a plus sign
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_pairMaslovIndex_ofNeg_graphLagrangianPath`). This
sign comes from the convention of
`TauCeti.SymplecticForm.conleyZehnderIndex`, which reads `ω` in bases in which it has the matrix
`Matrix.J`. In such a basis the constant orbit at a nondegenerate critical point `p` of a small
Hamiltonian `εF` with `ι_{X_F} ω = -dF` has index `n - ind_p(F)`
(`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`), while it has
index `ind_p(F) - n` in bases in which `ω` has the matrix `-J`, the coordinates of `ℂⁿ`
(`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_morseIndex_sub_card`). The index of
`(V, ω)` normalized by `ind_p(F) - n` is therefore `TauCeti.SymplecticForm.conleyZehnderIndex` of
`(V, -ω)`, which is minus the index of `(V, ω)`
(`TauCeti.SymplecticForm.conleyZehnderIndex_rescale_neg_one`). It is `-μ(Gr Ψ, Δ)` in `(-ω) ⊕ ω`
(`conleyZehnderIndex_rescale_neg_one_eq_neg_pairMaslovIndex_ofNeg_graphLagrangianPath`),
which is how Robbin and Salamon's identity with the opposite sign of the Conley–Zehnder index
reads.

The Conley–Zehnder index of `Ψ` is defined through its matrices `[Ψ t]` in a symplectic basis `b`,
as minus the Maslov index of the straightened graphs `T Γ([Ψ t])` relative to `ℝ^{n ⊕ n}`
(`TauCeti.GLSymplectic.conleyZehnderIndex`). The proof exhibits these as the images of the graphs of
`Ψ t` under one linear symplectomorphism `(V × V, ω ⊖ ω) ≃ (ℂ^{n ⊕ n}, Im ⟪·, ·⟫)`: in the
coordinates `x` of `b` and with `φ (x, y) = x + i y`, it sends `(u, v)` to
`T (conj (φ x(u)), φ x(v))`, where `T` is the diagonal straightening
`TauCeti.diagonalStraightening`. It carries the graph of `Ψ t` onto `T Γ([Ψ t])` and the diagonal
onto `T Γ(1) = ℝ^{n ⊕ n}`, so the index of `Ψ` is computed by the same frames as the
Robbin–Salamon index of the pair (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`).

## Main declarations

* `TauCeti.SymplecticForm.graphLagrangianPath`: the path of graphs of a path of linear maps
  preserving `ω`.
* `TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath`:
  `CZ(Ψ) = -μ(Gr Ψ, Δ)` in `ω ⊖ ω`.
* `TauCeti.SymplecticForm.conleyZehnderIndex_eq_pairMaslovIndex_ofNeg_graphLagrangianPath`:
  `CZ(Ψ) = μ(Gr Ψ, Δ)` in `(-ω) ⊕ ω`.
* `TauCeti.SymplecticForm.conleyZehnderIndex_rescale_neg_one`: negating the form negates the
  Conley–Zehnder index.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Section 4 (the Conley–Zehnder index as the Maslov index of the graph relative to the diagonal).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval ComplexConjugate InnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ω : SymplecticForm V)

/-- The **path of graphs** `t ↦ {(u, Ψ t u)}` of a path `Ψ` of linear maps preserving `ω`: a path
of Lagrangian subspaces of the twisted product `(V × V, ω ⊖ ω)`, the image of the diagonal under
`id × Ψ t`. -/
def graphLagrangianPath {A B : V →L[ℝ] V} (Ψ : Path A B)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) : (twistedProd ω ω).LagrangianPath where
  toFun t := (Ψ t : V →ₗ[ℝ] V).graph
  exists_frame := by
    refine ⟨_, isLagrangian_diagonal ω, fun t ↦ (ContinuousLinearMap.id ℝ V).prodMap (Ψ t),
      (ContinuousLinearMap.prodMapL ℝ V V V V).continuous.comp
        (continuous_const.prodMk Ψ.continuous), fun t p q ↦ by simp [hΨ], fun t ↦ ?_⟩
    ext ⟨u, v⟩
    simp [LinearMap.mem_graph_iff, eq_comm]

@[simp]
theorem graphLagrangianPath_apply {A B : V →L[ℝ] V} (Ψ : Path A B)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) (t : I) :
    ω.graphLagrangianPath Ψ hΨ t = (Ψ t : V →ₗ[ℝ] V).graph :=
  (rfl)

/-! ### Coordinates on the twisted product -/

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates `(u, v) ↦ (conj (φ x(u)), φ x(v))` of the twisted product, where `x` are the
coordinates of a basis `b` and `φ (x, y) = x + i y`. -/
private def graphCoord (b : Basis (ι ⊕ ι) ℝ V) : V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι) where
  toFun p := WithLp.toLp 2 (Sum.elim (fun i ↦ conj ((complexToRealPi ι).symm (b.repr p.1) i))
    fun i ↦ (complexToRealPi ι).symm (b.repr p.2) i)
  map_add' p q := by
    ext (i | i) <;> simp [complexToRealPi_symm_apply] <;> ring
  map_smul' c p := by
    ext (i | i) <;> simp [complexToRealPi_symm_apply] <;> ring

/-- In a symplectic basis, `ω (u, v)` is `-Im ⟪φ x(u), φ x(v)⟫`. -/
private theorem apply_eq_neg_im_sum {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (u v : V) :
    ω u v = -∑ i, (conj ((complexToRealPi ι).symm (b.repr u) i) *
      (complexToRealPi ι).symm (b.repr v) i).im := by
  have h := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b ω.toBilinForm u v
  rw [hb] at h
  -- `ω u v` elaborates to the beta-redex `(fun u v ↦ ω.toBilinForm u v) u v`.
  beta_reduce
  rw [h]
  simp [J, dotProduct, Fintype.sum_sum_type, complexToRealPi_symm_apply,
    mulVec, Matrix.one_apply, Complex.mul_im, Finset.sum_add_distrib]
  ring

/-- The coordinates `TauCeti.SymplecticForm.graphCoord` carry `ω ⊖ ω` to `Im ⟪·, ·⟫`. -/
private theorem im_inner_graphCoord {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (p q : V × V) :
    (⟪graphCoord b p, graphCoord b q⟫_ℂ).im = twistedProd ω ω p q := by
  rw [twistedProd_apply, apply_eq_neg_im_sum ω hb, apply_eq_neg_im_sum ω hb]
  simp [graphCoord, PiLp.inner_apply, Fintype.sum_sum_type, Complex.mul_im, Finset.sum_add_distrib,
    Complex.im_sum, mul_comm]
  ring

/-- The coordinates `TauCeti.SymplecticForm.graphCoord` carry the graph of `A` onto the graph
`Γ([A]_b)` of its matrix, framed by `Matrix.graphFrame`. -/
private theorem map_graph_graphCoord (b : Basis (ι ⊕ ι) ℝ V) (A : V →ₗ[ℝ] V) :
    A.graph.map (graphCoord b) = (graphFrame (LinearMap.toMatrix b b A)).realImage := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_graph_iff, mem_realImage_iff_exists_mulVec,
    graphFrame_mulVec]
  constructor
  · rintro ⟨⟨u, v⟩, rfl : v = A u, rfl⟩
    refine ⟨b.repr u, ?_⟩
    rw [LinearMap.toMatrix_mulVec_repr]
    ext (i | i) <;> simp [graphCoord, complexToRealPi_symm_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨(b.equivFun.symm x, A (b.equivFun.symm x)), rfl, ?_⟩
    have hx : ⇑(b.repr (b.equivFun.symm x)) = x := by
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hAx : ⇑(b.repr (A (b.equivFun.symm x))) = LinearMap.toMatrix b b A *ᵥ x := by
      rw [← LinearMap.toMatrix_mulVec_repr b b A, hx]
    ext (i | i) <;> simp only [graphCoord, LinearMap.coe_mk, AddHom.coe_mk, hx, hAx] <;>
      simp [complexToRealPi_symm_apply]

/-- The coordinates `TauCeti.SymplecticForm.graphCoord` followed by the diagonal
straightening `TauCeti.diagonalStraightening`. -/
private def graphCoordStraightened (b : Basis (ι ⊕ ι) ℝ V) :
    V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι) :=
  (((toEuclideanCLM (𝕜 := ℂ) (diagonalStraightening ι) :
    EuclideanSpace ℂ (ι ⊕ ι) →L[ℂ] EuclideanSpace ℂ (ι ⊕ ι)) :
      EuclideanSpace ℂ (ι ⊕ ι) →ₗ[ℂ] EuclideanSpace ℂ (ι ⊕ ι)).restrictScalars ℝ) ∘ₗ
    graphCoord b

private theorem graphCoordStraightened_apply (b : Basis (ι ⊕ ι) ℝ V) (p : V × V) :
    graphCoordStraightened b p =
      toEuclideanCLM (𝕜 := ℂ) (diagonalStraightening ι) (graphCoord b p) :=
  rfl

variable [FiniteDimensional ℝ V]

/-- The diagonal straightening of the coordinates `TauCeti.SymplecticForm.graphCoord`, a linear
symplectomorphism `(V × V, ω ⊖ ω) ≃ (ℂ^{n ⊕ n}, Im ⟪·, ·⟫)`. -/
private def graphCoordEquiv {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) :
    (V × V) ≃ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι) :=
  LinearEquiv.ofBijective (graphCoordStraightened b) <| by
    -- The map preserves the nondegenerate forms, so it is injective, and the dimensions agree.
    have hinj : Function.Injective (graphCoordStraightened b) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp ↦ (twistedProd ω ω).nondegenerate.1 p
        fun q ↦ ?_
      have h := mem_unitaryGroup_iff_inner_toEuclideanCLM.1
        (diagonalStraightening_mem_unitaryGroup (n := ι)) (graphCoord b p) (graphCoord b q)
      -- Nondegeneracy is stated for `toBilinForm`; `twistedProd ω ω p q` is its beta-redex.
      refine (im_inner_graphCoord ω hb p q).symm.trans ?_
      rw [← h]
      rw [graphCoordStraightened_apply] at hp
      simp [hp]
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
    rw [finrank_prod, finrank_eq_card_basis b, finrank_real_of_complex, finrank_euclideanSpace]
    simp only [Fintype.card_sum]
    ring

private theorem graphCoordEquiv_apply {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (p : V × V) :
    graphCoordEquiv ω hb p = toEuclideanCLM (𝕜 := ℂ) (diagonalStraightening ι) (graphCoord b p) :=
  (LinearEquiv.ofBijective_apply _ p).trans (graphCoordStraightened_apply b p)

/-- The linear map underlying `TauCeti.SymplecticForm.graphCoordEquiv`. -/
private theorem graphCoordEquiv_toLinearMap {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) :
    (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι)) = graphCoordStraightened b :=
  LinearMap.ext fun p ↦ LinearEquiv.ofBijective_apply _ p

private theorem isSymplectomorphism_graphCoordEquiv {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) :
    IsSymplectomorphism (twistedProd ω ω) (imInnerSymplecticForm _) (graphCoordEquiv ω hb) :=
  isSymplectomorphism_iff.2 fun p q ↦ by
    rw [imInnerSymplecticForm_apply, graphCoordEquiv_apply, graphCoordEquiv_apply,
      mem_unitaryGroup_iff_inner_toEuclideanCLM.1 diagonalStraightening_mem_unitaryGroup,
      im_inner_graphCoord ω hb]

/-- The symplectomorphism `TauCeti.SymplecticForm.graphCoordEquiv` carries the graph of a linear
map `A` preserving `ω` onto the straightened graph of its symplectic matrix, framed by its unitary
graph frame. -/
private theorem realImage_graphUnitaryFrame_toGLSymplectic {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (A : V →ₗ[ℝ] V)
    (hA : ∀ u v, ω (A u) (A v) = ω u v) :
    (GLSymplectic.graphUnitaryFrame (ω.toGLSymplectic hb A hA) :
        Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ).realImage =
      A.graph.map (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (ι ⊕ ι)) := by
  rw [GLSymplectic.realImage_graphUnitaryFrame, realImage_mul, coe_toGLSymplectic,
    ← map_graph_graphCoord, ← Submodule.map_comp, graphCoordEquiv_toLinearMap,
    graphCoordStraightened]

end Coordinates

/-! ### The Conley–Zehnder index as a Robbin–Salamon index -/

variable [FiniteDimensional ℝ V]

/-- **The Conley–Zehnder index is minus the Robbin–Salamon index of the graph relative to the
diagonal.** For a path `Ψ` of linear maps of a finite-dimensional symplectic vector space `(V, ω)`
preserving `ω`, the Conley–Zehnder index is `CZ(Ψ) = -μ(Gr Ψ, Δ)`, where `μ` is the Robbin–Salamon
index of the path of graphs of `Ψ` relative to the constant diagonal in `(V × V, ω ⊖ ω)`. The
form `ω ⊖ ω` is `ω ⊕ (-ω)`; in `(-ω) ⊕ ω` the identity reads `CZ(Ψ) = μ(Gr Ψ, Δ)`
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_pairMaslovIndex_ofNeg_graphLagrangianPath`). -/
theorem conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath {A B : V →L[ℝ] V}
    (Ψ : Path A B) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    ω.conleyZehnderIndex Ψ hΨ =
      -(ω.graphLagrangianPath Ψ hΨ).pairMaslovIndex
        (LagrangianPath.const (twistedProd ω ω) (isLagrangian_diagonal ω)) := by
  -- Read both indices through the unitary graph frames of the matrices of `Ψ` in a symplectic
  -- basis, which frame the images of the graphs under `TauCeti.SymplecticForm.graphCoordEquiv`.
  obtain ⟨m, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  have h1 : ∀ u v, ω ((LinearMap.id : V →ₗ[ℝ] V) u) ((LinearMap.id : V →ₗ[ℝ] V) v) = ω u v :=
    fun _ _ ↦ rfl
  -- The unitary graph frames of the matrices of `Ψ` frame the images of its graphs.
  have hgraph : ∀ t, ((ω.matrixPath hb Ψ hΨ).map GLSymplectic.continuous_graphUnitaryFrame t :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ).realImage =
        (ω.graphLagrangianPath Ψ hΨ t).map
          (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (Fin m ⊕ Fin m)) := fun t ↦ by
    rw [Path.map_coe, Function.comp_apply, matrixPath_apply, graphLagrangianPath_apply]
    exact realImage_graphUnitaryFrame_toGLSymplectic ω hb _ (hΨ t)
  -- The unitary graph frame of the identity frames the image of the diagonal.
  have hdiag : ∀ t, ((Path.refl (GLSymplectic.graphUnitaryFrame
      (ω.toGLSymplectic hb LinearMap.id h1))) t :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ).realImage =
          (LagrangianPath.const (twistedProd ω ω) (isLagrangian_diagonal ω) t).map
            (graphCoordEquiv ω hb : V × V →ₗ[ℝ] EuclideanSpace ℂ (Fin m ⊕ Fin m)) := fun t ↦ by
    rw [Path.refl_apply, LagrangianPath.const_apply]
    exact realImage_graphUnitaryFrame_toGLSymplectic ω hb _ h1
  -- The Souriau map of the graph frame of the identity is `1`.
  have hsouriau : (GLSymplectic.graphUnitaryFrame (1 : GLSymplectic (Fin m) ℝ) :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *
        (GLSymplectic.graphUnitaryFrame (1 : GLSymplectic (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ = 1 := by
    simpa [coe_souriau] using congrArg Subtype.val GLSymplectic.souriau_graphUnitaryFrame_one
  rw [ω.conleyZehnderIndex_eq hb Ψ hΨ, GLSymplectic.conleyZehnderIndex_def,
    LagrangianPath.pairMaslovIndex_eq _ _ (graphCoordEquiv ω hb)
      (isSymplectomorphism_graphCoordEquiv ω hb) _ _ hgraph hdiag,
    toGLSymplectic_id, pairMaslovIndex_refl _ _ hsouriau]

/-! ### The form `(-ω) ⊕ ω` of Robbin and Salamon -/

/-- **The Conley–Zehnder index is the Robbin–Salamon index of the graph in `(-ω) ⊕ ω`.** For a path
`Ψ` of linear maps of a finite-dimensional symplectic vector space `(V, ω)` preserving `ω`,
`CZ(Ψ) = μ(Gr Ψ, Δ)`, where `μ` is the Robbin–Salamon index of the path of graphs of `Ψ` relative
to the constant diagonal in `(V × V, (-ω) ⊕ ω)`. The form `(-ω) ⊕ ω` is the negative of `ω ⊖ ω`,
in which `CZ(Ψ) = -μ(Gr Ψ, Δ)`. -/
theorem conleyZehnderIndex_eq_pairMaslovIndex_ofNeg_graphLagrangianPath {A B : V →L[ℝ] V}
    (Ψ : Path A B) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    ω.conleyZehnderIndex Ψ hΨ =
      ((ω.graphLagrangianPath Ψ hΨ).ofNeg
          (rescale_prod_apply_eq_neg_twistedProd ω ω (by norm_num))).pairMaslovIndex
        ((LagrangianPath.const (twistedProd ω ω) (isLagrangian_diagonal ω)).ofNeg
          (rescale_prod_apply_eq_neg_twistedProd ω ω (by norm_num))) := by
  rw [LagrangianPath.pairMaslovIndex_ofNeg,
    conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath]

/-- **Negating the form negates the Conley–Zehnder index.** A path `Ψ` of linear maps preserving
`ω` also preserves `-ω`, and its Conley–Zehnder index for `-ω` is minus its index for `ω`. Both are
Robbin–Salamon indices of the same graphs relative to the diagonal, for the twisted products
`(-ω) ⊖ (-ω)` and `ω ⊖ ω`, which are negatives of each other. -/
theorem conleyZehnderIndex_rescale_neg_one {A B : V →L[ℝ] V} (Ψ : Path A B)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hΨ' : ∀ t u v, ω.rescale (-1) (by norm_num) (Ψ t u) (Ψ t v) =
      ω.rescale (-1) (by norm_num) u v) :
    (ω.rescale (-1) (by norm_num)).conleyZehnderIndex Ψ hΨ' = -ω.conleyZehnderIndex Ψ hΨ := by
  have h (p q : V × V) : twistedProd (ω.rescale (-1) (by norm_num)) (ω.rescale (-1) (by norm_num))
      p q = -twistedProd ω ω p q := by
    simp only [twistedProd_apply, rescale_apply]
    ring
  have hgraph : (ω.rescale (-1) (by norm_num)).graphLagrangianPath Ψ hΨ' =
      (ω.graphLagrangianPath Ψ hΨ).ofNeg h :=
    LagrangianPath.ext fun _ ↦ by simp
  have hdiag : LagrangianPath.const _ (isLagrangian_diagonal (ω.rescale (-1) (by norm_num))) =
      (LagrangianPath.const (twistedProd ω ω) (isLagrangian_diagonal ω)).ofNeg h :=
    LagrangianPath.ext fun _ ↦ by simp
  rw [conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath, hgraph, hdiag,
    LagrangianPath.pairMaslovIndex_ofNeg,
    conleyZehnderIndex_eq_neg_pairMaslovIndex_graphLagrangianPath]

/-- **The Conley–Zehnder index of `-ω` in `(-ω) ⊕ ω`.** For a path `Ψ` of linear maps preserving
`ω`, the Conley–Zehnder index of `(V, -ω)`, the index normalized by `ind_p(F) - n` described in the
module docstring, is `CZ(Ψ) = -μ(Gr Ψ, Δ)`, where `μ` is the Robbin–Salamon index of the path of
graphs of `Ψ` relative to the constant diagonal in `(V × V, (-ω) ⊕ ω)`. -/
theorem conleyZehnderIndex_rescale_neg_one_eq_neg_pairMaslovIndex_ofNeg_graphLagrangianPath
    {A B : V →L[ℝ] V} (Ψ : Path A B) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hΨ' : ∀ t u v, ω.rescale (-1) (by norm_num) (Ψ t u) (Ψ t v) =
      ω.rescale (-1) (by norm_num) u v) :
    (ω.rescale (-1) (by norm_num)).conleyZehnderIndex Ψ hΨ' =
      -((ω.graphLagrangianPath Ψ hΨ).ofNeg
          (rescale_prod_apply_eq_neg_twistedProd ω ω (by norm_num))).pairMaslovIndex
        ((LagrangianPath.const (twistedProd ω ω) (isLagrangian_diagonal ω)).ofNeg
          (rescale_prod_apply_eq_neg_twistedProd ω ω (by norm_num))) := by
  rw [conleyZehnderIndex_rescale_neg_one ω Ψ hΨ hΨ',
    conleyZehnderIndex_eq_pairMaslovIndex_ofNeg_graphLagrangianPath]

end TauCeti.SymplecticForm
