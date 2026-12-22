/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Pair
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis

/-!
# Negating the symplectic form negates the Robbin–Salamon index

A linear map preserves a symplectic form `ω` exactly when it preserves `-ω`, and a subspace is
Lagrangian for `ω` exactly when it is Lagrangian for `-ω`
(`TauCeti.SymplecticForm.isLagrangian_iff_of_forall_apply_eq_neg`). So a path of Lagrangian
subspaces of `(V, ω)` is also one of `(V, ω')` for every symplectic form `ω'` with `ω' = -ω`
(`TauCeti.SymplecticForm.LagrangianPath.ofNeg`). The Robbin–Salamon index of a pair of such paths
changes sign when the form is negated
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_ofNeg`):

`μ_{-ω}(Λ, Λ') = -μ_ω(Λ, Λ')`.

The index is computed in Darboux coordinates `e : (V, ω) ≃ (ℂⁿ, Im ⟪·, ·⟫)`
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`). Following `e` by the coordinatewise
complex conjugation of `ℂⁿ`, which negates `Im ⟪·, ·⟫`
(`TauCeti.imInnerSymplecticForm_piLpCongrRight_conjLIE`), gives Darboux coordinates for `-ω`. A
path `γ` of unitary frames of the images under `e` gives the path of conjugate frames of the images
under the new coordinates (`Matrix.realImage_map_star`), and conjugating both paths of frames
negates their pair index (`Matrix.UnitaryGroup.pairMaslovIndex_map_map_star`).

The twisted product `ω ⊖ ω = ω ⊕ (-ω)`, in which the Conley–Zehnder index is read as a
Robbin–Salamon index of graphs, is the negative of the form `(-ω) ⊕ ω` that Robbin and Salamon
use; this file supplies the sign relating the two.

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath.ofNeg`: a path of Lagrangian subspaces for `ω`, as a path
  of Lagrangian subspaces for a form `ω' = -ω`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_ofNeg`: negating the form negates the
  index.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Section 3 (the index of a pair of Lagrangian paths and its dependence on the sign of the form).
-/

public section

noncomputable section

open Module
open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω ω' : SymplecticForm V}

namespace LagrangianPath

/-- **A path of Lagrangian subspaces for the negated form.** The subspaces of a path of Lagrangian
subspaces of `(V, ω)` form a path of Lagrangian subspaces of `(V, ω')` when `ω' = -ω`: the linear
maps of its frame preserve `ω'` as well. -/
def ofNeg (Λ : ω.LagrangianPath) (h : ∀ u v, ω' u v = -ω u v) : ω'.LagrangianPath where
  toFun := Λ
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, hΛ⟩ := Λ.exists_frame
    exact ⟨L, (isLagrangian_iff_of_forall_apply_eq_neg h).2 hL, Φ, hc,
      fun t u v ↦ by rw [h, h, hΦ], hΛ⟩

@[simp]
theorem ofNeg_apply (Λ : ω.LagrangianPath) (h : ∀ u v, ω' u v = -ω u v) (t : I) :
    Λ.ofNeg h t = Λ t :=
  (rfl)

@[simp]
theorem ofNeg_ofNeg (Λ : ω.LagrangianPath) (h : ∀ u v, ω' u v = -ω u v)
    (h' : ∀ u v, ω u v = -ω' u v) : (Λ.ofNeg h).ofNeg h' = Λ :=
  ext fun _ ↦ rfl

@[simp]
theorem ofNeg_const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) (h : ∀ u v, ω' u v = -ω u v) :
    (const ω hL).ofNeg h = const ω' ((isLagrangian_iff_of_forall_apply_eq_neg h).2 hL) :=
  ext fun _ ↦ by simp

@[simp]
theorem ofNeg_symm (Λ : ω.LagrangianPath) (h : ∀ u v, ω' u v = -ω u v) :
    Λ.symm.ofNeg h = (Λ.ofNeg h).symm :=
  ext fun _ ↦ by simp

variable [FiniteDimensional ℝ V]

/-- **Negating the form negates the Robbin–Salamon index.** For paths `Λ` and `Λ'` of Lagrangian
subspaces of `(V, ω)` and a symplectic form `ω' = -ω`, the index of the pair for `ω'` is minus the
index for `ω`: `μ_{-ω}(Λ, Λ') = -μ_ω(Λ, Λ')`. -/
@[simp]
theorem pairMaslovIndex_ofNeg (Λ Λ' : ω.LagrangianPath) (h : ∀ u v, ω' u v = -ω u v) :
    (Λ.ofNeg h).pairMaslovIndex (Λ'.ofNeg h) = -Λ.pairMaslovIndex Λ' := by
  -- Darboux coordinates `e` for `ω`, followed by the complex conjugation `c` of `ℂᵐ`, are Darboux
  -- coordinates for `ω'`; the conjugate frames frame the images under `e.trans c`.
  obtain ⟨m, e, he⟩ := exists_isSymplectomorphism_euclideanSpace ω
  obtain ⟨_, _, γ, hγ⟩ := Λ.exists_path_realImage_eq e he
  obtain ⟨_, _, δ, hδ⟩ := Λ'.exists_path_realImage_eq e he
  let c := (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin m ↦ Complex.conjLIE).toLinearEquiv
  have hc : IsSymplectomorphism ω' (imInnerSymplecticForm _) (e.trans c) :=
    isSymplectomorphism_iff.2 fun u v ↦ by
      simp only [c, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv]
      exact (imInnerSymplecticForm_piLpCongrRight_conjLIE (e u) (e v)).trans
        ((congrArg Neg.neg (he.apply u v)).trans (h u v).symm)
  have hframe (Λ₀ : ω.LagrangianPath) {U₀ U₁ : Matrix.unitaryGroup (Fin m) ℂ} (γ₀ : Path U₀ U₁)
      (hγ₀ : ∀ t, (γ₀ t : Matrix (Fin m) (Fin m) ℂ).realImage =
        (Λ₀ t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ (Fin m))) (t : I) :
      (γ₀.map Matrix.UnitaryGroup.continuous_map_star t : Matrix (Fin m) (Fin m) ℂ).realImage =
        (Λ₀.ofNeg h t).map (e.trans c : V →ₗ[ℝ] EuclideanSpace ℂ (Fin m)) := by
    rw [Path.map_coe, Function.comp_apply, Matrix.UnitaryGroup.map_star_coe,
      Matrix.realImage_map_star, hγ₀, ofNeg_apply, LinearEquiv.coe_trans, Submodule.map_comp]
  rw [(Λ.ofNeg h).pairMaslovIndex_eq (Λ'.ofNeg h) (e.trans c) hc _ _ (hframe Λ γ hγ)
      (hframe Λ' δ hδ), Matrix.UnitaryGroup.pairMaslovIndex_map_map_star,
    Λ.pairMaslovIndex_eq Λ' e he γ δ hγ hδ]

end LagrangianPath

end TauCeti.SymplecticForm
