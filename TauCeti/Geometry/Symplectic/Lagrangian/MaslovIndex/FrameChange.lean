/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Pair
import TauCeti.Geometry.Symplectic.Complex.ImInner.Maslov
import TauCeti.LinearAlgebra.Dimension.Intersection
import TauCeti.Topology.Homotopy.Path

/-!
# Changing the symplectic trivialization of a pair of Lagrangian paths

Let `E → [0, 1]` be a symplectic vector bundle carrying two paths of Lagrangian subspaces, for
instance the pullback of `T M` along the boundary of a holomorphic strip with its two Lagrangian
boundary conditions. A symplectic trivialization of `E` with fibre `(V, ω)` reads them as two paths
`Λ` and `Λ'` of Lagrangian subspaces of `V`, whose Robbin–Salamon index
`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex` is the index of the pair. Another
trivialization differs from the first by a continuous path `Ψ` of linear maps of `V` preserving `ω`,
and reads the two paths as `t ↦ Ψ t (Λ t)` and `t ↦ Ψ t (Λ' t)`
(`TauCeti.SymplecticForm.LagrangianPath.mapPath`). The index does not depend on the
trivialization:

`μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')`

(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath`). In particular, the index of a
path of Lagrangian subspaces relative to a fixed Lagrangian subspace `L` is unchanged by a change of
trivialization fixing `L` (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_const`).
This is Robbin and Salamon's naturality axiom for a varying symplectic map; for a single linear
symplectomorphism it is `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_map`, and in the
coordinates of `ℂⁿ` it is `Matrix.UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin`.

The law follows from the homotopy axiom with moving endpoints
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_of_homotopy_of_finrank_eq`), applied to
the paths moved by `Ψ (s t)` at time `t`, and from naturality under the single symplectomorphism
`Ψ 0`.

**The loop law.** Moving only the first path by a loop `Φ` based at the identity shifts the index
by twice the Maslov index of the loop (`TauCeti.SymplecticForm.maslovIndex`),
`μ(Φ Λ, Λ') = μ(Λ, Λ') - 2 μ(Φ)`
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_left`). For a loop based at `A`,
the second path is moved by `A`: `μ(Φ Λ, A Λ') = μ(Λ, Λ') - 2 μ(Φ)`
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_map`). This is the change of the
boundary Maslov index of a bundle pair under a change of trivialization along a closed boundary
component.

The sign in the loop law is that of the conventions of `TauCeti.SymplecticForm.maslovIndex`, which
reads loops in symplectic bases where `ω` has the matrix `Matrix.J`. On `ℂ` with the form
`Im ⟪·, ·⟫`, the rotation loop `t ↦ e^{2π i t}` has Maslov index `-1` in these conventions
(`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq`), so the loop law gives
`μ(e^{2π i t} ℝ, ℝ) = 2` for the line `ℝ` turning once around.

The proof of the loop law reads the loop in Darboux coordinates `ℂⁿ`, as a loop of symplectic
matrices. The polar deformation (`TauCeti.GLSymplectic.polarHomotopy`) contracts it, through
loops based at the identity, to the loop of its orthogonal factors, which are complex-linear
unitary maps `W t`. Along this homotopy neither side of the law changes. For a loop of unitary
matrices `μ(W Λ, Λ') - μ(Λ, Λ')` is twice the winding number of `det W`
(`Matrix.UnitaryGroup.pairMaslovIndex_mul_left`), and the Maslov index of the loop is minus that
winding number (`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_eq_neg_degree`).

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath.mapPath`: the path `t ↦ Ψ t (Λ t)` of Lagrangian
  subspaces, for a continuous path `Ψ` of linear maps preserving `ω`, with its compatibility with
  `map` (`mapPath_fun_const`), `symm` (`symm_mapPath`), `subpath` (`subpath_mapPath`) and `trans`
  (`mapPath_trans`), and with composition (`mapPath_mapPath`) and linear symplectomorphisms
  (`map_mapPath`).
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath`: the change of trivialization
  law `μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_const`: the same law for the
  index relative to a Lagrangian subspace fixed by every `Ψ t`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_left`,
  `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_map`: the loop law.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the naturality and homotopy axioms for pairs of Lagrangian paths).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications **52**, 2012, Appendix C.3 (the boundary Maslov index of a bundle pair
  does not depend on the trivialization).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Theorem 2.3.7 (the product axiom `μ(Φ Λ) = μ(Λ) + 2 μ(Φ)` for loops).
-/

public section

noncomputable section

open Module Matrix
open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SymplecticForm V}

namespace LagrangianPath

/-- **Moving a path of Lagrangian subspaces along a path of symplectic maps.** For a continuous
path `Ψ` of linear maps preserving `ω`, the subspaces `Ψ t (Λ t)` form a path of Lagrangian
subspaces. When `Ψ` is the change between two symplectic trivializations of a bundle over
`[0, 1]`, this is the path `Λ` read in the other trivialization. -/
def mapPath (Λ : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) : ω.LagrangianPath where
  toFun t := (Λ t).map (Ψ t : V →ₗ[ℝ] V)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    exact ⟨L, hL, fun t ↦ (Ψ t).comp (Φ t), hΨc.clm_comp hc,
      fun t u v ↦ by simp only [ContinuousLinearMap.comp_apply, hΨ, hΦ],
      fun t ↦ by rw [h t]; exact (Submodule.map_comp (Φ t : V →ₗ[ℝ] V) (Ψ t : V →ₗ[ℝ] V) L).symm⟩

@[simp]
theorem mapPath_apply (Λ : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) (t : I) :
    Λ.mapPath Ψ hΨc hΨ t = (Λ t).map (Ψ t : V →ₗ[ℝ] V) :=
  (rfl)

/-- Moving the constant path at a Lagrangian subspace `L` along a path of symplectic maps fixing
`L` gives the constant path back. -/
theorem mapPath_const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) (Ψ : I → V →L[ℝ] V)
    (hΨc : Continuous Ψ) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hΨL : ∀ t, L.map (Ψ t : V →ₗ[ℝ] V) = L) : (const ω hL).mapPath Ψ hΨc hΨ = const ω hL :=
  ext fun t ↦ by simpa using hΨL t

/-- Reversing a path moved along `Ψ` is moving the reversed path along the reversed path
`t ↦ Ψ (1 - t)` of symplectic maps. -/
@[simp]
theorem symm_mapPath (Λ : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    (Λ.mapPath Ψ hΨc hΨ).symm =
      Λ.symm.mapPath (fun t ↦ Ψ (σ t)) (hΨc.comp unitInterval.continuous_symm)
        (fun t ↦ hΨ (σ t)) :=
  ext fun t ↦ by simp

/-- Restricting a path moved along `Ψ` to the interval from `p` to `q` is moving the restricted
path along the restriction `t ↦ Ψ ((1 - t) p + t q)` of `Ψ`. -/
@[simp]
theorem subpath_mapPath (Λ : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) (p q : I) :
    (Λ.mapPath Ψ hΨc hΨ).subpath p q =
      (Λ.subpath p q).mapPath (fun t ↦ Ψ (Set.Icc.convexComb p q t))
        (hΨc.comp (Set.Icc.continuous_convexComb p q)) (fun _ ↦ hΨ _) :=
  ext fun t ↦ by simp [subpath_apply]

/-- Moving a path of Lagrangian subspaces along `Φ` and then along `Ψ` is moving it along their
pointwise composition `t ↦ Ψ t ∘ Φ t`. -/
theorem mapPath_mapPath (Λ : ω.LagrangianPath) (Φ : I → V →L[ℝ] V) (hΦc : Continuous Φ)
    (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    (Λ.mapPath Φ hΦc hΦ).mapPath Ψ hΨc hΨ =
      Λ.mapPath (fun t ↦ Ψ t * Φ t) (hΨc.mul hΦc)
        (fun t u v ↦ by rw [mul_apply_eq_comp, mul_apply_eq_comp, hΨ, hΦ]) :=
  ext fun t ↦ by
    rw [mapPath_apply, mapPath_apply, mapPath_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp]

/-- The images `(s, t) ↦ Ψ (s, t) (Λ t)` of the subspaces of a path of Lagrangian subspaces under
a continuous two-parameter family of linear maps preserving `ω`, as a homotopy between the paths
they form at `s = 0` and `s = 1`. -/
private def mapHomotopy (Λ : ω.LagrangianPath) (Ψ : C(I × I, V →L[ℝ] V))
    (hΨ : ∀ p u v, ω (Ψ p u) (Ψ p v) = ω u v) {Λ₀ Λ₁ : ω.LagrangianPath}
    (h₀ : ∀ t, (Λ t).map (Ψ (0, t) : V →ₗ[ℝ] V) = Λ₀ t)
    (h₁ : ∀ t, (Λ t).map (Ψ (1, t) : V →ₗ[ℝ] V) = Λ₁ t) : Λ₀.Homotopy Λ₁ where
  toFun p := (Λ p.2).map (Ψ p : V →ₗ[ℝ] V)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    refine ⟨L, hL, fun p ↦ (Ψ p).comp (Φ p.2), Ψ.continuous.clm_comp (hc.comp continuous_snd),
      fun p u v ↦ by simp [hΨ, hΦ], fun p ↦ ?_⟩
    rw [h p.2, ← Submodule.map_comp, ContinuousLinearMap.toLinearMap_comp]
  apply_zero' := h₀
  apply_one' := h₁

private theorem mapHomotopy_apply (Λ : ω.LagrangianPath) (Ψ : C(I × I, V →L[ℝ] V))
    (hΨ : ∀ p u v, ω (Ψ p u) (Ψ p v) = ω u v) {Λ₀ Λ₁ : ω.LagrangianPath}
    (h₀ : ∀ t, (Λ t).map (Ψ (0, t) : V →ₗ[ℝ] V) = Λ₀ t)
    (h₁ : ∀ t, (Λ t).map (Ψ (1, t) : V →ₗ[ℝ] V) = Λ₁ t) (p : I × I) :
    Λ.mapHomotopy Ψ hΨ h₀ h₁ p = (Λ p.2).map (Ψ p : V →ₗ[ℝ] V) :=
  (rfl)

variable [FiniteDimensional ℝ V]

section Conj

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω' : SymplecticForm W}

/-- Moving along a path of linear maps preserving `ω` commutes with a linear symplectomorphism `e`,
which conjugates the path to `t ↦ e ∘ Ψ t ∘ e⁻¹`. -/
theorem map_mapPath (Λ : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) (e : V ≃L[ℝ] W)
    (he : IsSymplectomorphism ω ω' e.toLinearEquiv) :
    (Λ.mapPath Ψ hΨc hΨ).map e.toLinearEquiv he =
      (Λ.map e.toLinearEquiv he).mapPath
        (fun t ↦ (e : V →L[ℝ] W) ∘L Ψ t ∘L (e.symm : W →L[ℝ] V))
        (continuous_const.clm_comp (hΨc.clm_comp continuous_const)) (fun t u v ↦ by
          have he' (x y : V) : ω' (e x) (e y) = ω x y := he.apply x y
          have key := he' (Ψ t (e.symm u)) (Ψ t (e.symm v))
          rw [hΨ, ← he', e.apply_symm_apply, e.apply_symm_apply] at key
          simpa using key) := by
  refine ext fun t ↦ ?_
  rw [map_apply, mapPath_apply, mapPath_apply, map_apply, ← Submodule.map_comp,
    ← Submodule.map_comp]
  congr 1
  ext v
  simp

end Conj

/-- Moving a path along a constant path `ψ` of symplectic maps is moving it by the single linear
symplectomorphism `ψ`. -/
@[simp]
theorem mapPath_fun_const (Λ : ω.LagrangianPath) (ψ : V →L[ℝ] V)
    (hψ : ∀ u v, ω (ψ u) (ψ v) = ω u v) :
    Λ.mapPath (fun _ ↦ ψ) continuous_const (fun _ ↦ hψ) =
      Λ.map (ω.equivOfMapEq (ψ : V →ₗ[ℝ] V) hψ) (ω.isSymplectomorphism_equivOfMapEq _ hψ) :=
  ext fun t ↦ by simp

/-- Moving a catenation along `Ψ` catenates the two paths moved along the two halves
`t ↦ Ψ (t / 2)` and `t ↦ Ψ ((1 + t) / 2)` of `Ψ`. -/
theorem mapPath_trans (Λ₁ Λ₂ : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0) (Ψ : I → V →L[ℝ] V)
    (hΨc : Continuous Ψ) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    (Λ₁.trans Λ₂ h).mapPath Ψ hΨc hΨ =
      (Λ₁.mapPath (fun t ↦ Ψ (Set.Icc.convexComb 0 unitInterval.half t))
        (hΨc.comp (Set.Icc.continuous_convexComb _ _)) (fun _ ↦ hΨ _)).trans
      (Λ₂.mapPath (fun t ↦ Ψ (Set.Icc.convexComb unitInterval.half 1 t))
        (hΨc.comp (Set.Icc.continuous_convexComb _ _)) (fun _ ↦ hΨ _)) (by simp [h]) :=
  ext fun t ↦ by
    simp only [mapPath_apply, trans_apply]
    split_ifs <;> congr 3 <;> ext <;> simp [unitInterval.coe_half] <;> ring

/-- The homotopy `(s, t) ↦ Ψ (s t) (Λ t)` from the path `Λ` moved by the single symplectomorphism
`Ψ 0` to the path `Λ` moved along `Ψ`. -/
private def mapPathHomotopy (Λ : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    (Λ.map (ω.equivOfMapEq (Ψ 0 : V →ₗ[ℝ] V) (hΨ 0))
      (ω.isSymplectomorphism_equivOfMapEq _ (hΨ 0))).Homotopy (Λ.mapPath Ψ hΨc hΨ) where
  toFun p := (Λ p.2).map (Ψ (p.1 * p.2) : V →ₗ[ℝ] V)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    exact ⟨L, hL, fun p ↦ (Ψ (p.1 * p.2)).comp (Φ p.2),
      Continuous.clm_comp (by fun_prop) (by fun_prop),
      fun p u v ↦ by simp only [ContinuousLinearMap.comp_apply, hΨ, hΦ],
      fun p ↦ by
        rw [h p.2]
        exact (Submodule.map_comp (Φ p.2 : V →ₗ[ℝ] V) (Ψ (p.1 * p.2) : V →ₗ[ℝ] V) L).symm⟩
  apply_zero' t := by simp
  apply_one' t := by simp

/-- The homotopy `(s, t) ↦ Ψ (s t) (Λ t)` at the parameters `p`. -/
private theorem mapPathHomotopy_apply (Λ : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V)
    (hΨc : Continuous Ψ) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) (p : I × I) :
    Λ.mapPathHomotopy Ψ hΨc hΨ p = (Λ p.2).map (Ψ (p.1 * p.2) : V →ₗ[ℝ] V) :=
  (rfl)

/-- **Changing the trivialization does not change the Robbin–Salamon index.** Moving two paths of
Lagrangian subspaces by the same continuous path `Ψ` of linear maps preserving `ω` does not change
their index: `μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')`. -/
@[simp]
theorem pairMaslovIndex_mapPath (Λ Λ' : ω.LagrangianPath) (Ψ : I → V →L[ℝ] V)
    (hΨc : Continuous Ψ) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    (Λ.mapPath Ψ hΨc hΨ).pairMaslovIndex (Λ'.mapPath Ψ hΨc hΨ) = Λ.pairMaslovIndex Λ' := by
  -- At the ends `t = 0` and `t = 1` both paths are moved by the same symplectic map `Ψ (s t)`,
  -- so the dimensions of the intersections do not depend on `s`.
  have hk (x : I) (s : I) :
      finrank ℝ (Λ.mapPathHomotopy Ψ hΨc hΨ (s, x) ⊓ Λ'.mapPathHomotopy Ψ hΨc hΨ (s, x) :
        Submodule ℝ V) = finrank ℝ (Λ x ⊓ Λ' x : Submodule ℝ V) := by
    rw [mapPathHomotopy_apply, mapPathHomotopy_apply,
      ← ω.coe_equivOfMapEq (Ψ (s * x) : V →ₗ[ℝ] V) (hΨ _),
      ← Submodule.map_inf _ (ω.equivOfMapEq _ (hΨ _)).injective, LinearEquiv.finrank_map_eq]
  rw [← pairMaslovIndex_eq_of_homotopy_of_finrank_eq (Λ.mapPathHomotopy Ψ hΨc hΨ)
    (Λ'.mapPathHomotopy Ψ hΨc hΨ) (hk 0) (hk 1), pairMaslovIndex_map]

/-- **Changing the trivialization, relative to a fixed Lagrangian subspace.** If every `Ψ t` maps
the Lagrangian subspace `L` onto itself, moving a path of Lagrangian subspaces `Λ` along `Ψ` does
not change its index relative to `L`: `μ(Ψ Λ, L) = μ(Λ, L)`. -/
theorem pairMaslovIndex_mapPath_const (Λ : ω.LagrangianPath) {L : Submodule ℝ V}
    (hL : ω.IsLagrangian L) (Ψ : I → V →L[ℝ] V) (hΨc : Continuous Ψ)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) (hΨL : ∀ t, L.map (Ψ t : V →ₗ[ℝ] V) = L) :
    (Λ.mapPath Ψ hΨc hΨ).pairMaslovIndex (const ω hL) = Λ.pairMaslovIndex (const ω hL) := by
  have h := pairMaslovIndex_mapPath Λ (const ω hL) Ψ hΨc hΨ
  rwa [mapPath_const hL Ψ hΨc hΨ hΨL] at h

/-! ### The loop law in `ℂⁿ` -/

section EuclideanSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The polar deformation of a loop of symplectic maps of `ℂⁿ`.** A loop `Φ` of real-linear maps
of `ℂⁿ` preserving `Im ⟪·, ·⟫`, based at the identity, is homotopic through such loops based at the
identity to a loop of unitary matrices `W`, acting by `v ↦ W t v`. -/
private theorem exists_homotopy_unitary
    (Φ : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1)
    (hΦ : ∀ t u v, imInnerSymplecticForm _ (Φ t u) (Φ t v) = imInnerSymplecticForm _ u v) :
    ∃ (W : Path (1 : unitaryGroup n ℂ) 1)
      (F : C(I × I, EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n)),
      (∀ p u v, imInnerSymplecticForm _ (F p u) (F p v) = imInnerSymplecticForm _ u v) ∧
      (∀ t, F (0, t) = Φ t) ∧ (∀ s, F (s, 0) = 1) ∧ (∀ s, F (s, 1) = 1) ∧
      ∀ t v, F (1, t) v = WithLp.toLp 2 ((W t : Matrix n n ℂ) *ᵥ WithLp.ofLp v) := by
  -- The symplectic matrices `P t` of `Φ t` form a loop based at the identity, and the polar
  -- deformation contracts it to the loop of its orthogonal polar factors.
  obtain ⟨P, hP⟩ := exists_continuous_realCoordLin_eq Φ.continuous hΦ
  have hP₀ : P 0 = 1 :=
    Subtype.ext (Units.ext (realCoordLin_inj.1 (by simp [hP, Module.End.one_eq_id])))
  have hP₁ : P 1 = 1 :=
    Subtype.ext (Units.ext (realCoordLin_inj.1 (by simp [hP, Module.End.one_eq_id])))
  let D := GLSymplectic.polarHomotopy (n := n)
  let e := unitaryGroupEquivSymplecticInfOrthogonal (n := n)
  refine ⟨⟨⟨fun t ↦ e.symm (GLSymplectic.polarUnitary (P t)),
      e.symm.continuous.comp (GLSymplectic.continuous_polarUnitary.comp P.continuous)⟩,
      by simp [hP₀], by simp [hP₁]⟩,
    ⟨fun p ↦ GLSymplectic.realCoordCLM (D (p.1, P p.2)),
      GLSymplectic.continuous_realCoordCLM.comp
        (D.continuous.comp (continuous_fst.prodMk (P.continuous.comp continuous_snd)))⟩,
    fun p ↦ GLSymplectic.imInnerSymplecticForm_realCoordCLM_realCoordCLM _, fun t ↦ ?_,
    fun s ↦ by simp [D, hP₀], fun s ↦ by simp [D, hP₁], fun t v ↦ ?_⟩
  · ext v
    simp [D, hP]
  · -- At the end of the deformation, `P t` is the realification of a unitary matrix.
    have hD : D (1, P t) = GLSymplectic.ofUnitary (e.symm (GLSymplectic.polarUnitary (P t))) := by
      rw [ContinuousMap.Homotopy.apply_one, GLSymplectic.ofUnitary_apply]
      simp [e]
    simp only [ContinuousMap.coe_mk, hD, GLSymplectic.realCoordCLM_apply,
      GLSymplectic.coe_ofUnitary, realCoordLin_realify, Path.coe_mk_mk]

/-- Moving the first path of Lagrangian subspaces of `ℂⁿ` by a loop of unitary matrices based at
the identity adds twice the winding number of its determinant to the Robbin–Salamon index. -/
private theorem pairMaslovIndex_mapPath_left_of_unitary
    (Λ Λ' : (imInnerSymplecticForm (EuclideanSpace ℂ n)).LagrangianPath)
    {g : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1}
    (hg : ∀ t u v, imInnerSymplecticForm _ (g t u) (g t v) = imInnerSymplecticForm _ u v)
    {W : Path (1 : unitaryGroup n ℂ) 1}
    (hgW : ∀ t v, g t v = WithLp.toLp 2 ((W t : Matrix n n ℂ) *ᵥ WithLp.ofLp v)) :
    (Λ.mapPath g g.continuous hg).pairMaslovIndex Λ' =
      Λ.pairMaslovIndex Λ' + 2 * Circle.degree (W.map UnitaryGroup.continuous_detCircle) := by
  -- In unitary frames `γ`, `δ` of `Λ`, `Λ'`, the moved path has the frames `W γ`.
  obtain ⟨_, _, γ, hγ⟩ := Λ.exists_path_realImage_eq _ (IsSymplectomorphism.refl _)
  obtain ⟨_, _, δ, hδ⟩ := Λ'.exists_path_realImage_eq _ (IsSymplectomorphism.refl _)
  have hWγ (t : I) : ((W.mul γ t : unitaryGroup n ℂ) : Matrix n n ℂ).realImage =
      (Λ.mapPath g g.continuous hg t).map (LinearEquiv.refl ℝ (EuclideanSpace ℂ n) :
        EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n) := by
    have hlin : realCoordLin (W t : Matrix n n ℂ).realify = (g t : _ →ₗ[ℝ] _) := by
      ext v
      rw [realCoordLin_realify, ContinuousLinearMap.coe_coe, hgW]
    rw [Path.mul_apply, UnitaryGroup.mul_val, ← realCoordMul_realify, realImage_realCoordMul,
      hlin, hγ, mapPath_apply]
    simp
  rw [(Λ.mapPath g g.continuous hg).pairMaslovIndex_eq Λ' _ (IsSymplectomorphism.refl _) _ δ hWγ hδ,
    UnitaryGroup.pairMaslovIndex_mul_left,
    Λ.pairMaslovIndex_eq Λ' _ (IsSymplectomorphism.refl _) γ δ hγ hδ]

omit [DecidableEq n] in
/-- **The loop law in `ℂⁿ`.** -/
private theorem pairMaslovIndex_mapPath_left_euclideanSpace
    (Λ Λ' : (imInnerSymplecticForm (EuclideanSpace ℂ n)).LagrangianPath)
    (Φ : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1)
    (hΦ : ∀ t u v, imInnerSymplecticForm _ (Φ t u) (Φ t v) = imInnerSymplecticForm _ u v) :
    (Λ.mapPath Φ Φ.continuous hΦ).pairMaslovIndex Λ' =
      Λ.pairMaslovIndex Λ' - 2 * (imInnerSymplecticForm _).maslovIndex Φ hΦ := by
  classical
  -- Deform `Φ` to a loop `g` of unitary matrices `W t`; neither side changes along the way.
  obtain ⟨W, F, hF, hF₀, hF0, hF1, hFW⟩ := exists_homotopy_unitary Φ hΦ
  let g : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1 :=
    ⟨⟨fun t ↦ F (1, t), by fun_prop⟩, hF0 1, hF1 1⟩
  have hgF (t : I) : g t = F (1, t) := rfl
  have hg (t : I) : ∀ u v, imInnerSymplecticForm _ (g t u) (g t v) =
      imInnerSymplecticForm _ u v :=
    hF (1, t)
  have hμ : (imInnerSymplecticForm _).maslovIndex Φ hΦ =
      (imInnerSymplecticForm _).maslovIndex g hg :=
    (imInnerSymplecticForm _).maslovIndex_eq_of_homotopy Φ g F hF hF₀ (fun _ ↦ rfl)
      fun s ↦ (hF0 s).trans (hF1 s).symm
  -- The deformation is a homotopy of the first path relative to its endpoints.
  have hpair : (Λ.mapPath Φ Φ.continuous hΦ).pairMaslovIndex Λ' =
      (Λ.mapPath g g.continuous hg).pairMaslovIndex Λ' :=
    pairMaslovIndex_eq_of_homotopy_rel
      (Λ.mapHomotopy F hF (fun t ↦ by rw [hF₀, mapPath_apply])
        fun t ↦ by rw [mapPath_apply, hgF]) (Homotopy.refl Λ')
      (fun s ↦ by simp [mapHomotopy_apply, hF0]) (fun s ↦ by simp [mapHomotopy_apply, hF1])
      (fun s ↦ Homotopy.refl_apply (Λ₀ := Λ') (s, 0))
      fun s ↦ Homotopy.refl_apply (Λ₀ := Λ') (s, 1)
  rw [hpair, pairMaslovIndex_mapPath_left_of_unitary Λ Λ' hg (W := W) hFW, hμ,
    maslovIndex_imInnerSymplecticForm_eq_neg_degree g hg (W := W) hFW]
  push_cast
  ring

end EuclideanSpace

/-- **The loop law.** Moving the first of two paths of Lagrangian subspaces by a loop `Φ` of linear
maps preserving `ω`, based at the identity, changes the Robbin–Salamon index by twice the Maslov
index of the loop: `μ(Φ Λ, Λ') = μ(Λ, Λ') - 2 μ(Φ)`. -/
theorem pairMaslovIndex_mapPath_left (Λ Λ' : ω.LagrangianPath) (Φ : Path (1 : V →L[ℝ] V) 1)
    (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) :
    (Λ.mapPath Φ Φ.continuous hΦ).pairMaslovIndex Λ' =
      Λ.pairMaslovIndex Λ' - 2 * ω.maslovIndex Φ hΦ := by
  -- Read everything in Darboux coordinates `e : V ≃ ℂᵐ`, where `Φ` becomes `e ∘ Φ ∘ e⁻¹`.
  obtain ⟨m, e₀, he₀⟩ := exists_isSymplectomorphism_euclideanSpace ω
  let e := e₀.toContinuousLinearEquiv
  have he : IsSymplectomorphism ω (imInnerSymplecticForm _) e.toLinearEquiv := he₀
  let Φ' := Φ.map (f := fun C : V →L[ℝ] V ↦
    (e : V →L[ℝ] EuclideanSpace ℂ (Fin m)) ∘L C ∘L (e.symm : EuclideanSpace ℂ (Fin m) →L[ℝ] V))
    (by fun_prop)
  have hΦ' := apply_path_map_conj_apply ω e he hΦ
  have h1 : (e : V →L[ℝ] EuclideanSpace ℂ (Fin m)) ∘L 1 ∘L
      (e.symm : EuclideanSpace ℂ (Fin m) →L[ℝ] V) = 1 := by
    ext v
    simp
  let Φ₁ : Path (1 : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)) 1 :=
    Φ'.cast h1.symm h1.symm
  have hΦ₁ : ∀ t u v, imInnerSymplecticForm _ (Φ₁ t u) (Φ₁ t v) = imInnerSymplecticForm _ u v :=
    hΦ'
  have hΛ : (Λ.mapPath Φ Φ.continuous hΦ).map e.toLinearEquiv he =
      (Λ.map e.toLinearEquiv he).mapPath Φ₁ Φ₁.continuous hΦ₁ :=
    (map_mapPath Λ Φ Φ.continuous hΦ e he).trans (ext fun _ ↦ rfl)
  rw [← pairMaslovIndex_map (Λ.mapPath Φ Φ.continuous hΦ) Λ' e.toLinearEquiv he, hΛ,
    ← pairMaslovIndex_map Λ Λ' e.toLinearEquiv he, ← ω.maslovIndex_map_conj e he Φ hΦ,
    (imInnerSymplecticForm _).maslovIndex_congr Φ' Φ₁ hΦ' fun _ ↦ rfl]
  exact pairMaslovIndex_mapPath_left_euclideanSpace (Λ.map e.toLinearEquiv he)
    (Λ'.map e.toLinearEquiv he) Φ₁ hΦ₁

/-- **The loop law, at any base point.** Moving the first of two paths of Lagrangian subspaces by a
loop `Φ` of linear maps preserving `ω` based at `A`, and the second by the linear
symplectomorphism `A`, changes the Robbin–Salamon index by twice the Maslov index of the loop:
`μ(Φ Λ, A Λ') = μ(Λ, Λ') - 2 μ(Φ)`. -/
theorem pairMaslovIndex_mapPath_map (Λ Λ' : ω.LagrangianPath) {A : V →L[ℝ] V}
    (Φ : Path A A) (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) :
    (Λ.mapPath Φ Φ.continuous hΦ).pairMaslovIndex
        (Λ'.map (ω.equivOfMapEq A (by simpa using hΦ 0))
          (ω.isSymplectomorphism_equivOfMapEq _ (by simpa using hΦ 0))) =
      Λ.pairMaslovIndex Λ' - 2 * ω.maslovIndex Φ hΦ := by
  -- Write `Φ = A ∘ (A⁻¹ ∘ Φ)`, where `A⁻¹ ∘ Φ` is a loop based at the identity.
  have hA₀ : ∀ u v, ω (A u) (A v) = ω u v := by simpa using hΦ 0
  let a := ω.equivOfMapEq A hA₀
  have ha := ω.isSymplectomorphism_equivOfMapEq _ hA₀
  let B : V →L[ℝ] V := a.symm.toContinuousLinearEquiv
  have hBA : B * A = 1 := by
    ext v
    simpa [B, a] using a.symm_apply_apply v
  have hB : ∀ t u v, ω (Path.refl B t u) (Path.refl B t v) = ω u v := fun _ ↦ ha.symm.apply
  let Ψ : Path (1 : V →L[ℝ] V) 1 := ((Path.refl B).mul Φ).cast hBA.symm hBA.symm
  have hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v := ω.apply_path_mul_apply hB hΦ
  have hAB : A * B = 1 := by
    ext v
    have h := (ω.equivOfMapEq A hA₀).apply_symm_apply v
    rw [ω.equivOfMapEq_apply] at h
    simpa [B, a] using h
  -- `Φ t = A ∘ Ψ t`, so moving by `Φ` is moving by `Ψ` and then by the constant `A`.
  have hΛ : Λ.mapPath Φ Φ.continuous hΦ = (Λ.mapPath Ψ Ψ.continuous hΨ).map a ha := by
    rw [← mapPath_fun_const _ A hA₀, mapPath_mapPath]
    refine ext fun t ↦ ?_
    rw [mapPath_apply, mapPath_apply, Path.cast_coe, Path.mul_apply, Path.refl_apply,
      ← mul_assoc, hAB, one_mul]
  have hμ : ω.maslovIndex Ψ hΨ = ω.maslovIndex Φ hΦ := by
    rw [ω.maslovIndex_congr Ψ ((Path.refl B).mul Φ) hΨ fun _ ↦ rfl,
      ω.maslovIndex_mul (Path.refl B) Φ hB hΦ, ω.maslovIndex_refl B hB, zero_add]
  rw [hΛ, pairMaslovIndex_map, pairMaslovIndex_mapPath_left, hμ]

end LagrangianPath

end TauCeti.SymplecticForm
