/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex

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

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath.mapPath`: the path `t ↦ Ψ t (Λ t)` of Lagrangian
  subspaces, for a continuous path `Ψ` of linear maps preserving `ω`, with its compatibility with
  `map` (`mapPath_fun_const`), `symm` (`symm_mapPath`), `subpath` (`subpath_mapPath`) and `trans`
  (`mapPath_trans`).
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath`: the change of trivialization
  law `μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_const`: the same law for the
  index relative to a Lagrangian subspace fixed by every `Ψ t`.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the naturality and homotopy axioms for pairs of Lagrangian paths).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications **52**, 2012, Appendix C.3 (the boundary Maslov index of a bundle pair
  does not depend on the trivialization).
-/

public section

noncomputable section

open Module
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

variable [FiniteDimensional ℝ V]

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

end LagrangianPath

end TauCeti.SymplecticForm
