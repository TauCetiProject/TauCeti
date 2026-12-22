/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Coordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.HomogeneousCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Theta coordinates of isomorphic line bundles

Let `N` be a line bundle on a scheme `X` and `M` a sheaf of modules isomorphic to `N`, with
families of global sections `s i` of `N` and `t j` of `M`, and let `φ` be a family of complex
points of `X` parametrized by `V`, analytic everywhere and periodic under a subgroup `L` of `V`.
Suppose that `N` has theta coordinates `θ` of type `D` along `φ` for the sections `s`, without
common zero, and that the vectors `θ' z` are homogeneous coordinates of the points `φ z` for the
sections `t` of `M`.

At each `z`, the two coordinate vectors fit together under the isomorphism `e : M ≅ N` after
`θ' z` is multiplied by a scalar `u z ≠ 0`. Each quotient `u * θ'_j / θ_i` is analytic where
`θ_i ≠ 0`, as a quotient of homogeneous coordinates along an analytic family; since the `θ_i`
have no common zero, `u * θ'_j` is differentiable everywhere. As `φ` is periodic, the joint
coordinates at `z + l` and at `z` differ by one factor, which is `D.factor l z`. So the
functions `u * θ'_j` are theta functions of type `D`: the type of theta coordinates passes to
isomorphic sheaves. If the `θ'_j` are themselves theta coordinates of a type `D'`, without common
zero, then `θ'` and `u * θ'` are two systems of theta coordinates of `M` for the same sections,
of types `D'` and `D`. Comparing them shows that `u` is a theta function of type `D - D'` and,
over a full lattice in a finite-dimensional complex space, that `D` and `D'` have the same
Riemann form and the same semicharacter and that `u z = c * exp ((D.form z z - D'.form z z) / 2)`
for a constant `c ≠ 0`.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_sumElim_of_iso`: for some function `u`
  without zeros, `θ` and `u * θ'` together are theta coordinates of type `D` for the sections
  `s i` and `e (t j)` of `N`. In particular `u * θ'` are theta coordinates of type `D` for the
  sections `t j` of `M`, by `CategoryTheory.Iso.hasThetaCoordinates_hom_app_iff`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_mem_thetaSpace_sub_sumElim_of_iso`: if the
  `θ'_j` are theta coordinates of type `D'` without common zero, the same holds for some theta
  function `u` of type `D - D'` without zeros.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_sumElim_exp_of_iso`: over a full
  lattice in a finite-dimensional complex space, if the `θ'_j` are theta coordinates of type `D'`
  without common zero, `D` and `D'` have the same Riemann form and the same semicharacter, and
  `θ` and `c * exp ((D.form z z - D'.form z z) / 2) * θ'` together are theta coordinates of
  type `D` for the sections `s i` and `e (t j)`, for some constant `c ≠ 0`.

## References

* D. Mumford, *Abelian Varieties*, §§1–3.
* Compare `New.HasThetaCoords.riemannForm_eq_of_isFrame`
  (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for the comparison of the theta coordinates
  of two isomorphic line bundles.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open SchemePointTopology

namespace HasThetaCoordinates

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {φ : V → Points (R := ℂ) f} {M N : X.Modules} {ι κ : Type*} {s : ι → Γ(N, ⊤)}
  {t : κ → Γ(M, ⊤)} {D D' : AppellHumbertData L} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}

/-- **Theta coordinates of isomorphic line bundles fit together.** Let `e : M ≅ N` be an
isomorphism onto a line bundle `N`, and let `φ` be a family of complex points, analytic
everywhere and periodic under `L`. If `θ` are theta coordinates of type `D` for sections `s i` of
`N`, without common zero, and the vectors `θ' z` are homogeneous coordinates of the points `φ z`
for sections `t j` of `M`, then for some function `u` without zeros the functions `θ_i` and
`u * θ'_j` together are theta coordinates of type `D` for the sections `s i` and `e (t j)` of
`N`. -/
theorem exists_sumElim_of_iso [SheafOfModules.isInvertible X N]
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) (hL : ∀ (l : L) (z : V), φ (z + l) = φ z) (e : M ≅ N)
    (h : HasThetaCoordinates N s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (h' : ∀ z, (φ z).val.IsHomogeneousCoordinates M t fun j ↦
      (Scheme.ΓSpecIso (.of ℂ)).inv (θ' z j)) :
    ∃ u : V → ℂ, (∀ z, u z ≠ 0) ∧
      HasThetaCoordinates N (Sum.elim s fun j ↦ e.hom.app ⊤ (t j)) (fun z ↦ (φ z).val) D
        fun z ↦ Sum.elim (θ z) fun j ↦ u z * θ' z j := by
  -- at each `z`, a unit fits the two coordinate vectors together
  choose U hU using fun z ↦ (h.isHomogeneousCoordinates z).exists_units_sumElim
    ((Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff e).2 (h' z))
  have hW (z : V) : (φ z).val.IsHomogeneousCoordinates N (Sum.elim s fun j ↦ e.hom.app ⊤ (t j))
      fun k ↦ (Scheme.ΓSpecIso (.of ℂ)).inv
        (Sum.elim (θ z) (fun j ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (U z) * θ' z j) k) := by
    convert hU z using 1
    funext k
    rcases k with i | j <;> simp
  refine ⟨fun z ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (U z),
    fun z ↦ ((U z).isUnit.map (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero, fun k ↦ ?_, hW⟩
  rcases k with i | j
  · exact h.mem_thetaSpace i
  refine D.mem_thetaSpace_iff.2 ⟨fun z ↦ ?_, fun l z ↦ ?_⟩
  · -- near `z`, the function is `θ_i` times a quotient of homogeneous coordinates
    obtain ⟨i, hi⟩ := hθ z
    have hq := (hφ z).analyticAt_div_of_isHomogeneousCoordinates hW (i := .inl i) hi (.inr j)
    refine DifferentiableAt.congr_of_eventuallyEq
      (DifferentiableAt.mul hq.differentiableAt (h.differentiable i z)) ?_
    filter_upwards [(h.differentiable i).continuous.continuousAt.eventually_ne hi] with w hw
    simp [div_mul_cancel₀ _ hw]
  · -- the coordinates at `z + l` and at `z` are coordinates of the same point
    obtain ⟨i, hi⟩ := hθ z
    obtain ⟨c, hc⟩ := (hW z).exists_units_eq_mul (by simpa only [hL l z] using hW (z + l))
    have hc' (k : ι ⊕ κ) := congrArg (Scheme.ΓSpecIso (.of ℂ)).hom (hc k)
    simp only [map_mul, Iso.inv_hom_id_apply] at hc'
    have hcD : (Scheme.ΓSpecIso (.of ℂ)).hom c = D.factor l z :=
      mul_right_cancel₀ hi ((hc' (.inl i)).symm.trans (h.apply_add l z i))
    simpa only [Sum.elim_inr, hcD] using hc' (.inr j)

/-- **The factor between theta coordinates of isomorphic line bundles is a theta function.** Let
`e : M ≅ N` be an isomorphism onto a line bundle `N`, and let `φ` be a family of complex points,
analytic everywhere and periodic under `L`. If `θ` are theta coordinates of type `D` for sections
`s i` of `N` and `θ'` are theta coordinates of type `D'` for sections `t j` of `M`, both without
common zero, then for some theta function `u` of type `D - D'` without zeros the functions `θ_i`
and `u * θ'_j` together are theta coordinates of type `D` for the sections `s i` and `e (t j)`
of `N`. -/
theorem exists_mem_thetaSpace_sub_sumElim_of_iso [SheafOfModules.isInvertible X N]
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) (hL : ∀ (l : L) (z : V), φ (z + l) = φ z) (e : M ≅ N)
    (h : HasThetaCoordinates N s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (h' : HasThetaCoordinates M t (fun z ↦ (φ z).val) D' θ') (hθ' : ∀ z, ∃ j, θ' z j ≠ 0) :
    ∃ u ∈ (D - D').thetaSpace, (∀ z, u z ≠ 0) ∧
      HasThetaCoordinates N (Sum.elim s fun j ↦ e.hom.app ⊤ (t j)) (fun z ↦ (φ z).val) D
        fun z ↦ Sum.elim (θ z) fun j ↦ u z * θ' z j := by
  obtain ⟨u, hu0, hu⟩ := exists_sumElim_of_iso hφ hL e h hθ h'.isHomogeneousCoordinates
  obtain ⟨u', hu', huu'⟩ := h'.exists_mem_thetaSpace_sub_forall_eq_mul
    (e.hasThetaCoordinates_hom_app_iff.1 (hu.comp_sections Sum.inr)) hθ'
  have huu : u' = u := funext fun z ↦ by
    obtain ⟨j, hj⟩ := hθ' z
    exact (mul_right_cancel₀ hj (huu' z j)).symm
  exact ⟨u, huu ▸ hu', hu0, hu⟩

/-- **Theta coordinates of isomorphic line bundles have the same Riemann form and
semicharacter.** Let `L` be a full lattice in a finite-dimensional space `V`, `e : M ≅ N` an
isomorphism onto a line bundle `N`, and `φ` a family of complex points, analytic everywhere and
periodic under `L`. If `θ` are theta coordinates of type `D` for sections `s i` of `N` and `θ'`
are theta coordinates of type `D'` for sections `t j` of `M`, both without common zero, then `D`
and `D'` have the same Riemann form and the same semicharacter, and for some constant `c ≠ 0` the
functions `θ_i` and `c * exp ((D.form z z - D'.form z z) / 2) * θ'_j` together are theta
coordinates of type `D` for the sections `s i` and `e (t j)` of `N`. -/
theorem exists_ne_zero_sumElim_exp_of_iso [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] [SheafOfModules.isInvertible X N]
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) (hL : ∀ (l : L) (z : V), φ (z + l) = φ z) (e : M ≅ N)
    (h : HasThetaCoordinates N s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (h' : HasThetaCoordinates M t (fun z ↦ (φ z).val) D' θ') (hθ' : ∀ z, ∃ j, θ' z j ≠ 0) :
    D.riemannForm = D'.riemannForm ∧ D.semichar = D'.semichar ∧ ∃ c : ℂ, c ≠ 0 ∧
      HasThetaCoordinates N (Sum.elim s fun j ↦ e.hom.app ⊤ (t j)) (fun z ↦ (φ z).val) D
        fun z ↦ Sum.elim (θ z) fun j ↦
          c * Complex.exp ((D.form z z - D'.form z z) / 2) * θ' z j := by
  obtain ⟨u, hu, hu0, hjoint⟩ :=
    exists_mem_thetaSpace_sub_sumElim_of_iso hφ hL e h hθ h' hθ'
  obtain ⟨hE, hχ, hexp⟩ := AppellHumbertData.eq_exp_mul_of_mem_thetaSpace_sub hu hu0
  have hfun : (fun z ↦ Sum.elim (θ z) fun j ↦ u z * θ' z j) =
      fun z ↦ Sum.elim (θ z) fun j ↦
        u 0 * Complex.exp ((D.form z z - D'.form z z) / 2) * θ' z j := by
    funext z k
    rcases k with i | j
    · rfl
    · rw [Sum.elim_inr, Sum.elim_inr, hexp z, mul_comm (Complex.exp _)]
  exact ⟨hE.symm, hχ.symm, u 0, hu0 0, hfun ▸ hjoint⟩

end HasThetaCoordinates

end TauCeti.AlgebraicGeometry
