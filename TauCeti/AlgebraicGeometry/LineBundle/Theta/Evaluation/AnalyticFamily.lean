/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Isomorphism

/-!
# Theta evaluation along an analytic family

Let `θ` be theta coordinates of type `D`, without common zero, for sections `s i` of a line bundle
`M` on a scheme `X`, along a family `φ` of complex points of `X` parametrized by `V` that is
analytic everywhere and periodic under the subgroup `L` of `V`. The theta evaluation
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval`) of a global section `t` of `M` is the
quotient of `t` by the coordinate sections, times `θ`.

Along such a family the theta evaluation of *every* section is a theta function of type `D`: near
a point where `θ_i ≠ 0` it is `θ_i` times a quotient of homogeneous coordinates along an analytic
family, and at `z + l` and `z` the evaluations are coordinates of the same point.

Let `g` be an endomorphism of `X` that moves the point `φ z` to the point `φ (z + a)`, for
instance the translation by the image of `a` on a group scheme with a uniformization, and let `Λ`
be a lift of `g` to the sections of `M`. Then, over a full lattice `L`, the vector `a` lies in
the dual `L^⊥` of `L` for the Riemann form of `D`, and the theta evaluation carries `Λ` to a
multiple of the twisted translation `T_a` (`TauCeti.AppellHumbertData.twistedTranslate`): the theta
evaluations of the sections `Λ (s i)` and the twisted translates of the `θ_i` are two systems of
theta coordinates along `φ` for the same sections, of types `D` and `D` twisted by the character
`exp (2πi E (a, ·))`.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_mem_thetaSpace_of_isAnalyticFamilyAt`:
  along an analytic periodic family, with theta coordinates without common zero, the theta
  evaluation of every section of a line bundle is a theta function of type `D`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_thetaEval_eq_smul_twistedTranslate`: for a
  lift `Λ` of an endomorphism that moves `φ z` to `φ (z + a)`, over a full lattice, `a` lies in
  `L^⊥` and `h.thetaEval (Λ t) = c • D.twistedTranslate a (h.thetaEval t)` for all sections `t`,
  with one constant `c ≠ 0`.

## References

* D. Mumford, *Abelian Varieties*, §23, for the lifts of translations to the sections of a line
  bundle and their action on theta functions.
* Compare `New.Variety.exists_theta_evaluation` (`Lib/Shimura/ArcExtension`, in the folder `grh`
  of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for the theta evaluation of lifts of
  translations.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {φ : V → Points (R := ℂ) f} {M : X.Modules} [SheafOfModules.isInvertible X M] {ι : Type*}
  {s : ι → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}

/-- **Theta evaluations along an analytic family are theta functions.** Let `φ` be a family of
complex points, analytic everywhere and periodic under `L`, and `θ` theta coordinates of type `D`
along `φ`, without common zero, for sections of a line bundle `M`. Then the theta evaluation of
every global section of `M` is a theta function of type `D`. -/
theorem thetaEval_mem_thetaSpace_of_isAnalyticFamilyAt (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (t : Γ(M, ⊤)) : h.thetaEval t ∈ D.thetaSpace := by
  obtain ⟨u, -, hu⟩ := exists_sumElim_of_iso hφ hL (Iso.refl M) h hθ
    fun z ↦ h.isHomogeneousCoordinates_thetaEval z fun _ : Unit ↦ t
  convert hu.mem_thetaSpace (.inr ()) using 1
  funext z
  -- the unit between the two joint coordinate vectors at `z` is `1`, as some `θ z i` is nonzero
  obtain ⟨i, hi⟩ := hθ z
  obtain ⟨c, hc⟩ := (h.isHomogeneousCoordinates_thetaEval z
    (Sum.elim s fun _ : Unit ↦ t)).exists_units_eq_mul (hu.isHomogeneousCoordinates z)
  have hc' (j : ι ⊕ Unit) := congrArg (Scheme.ΓSpecIso (.of ℂ)).hom (hc j)
  simp only [map_mul, Iso.inv_hom_id_apply] at hc'
  have h1 : (Scheme.ΓSpecIso (.of ℂ)).hom c = 1 := by
    simpa [hi] using hc' (.inl i)
  simpa [h1] using (hc' (.inr ())).symm

/-- **Lifts of translations become multiples of twisted translations.** Let `L` be a full lattice
in a finite-dimensional space `V`, `φ` a family of complex points, analytic everywhere and
periodic under `L`, and `θ` theta coordinates of type `D` along `φ`, without common zero, for
sections of a line bundle `M`. Let `g` be an endomorphism of the scheme that maps the point `φ z`
to the point `φ (z + a)` for all `z`, and `Λ` a lift of `g` to the sections of `M`. Then `a` lies
in the dual `L^⊥` of `L` for the Riemann form of `D`, and for one constant `c ≠ 0` the theta
evaluation of `Λ t` is `c` times the twisted translate by `a` of the theta evaluation of `t`, for
every section `t`. -/
theorem exists_thetaEval_eq_smul_twistedTranslate [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] (hφ : ∀ z, IsAnalyticFamilyAt φ z) (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    {g : X ⟶ X} {Λ : Γ(M, ⊤) → Γ(M, ⊤)} (hΛ : g.IsSectionLift M M Λ) {a : V}
    (hg : ∀ z, (φ z).val ≫ g = (φ (z + a)).val) :
    a ∈ D.riemannForm.dualSubmodule L ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ t, h.thetaEval (Λ t) = c • D.twistedTranslate a (h.thetaEval t) := by
  obtain ⟨c, -, hc⟩ := exists_thetaEval_apply_eq_mul hΛ h h (· + a) hg
  -- the twisted translates of the `θ_i` and the theta evaluations of the `Λ (s i)` are two
  -- systems of theta coordinates along `φ` for the sections `Λ (s i)`
  have h₁ := comp_isSectionLift hΛ (by simpa only [← hg] using h.twistedTranslate a)
  have h₂ := h.hasThetaCoordinates_thetaEval (t := Λ ∘ s) fun i ↦
    thetaEval_mem_thetaSpace_of_isAnalyticFamilyAt hφ hL h hθ (Λ (s i))
  obtain ⟨-, hχ, c₀, hc₀, hcf⟩ := h₁.exists_ne_zero_forall_eq_mul_exp_mul h₂
    fun z ↦ (hθ (z + a)).imp fun i hi ↦ by simpa using hi
  have hcz (z : V) : c z = c₀ * Complex.exp (-(D.form a z + D.form a a / 2)) := by
    obtain ⟨i, hi⟩ := hθ (z + a)
    have h1 := hcf z i
    simp only [Function.comp_apply, hc, thetaEval_section, AppellHumbertData.form_add_ofAddChar,
      sub_self, zero_div, Complex.exp_zero, mul_one, AppellHumbertData.twistedTranslate_apply,
      ← mul_assoc] at h1
    exact mul_right_cancel₀ hi h1
  refine ⟨D.riemannChar_eq_one_iff.1 ?_, c₀, hc₀, fun t ↦ funext fun z ↦ ?_⟩
  · simp only [AppellHumbertData.semichar_add, AppellHumbertData.semichar_ofAddChar] at hχ
    exact DFunLike.coe_injective (mul_eq_left.1 hχ)
  · rw [hc, hcz]
    simp [mul_assoc]

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
