/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.Cusp.Monodromy

/-!
# Bounded unitary weight-zero forms

For a finite-index subgroup of `SL(2, ℤ)`, a holomorphic weight-zero vector-valued modular
function in a finite-dimensional complex inner product space, with unitary multiplier and bounded
at every cusp, is constant and its value is multiplier-invariant.
-/

namespace TauCeti.VectorValuedModularForm

open _root_.UpperHalfPlane _root_.Subgroup _root_.Subgroup.CompactifiedQuotient
open TauCeti.Subgroup.CuspDatum
open scoped Manifold InnerProductSpace MatrixGroups ContDiff

public noncomputable section

/-- For a finite-index subgroup of `SL(2, ℤ)`, a holomorphic weight-zero vector-valued modular
function in a finite-dimensional complex inner product space, with unitary multiplier and bounded
at every cusp, is constant and its value is multiplier-invariant. -/
theorem exists_eq_const_of_bounded_unitary
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    {G : Subgroup SL(2, ℤ)} [G.FiniteIndex]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : UpperHalfPlane → V)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (haut : ∀ γ : G, ∀ τ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ τ in atImInfty, ‖F (g • τ)‖ ≤ C) :
    ∃ v : V, (∀ τ, F τ = v) ∧ ∀ γ : G, ρ γ v = v := by
  suffices hconst : ∃ v : V, ∀ τ, F τ = v by
    obtain ⟨v, hv⟩ := hconst
    refine ⟨v, hv, fun γ ↦ ?_⟩
    calc
      ρ γ v = ρ γ (F UpperHalfPlane.I) := by rw [hv]
      _ = F ((γ : SL(2, ℤ)) • UpperHalfPlane.I) := (haut γ _).symm
      _ = v := hv _
  let f : UpperHalfPlane → ℝ := fun z => ‖F z‖
  have hinv : ∀ g : G.map sl2zToPSL2R, ∀ z, f (g • z) = f z := fun g z ↦
    G.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff.2 (fun γ hγ τ ↦
      (congrArg norm (haut ⟨γ, hγ⟩ τ)).trans ((ρ ⟨γ, hγ⟩).norm_map (F τ))) g g.property z
  have hcont : Continuous f := continuous_norm.comp hol.continuous
  have hcusp := fun C =>
    TauCeti.UpperHalfPlane.exists_cuspDatum_tendsto_inv_smul_and_norm ρ F hol haut hbdd C
  choose D v hDC hv hnorm using hcusp
  obtain ⟨fbar, hfbar, hinterior, hcuspval⟩ :=
    exists_continuous_extension_of_tendsto_cusp (G.map sl2zToPSL2R) f hinv hcont (fun C => ‖v C‖)
      (fun C => ⟨D C, hDC C, hnorm C⟩)
  rcases exists_forall_ge_ofQuotient_or_ofCusp fbar hfbar with
    hInterior | hCusp
  · obtain ⟨q, hq⟩ := hInterior
    obtain ⟨τ₀, rfl⟩ := Quotient.exists_rep q
    have hmax : ∀ τ, ‖F τ‖ ≤ ‖F τ₀‖ := fun τ ↦
      (hinterior τ).symm.trans_le ((hq _).trans_eq (hinterior τ₀))
    have : InnerProductSpaceable V := InnerProductSpace.toInnerProductSpaceable (𝕜 := ℂ)
    have hconst : ∀ τ, F τ = F τ₀ := fun τ ↦
      hol.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm (U := Set.univ)
        isPreconnected_univ isOpen_univ (Set.mem_univ τ₀) (fun τ _ ↦ hmax τ) (Set.mem_univ τ)
    exact ⟨F τ₀, hconst⟩
  · obtain ⟨C, hC⟩ := hCusp
    let H : UpperHalfPlane → V := fun z => F ((D C).scaling⁻¹ • z)
    have hHhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H :=
      TauCeti.Subgroup.CuspDatum.mdifferentiable_inv_smul (D C) F hol
    obtain ⟨γ, hγ⟩ := sl2zToPSL2R.subgroupMap_surjective G (D C).generator
    have hγval := congrArg Subtype.val hγ
    have hHconst := TauCeti.UpperHalfPlane.eq_const_of_cusp_limit_max (ρ γ)
      (D C).width_pos.ne' H
      (TauCeti.Subgroup.CuspDatum.apply_inv_smul_width_vadd
        (D C) γ hγval (fun γ ↦ ρ γ) F (haut γ))
      hHhol (v C) (hv C)
      fun z ↦ (hinterior _).symm.trans_le ((hC _).trans_eq (hcuspval C))
    refine ⟨v C, fun τ ↦ ?_⟩
    simpa only [H, inv_smul_smul] using hHconst ((D C).scaling • τ)

end

end TauCeti.VectorValuedModularForm
