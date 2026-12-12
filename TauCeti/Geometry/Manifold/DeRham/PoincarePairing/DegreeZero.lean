/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective

/-!
# The Poincaré pairing in degree zero

On an oriented boundaryless manifold `M` of dimension `l`, the Poincaré pairing in degrees
`(0, l)` pairs a locally constant function `f`, a class of `H⁰_dR(M)`, with a compactly supported
top-degree class `[ψ]`, giving `∫_M f ψ`. For the constant function `1` this is integration
(`TauCeti.poincarePairing_const_mk`). Hence on a preconnected manifold, where every class of
`H⁰_dR(M)` is a constant, the pairing is injective
(`TauCeti.injective_poincarePairing_zero`), and on a connected manifold, where both `H⁰_dR(M)`
and `H^l_c(M)` are lines, it is bijective (`TauCeti.bijective_poincarePairing_zero`). This is
Poincaré duality in degree zero, the degree in which the de Rham and compactly supported
cohomologies of a convex open set are not zero.

## Main results

* `TauCeti.poincarePairing_const_mk`: the pairing of the constant class `r` with the class of a
  compactly supported top form `ψ` is `r ∫_M ψ`.
* `TauCeti.injective_poincarePairing_zero`: the pairing `H⁰_dR(M) → (H^l_c(M))^*` is injective
  on a preconnected manifold.
* `TauCeti.bijective_poincarePairing_zero`: it is bijective on a connected manifold.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] {l : ℕ}

/-- **The Poincaré pairing with a constant class.** On an oriented boundaryless manifold of
dimension `0 + l`, the pairing of the constant class `r` of `H⁰_dR(M)` with the class of a
compactly supported closed `l`-form `ψ` is `r` times the integral of `ψ`, read as a top form. -/
theorem poincarePairing_const_mk (o : Manifold.Orientation I M (Fin (0 + l))) (r : ℝ)
    (ψ : compactlySupportedClosedForms I M l) :
    poincarePairing I M o (deRhamCohomology.const I M r)
        (compactlySupportedDeRhamCohomology.mk I l ψ) =
      r * integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q)
        (zero_add l).symm ψ.val).val := by
  rw [deRhamCohomology.const_eq_mk, poincarePairing_mk, coe_closedFormsZeroEquiv_symm_apply,
    ← integralTopForm_smul]
  congr 1
  funext x
  ext v
  rw [RoughForm.ofFunction_wedge_apply, Pi.smul_apply, smul_apply, SmoothForm.cast_apply,
    LocallyConstant.coe_const, Function.const_apply, smul_eq_mul]
  congr 2

/-- **Poincaré duality in degree zero, injectivity.** On a preconnected oriented boundaryless
manifold of dimension `0 + l`, the Poincaré pairing `H⁰_dR(M) → (H^l_c(M))^*` is injective: a
nonzero constant pairs nontrivially with a compactly supported top form of nonzero integral. The
empty manifold is included. -/
theorem injective_poincarePairing_zero [PreconnectedSpace M]
    (o : Manifold.Orientation I M (Fin (0 + l))) :
    Function.Injective (poincarePairing I M o) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨r, rfl⟩ := deRhamCohomology.exists_eq_const x
  rcases isEmpty_or_nonempty M with hM | hM
  · have : Subsingleton (LocallyConstant M ℝ) :=
      ⟨fun f g ↦ LocallyConstant.ext fun x ↦ isEmptyElim x⟩
    have : Subsingleton (deRhamCohomology I M 0) :=
      (deRhamCohomologyZeroEquiv I M).toEquiv.subsingleton
    exact Subsingleton.elim _ _
  -- A compactly supported top form of integral one, read in degree `l`.
  obtain ⟨z, hz⟩ := compactlySupportedDeRhamCohomology.surjective_integral o 1
  obtain ⟨w, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I (0 + l) z
  have hl : finrank ℝ E ≤ l := by
    have := o.card_eq
    rw [Fintype.card_fin] at this
    omega
  let ψ : compactlySupportedClosedForms I M l :=
    ⟨LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) (zero_add l) w.val,
      (mem_compactlySupportedClosedForms I).mpr
        ⟨(cast_mem_compactlySupportedForms_iff I (zero_add l)).mpr
          (compactlySupportedClosedForms_le_compactlySupportedForms I _ w.property),
          mem_closedForms_of_finrank_le I hl _⟩⟩
  have hψ : LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) (zero_add l).symm
      ψ.val = w.val := by
    have key : ∀ {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a),
        LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) h.symm
          (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) h φ) = φ := by
      intro a b h φ
      subst h
      rfl
    exact key _ _
  have h := LinearMap.congr_fun hx (compactlySupportedDeRhamCohomology.mk I l ψ)
  rw [poincarePairing_const_mk, LinearMap.zero_apply, hψ,
    ← compactlySupportedDeRhamCohomology.integral_mk, hz, mul_one] at h
  rw [h, map_zero]

/-- **Poincaré duality in degree zero.** On a connected oriented boundaryless manifold of
dimension `0 + l`, the Poincaré pairing `H⁰_dR(M) → (H^l_c(M))^*` is bijective: both cohomology
groups are lines, and the pairing is injective. -/
theorem bijective_poincarePairing_zero [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin (0 + l))) :
    Function.Bijective (poincarePairing I M o) := by
  have h₀ := finrank_deRhamCohomology_zero (I := I) M
  have hl : finrank ℝ (compactlySupportedDeRhamCohomology I M l) = 1 :=
    finrank_compactlySupportedDeRhamCohomology_top (o.reindex (finCongr (zero_add l)))
  have : FiniteDimensional ℝ (deRhamCohomology I M 0) := Module.finite_of_finrank_eq_succ h₀
  have : FiniteDimensional ℝ (compactlySupportedDeRhamCohomology I M l) :=
    Module.finite_of_finrank_eq_succ hl
  have hinj := injective_poincarePairing_zero o
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  exact h₀.trans (hl.symm.trans Subspace.dual_finrank_eq.symm)

end TauCeti
