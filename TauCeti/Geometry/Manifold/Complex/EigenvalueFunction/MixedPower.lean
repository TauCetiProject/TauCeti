/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Mixed powers and relative eigenvalues on a Hermitian manifold

For a real (1,1)-form `α` and a Hermitian reference form `κ` on a complex manifold of
dimension `n`, the mixed top power `α^k ∧ κ^l`, where `k + l = n`, equals
`(k! l! / n!) σ_k(λ_κ[α]) κ^n`. The same formula applies to `χ + i ∂∂bar φ` for a
real `C²` potential. This identifies the elementary symmetric functions in a complex
Hessian equation with its mixed wedge densities.

The statements compare evaluations on tuples, reindexed along the equality of the
degrees. They include `k = 0`, `l = 0`, and dimension zero, and require no regularity of
`α` away from the point of evaluation.

## References

* S. Dinew and S. Kołodziej, *A priori estimates for complex Hessian equations*,
  Anal. PDE 7 (2014), arXiv:1112.3063v1, the form identity in the introduction.
-/

public noncomputable section

open Complex Module ContinuousAlternatingMap
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {x : X}

private theorem mixedPower_eigenbasis
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) :
    ∃ B : Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (κ.val x).wedgePow (finrank ℂ E) B = (finrank ℂ E).factorial ∧
      ∀ k l (hkl : k + l = finrank ℂ E),
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          ((α x).wedgePow k) ((κ.val x).wedgePow l) (B ∘ Fin.cast (by omega)) =
          k.factorial * l.factorial * MvPolynomial.eval
            (relEigenvalueFunction E κ α 0 x) (MvPolynomial.esymm (Fin (finrank ℂ E)) ℝ k) := by
  let n := finrank ℂ E
  let μ := relEigenvalueFunction E κ α 0 x
  obtain ⟨b, hb⟩ := (isRelEigenvalueVector_def _ _ _).mp
    (hκ.isRelEigenvalueVector_relEigenvalueFunction (φ := (0 : X → ℝ)) hα contMDiffAt_const)
  -- Pass from the Hermitian eigenbasis to consecutive real pairs.
  let pairs (ij : Fin n × Fin 2) : TangentSpace 𝓘(ℝ, E) x := ![b ij.1, I • b ij.1] ij.2
  let v (r : Fin (2 * n)) : TangentSpace 𝓘(ℝ, E) x :=
    pairs (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))
  have hdiag (β : RoughForm 𝓘(ℝ, E) X ℝ 2) (d : Fin n → ℝ)
      (hβ : ∀ i j, twoFormHermitianForm E β x (b i) (b j) =
        if i = j then (d i : ℂ) else 0) :
      (∀ i j, β x ![pairs (i, 0), pairs (j, 0)] = 0) ∧
      (∀ i j, β x ![pairs (i, 0), pairs (j, 1)] = if i = j then d i else 0) := by
    constructor
    · intro i j
      simpa only [pairs, Matrix.cons_val_zero, twoFormHermitianForm_def, apply_ite,
        Complex.ofReal_im, Complex.zero_im, ite_self] using congrArg Complex.im (hβ i j)
    · intro i j
      simpa only [pairs, Matrix.cons_val_zero, Matrix.cons_val_one, twoFormHermitianForm_def,
        apply_ite, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re (hβ i j)
  have hκdiag := hdiag κ.val 1 (fun i j ↦ by simpa using (hb i j).1)
  have hαdiag := hdiag α μ (fun i j ↦ by
    have h := (hb i j).2
    rw [ddbarHermitianForm_zero] at h
    exact h)
  have hvol : (κ.val x).wedgePow n v = n.factorial := by
    simpa only [Pi.one_apply, Finset.prod_const_one, mul_one] using
      wedgePow_apply_finProdFinEquiv_eq_mul_prod _ pairs 1 hκdiag.1 hκdiag.2
  have hli : LinearIndependent ℝ v := by
    by_contra h
    have hz := ((κ.val x).wedgePow n).toAlternatingMap.map_linearDependent v h
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (hvol.symm.trans hz)
  -- Nonzero metric volume makes this real frame a basis, also in dimension zero.
  have hcard : Fintype.card (Fin (2 * n)) = finrank ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (Fintype.card_fin _).trans (finrank_real_of_complex E).symm
  let B := basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  refine ⟨B, by rw [hB]; exact hvol, fun k l hkl ↦ ?_⟩
  rw [hB]
  exact pairedWedge_wedgePow_wedgePow_apply_finProdFinEquiv _ _ hkl pairs _
    hαdiag.1 hαdiag.2 hκdiag.1 hκdiag.2

/-- **The mixed-power identity.** At a point where `α` has type (1,1), its mixed top power
with the Hermitian reference form is `α^k ∧ κ^l = (k! l! / n!) σ_k(λ_κ[α]) κ^n`,
where `k + l = n`. -/
theorem Compatible.pairedWedge_wedgePow_wedgePow_eq_esymm_relEigenvalueFunction
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) {k l : ℕ}
    (hkl : k + l = finrank ℂ E) (v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        ((α x).wedgePow k) ((κ.val x).wedgePow l) (v ∘ Fin.cast (by omega)) =
      (k.factorial * l.factorial / (finrank ℂ E).factorial * MvPolynomial.eval
        (relEigenvalueFunction E κ α 0 x) (MvPolynomial.esymm (Fin (finrank ℂ E)) ℝ k)) *
        (κ.val x).wedgePow (finrank ℂ E) v := by
  obtain ⟨B, hvol, hval⟩ := mixedPower_eigenbasis hκ hα
  -- Top-degree forms are determined by their value on this basis.
  have hcast : 2 * k + 2 * l = 2 * finrank ℂ E := by omega
  rw [apply_eq_det_mul _ (B.reindex (finCongr hcast.symm)),
    apply_eq_det_mul _ B v, Basis.det_reindex, Basis.coe_reindex]
  have hv : v ∘ Fin.cast (by omega) ∘ finCongr hcast.symm = v := by
    funext r
    simp
  have hB : ⇑B ∘ (finCongr hcast.symm).symm = ⇑B ∘ Fin.cast (by omega) := by
    funext r
    rfl
  rw [Function.comp_assoc, hv, hB, hval k l hkl, hvol]
  have hf : ((finrank ℂ E).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The mixed-power identity for `χ_φ = χ + i ∂∂bar φ`, expressed using the relative
eigenvalues of the perturbed form. -/
theorem Compatible.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ : X → ℝ}
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) {k l : ℕ}
    (hkl : k + l = finrank ℂ E) (v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (((χ + ddbarForm E φ) x).wedgePow k) ((κ.val x).wedgePow l)
        (v ∘ Fin.cast (by omega)) =
      (k.factorial * l.factorial / (finrank ℂ E).factorial * MvPolynomial.eval
        (relEigenvalueFunction E κ χ φ x) (MvPolynomial.esymm (Fin (finrank ℂ E)) ℝ k)) *
        (κ.val x).wedgePow (finrank ℂ E) v := by
  rw [← relEigenvalueFunction_add_ddbarForm κ χ hφ]
  exact hκ.pairedWedge_wedgePow_wedgePow_eq_esymm_relEigenvalueFunction
    (fun u v ↦ by simp [hχ]) hkl v

end TauCeti.SmoothTwoForm
