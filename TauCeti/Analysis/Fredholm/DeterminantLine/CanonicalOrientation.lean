/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity

/-!
# The canonical orientation of a determinant line in two realizations

Let `B` be a Fredholm operator between real Banach spaces which is a compact perturbation of a
complex-linear Fredholm operator `A`. The complex orientation of `det A` transports to the canonical
orientation of `det B` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). When `B` realizes
an operator `D` of smooth sections with elliptic regularity, the canonical orientation is read on
`det D` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`).

A differential operator often has two such realizations, on two models of the same Sobolev spaces,
and is written in two ways on smooth sections: as `D : Γ → Γ'`, and as `T₀ : Ω → Ω'` on isomorphic
spaces of forms, or as `T = R T₀` after an automorphism `R` of the target. This file proves that the
canonical orientation does not see the difference. If isomorphisms `u` and `v` of the Banach spaces
carry the pair `(A₂, B₂)` and its complex structures to `(A, B)`, and are compatible with the
identifications of smooth sections, the canonical orientation of `B₂`, read on `det D`, then on
`det T₀`, then on `det T`, and carried to `det B`, is the canonical orientation of `B`.

## Main results

* `TauCeti.IsComplexLinearMap.`
  `map_detLineEquivOfRegularity_map_detLineCongr_eq_canonicalDetLineOrientation`: the comparison of
  the canonical orientations of two realizations.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §5.2 and §7.1.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, American
  Mathematical Society, 2012, Appendix A.
-/

public section

open ContinuousLinearMap

namespace TauCeti

variable {E F E₂ F₂ Γ Γ' Ω Ω' Ω'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [AddCommGroup Γ] [Module ℝ Γ] [AddCommGroup Γ'] [Module ℝ Γ']
  [AddCommGroup Ω] [Module ℝ Ω] [AddCommGroup Ω'] [Module ℝ Ω'] [AddCommGroup Ω''] [Module ℝ Ω'']
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
  {J₂ : AlmostComplexStructure E₂} {J₂' : AlmostComplexStructure F₂}
  {A B : E →L[ℝ] F} {A₂ B₂ : E₂ →L[ℝ] F₂} {D : Γ →ₗ[ℝ] Γ'} {T₀ : Ω →ₗ[ℝ] Ω'} {T : Ω →ₗ[ℝ] Ω''}
  {i₂ : Γ →ₗ[ℝ] E₂} {j₂ : Γ' →ₗ[ℝ] F₂} {i : Ω →ₗ[ℝ] E} {j : Ω'' →ₗ[ℝ] F}

/-- **The canonical orientations of two realizations of an operator agree.** The operator `B` is a
compact perturbation of the complex-linear operator `A` and extends `T : Ω → Ω''` with regularity;
`B₂` is a compact perturbation of the complex-linear operator `A₂` and extends `D : Γ → Γ'` with
regularity. The operator `T₀ : Ω → Ω'` is `D` read through the isomorphisms `e₁` and `e₂`, and
`T = R T₀`. Suppose that isomorphisms `u : E₂ ≃ E` and `v : F₂ ≃ F` carry `A₂` to `A` and `B₂` to
`B`, are complex linear, and restrict to `e₁⁻¹` and `R e₂⁻¹` on the smooth sections. Then the
canonical orientation of `B₂`, read successively on `det D`, `det T₀`, `det T` and `det B`, is the
canonical orientation of `det B`. -/
theorem
    IsComplexLinearMap.map_detLineEquivOfRegularity_map_detLineCongr_eq_canonicalDetLineOrientation
    (hA₂ : IsComplexLinearMap J₂ J₂' (A₂ : E₂ →ₗ[ℝ] F₂)) (hA₂F : A₂.IsFredholm)
    (hK₂ : IsCompactOperator ⇑(B₂ - A₂)) (hcomm₂ : ∀ x, B₂ (i₂ x) = j₂ (D x))
    (hi₂ : Function.Injective i₂) (hj₂ : Function.Injective j₂) (hjd₂ : DenseRange j₂)
    (hreg₂ : ∀ x y, B₂ x = j₂ y → ∃ x', i₂ x' = x)
    (e₁ : Ω ≃ₗ[ℝ] Γ) (e₂ : Ω' ≃ₗ[ℝ] Γ') (he : D ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ T₀)
    (R : Ω' ≃ₗ[ℝ] Ω'')
    (hR : T ∘ₗ (LinearEquiv.refl ℝ Ω).toLinearMap = R.toLinearMap ∘ₗ T₀)
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hBF : B.IsFredholm) (hcomm : ∀ x, B (i x) = j (T x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) (u : E₂ ≃L[ℝ] E) (v : F₂ ≃L[ℝ] F)
    (huA : ∀ x, A (u x) = v (A₂ x)) (huB : ∀ x, B (u x) = v (B₂ x))
    (huJ : ∀ x, u (J₂ x) = J (u x)) (hvJ : ∀ y, v (J₂' y) = J' (v y))
    (hii : ∀ x, u (i₂ (e₁ x)) = i x) (hjj : ∀ y, v (j₂ (e₂ y)) = j (R y)) :
    Module.Ray.map (hBF.detLineEquivOfRegularity hcomm hi hj hjd hreg)
        (Module.Ray.map (T₀.detLineCongr (LinearEquiv.refl ℝ Ω) R hR)
          (Module.Ray.map (T₀.detLineCongr e₁ e₂ he).symm
            (hA₂.canonicalDetLineOrientationOfRegularity hA₂F hK₂ hcomm₂ hi₂ hj₂ hjd₂ hreg₂))) =
      hA.canonicalDetLineOrientation hAF hK := by
  have hB₂F : B₂.IsFredholm := by
    simpa using hA₂F.add_of_isCompactOperator hK₂
  -- The canonical orientation of `B` is that of `B₂`, carried by the isomorphisms `u` and `v`.
  have huB' (x : E₂) : B ((u : E₂ →ₗ[ℝ] E) x) = (v : F₂ →ₗ[ℝ] F) ((B₂ : E₂ →ₗ[ℝ] F₂) x) := huB x
  have h : Module.Ray.map (hBF.detLineEquivOfRegularity huB' u.injective v.injective
      v.surjective.denseRange fun x _ _ ↦ u.surjective x)
        (hA₂.canonicalDetLineOrientation hA₂F hK₂) = hA.canonicalDetLineOrientation hAF hK :=
    hA.map_detLineEquivOfRegularity_canonicalDetLineOrientation hAF hK hA₂ hA₂F hK₂ hBF
      (i := (u : E₂ →L[ℝ] E)) (j := (v : F₂ →ₗ[ℝ] F)) huA huB u.injective v.injective
      v.surjective.denseRange (fun _ _ x _ _ ↦ u.surjective x) huJ hvJ
  rw [← h, ← hA₂.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity hA₂F hK₂ hB₂F
    hcomm₂ hi₂ hj₂ hjd₂ hreg₂]
  generalize hA₂.canonicalDetLineOrientationOfRegularity hA₂F hK₂ hcomm₂ hi₂ hj₂ hjd₂ hreg₂ = r
  obtain ⟨r, rfl⟩ := (Module.Ray.map (T₀.detLineCongr e₁ e₂ he)).surjective r
  rw [← Module.Ray.map_symm, Equiv.symm_apply_apply]
  simp only [← Module.Ray.map_trans]
  congr 2
  rw [IsFredholm.detLineEquivOfRegularity_def, IsFredholm.detLineEquivOfRegularity_def,
    IsFredholm.detLineEquivOfRegularity_def, LinearMap.detLineCongr_eq_detLineCongrKerCoker,
    LinearMap.detLineCongr_eq_detLineCongrKerCoker]
  simp only [← LinearMap.detLineCongrKerCoker_trans]
  congr 1
  · refine LinearEquiv.ext fun x ↦ Subtype.ext ?_
    simp [← hii]
  · refine LinearEquiv.ext fun y ↦ ?_
    induction y using Submodule.Quotient.induction_on with
    | H y => simp [← hjj]

end TauCeti
