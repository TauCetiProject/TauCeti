/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
public import TauCeti.Geometry.Symplectic.AlmostComplex
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.LinearAlgebra.Alternating.RestrictScalars
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# The comass of complex-linear forms on unitary frames

Let `J` be an almost complex structure on a real inner product space `V` preserving the inner
product. A frame `u` of `V` is *unitary* when it is orthonormal and `⟪J uᵢ, uⱼ⟫ = 0` for all `i`
and `j`, that is, orthonormal for the Hermitian inner product `⟪v, w⟫ + i ⟪J v, w⟫`. Let `Ω` be a
real alternating form with values in a complex normed space which is complex-linear in each
argument: `Ω (…, J vᵢ, …) = i • Ω (…, vᵢ, …)`.

The comass of a real form is tested on real orthonormal frames
(`ContinuousAlternatingMap.opNorm_le_iff_le_orthonormal`). For such an `Ω` it suffices to test it
on the unitary frames (`ContinuousAlternatingMap.opNorm_le_iff_le_unitary`). A frame `v` lies in
the finite-dimensional span of the `vᵢ` and the `J vᵢ`, which `J` preserves. Through a real
linear isometry from `ℂᵐ` onto that span turning multiplication by `i` into `J`, the form `Ω`
becomes a complex alternating form, whose norm is tested on complex orthonormal frames by the
same criterion over `ℂ`. Its value on a frame is its value on a unitary basis of the complex span
of the frame times a complex determinant, and Hadamard's inequality bounds that determinant by the
product of the norms of the vectors.

In particular the special Lagrangian forms `Re (e^(-iθ) Ω)` of a form `Ω` of modulus at most one
on unitary frames have comass at most one.

## Main results

* `ContinuousAlternatingMap.opNorm_le_iff_le_unitary`: a nonnegative `C` bounds the comass of a
  complex-linear form exactly when it bounds the norms of its values on unitary frames.

## References

* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. **148** (1982), 47–157,
  Theorem III.1.10.
-/

public section

open scoped RealInnerProductSpace

namespace ContinuousAlternatingMap

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ} {J : TauCeti.AlmostComplexStructure V}

/-- The bound of `ContinuousAlternatingMap.opNorm_le_iff_le_unitary` on a finite-dimensional
space: in a real linear isometry `ℂᵐ ≃ V` turning `i` into `J`, the form becomes a complex
alternating form, whose norm is tested on complex orthonormal frames. -/
private theorem opNorm_le_of_le_unitary [FiniteDimensional ℝ V]
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {Ω : V [⋀^Fin n]→L[ℝ] F}
    (hΩ : ∀ (v : Fin n → V) (i : Fin n), Ω (Function.update v i (J (v i))) = Complex.I • Ω v)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : Fin n → V, Orthonormal ℝ u → (∀ i j, ⟪J (u i), u j⟫ = 0) → ‖Ω u‖ ≤ C) :
    ‖Ω‖ ≤ C := by
  obtain ⟨m, Φ, hΦ⟩ := J.exists_linearIsometryEquiv_euclideanSpace (J.norm_apply hJ)
  -- Transported to `ℂᵐ`, the form has type `(n, 0)`, so it is complex-linear in each argument.
  let Ψ : EuclideanSpace ℂ (Fin m) [⋀^Fin n]→L[ℝ] F :=
    Ω.compContinuousLinearMap Φ.toContinuousLinearEquiv.toContinuousLinearMap
  have hΨI : Ψ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ _) n 0 :=
    isOfType_of_apply_update_eq_I_smul fun x i ↦ by
      have h := hΩ (Φ ∘ x) i
      simp only [Function.comp_apply, ← hΦ] at h
      simpa [Ψ, Function.comp_update] using h
  have hΨ (x : Fin n → EuclideanSpace ℂ (Fin m)) (i : Fin n) (c : ℂ)
      (y : EuclideanSpace ℂ (Fin m)) :
      Ψ (Function.update x i (c • y)) = c • Ψ (Function.update x i y) := by
    simpa using hΨI.map_update_smul (Function.update x i y) i c
  let Ψc : EuclideanSpace ℂ (Fin m) [⋀^Fin n]→L[ℂ] F :=
    { Ψ.toAlternatingMap.ofRestrictScalars ℂ hΨ with
      cont := by
        -- The field is stated for the underlying multilinear map; restate it for the coercion.
        change Continuous ⇑(Ψ.toAlternatingMap.ofRestrictScalars ℂ hΨ)
        rw [AlternatingMap.coe_ofRestrictScalars]
        exact Ψ.cont }
  have hΨc (w : Fin n → EuclideanSpace ℂ (Fin m)) : Ψc w = Ψ w :=
    Ψ.toAlternatingMap.ofRestrictScalars_apply ℂ hΨ w
  have hΨcC : ‖Ψc‖ ≤ C := (opNorm_le_iff_le_orthonormal hC).2 fun u hu ↦ by
    rw [hΨc]
    refine h (Φ ∘ u) (hu.real.comp_linearIsometryEquiv Φ) fun i j ↦ ?_
    rw [Function.comp_apply, ← hΦ, Function.comp_apply, Φ.inner_map_map]
    exact hu.real_inner_I_smul_eq_zero i j
  refine Ω.opNorm_le_bound hC fun v ↦ ?_
  calc ‖Ω v‖ = ‖Ψc (Φ.symm ∘ v)‖ := by simp [hΨc, Ψ, Function.comp_def]
    _ ≤ ‖Ψc‖ * ∏ i, ‖(Φ.symm ∘ v) i‖ := Ψc.le_opNorm _
    _ ≤ C * ∏ i, ‖v i‖ := by
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
      gcongr

/-- **The comass of a complex-linear form is tested on unitary frames.** Let `J` preserve the
inner product, and let `Ω` be complex-linear in each argument for `J`. Then a nonnegative `C`
bounds the comass of `Ω` exactly when it bounds `‖Ω u‖` on every unitary frame `u`: `u` is
orthonormal and `⟪J uᵢ, uⱼ⟫ = 0` for all `i` and `j`. -/
theorem opNorm_le_iff_le_unitary (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {Ω : V [⋀^Fin n]→L[ℝ] F}
    (hΩ : ∀ (v : Fin n → V) (i : Fin n), Ω (Function.update v i (J (v i))) = Complex.I • Ω v)
    {C : ℝ} (hC : 0 ≤ C) :
    ‖Ω‖ ≤ C ↔ ∀ u : Fin n → V, Orthonormal ℝ u → (∀ i j, ⟪J (u i), u j⟫ = 0) → ‖Ω u‖ ≤ C := by
  refine ⟨fun h u hu _ ↦ (opNorm_le_iff_le_orthonormal hC).1 h u hu,
    fun h ↦ Ω.opNorm_le_bound hC fun v ↦ ?_⟩
  -- Restrict to the finite-dimensional span `W` of the `vᵢ` and the `J vᵢ`, which `J` preserves.
  let W := Submodule.span ℝ (Set.range v ∪ Set.range (J ∘ v))
  have hW : ∀ x ∈ W, J x ∈ W := by
    have hmap : W.map J.toLinearMap ≤ W := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨x, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
      · rw [Function.comp_apply, J.apply_apply]
        exact W.neg_mem (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    exact fun x hx ↦ hmap (Submodule.mem_map_of_mem hx)
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range v).union (Set.finite_range _))
  let JW := J.restrict W hW
  let ΩW := Ω.compContinuousLinearMap W.subtypeL
  have hΩW : ‖ΩW‖ ≤ C := by
    refine opNorm_le_of_le_unitary (J := JW) (fun a b ↦ ?_) (fun u i ↦ ?_) hC fun u hu huJ ↦ ?_
    · simpa [JW] using hJ a b
    · simpa [ΩW, JW, Function.comp_update] using hΩ (W.subtype ∘ u) i
    · refine h (W.subtype ∘ u) (hu.comp_linearIsometry W.subtypeₗᵢ) fun i j ↦ ?_
      simpa [JW] using huJ i j
  let w : Fin n → W := fun i ↦ ⟨v i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  calc ‖Ω v‖ = ‖ΩW w‖ := by simp [ΩW, w, Function.comp_def]
    _ ≤ ‖ΩW‖ * ∏ i, ‖w i‖ := ΩW.le_opNorm w
    _ ≤ C * ∏ i, ‖v i‖ := by
      gcongr
      exact le_of_eq (by simp [w])

end ContinuousAlternatingMap
