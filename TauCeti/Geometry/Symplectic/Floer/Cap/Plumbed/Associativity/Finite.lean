/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity.Area
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere
import TauCeti.Geometry.Symplectic.Floer.Cap.Finite

/-!
# Members of the associativity family represent finitely many cap classes

Let `u_i` be maps of spheres of members `τ_i` of the associativity family, with neck lengths
`L_i > 4`, into a closed manifold `M`, smooth on the spheres, whose loops along the ends converge in
`C¹` to fixed contractible loops. Each `u_i` glues cap classes of the three input loops to a cap
class of the output loop (`TauCeti.Floer.SphericalCapClass.associativityGlue`). This file proves
that only finitely many cap classes arise in this way once the integrals of `u_i^* φ` over the
truncations of the spheres are bounded uniformly in `i`, for every closed two-form `φ` on `M`. The
members and the neck lengths may vary with `i` without any bound, and no equation for `u_i` is
assumed.

The integrals of `u_i^* φ` over the truncations converge to the difference of the `φ`-areas of the
glued cap and of the caps of the inputs
(`TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_puncturedSphereTruncation_area_associativityGlue`).
Hence the glued caps have bounded areas for all closed two-forms, and only finitely many cap classes
have such areas (`TauCeti.Floer.SphericalCapClass.finite_setOf_mk_of_forall_abs_area_le`). The
periods of the homomorphism defining the cap classes may be dense in `ℝ`. This is the form of
`TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le` for the
four-punctured spheres of the family.

## Main results

* `TauCeti.Floer.SphericalCapClass.finite_range_associativityGlue_of_forall_norm_setIntegral_le`:
  members with bounded integrals of all closed two-forms represent finitely many glued cap classes.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy).
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Topology _root_.Manifold

namespace TauCeti.Floer.SphericalCapClass

-- De Rham's theorem is available for model spaces in `Type`.
variable {E H : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L τ : ι → ℝ} {u : ι → ℝ × ℝ → M} {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂}
  {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- **Members of the associativity family with bounded integrals of all closed two-forms represent
finitely many cap classes.** Let `u_i` be maps of the spheres of the members `τ_i` of the
associativity family of neck length `L_i > 4` into a closed manifold `M`, smooth on the spheres,
whose loops along the input ends converge to contractible loops `γ₁`, `γ₂`, `γ₃` and along the
output end to a contractible loop `γ`, in `C¹` to smooth loops. Suppose that for every closed
two-form `φ` on `M` and every `i`, the integrals of `u_i^* φ` over the truncations of the sphere are
at most `C φ` in absolute value for arbitrarily large truncations. Then for all cap classes `κ₁`,
`κ₂`, `κ₃` of `γ₁`, `γ₂`, `γ₃` only finitely many cap classes of `γ` are glued from them along the
`u_i`.

The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in particular
the periods of `a` may be dense. No equation for `u_i` is assumed. -/
theorem finite_range_associativityGlue_of_forall_norm_setIntegral_le (hL : ∀ i, 4 < L i)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i)
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) j})
    (hγ₁ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 0 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 1 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 2 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hin : ∀ i j, ∃ g, HasLoopLimit I (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) j +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) j * zero.cylindricalEndLift w)) g)
    (hout : ∀ i, ∃ g, HasLoopLimit I (fun z ↦ u i (endChart inf (-z.1, z.2))) g)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (C : closedForms I M 2 → ℝ)
    (hC : ∀ (φ : closedForms I M 2) i, ∃ᶠ R in atTop,
      ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i))
            (associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i)) R,
        (φ.val : RoughForm I M ℝ 2) (u i z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)]‖ ≤ C φ)
    (κ₁ : SphericalCapClass a c γ₁) (κ₂ : SphericalCapClass a c γ₂)
    (κ₃ : SphericalCapClass a c γ₃) :
    (range fun i ↦ associativityGlue (hL i) (hu i).continuousOn (hγ₁ i) (hγ₂ i) (hγ₃ i) (hγ i)
      κ₁ κ₂ κ₃).Finite := by
  induction κ₁ using induction_on with | h D₁ =>
  induction κ₂ using induction_on with | h D₂ =>
  induction κ₃ using induction_on with | h D₃ =>
  refine (finite_setOf_mk_of_forall_abs_area_le h fun φ ↦ C φ + |RawCap.area φ.val hc₁ D₁| +
    |RawCap.area φ.val hc₂ D₂| + |RawCap.area φ.val hc₃ D₃|).subset ?_
  rintro _ ⟨i, rfl⟩
  simp only [associativityGlue_def, transport_mk, glue₃_mk]
  refine ⟨_, rfl, fun φ ↦ ?_⟩
  have hφ : IsSmoothForm I 1 (φ.val : RoughForm I M ℝ 2) := φ.val.isSmoothForm.of_le (by simp)
  have hdφ : mextDeriv (φ.val : RoughForm I M ℝ 2) = 0 := (mem_closedForms I _).mp φ.property
  -- The truncated integrals converge to the area of the glued cap minus those of the inputs.
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hφ hdφ
  obtain ⟨g₁, hg₁⟩ := hin i 0
  obtain ⟨g₂, hg₂⟩ := hin i 1
  obtain ⟨g₃, hg₃⟩ := hin i 2
  obtain ⟨g, hg⟩ := hout i
  have hlim := tendsto_setIntegral_puncturedSphereTruncation_area_associativityGlue (hσ := hφ)
    (hdσ := hdφ) (c := 0) (hL i) (hu i) (hγ₁ i) (hγ₂ i) (hγ₃ i) (hγ i) hg₁ hg₂ hg₃ hg hP hc₁ hc₂
    hc₃ h (.mk P 0 D₁) (.mk P 0 D₂) (.mk P 0 D₃)
  simp only [associativityGlue_def, transport_mk, glue₃_mk, area_mk] at hlim
  have hle := le_of_tendsto_of_frequently hlim.norm (hC φ i)
  rw [Real.norm_eq_abs, abs_le] at hle
  rw [abs_le]
  have h₁ := abs_le.1 (le_refl |RawCap.area (φ.val : RoughForm I M ℝ 2) hc₁ D₁|)
  have h₂ := abs_le.1 (le_refl |RawCap.area (φ.val : RoughForm I M ℝ 2) hc₂ D₂|)
  have h₃ := abs_le.1 (le_refl |RawCap.area (φ.val : RoughForm I M ℝ 2) hc₃ D₃|)
  constructor <;> linarith [hle.1, hle.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

end TauCeti.Floer.SphericalCapClass
