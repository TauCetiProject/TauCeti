/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Area
import TauCeti.Geometry.Symplectic.Floer.Cap.Finite

/-!
# Cylinders with bounded integrals lift a cap to finitely many classes

Let `u_i` be smooth cylinders in a closed manifold `M`, of period one in their second coordinate,
whose loops converge to `γ₀` as `s → -∞` and to `γ₁` as `s → ∞`. Following a cap class `κ` of `γ₁`
along `u_i` gives a cap class of `γ₀` (`TauCeti.Floer.SphericalCapClass.transportAlong`). This file
shows that these cap classes are finitely many if for every closed two-form `φ` on `M` the integrals
of `u_i^* φ` over the rectangles `[-T, T] × [0, 1]` are bounded uniformly in `i`
(`finite_range_transportAlong_of_forall_norm_rectangleIntegral_le` in the namespace
`TauCeti.Floer.SphericalCapClass`).

The integrals over the rectangles converge to the difference of the `φ`-areas of the lifted cap and
of `κ`, so the lifted caps have bounded areas for every closed two-form, and only finitely many cap
classes contain such caps (`TauCeti.Floer.SphericalCapClass.finite_setOf_mk_of_forall_abs_area_le`).
No equation for the `u_i` is assumed. For solutions of the Floer equation of bounded energy the
hypothesis on the integrals holds, and the theorem gives the finiteness condition on the counts of
Floer cylinders over a Novikov ring.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
-/

public section

open Set Filter CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.Floer.SphericalCapClass

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ι → ℝ × ℝ → M} {y₀ y₁ : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

/-- **Cylinders with bounded integrals of all closed two-forms lift a cap class to finitely many cap
classes.** Let `u_i` be smooth maps of the plane into a closed manifold `M`, of period one in their
second coordinate, whose loops converge to contractible loops `γ₀` as `s → -∞` and `γ₁` as
`s → ∞`, in `C¹` to smooth loops (`TauCeti.Floer.HasLoopLimit`). Suppose that for every closed
two-form `φ` on `M` and every `i` the integrals of `u_i^* φ` over `[-T, T] × [0, 1]`, for
arbitrarily large `T`, are at most `C φ` in absolute value. Then for every cap class `κ` of `γ₁`
only finitely many cap classes of `γ₀` arise by following `κ` along some `u_i`.

The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in
particular the periods of `a` may be dense. -/
theorem finite_range_transportAlong_of_forall_norm_rectangleIntegral_le
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i))
    (hup : ∀ i, ∀ z : ℝ × ℝ, u i (z.1, z.2 + 1) = u i z)
    (h₀ : ∀ i, Tendsto (cylinderLoops (u i) (hu i).continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : ∀ i, Tendsto (cylinderLoops (u i) (hu i).continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hg₀ : ∀ i, ∃ g, HasLoopLimit I (fun z ↦ u i (-z.1, z.2)) g)
    (hg₁ : ∀ i, ∃ g, HasLoopLimit I (u i) g)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (C : closedForms I M 2 → ℝ)
    (hC : ∀ (φ : closedForms I M 2) i, ∃ᶠ T in atTop,
      ‖rectangleIntegral (φ.val : RoughForm I M ℝ 2) (u i) (-T, 0) (T, 1)‖ ≤ C φ)
    (κ : SphericalCapClass a c γ₁) :
    (range fun i ↦ transportAlong (cylinderLoopHomotopy (hu i).continuous
      (apply_mk_zero_eq_apply_mk_one (hup i)) (h₀ i) (h₁ i)) κ).Finite := by
  induction κ using induction_on with | h D =>
  simp only [transportAlong_mk]
  -- The lifted caps have bounded areas for all closed two-forms.
  refine (finite_setOf_mk_of_forall_abs_area_le hc₀
    fun φ ↦ C φ + |RawCap.area (φ.val : RoughForm I M ℝ 2) hc₁ D|).subset ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨_, rfl, fun φ ↦ ?_⟩
  have hφ : IsSmoothForm I 1 (φ.val : RoughForm I M ℝ 2) := φ.val.isSmoothForm.of_le (by simp)
  have hdφ : mextDeriv (φ.val : RoughForm I M ℝ 2) = 0 := (mem_closedForms I _).mp φ.property
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hφ hdφ
  obtain ⟨g₀, hg₀⟩ := hg₀ i
  obtain ⟨g₁, hg₁⟩ := hg₁ i
  have hlim := tendsto_rectangleIntegral_area_transportAlong_sub_area (hσ := hφ) (hdσ := hdφ)
    (c := 0) (hu i) (hup i) (h₀ i) (h₁ i) hg₀ hg₁ (hP y₀) (hP y₁) hc₀ hc₁ (mk P 0 D)
  rw [transportAlong_mk, area_mk, area_mk] at hlim
  have hle := le_of_tendsto_of_frequently hlim.norm (hC φ i)
  rw [Real.norm_eq_abs] at hle
  linarith [abs_sub_abs_le_abs_sub (RawCap.area (φ.val : RoughForm I M ℝ 2) hc₀
    (RawCap.transportAlong (cylinderLoopHomotopy (hu i).continuous
      (apply_mk_zero_eq_apply_mk_one (hup i)) (h₀ i) (h₁ i)) D))
    (RawCap.area (φ.val : RoughForm I M ℝ 2) hc₁ D)]

end TauCeti.Floer.SphericalCapClass
