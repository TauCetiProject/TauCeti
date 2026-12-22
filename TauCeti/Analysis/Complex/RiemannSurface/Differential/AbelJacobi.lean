/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.PeriodLattice
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Algebra.Quotient
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.Instances.Shrink

/-!
# Surfaces of genus one are complex tori

Let `ω` be a nowhere vanishing holomorphic `1`-form on a connected Riemann surface `X`, with
periods `Λ` at a base point `x₀`. Integration of `ω` from `x₀` modulo `Λ`,
`TauCeti.integralModPeriods ω.toRoughForm x₀ : X → ℂ ⧸ Λ`, is near every point the class of a
holomorphic primitive of `ω`, whose differential `ω` vanishes nowhere. So it is a local
biholomorphism (`TauCeti.RiemannSurface.OneForm.isLocalDiffeomorph_integralModPeriods`).

If `X` is compact, the developing map of `ω` is a covering map of `ℂ`
(`TauCeti.RiemannSurface.OneForm.isCoveringMap_value_toRoughForm`), so integration modulo the
periods is bijective (`TauCeti.bijective_integralModPeriods`), and `Λ` is a lattice
(`TauCeti.RiemannSurface.OneForm.isZLattice_range_periodHom_toRoughForm`). Hence `X` is
biholomorphic to the complex torus `ℂ ⧸ Λ`
(`TauCeti.RiemannSurface.OneForm.integralModPeriodsDiffeomorph`), the torus being the orbit space
`AddAction.orbitRel.Quotient Λ ℂ` with its quotient complex structure.

A compact connected Riemann surface of genus one, equivalently of Euler characteristic zero,
carries such a form, so it is biholomorphic to `ℂ ⧸ L` for a lattice `L`
(`TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_genus_eq_one`,
`TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_eulerChar_eq_zero`). No
uniformization theorem and no universal cover of `X` is used: the lattice and the map both come from
the flat structure of `ω`.

## Main results

* `TauCeti.RiemannSurface.OneForm.isLocalDiffeomorph_integralModPeriods`: integration of a
  nowhere vanishing holomorphic `1`-form modulo its periods is a local biholomorphism.
* `TauCeti.RiemannSurface.OneForm.integralModPeriodsDiffeomorph`: on a compact connected surface it
  is a biholomorphism onto the complex torus of the periods.
* `TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_eulerChar_eq_zero`: a compact
  connected Riemann surface of Euler characteristic zero is biholomorphic to a complex torus.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §21 (every Riemann surface of genus one is a torus `ℂ ⧸ Γ`, by integrating a holomorphic
  `1`-form modulo its periods).
* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter VIII §1 (the Abel–Jacobi map of a curve of genus
  one).
-/

public section

noncomputable section

open Function

open scoped Manifold

namespace TauCeti.RiemannSurface.OneForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [ConnectedSpace X] {ω : OneForm X}

/-- A complex curve is a smooth real surface (`IsManifold.restrictScalars_of_ne_zero`). -/
local instance : IsManifold 𝓘(ℝ, ℂ) (⊤ : ℕ∞) X :=
  IsManifold.restrictScalars_of_ne_zero _ one_ne_zero ‹_›

/-- **Integration modulo the periods is a local biholomorphism.** On a connected Riemann surface,
integration from `x₀` of a nowhere vanishing holomorphic `1`-form `ω` modulo its periods at `x₀`
is a local biholomorphism into the quotient of `ℂ` by the periods, of every class `C^n`. -/
theorem isLocalDiffeomorph_integralModPeriods (hω : ∀ x, ω.HolomorphicAt x)
    (hω₀ : ∀ x, ω x ≠ 0) (x₀ : X)
    [DiscreteTopology (periodHom ω.toRoughForm x₀).range.toIntSubmodule] {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) n (integralModPeriods ω.toRoughForm x₀) := by
  intro x
  -- a holomorphic primitive `f` of `ω` on an open neighbourhood `U` of `x`
  obtain ⟨f, hf, hdf⟩ := (hω x).exists_mvfderiv_eventuallyEq
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hf.and hdf)
  have hg := isPrimitiveOn_toRoughForm hUo (fun y hy ↦ (hU y hy).1) fun y hy ↦ (hU y hy).2
  -- near `x`, integration modulo the periods is the class of a translate `f + c`
  obtain ⟨c, hc⟩ := exists_eventually_integralModPeriods_eq (isSmoothForm_toRoughForm hω)
    (mextDeriv_toRoughForm hω) x₀ hg hxU
  set q := _root_.Quotient.mk
    (AddAction.orbitRel (periodHom ω.toRoughForm x₀).range.toIntSubmodule ℂ)
  have hq (z : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q z :=
    (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ)) (n := 1) z).mdifferentiableAt
      one_ne_zero
  have hfc (y : X) (hy : y ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ f z + c) y :=
    (hU y hy).1.add mdifferentiableAt_const
  -- the differential of `q ∘ (f + c)` at `x` is `ω x`: the differential of `q` is the identity,
  -- and the differential of `f + c` is that of `f`, read in `ℂ` by `mvfderiv`
  have hderiv (v : ℂ) : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ q (f y + c)) x v = ω x v := by
    refine (mfderiv_comp_apply x (hq _) (hfc x hxU) v).trans ?_
    rw [Submodule.mfderiv_orbitRelQuotient_mk, ← (hU x hxU).2,
      ← TauCeti.mvfderiv_add_const (c := c)]
    exact (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓘(ℂ)) (fun z ↦ f z + c) x v).symm
  -- it is nonzero since `ω x` is, and a nonzero complex linear map between the tangent spaces,
  -- which are `ℂ`, is bijective
  have hne : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ q (f y + c)) x ≠ 0 := fun h ↦
    hω₀ x <| ContinuousLinearMap.ext fun v ↦ (hderiv v).symm.trans (DFunLike.congr_fun h v)
  have : IsSimpleModule ℂ (TangentSpace 𝓘(ℂ) x) := inferInstanceAs (IsSimpleModule ℂ ℂ)
  have : IsSimpleModule ℂ (TangentSpace 𝓘(ℂ) (q (f x + c))) :=
    inferInstanceAs (IsSimpleModule ℂ ℂ)
  have hb : Bijective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ q (f y + c)) x) :=
    LinearMap.bijective_of_ne_zero (ContinuousLinearMap.coe_injective.ne hne)
  exact (MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv
    (fun y hy ↦ ((hq _).comp y (hfc y hy)).mdifferentiableWithinAt) (hUo.mem_nhds hxU)
    hb).congr_of_eventuallyEq hc

variable [CompactSpace X]

/-- **The surface is the torus of its periods.** On a compact connected Riemann surface,
integration from `x₀` of a nowhere vanishing holomorphic `1`-form `ω` modulo its periods `Λ` at
`x₀` is a biholomorphism `X ≃ ℂ ⧸ Λ`, of every class `C^n`. The periods form a lattice
(`TauCeti.RiemannSurface.OneForm.isZLattice_range_periodHom_toRoughForm`), so `ℂ ⧸ Λ` is a complex
torus. -/
def integralModPeriodsDiffeomorph (hω : ∀ x, ω.HolomorphicAt x) (hω₀ : ∀ x, ω x ≠ 0) (x₀ : X)
    [DiscreteTopology (periodHom ω.toRoughForm x₀).range.toIntSubmodule] (n : WithTop ℕ∞) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X
      (AddAction.orbitRel.Quotient (periodHom ω.toRoughForm x₀).range.toIntSubmodule ℂ) n :=
  (isLocalDiffeomorph_integralModPeriods hω hω₀ x₀).diffeomorphOfBijective
    (bijective_integralModPeriods (isSmoothForm_toRoughForm hω) (mextDeriv_toRoughForm hω)
      (isCoveringMap_value_toRoughForm hω hω₀) x₀)

/-- The biholomorphism `TauCeti.RiemannSurface.OneForm.integralModPeriodsDiffeomorph` is
integration modulo the periods. -/
@[simp]
theorem coe_integralModPeriodsDiffeomorph (hω : ∀ x, ω.HolomorphicAt x) (hω₀ : ∀ x, ω x ≠ 0)
    (x₀ : X) [DiscreteTopology (periodHom ω.toRoughForm x₀).range.toIntSubmodule] (n : WithTop ℕ∞) :
    ⇑(integralModPeriodsDiffeomorph hω hω₀ x₀ n) = integralModPeriods ω.toRoughForm x₀ :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

end TauCeti.RiemannSurface.OneForm

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- A complex curve is a smooth real surface (`IsManifold.restrictScalars_of_ne_zero`). -/
local instance : IsManifold 𝓘(ℝ, ℂ) (⊤ : ℕ∞) X :=
  IsManifold.restrictScalars_of_ne_zero _ one_ne_zero ‹_›

open scoped ContDiff in
/-- **Classification of compact Riemann surfaces of Euler characteristic zero.** A compact
connected Riemann surface of Euler characteristic zero, that is of genus one, is biholomorphic to a
complex torus `ℂ ⧸ L` for a lattice `L ⊂ ℂ`: the lattice of periods of a nonzero holomorphic
`1`-form. -/
theorem exists_zlattice_nonempty_diffeomorph_of_eulerChar_eq_zero (hχ : eulerChar X = 0) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AddAction.orbitRel.Quotient L ℂ) := by
  -- `X` is biholomorphic to `X₀ = Shrink.{0} X` with the pulled-back charts, a Riemann surface in
  -- `Type` of the same Euler characteristic, which carries a nowhere vanishing holomorphic form
  have := ChartedSpace.small_of_lindelof.{0} ℂ X
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  let : ChartedSpace ℂ (Shrink.{0} X) := e.symm.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) 1 (Shrink.{0} X) := e.symm.pullback_isManifold 𝓘(ℂ) 1
  have : ConnectedSpace (Shrink.{0} X) := e.surjective.connectedSpace e.continuous
  have hχ₀ : eulerChar (Shrink.{0} X) = 0 := by
    rw [← hχ, (e.trans Homeomorph.ulift.symm).eulerChar_eq, eulerChar_ulift]
  obtain ⟨η, hη, hη₀⟩ :=
    exists_mem_holomorphicOneForms_forall_apply_ne_zero_iff_eulerChar_eq_zero.2 hχ₀
  have hhol := mem_holomorphicOneForms.1 hη
  obtain ⟨x₀⟩ := ‹ConnectedSpace (Shrink.{0} X)›.toNonempty
  have : DiscreteTopology (periodHom η.toRoughForm x₀).range.toIntSubmodule :=
    OneForm.discreteTopology_range_periodHom_toRoughForm hhol hη₀ x₀
  exact ⟨_, this, OneForm.isZLattice_range_periodHom_toRoughForm hhol hη₀ x₀,
    ⟨(e.symm.pullbackDiffeomorph 𝓘(ℂ) ∞).symm.trans
      (OneForm.integralModPeriodsDiffeomorph hhol hη₀ x₀ _)⟩⟩

open scoped ContDiff in
/-- **Classification of compact Riemann surfaces of genus one.** A compact connected Riemann
surface of genus one is biholomorphic to a complex torus `ℂ ⧸ L` for a lattice `L ⊂ ℂ`. -/
theorem exists_zlattice_nonempty_diffeomorph_of_genus_eq_one (hg : genus X = 1) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AddAction.orbitRel.Quotient L ℂ) :=
  exists_zlattice_nonempty_diffeomorph_of_eulerChar_eq_zero <| by
    rw [eulerChar_eq_two_sub_two_mul_genus X, hg]
    norm_num

end TauCeti.RiemannSurface
