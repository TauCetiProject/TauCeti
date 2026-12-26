/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.InverseFunction
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Analysis.Complex.Injective
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Injective holomorphic maps of complex manifolds

Between boundaryless complex manifolds of the same finite dimension, a holomorphic
injection is a biholomorphism onto an open submanifold. The coordinate theorem of
Curry and Lebl (*Tasty Bits of Several Complex Variables*, Theorem 1.9) gives
bijectivity of the manifold derivative even for a map injective only near the point.

`MDifferentiable.isLocalDiffeomorph_of_injective` gives the local biholomorphism at
any regularity, including analytic regularity. Apply `IsLocalDiffeomorph.isOpenMap`
for openness and `IsLocalDiffeomorph.diffeomorphOfBijective` for a holomorphic bijection.
For an injection, `MDifferentiable.exists_diffeomorph_range_of_injective` uses the
restricted atlas on its open range.
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℂ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {f : M → N} {s : Set M} {x : M} {n : ℕ∞ω}

/-- A holomorphic map that is injective near a point has bijective differential there
if the complex dimensions agree. -/
theorem MDifferentiableOn.bijective_mfderiv_of_injOn (hf : MDifferentiableOn I J f s)
    (hs : s ∈ 𝓝 x) (hi : InjOn f s) (hdim : Module.finrank ℂ E = Module.finrank ℂ F) :
    Bijective (mfderiv I J f x) := by
  have hx := hf.mdifferentiableAt hs
  rw [hx.mfderiv_eq_fderiv_extChartAt_conj rfl]
  apply ((mdifferentiableOn_iff.mp hf).2 x (f x)).bijective_fderiv_of_injOn _ _ hdim
  · exact inter_mem (extChartAt_target_mem_nhds x) (extChartAt_preimage_mem_nhds
      (inter_mem hs (hx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x)))))
  · intro u hu v hv huv
    exact (extChartAt I x).symm.injOn hu.1 hv.1
      (hi hu.2.1 hv.2.1 ((extChartAt J (f x)).injOn hu.2.2 hv.2.2 huv))

variable [J.Boundaryless]

/-- A map holomorphic and injective on a neighbourhood is a local biholomorphism
at its centre when the complex dimensions agree. -/
theorem MDifferentiableOn.isLocalDiffeomorphAt_of_injOn (hf : MDifferentiableOn I J f s)
    (hs : s ∈ 𝓝 x) (hi : InjOn f s) (hdim : Module.finrank ℂ E = Module.finrank ℂ F) :
    IsLocalDiffeomorphAt I J n f x :=
  hf.isLocalDiffeomorphAt_of_bijective_mfderiv hs (hf.bijective_mfderiv_of_injOn hs hi hdim)

/-- An injective holomorphic map between complex manifolds of the same finite dimension
is a local biholomorphism, in particular an open map. -/
theorem MDifferentiable.isLocalDiffeomorph_of_injective (hf : MDifferentiable I J f)
    (hi : Injective f) (hdim : Module.finrank ℂ E = Module.finrank ℂ F) :
    IsLocalDiffeomorph I J n f :=
  fun _ ↦ hf.mdifferentiableOn.isLocalDiffeomorphAt_of_injOn Filter.univ_mem hi.injOn hdim

/-- An injective holomorphic map between complex manifolds of equal finite dimension
is a biholomorphism onto its open range, with the original map as its forward map. -/
theorem MDifferentiable.exists_diffeomorph_range_of_injective (hf : MDifferentiable I J f)
    (hi : Injective f) (hdim : Module.finrank ℂ E = Module.finrank ℂ F) :
    ∃ h : IsOpen (range f), ∃ Φ : Diffeomorph I J M (⟨range f, h⟩ : TopologicalSpace.Opens N) n,
      ∀ x, (Φ x : N) = f x := by
  have h : IsLocalDiffeomorph I J n f := hf.isLocalDiffeomorph_of_injective hi hdim
  exact ⟨h.isOpen_range, h.diffeomorphOfInjective hi, h.coe_diffeomorphOfInjective_apply hi⟩
