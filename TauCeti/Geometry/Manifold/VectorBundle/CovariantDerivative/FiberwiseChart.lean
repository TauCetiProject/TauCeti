/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connector
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.FiberwiseDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Connector
import TauCeti.Geometry.Manifold.VectorBundle.Hom.AlongMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Topology.FiberBundle.Separation

/-!
# The covariant derivative of a section in a fibrewise chart

Let `V → M` be a real vector bundle with a connection, and let `Φ` be a partial diffeomorphism
from the total space of `V` to `M × N` which covers the identity of `M`. A section `s` of `V` with
values in the source of `Φ` gives the map `f x = (Φ (x, s x)).2` from `M` to `N`; when `Φ` is the
exponential chart along a map `f₀` this is `f x = exp_{f₀ x} (s x)`. This file expresses the
differential of `f` through the covariant derivative of `s`.

For `w` in the total space write `π w` for its base point and `K_w : T_w V → V_{π w}` for the
connector of the connection. The composite `K_w ∘ (dΦ_w)⁻¹` is a linear map from
`T_{Φ w} (M × N) = T_{π w} M × T_{(Φ w).2} N` to `V_{π w}`. Its restrictions to the two factors are
the *horizontal part* `H_w` and the *vertical part* `P_w`, and

`∇ s = H_s + P_s ∘ df`.

Both sides are linear in the derivative of `s`, while `H` and `P` depend only on the value of `s`.
The vertical part is invertible, with inverse the derivative `L_w` of `(Φ ·).2` along the fibre
through `w`; in particular, for `w` in the source of `Φ` it does not depend on the connection.

The parts `H_w` and `P_w ∘ B ∘ L_w`, for a smooth field `B` of endomorphisms of `TN`, are maps
between bundles over `M`, and they depend smoothly on `w`. They are therefore admissible
coefficients of superposition operators on Sobolev spaces of sections, which is how first order
operators on maps `M → N` are read in the chart `Φ`.

The derivative `L_w` along the fibre is `TauCeti.Manifold.fiberwiseDeriv`, which needs no
connection.

## Main definitions

* `CovariantDerivative.fiberwiseChartConnector`: the composite `K_w ∘ (dΦ_w)⁻¹`
  (`CovariantDerivative.fiberwiseChartConnector_def`).
* `CovariantDerivative.fiberwiseChartHorizontal`, `CovariantDerivative.fiberwiseChartVertical`: its
  restrictions `H_w` and `P_w` to the tangent spaces of `M` and `N`.

## Main results

* `CovariantDerivative.fiberwiseChartConnector_mfderiv`: `K_w ∘ (dΦ_w)⁻¹` sends `dΦ_w ζ` to `K_w ζ`.
* `CovariantDerivative.apply_eq_fiberwiseChartHorizontal_add_fiberwiseChartVertical_comp_mfderiv`:
  the formula `∇ s = H_s + P_s ∘ df`.
* `CovariantDerivative.fiberwiseChartVertical_fiberwiseDeriv`,
  `CovariantDerivative.fiberwiseDeriv_fiberwiseChartVertical`: `P_w` and `L_w` are inverse to each
  other.
* `CovariantDerivative.fiberwiseChartVertical_eq`: on the source of `Φ`, `P_w` does not depend on
  the connection.
* `CovariantDerivative.contMDiffAt_fiberwiseChartConnector_apply`: `K_w ∘ (dΦ_w)⁻¹` sends smooth
  vector fields along `Φ` to smooth fields.
* `CovariantDerivative.contMDiffAt_fiberwiseChartVertical_apply`: `P_w` sends smooth fields to
  smooth fields.
* `CovariantDerivative.contMDiffAt_inCoordinates_fiberwiseChartVertical`: read in trivializations of
  `TN` and `V`, the vertical part is a smooth function with values in the bounded operators.
* `CovariantDerivative.continuousAt_fiberwiseChartVertical_comp_symmL`: read in trivializations of
  `V` and `TN`, `P_w` is continuous in `w` for the operator norm.
* `CovariantDerivative.contMDiffAt_fiberwiseChartVertical_comp_comp_fiberwiseDeriv_prodMk`: for a
  field `B a` of endomorphisms of `TN` which depends smoothly on a parameter `a`,
  `P_w ∘ B a ∘ L_w` is smooth in `(a, w)`.
* `CovariantDerivative.contMDiffOn_fiberwiseChartHorizontal`,
  `CovariantDerivative.contMDiffOn_fiberwiseChartVertical_comp_comp_fiberwiseDeriv`: `H_w` and
  `P_w ∘ B ∘ L_w` are smooth in `w`.
* `CovariantDerivative.tendsto_inv_smul_fiberwiseChartVertical_apply`: the derivative of
  `t ↦ P_{w t} (b t)` for a curve `w` in one fibre, where `b` vanishes.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

namespace CovariantDerivative

open TauCeti.Manifold

variable [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (cov : CovariantDerivative I F V)

section Basic

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- The connector of a connection read through a map `Φ : V → M × N`: the composite of the
connector `T_w V → V_{π w}` with the inverse of the differential of `Φ` at `w`. -/
def fiberwiseChartConnector (I' : ModelWithCorners ℝ E' H')
    (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) :
    TangentSpace (I.prod I') (Φ w) →L[ℝ] V w.proj :=
  ((cov.isCovariantDerivativeOn (s := univ)).connector w) ∘L
    (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w).inverse

/-- The connector read through `Φ` is the composite `K_w ∘ (dΦ_w)⁻¹` of the connector of the
connection with the inverse of the differential of `Φ`. -/
theorem fiberwiseChartConnector_def (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) :
    cov.fiberwiseChartConnector I' Φ w =
      ((cov.isCovariantDerivativeOn (s := univ)).connector w) ∘L
        (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w).inverse :=
  (rfl)

/-- The horizontal part at `w` of a connection read through `Φ : V → M × N`: the restriction of
`CovariantDerivative.fiberwiseChartConnector` to the tangent space of `M`. -/
def fiberwiseChartHorizontal (I' : ModelWithCorners ℝ E' H')
    (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) :
    TangentSpace I w.proj →L[ℝ] V w.proj :=
  (cov.fiberwiseChartConnector I' Φ w : E × E' →L[ℝ] V w.proj) ∘L
    ContinuousLinearMap.inl ℝ E E'

/-- The vertical part at `w` of a connection read through `Φ : V → M × N`: the restriction of
`CovariantDerivative.fiberwiseChartConnector` to the tangent space of `N`. -/
def fiberwiseChartVertical (I' : ModelWithCorners ℝ E' H')
    (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) :
    TangentSpace I' (Φ w).2 →L[ℝ] V w.proj :=
  (cov.fiberwiseChartConnector I' Φ w : E × E' →L[ℝ] V w.proj) ∘L
    ContinuousLinearMap.inr ℝ E E'

/-- The horizontal part is the connector read through `Φ` on the vectors tangent to `M`. -/
theorem fiberwiseChartHorizontal_apply (Φ : TotalSpace F V → M × N) (w : TotalSpace F V)
    (u : TangentSpace I w.proj) :
    cov.fiberwiseChartHorizontal I' Φ w u =
      cov.fiberwiseChartConnector I' Φ w ((u, 0) : E × E') :=
  (rfl)

/-- The vertical part is the connector read through `Φ` on the vectors tangent to `N`. -/
theorem fiberwiseChartVertical_apply (Φ : TotalSpace F V → M × N) (w : TotalSpace F V)
    (b : TangentSpace I' (Φ w).2) :
    cov.fiberwiseChartVertical I' Φ w b =
      cov.fiberwiseChartConnector I' Φ w ((0, b) : E × E') :=
  (rfl)

/-- The connector read through `Φ` is the sum of its horizontal and vertical parts. -/
theorem fiberwiseChartConnector_apply (Φ : TotalSpace F V → M × N) (w : TotalSpace F V)
    (u : TangentSpace I w.proj) (b : TangentSpace I' (Φ w).2) :
    cov.fiberwiseChartConnector I' Φ w ((u, b) : E × E') =
      cov.fiberwiseChartHorizontal I' Φ w u + cov.fiberwiseChartVertical I' Φ w b :=
  (ContinuousLinearMap.comp_inl_add_comp_inr
    (cov.fiberwiseChartConnector I' Φ w : E × E' →L[ℝ] V w.proj) (u, b)).symm

section Formula

variable {n : ℕ∞ω}
  {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) n}

/-- The connector read through `Φ` undoes the differential of `Φ` before applying the connector. -/
@[simp]
theorem fiberwiseChartConnector_mfderiv (hn : n ≠ 0) {w : TotalSpace F V}
    (hw : w ∈ Φ.source) (ζ : TangentSpace (I.prod 𝓘(ℝ, F)) w) :
    cov.fiberwiseChartConnector I' Φ w (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w ζ) =
      (cov.isCovariantDerivativeOn (s := univ)).connector w ζ := by
  rw [fiberwiseChartConnector_def, ContinuousLinearMap.comp_apply,
    (Φ.isInvertible_mfderiv hn hw).inverse_apply_self]

/-- **The covariant derivative in a fibrewise chart.** Let `Φ` be a partial diffeomorphism from the
total space of `V` to `M × N` covering the identity of `M`, let `s` be a section differentiable at
`x` with `(x, s x)` in the source of `Φ`, and put `f y = (Φ (y, s y)).2`. Then
`∇ s = H + P ∘ df` at `x`, where `H` and `P` are the horizontal and vertical parts of the
connection at `(x, s x)`. -/
theorem apply_eq_fiberwiseChartHorizontal_add_fiberwiseChartVertical_comp_mfderiv (hn : n ≠ 0)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    {s : ∀ x, V x} {x : M} (hs : MDiffAt (T% s) x) (hx : TotalSpace.mk' F x (s x) ∈ Φ.source) :
    cov s x = cov.fiberwiseChartHorizontal I' Φ ⟨x, s x⟩ +
      (cov.fiberwiseChartVertical I' Φ ⟨x, s x⟩).comp
        (mfderiv I I' (fun y ↦ (Φ (TotalSpace.mk' F y (s y))).2) x) := by
  have hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, F)) (I.prod I') Φ (TotalSpace.mk' F x (s x)) :=
    Φ.mdifferentiableAt hn hx
  have hg := hΦ.comp x hs
  -- The composite is the graph of `f`.
  have hgraph : (Φ ∘ T% s) =ᶠ[𝓝 x] fun y ↦ (y, (Φ (TotalSpace.mk' F y (s y))).2) := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hx)] with y hy
    exact Prod.ext (hproj _ hy) rfl
  have hf : MDifferentiableAt I I' (fun y ↦ (Φ (TotalSpace.mk' F y (s y))).2) x :=
    mdifferentiableAt_snd.comp x hg
  ext u
  have hu := (TauCeti.mfderiv_apply_mfderiv_of_eventuallyEq_comp hgraph hΦ hs u).trans
    (MDifferentiableAt.mfderiv_prodMk_apply (mdifferentiableAt_id (I := I) (x := x)) hf u)
  rw [mfderiv_id, ContinuousLinearMap.id_apply] at hu
  rw [← (cov.isCovariantDerivativeOn (s := univ)).connector_mfderiv (mem_univ x) hs u,
    ← cov.fiberwiseChartConnector_mfderiv hn hx]
  -- `hu` compares `dΦ (ds u)` with the pair `(u, df u)` in `E × E'`, which is the tangent space of
  -- `M × N` at every point by definition.
  exact (congrArg _ hu).trans (cov.fiberwiseChartConnector_apply Φ _ u _)

/-- The vertical part of the connection is a left inverse of the fibre derivative of `Φ`. -/
@[simp]
theorem fiberwiseChartVertical_fiberwiseDeriv (hn : n ≠ 0)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w : TotalSpace F V} (hw : w ∈ Φ.source)
    (b : V w.proj) :
    cov.fiberwiseChartVertical I' Φ w (fiberwiseDeriv I I' Φ w b) = b := by
  set ζ := mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
    (fun r : ℝ ↦ TotalSpace.mk' F w.proj (w.snd + r • b)) 0 (1 : ℝ) with hζ
  have h₁ : (ζ : E × F).1 = 0 := by rw [hζ, mfderiv_totalSpaceMk_add_smul_apply_one]
  have h₂ : (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w ζ : E × E') =
      (0, fiberwiseDeriv I I' Φ w b) :=
    Prod.ext ((fst_mfderiv_apply_of_proj_eq (Φ.mdifferentiableAt hn hw)
      (eventually_of_mem (Φ.open_source.mem_nhds hw) hproj) ζ).trans h₁)
      (fiberwiseDeriv_apply Φ w b).symm
  rw [fiberwiseChartVertical_apply]
  -- The equality `h₂` in `E × E'` is one in the tangent space of `M × N` at `Φ w`, which is
  -- `E × E'` by definition.
  exact (congrArg (cov.fiberwiseChartConnector I' Φ w) h₂.symm).trans
    ((cov.fiberwiseChartConnector_mfderiv hn hw ζ).trans
      ((cov.isCovariantDerivativeOn (s := univ)).connector_mfderiv_add_smul w.proj w.snd b))

/-- The vertical part of the connection is a right inverse of the fibre derivative of `Φ`. -/
@[simp]
theorem fiberwiseDeriv_fiberwiseChartVertical (hn : n ≠ 0)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w : TotalSpace F V} (hw : w ∈ Φ.source)
    (b : TangentSpace I' (Φ w).2) :
    fiberwiseDeriv I I' Φ w (cov.fiberwiseChartVertical I' Φ w b) = b := by
  obtain ⟨ζ, hζ⟩ := (Φ.isInvertible_mfderiv hn hw).bijective.surjective ((0, b) : E × E')
  have h₁ : (ζ : E × F).1 = 0 := by
    rw [← fst_mfderiv_apply_of_proj_eq (Φ.mdifferentiableAt hn hw)
      (eventually_of_mem (Φ.open_source.mem_nhds hw) hproj) ζ, hζ]
  have hK : cov.fiberwiseChartVertical I' Φ w b =
      (trivializationAt F V w.proj).symmL ℝ w.proj (ζ : E × F).2 := by
    rw [fiberwiseChartVertical_apply]
    -- The pair `(0, b)` in `E × E'` is a tangent vector of `M × N` at `Φ w`: that tangent space is
    -- `E × E'` by definition.
    refine (congrArg (cov.fiberwiseChartConnector I' Φ w) hζ.symm).trans
      ((cov.fiberwiseChartConnector_mfderiv hn hw ζ).trans
        (((cov.isCovariantDerivativeOn (s := univ)).connector_apply w ζ).trans ?_))
    rw [h₁, map_zero, sub_zero]
  have hv : (((0 : E), (trivializationAt F V w.proj).continuousLinearMapAt ℝ w.proj
      (cov.fiberwiseChartVertical I' Φ w b)) : E × F) = ζ := by
    rw [hK, (trivializationAt F V w.proj).continuousLinearMapAt_symmL
      (FiberBundle.mem_baseSet_trivializationAt F V w.proj)]
    exact Prod.ext h₁.symm rfl
  -- `fiberwiseDeriv` applies `dΦ_w` to the pair in `hv`, a vector of `E × F`, which is the tangent
  -- space of the total space at `w` by definition.
  rw [fiberwiseDeriv_apply, mfderiv_totalSpaceMk_add_smul_apply_one]
  exact (congrArg (fun z : E × F ↦ (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w z : E × E').2)
    hv).trans (congrArg Prod.snd hζ)

/-- On the source of `Φ` the vertical part does not depend on the connection: for any two
connections it is the inverse of the fibre derivative of `Φ`. -/
theorem fiberwiseChartVertical_eq (cov' : CovariantDerivative I F V) (hn : n ≠ 0)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w : TotalSpace F V} (hw : w ∈ Φ.source) :
    cov.fiberwiseChartVertical I' Φ w = cov'.fiberwiseChartVertical I' Φ w :=
  ContinuousLinearMap.coeFn_injective (Function.LeftInverse.eq_rightInverse
    (cov.fiberwiseChartVertical_fiberwiseDeriv hn hproj hw)
    (cov'.fiberwiseDeriv_fiberwiseChartVertical hn hproj hw))

end Formula

end Basic

section Smooth

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I' ∞ N]
  [cov.ContMDiffCovariantDerivative ∞]
  {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) ∞}

/-- The connector read through `Φ` sends smooth vector fields along `Φ` to smooth vector fields
along the projection. -/
theorem contMDiffAt_fiberwiseChartConnector_apply {w₀ : TotalSpace F V}
    (hw₀ : w₀ ∈ Φ.source) {a : Π w : TotalSpace F V, TangentSpace (I.prod I') (Φ w)}
    (ha : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I').tangent ∞
      (fun w ↦ (⟨Φ w, a w⟩ : TangentBundle (I.prod I') (M × N))) w₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun w ↦ TotalSpace.mk' F w.proj (cov.fiberwiseChartConnector I' Φ w (a w))) w₀ := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (∞ + 1) F V I := by simpa using ‹ContMDiffVectorBundle ∞ F V I›
  have : IsManifold (I.prod 𝓘(ℝ, F)) 1 (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := I) F V
  have hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') ∞ Φ w₀ :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hw₀)
  refine cov.contMDiffAt_connector_apply (n := ∞) ?_
  have h := (contMDiffWithinAt_univ.2
    (hΦ.mfderiv_const (m := ∞) (by simp))).inCoordinates_clm_inverse
      (Φ.isInvertible_mfderiv (by simp) hw₀)
  exact ContMDiffAt.clm_apply_of_inCoordinates (contMDiffWithinAt_univ.1 h) ha contMDiffAt_id

/-- The connector read through `Φ` sends a vector field along `Φ` with smooth components along `M`
and along `N` to a smooth vector field along the projection. -/
private theorem contMDiffAt_fiberwiseChartConnector_apply_prod
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w₀ : TotalSpace F V} (hw₀ : w₀ ∈ Φ.source)
    {a : Π w : TotalSpace F V, TangentSpace I w.proj}
    {b : Π w : TotalSpace F V, TangentSpace I' (Φ w).2}
    (ha : ContMDiffAt (I.prod 𝓘(ℝ, F)) I.tangent ∞
      (fun w ↦ (⟨w.proj, a w⟩ : TangentBundle I M)) w₀)
    (hb : ContMDiffAt (I.prod 𝓘(ℝ, F)) I'.tangent ∞
      (fun w ↦ (⟨(Φ w).2, b w⟩ : TangentBundle I' N)) w₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun w ↦ TotalSpace.mk' F w.proj
        (cov.fiberwiseChartConnector I' Φ w ((a w, b w) : E × E'))) w₀ := by
  refine cov.contMDiffAt_fiberwiseChartConnector_apply hw₀
    (a := fun w ↦ ((a w, b w) : E × E')) ?_
  refine ((contMDiff_equivTangentBundleProd_symm (I := I) (I' := I') (M := M) (M' := N)
    (n := ∞) _).comp w₀ (ha.prodMk hb)).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_source.mem_nhds hw₀] with w hw
  have h : Φ w = (w.proj, (Φ w).2) := Prod.ext (hproj w hw) rfl
  -- The vector `(a w, b w)` stays fixed while the base point moves along `h`: the tangent spaces of
  -- `M × N` are all `E × E'` by definition.
  exact congrArg (fun q : M × N ↦
    (⟨q, ((a w, b w) : E × E')⟩ : TangentBundle (I.prod I') (M × N))) h

/-- The horizontal part of a smooth connection in a smooth fibrewise chart depends smoothly on the
point of the total space. -/
theorem contMDiffOn_fiberwiseChartHorizontal (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) :
    ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun w ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun x ↦ TangentSpace I x →L[ℝ] V x) w.proj
        (cov.fiberwiseChartHorizontal I' Φ w)) Φ.source := by
  have : IsManifold (I.prod 𝓘(ℝ, F)) ∞ (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := I) F V
  refine contMDiffOn_hom_along_of_forall_contMDiff le_rfl le_rfl (contMDiff_proj V)
    fun s hs w₀ hw₀ ↦ ContMDiffAt.contMDiffWithinAt ?_
  have hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') ∞ Φ w₀ :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hw₀)
  simp only [fiberwiseChartHorizontal_apply]
  exact cov.contMDiffAt_fiberwiseChartConnector_apply_prod hproj hw₀
    (a := s) (b := fun _ ↦ 0) (hs w₀)
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I' : N → Type _) _).comp w₀
      (contMDiffAt_snd.comp w₀ hΦ))

/-- The vertical part of a smooth connection in a smooth fibrewise chart sends a smooth vector field
along `(Φ ·).2` to a field `P_w (b w) ∈ V_{π w}` which is smooth in `w`. -/
theorem contMDiffAt_fiberwiseChartVertical_apply (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    {w₀ : TotalSpace F V} (hw₀ : w₀ ∈ Φ.source)
    {b : Π w : TotalSpace F V, TangentSpace I' (Φ w).2}
    (hb : ContMDiffAt (I.prod 𝓘(ℝ, F)) I'.tangent ∞
      (fun w ↦ (⟨(Φ w).2, b w⟩ : TangentBundle I' N)) w₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun w ↦ TotalSpace.mk' F w.proj (cov.fiberwiseChartVertical I' Φ w (b w))) w₀ := by
  simp only [fiberwiseChartVertical_apply]
  exact cov.contMDiffAt_fiberwiseChartConnector_apply_prod hproj hw₀ (a := fun _ ↦ 0)
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) _).comp w₀
      (contMDiff_proj V w₀)) hb

/-- The vertical part of a smooth connection in a smooth fibrewise chart is a smooth family of
linear maps `P_w : T_{(Φ w).2} N → V_{π w}`: read in the trivialization of `TN` at `(Φ w₀).2` and in
the trivialization of `V` at `π w₀`, it is smooth at `w₀` as a map with values in the operators
`E' →L[ℝ] F`. -/
theorem contMDiffAt_inCoordinates_fiberwiseChartVertical
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w₀ : TotalSpace F V} (hw₀ : w₀ ∈ Φ.source) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, E' →L[ℝ] F) ∞ (fun w ↦
      ContinuousLinearMap.inCoordinates E' (TangentSpace I' : N → Type _) F V (Φ w₀).2 (Φ w).2
        w₀.proj w.proj (cov.fiberwiseChartVertical I' Φ w)) w₀ := by
  -- The vertical part is injective, so `N` has finite dimension; its tangent spaces are `E'` by
  -- definition.
  have : FiniteDimensional ℝ E' :=
    have : FiniteDimensional ℝ (V w₀.proj) := .of_injective
      ((trivializationAt F V w₀.proj).continuousLinearEquivAt ℝ w₀.proj
        (FiberBundle.mem_baseSet_trivializationAt F V w₀.proj)).toLinearMap (by
          exact ContinuousLinearEquiv.injective _)
    .of_injective (V := TangentSpace I' (Φ w₀).2)
      (cov.fiberwiseChartVertical I' Φ w₀).toLinearMap
      (Function.LeftInverse.injective
        (cov.fiberwiseDeriv_fiberwiseChartVertical (by simp) hproj hw₀))
  have hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) I' ∞ (fun w ↦ (Φ w).2) w₀ :=
    contMDiffAt_snd.comp w₀ (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hw₀))
  exact TauCeti.contMDiffAt_inCoordinates_of_forall_section hΦ.continuousAt
    (FiberBundle.mem_baseSet_trivializationAt E' _ _)
    (FiberBundle.mem_baseSet_trivializationAt F V _) fun s hs ↦
      cov.contMDiffAt_fiberwiseChartVertical_apply hproj hw₀ (b := fun w ↦ s (Φ w).2)
        (hs.comp w₀ hΦ)

/-- The vertical part of a smooth connection in a smooth fibrewise chart, read in the trivialization
of `TN` at `(Φ w₀).2` and in the trivialization of `V` at `π w₀`, is continuous at `w₀` as a map
with values in the operators `E' →L[ℝ] F`. -/
theorem continuousAt_fiberwiseChartVertical_comp_symmL
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w₀ : TotalSpace F V} (hw₀ : w₀ ∈ Φ.source) :
    ContinuousAt (fun z : TotalSpace F V ↦
      ((trivializationAt F V w₀.proj).continuousLinearMapAt ℝ z.proj).comp
        ((cov.fiberwiseChartVertical I' Φ z).comp
          ((trivializationAt E' (TangentSpace I' : N → Type _) (Φ w₀).2).symmL ℝ (Φ z).2))) w₀ := by
  simpa only [ContinuousLinearMap.inCoordinates] using
    (cov.contMDiffAt_inCoordinates_fiberwiseChartVertical hproj hw₀).continuousAt

/-- Let `B a` be a field of endomorphisms of `TN` depending on a parameter `a` in a normed space. If
`(a, y) ↦ B a y` is smooth at `(a₀, (Φ w₀).2)`, then the endomorphism `P_w ∘ B a ∘ L_w` of the fibre
of `V` through `w` is smooth in `(a, w)` at `(a₀, w₀)`. Here `P_w` is the vertical part of the
connection in the chart `Φ` and `L_w` is the fibre derivative of `Φ`. -/
theorem contMDiffAt_fiberwiseChartVertical_comp_comp_fiberwiseDeriv_prodMk
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    {B : P → Π y : N, TangentSpace I' y →L[ℝ] TangentSpace I' y}
    {q₀ : P × TotalSpace F V} (hq₀ : q₀.2 ∈ Φ.source)
    (hB : ContMDiffAt (𝓘(ℝ, P).prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun q : P × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2 (B q.1 q.2))
      (q₀.1, (Φ q₀.2).2)) :
    ContMDiffAt (𝓘(ℝ, P).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q : P × TotalSpace F V ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x)
        q.2.proj ((cov.fiberwiseChartVertical I' Φ q.2).comp
          ((B q.1 (Φ q.2).2).comp (fiberwiseDeriv I I' Φ q.2)))) q₀ := by
  have hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') ∞ Φ q₀.2 :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hq₀)
  have hP := (cov.contMDiffAt_inCoordinates_fiberwiseChartVertical hproj hq₀).comp q₀
    (contMDiffAt_snd (I := 𝓘(ℝ, P)))
  refine TauCeti.contMDiffAt_hom_along_of_forall_contMDiffAt fun s hs ↦ ?_
  have hL := contMDiffAt_fiberwiseDeriv_apply hΦ (b := fun w ↦ s w.proj)
    (hs.comp q₀.2 (contMDiff_proj V _))
  have hΦ' : ContMDiffAt (𝓘(ℝ, P).prod (I.prod 𝓘(ℝ, F))) (𝓘(ℝ, P).prod I') ∞
      (fun q : P × TotalSpace F V ↦ (q.1, (Φ q.2).2)) q₀ :=
    contMDiffAt_fst.prodMk (contMDiffAt_snd.comp q₀ (hΦ.comp q₀ contMDiffAt_snd))
  exact ContMDiffAt.clm_apply_of_inCoordinates (E₁ := (TangentSpace I' : N → Type _))
    (E₂ := V) (b₁ := fun q : P × TotalSpace F V ↦ (Φ q.2).2) (b₂ := fun q ↦ q.2.proj)
    (ϕ := fun q ↦ cov.fiberwiseChartVertical I' Φ q.2) hP
    ((hB.comp q₀ hΦ').clm_bundle_apply (hL.comp q₀ contMDiffAt_snd))
    ((contMDiff_proj V _).comp q₀ contMDiffAt_snd)

/-- For a smooth field `B` of endomorphisms of `TN`, the endomorphism `P_w ∘ B ∘ L_w` of the fibre
of `V` through `w` depends smoothly on `w`. Here `P_w` is the vertical part of the connection in the
chart `Φ` and `L_w` is the fibre derivative of `Φ`. -/
theorem contMDiffOn_fiberwiseChartVertical_comp_comp_fiberwiseDeriv
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    {B : Π y : N, TangentSpace I' y →L[ℝ] TangentSpace I' y}
    (hB : ContMDiff I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞ (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E')
      (E := fun y ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) y (B y))) :
    ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun w ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) w.proj
        ((cov.fiberwiseChartVertical I' Φ w).comp
          ((B (Φ w).2).comp (fiberwiseDeriv I I' Φ w)))) Φ.source := fun w hw ↦
  ((cov.contMDiffAt_fiberwiseChartVertical_comp_comp_fiberwiseDeriv_prodMk (P := ℝ)
    (B := fun _ ↦ B) hproj (q₀ := (0, w)) hw ((hB _).comp _ contMDiffAt_snd)).comp w
      (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt

/-- **The derivative of the vertical part along a curve of vectors which starts at zero.** Let `v`
be a curve in the fibre `V x`, continuous at `0`, and let `b` be a vector field along the curve
`t ↦ (Φ (x, v t)).2` in `N` with `b 0 = 0`, whose reading in the tangent trivialization at the
initial point has derivative `σ` at `0`. Then the curve `t ↦ P_{(x, v t)} (b t)` in `V x`, which
vanishes at `0`, has derivative `P_{(x, v 0)} σ` there: the derivative of `P` does not enter. -/
theorem tendsto_inv_smul_fiberwiseChartVertical_apply
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    {x : M} {v : ℝ → V x} (hv : ContinuousAt v 0) (hw : TotalSpace.mk' F x (v 0) ∈ Φ.source)
    {b : ∀ t, TangentSpace I' (Φ (TotalSpace.mk' F x (v t))).2} (hb0 : b 0 = 0) {σ : E'}
    (hb : HasDerivAt (sectionCoord ℝ (F := E') (fun t ↦ (Φ (TotalSpace.mk' F x (v t))).2) b
      (Φ (TotalSpace.mk' F x (v 0))).2) σ 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • cov.fiberwiseChartVertical I' Φ ⟨x, v t⟩ (b t)) (𝓝[≠] 0)
      (𝓝 (cov.fiberwiseChartVertical I' Φ ⟨x, v 0⟩ σ)) := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  set w₀ : TotalSpace F V := TotalSpace.mk' F x (v 0)
  set e := trivializationAt E' (TangentSpace I' : N → Type _) (Φ w₀).2
  have hbase : (Φ w₀).2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') ∞ Φ w₀ :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hw)
  have hc : ContinuousAt (fun t ↦ TotalSpace.mk' F x (v t)) 0 :=
    (FiberBundle.totalSpaceMk_isInducing F V x).continuous.continuousAt.comp hv
  -- `P` after the inverse of the trivialization, read in the fixed fibre `V x`.
  let e₀ := (trivializationAt F V x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt F V x)
  let Q : ℝ → E' →L[ℝ] F := fun t ↦
    (e₀ : V x →L[ℝ] F).comp ((cov.fiberwiseChartVertical I' Φ ⟨x, v t⟩).comp
      (e.symmL ℝ (Φ (TotalSpace.mk' F x (v t))).2))
  have he₀ : (e₀ : V x →L[ℝ] F) = (trivializationAt F V x).continuousLinearMapAt ℝ x :=
    DFunLike.coe_injective ((trivializationAt F V x).coe_continuousLinearEquivAt_eq
      (FiberBundle.mem_baseSet_trivializationAt F V x))
  have hQ : ContinuousAt Q 0 := by
    simp only [Q, he₀]
    exact ContinuousAt.comp (x := (0 : ℝ)) (f := fun t ↦ TotalSpace.mk' F x (v t))
      (cov.continuousAt_fiberwiseChartVertical_comp_symmL hproj hw) hc
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (Φ (TotalSpace.mk' F x (v t))).2 ∈ e.baseSet :=
    nhdsWithin_le_nhds <| (ContinuousAt.comp (x := (0 : ℝ)) (g := Prod.snd ∘ Φ)
      (contMDiffAt_snd.comp w₀ hΦ).continuousAt hc).preimage_mem_nhds
        (e.open_baseSet.mem_nhds hbase)
  have hs := hb.tendsto_slope_zero
  have h0 : sectionCoord ℝ (F := E') (fun t ↦ (Φ (TotalSpace.mk' F x (v t))).2) b
      (Φ w₀).2 0 = 0 := by rw [sectionCoord_apply, hb0, map_zero]
  have hlim := (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.continuousAt.tendsto.comp
    ((hQ.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hs)
  have hlim' := (e₀.symm.continuous.tendsto _).comp hlim
  refine (hlim'.congr' ?_).trans_eq ?_
  · filter_upwards [hmem] with t ht
    simp only [Function.comp_apply, zero_add, h0, sub_zero, map_smul, Q,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, sectionCoord_apply]
    rw [e.symmL_continuousLinearMapAt ht]
  · simp only [Q, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (fun z ↦ 𝓝 (cov.fiberwiseChartVertical I' Φ ⟨x, v 0⟩ z))
      (TauCeti.Manifold.symmL_trivializationAt_self _ _)

end Smooth

end CovariantDerivative
