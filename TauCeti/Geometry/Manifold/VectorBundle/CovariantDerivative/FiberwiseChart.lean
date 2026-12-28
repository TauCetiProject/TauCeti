/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connector
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Connector
import TauCeti.Geometry.Manifold.VectorBundle.Hom.AlongMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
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

## Main definitions

* `TauCeti.Manifold.fiberwiseDeriv`: the derivative `L_w` along the fibre.
* `CovariantDerivative.fiberwiseChartConnector`: the composite `K_w ∘ (dΦ_w)⁻¹`
  (`CovariantDerivative.fiberwiseChartConnector_def`).
* `CovariantDerivative.fiberwiseChartHorizontal`, `CovariantDerivative.fiberwiseChartVertical`: its
  restrictions `H_w` and `P_w` to the tangent spaces of `M` and `N`.

## Main results

* `TauCeti.Manifold.fst_mfderiv_apply_of_proj_eq`: `dΦ_w` keeps the component along `M`.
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
* `TauCeti.Manifold.contMDiffAt_fiberwiseDeriv_apply`,
  `CovariantDerivative.contMDiffAt_fiberwiseChartVertical_apply`: `L_w` and `P_w` send smooth fields
  to smooth fields.
* `CovariantDerivative.contMDiffOn_fiberwiseChartHorizontal`,
  `CovariantDerivative.contMDiffOn_fiberwiseChartVertical_comp_comp_fiberwiseDeriv`: `H_w` and
  `P_w ∘ B ∘ L_w` are smooth in `w`.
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

namespace TauCeti.Manifold

variable (I I')

/-- The derivative at `w` of the second component of `Φ : V → M × N` along the fibre through `w`,
as a linear map from that fibre to the tangent space of `N`. -/
def fiberwiseDeriv (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) :
    V w.proj →L[ℝ] TangentSpace I' (Φ w).2 :=
  (ContinuousLinearMap.snd ℝ E E') ∘L
    (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w : E × F →L[ℝ] E × E') ∘L
      (ContinuousLinearMap.inr ℝ E F) ∘L
        (trivializationAt F V w.proj).continuousLinearMapAt ℝ w.proj

variable {I I'}

/-- The fibre derivative of `Φ` in the direction `b` is the second component of the image under `dΦ`
of the velocity of the line `r ↦ w + r • b` in the fibre. -/
theorem fiberwiseDeriv_apply (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) (b : V w.proj) :
    fiberwiseDeriv I I' Φ w b =
      (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w
        (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
          (fun r : ℝ ↦ TotalSpace.mk' F w.proj (w.snd + r • b)) 0 (1 : ℝ)) : E × E').2 := by
  rw [mfderiv_totalSpaceMk_add_smul_apply_one]
  -- Tangent spaces of products are the model products `E × F` and `E × E'` by definition, so both
  -- sides are the second component of `dΦ_w (0, b)`, for `b` read in the trivialization.
  rfl

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- A map `Φ` from the total space to `M × N` which is differentiable at `w` and covers the identity
of `M` near `w` keeps the components of tangent vectors along `M`: `(dΦ_w ζ).1 = ζ.1`. -/
theorem fst_mfderiv_apply_of_proj_eq {Φ : TotalSpace F V → M × N} {w : TotalSpace F V}
    (hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w)
    (hproj : ∀ᶠ z in 𝓝 w, (Φ z).1 = z.proj) (ζ : TangentSpace (I.prod 𝓘(ℝ, F)) w) :
    (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w ζ : E × E').1 = (ζ : E × F).1 := by
  have h := TauCeti.mfderiv_apply_mfderiv_of_eventuallyEq_comp (Φ := Prod.fst) (Ψ := Φ)
    (κ := TotalSpace.proj) hproj mdifferentiableAt_fst hΦ ζ
  rw [mfderiv_fst, Bundle.mfderiv_proj_apply] at h
  -- `ContinuousLinearMap.fst` on the tangent space of `M × N` is the first component in the model
  -- product `E × E'`, which is that tangent space by definition.
  exact h

end TauCeti.Manifold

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

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [T2Space M] [ContMDiffVectorBundle ∞ F V I] [IsManifold I' ∞ N] in
/-- The fibre derivative as the velocity at `0` of the curve `r ↦ (Φ (w + r • b)).2`. -/
private theorem mk_fiberwiseDeriv_eq {Φ : TotalSpace F V → M × N} {w : TotalSpace F V}
    (hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w) (b : V w.proj) :
    (⟨(Φ w).2, fiberwiseDeriv I I' Φ w b⟩ : TangentBundle I' N) =
      ⟨(Φ (TotalSpace.mk' F w.proj (w.snd + (0 : ℝ) • b))).2,
        mfderiv 𝓘(ℝ) I' (fun r : ℝ ↦ (Φ (TotalSpace.mk' F w.proj (w.snd + r • b))).2) 0
          (1 : ℝ)⟩ := by
  have h0 : TotalSpace.mk' F w.proj (w.snd + (0 : ℝ) • b) = w := by simp
  have hd := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (g := fun z ↦ (Φ z).2)
    (mdifferentiableAt_snd.comp w hΦ) (hasMFDerivAt_totalSpaceMk_add_smul (IB := I) (F := F)
      w.proj w.snd b).mdifferentiableAt h0 (1 : ℝ)
  refine Bundle.TotalSpace.ext (congrArg (fun z ↦ (Φ z).2) h0.symm) (heq_of_eq ?_)
  -- The tangent spaces of `N` at the two base points are both `E'` by definition.
  exact (fiberwiseDeriv_apply Φ w b).trans ((hΦ.mfderiv_snd_apply _).symm.trans hd.symm)

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiniteDimensional ℝ E] [T2Space M] in
/-- The fibre derivative of a map `Φ : V → M × N` which is smooth at `w₀` sends a field
`b w ∈ V_{π w}` which is smooth in `w` to a smooth vector field along `(Φ ·).2`. -/
theorem _root_.TauCeti.Manifold.contMDiffAt_fiberwiseDeriv_apply {Φ : TotalSpace F V → M × N}
    {w₀ : TotalSpace F V} (hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') ∞ Φ w₀)
    {b : Π w : TotalSpace F V, V w.proj}
    (hb : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun w ↦ TotalSpace.mk' F w.proj (b w)) w₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) I'.tangent ∞ (fun w : TotalSpace F V ↦
      (⟨(Φ w).2, fiberwiseDeriv I I' Φ w (b w)⟩ : TangentBundle I' N)) w₀ := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold (I.prod 𝓘(ℝ, F)) 1 (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := I) F V
  -- The translates `w + r • b w`, jointly smooth in `r` and `w`.
  have hc : ContMDiffAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × TotalSpace F V ↦ TotalSpace.mk' F q.2.proj (q.2.snd + q.1 • b q.2))
      (0, w₀) := by
    have hid : ContMDiffAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : ℝ × TotalSpace F V ↦ TotalSpace.mk' F (E := V) q.2.proj q.2.snd) (0, w₀) :=
      contMDiffAt_snd
    exact hid.add_sectionAlong
      (contMDiffAt_fst.smul_totalSpace (hb.comp ((0 : ℝ), w₀) contMDiffAt_snd))
  -- The fibre derivative is the variation field at `0` of their images under `(Φ ·).2`.
  let f (r : ℝ) (w : TotalSpace F V) : N := (Φ (TotalSpace.mk' F w.proj (w.snd + r • b w))).2
  have hf : ContMDiffAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) I' ∞ (Function.uncurry f) (0, w₀) :=
    contMDiffAt_snd.comp ((0 : ℝ), w₀) (ContMDiffAt.comp_of_eq hΦ hc (by simp))
  -- `Φ` is differentiable near `w₀`, where the variation field is the fibre derivative.
  have : IsManifold (I.prod I') 1 (M × N) := .of_le (n := ∞) (by simp)
  have hΦ₁ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hΦ.of_le (by simp))
  refine (TauCeti.contMDiffAt_familyVariationField (m := ∞) hf (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hΦ₁] with w hw
  rw [TauCeti.familyVariationField_apply, curveVelocity_apply]
  exact mk_fiberwiseDeriv_eq (hw.mdifferentiableAt (by simp)) (b w)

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
          ((B (Φ w).2).comp (fiberwiseDeriv I I' Φ w)))) Φ.source := by
  have : IsManifold (I.prod 𝓘(ℝ, F)) ∞ (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := I) F V
  refine contMDiffOn_hom_along_of_forall_contMDiff le_rfl le_rfl (contMDiff_proj V)
    fun s hs w₀ hw₀ ↦ ContMDiffAt.contMDiffWithinAt ?_
  have hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') ∞ Φ w₀ :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hw₀)
  have hL : ContMDiffAt (I.prod 𝓘(ℝ, F)) I'.tangent ∞ (fun w : TotalSpace F V ↦
      (⟨(Φ w).2, fiberwiseDeriv I I' Φ w (s w)⟩ : TangentBundle I' N)) w₀ :=
    contMDiffAt_fiberwiseDeriv_apply hΦ (hs w₀)
  have h₂ : ContMDiffAt (I.prod 𝓘(ℝ, F)) I'.tangent ∞ (fun w : TotalSpace F V ↦
      (⟨(Φ w).2, B (Φ w).2 (fiberwiseDeriv I I' Φ w (s w))⟩ : TangentBundle I' N)) w₀ :=
    ((hB _).comp w₀ (contMDiffAt_snd.comp w₀ hΦ)).clm_bundle_apply hL
  simp only [ContinuousLinearMap.comp_apply]
  exact cov.contMDiffAt_fiberwiseChartVertical_apply hproj hw₀ h₂

end Smooth

end CovariantDerivative
