/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Convex.SecondDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Legendre map of a Lagrangian

A *Lagrangian* on a manifold `M` is a function `L : TM → 𝕜` on its tangent bundle. Restricting `L`
to the tangent space `T_x M`, a vector space, and differentiating there gives its **fibre
derivative**, or **Legendre map**, `FL : TM → T*M`
(`TauCeti.legendreMap`): a tangent vector `v` at `x` goes to the covector at `x`

`FL(v)(w) = d/dt|_(t=0) L(v + t w)`,

the derivative at `v` of `L` restricted to the fibre `T_x M`. This needs no chart or connection,
since only derivatives along a single fibre occur, and it covers the identity of `M`. In a bundle
chart with coordinates `(q, v)` it is the partial derivative `(q, v) ↦ (q, ∂L/∂v)` of the local
Lagrangian `L ∘ (chart)⁻¹` (`TauCeti.extChartAt_legendreMap_extChartAt_symm`), so it loses one
degree of smoothness: if `L` is `C^n` then `FL` is `C^m` whenever `m + 1 ≤ n`
(`TauCeti.contMDiff_legendreMap`).

The Legendre map carries the canonical structures of `T*M` back to `TM`. The **energy** of `L` is
`E_L(v) = FL(v)(v) - L(v)` (`TauCeti.lagrangianEnergy`), and for real smooth `L` the **Cartan
one-form** `θ_L = FL^*λ` (`TauCeti.cartanForm`) and **Cartan two-form** `ω_L = -dθ_L`
(`TauCeti.cartanTwoForm`) are the pullbacks of the Liouville form `λ` and of the canonical
symplectic form `ω = -dλ` of the cotangent bundle (`TauCeti.mpullback_legendreMap_symplecticForm`).
Explicitly `θ_L(v)(ξ) = FL(v)(dπ ξ)` (`TauCeti.cartanForm_apply`). These are the structures
through which a Lagrangian system on `TM` is compared with a Hamiltonian system on `T*M`: when `FL`
is a diffeomorphism, the corresponding Hamiltonian is `E_L ∘ FL⁻¹`. On a boundaryless manifold,
read in a tangent-bundle chart with local Lagrangian `ℓ`, the differential of `FL` is that of the
Legendre map of `ℓ` (`TauCeti.mfderiv_legendreMap_eq_fderiv_linearLegendreMap`), `dE_L` is the
derivative of the local energy (`TauCeti.mvfderiv_lagrangianEnergy_eq_fderiv`), and `ω_L` is the
pullback of the canonical form of `E × E'` by that differential
(`TauCeti.eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap`).

Differentiating the Legendre map once more along the fibre gives the **fibre Hessian**
(`TauCeti.fiberHessian`): at a tangent vector `v` at `x` it is the bilinear form on `T_x M` given by
the second derivative at `v` of `L` restricted to `T_x M`, in coordinates the matrix
`∂²L/∂v∂v`. A Lagrangian is **regular** when all its fibre Hessians are invertible
(`TauCeti.IsRegularLagrangian`). Regularity is exactly the condition for inverting the Legendre
map locally, which relates the Lagrangian and Hamiltonian descriptions of a mechanical system. In
bundle charts with coordinates `(q, v)` and `(q, p)`, the differential of `FL` at a tangent vector
has the block lower triangular form `(δq, δv) ↦ (δq, ∂²L/∂q∂v δq + ∂²L/∂v∂v δv)`, so it is
invertible exactly when the fibre Hessian there is
(`TauCeti.isInvertible_mfderiv_legendreMap_iff`). By the inverse function theorem, the Legendre
map of a `C^(m+1)` Lagrangian, `1 ≤ m`, is a `C^m` local diffeomorphism at an interior tangent
vector exactly when the fibre Hessian there is invertible
(`TauCeti.isLocalDiffeomorphAt_legendreMap_iff`); on a boundaryless manifold it is a local
diffeomorphism exactly when the Lagrangian is regular
(`TauCeti.isLocalDiffeomorph_legendreMap_iff`), so for a smooth regular Lagrangian it is a smooth
local diffeomorphism (`TauCeti.IsRegularLagrangian.isLocalDiffeomorph_legendreMap`) and the Cartan
two-form `ω_L = FL^*ω` is symplectic (`TauCeti.IsRegularLagrangian.isSymplectic_cartanTwoForm`).

Subtracting a potential `V : M → 𝕜` changes neither the Legendre map, nor the fibre Hessian, nor the
Cartan forms, and adds `V` to the energy (`TauCeti.legendreMap_sub_comp_proj`,
`TauCeti.fiberHessian_sub_comp_proj`, `TauCeti.cartanForm_sub_comp_proj`,
`TauCeti.cartanTwoForm_sub_comp_proj`, `TauCeti.lagrangianEnergy_sub_comp_proj`).
The basic example is the Lagrangian `L(v) = ½ g(v, v) - V(x)` of a mechanical system with kinetic
energy given by a fibrewise symmetric bilinear form `g`, such as the `inner` field of a Riemannian
metric (`TauCeti.mechanicalLagrangian`). Its Legendre map is `v ↦ g(v, ·)`, the index-lowering map
of `g`, and its energy is the total energy `½ g(v, v) + V(x)`
(`TauCeti.legendreMap_mechanicalLagrangian`, `TauCeti.legendreMap_mechanicalLagrangian_snd`,
`TauCeti.lagrangianEnergy_mechanicalLagrangian`).
Its fibre Hessian is `g` itself (`TauCeti.fiberHessian_mechanicalLagrangian`), so it is regular
exactly when each `g x` is invertible as a map from `T_x M` onto its continuous dual
(`TauCeti.isRegularLagrangian_mechanicalLagrangian_iff`). On a finite-dimensional manifold this
means `g` is nondegenerate, and holds in particular when `g` is positive definite, as for a
Riemannian metric (`TauCeti.isRegularLagrangian_mechanicalLagrangian`).

## Main declarations

* `TauCeti.legendreMap`: the fibre derivative `FL : TM → T*M` of a Lagrangian.
* `TauCeti.contMDiff_legendreMap`: `FL` is `C^m` when `L` is `C^n` and `m + 1 ≤ n`.
* `TauCeti.extChartAt_legendreMap_extChartAt_symm`: in a tangent-bundle chart, `FL` is the
  Legendre map `TauCeti.linearLegendreMap` of the local Lagrangian.
* `TauCeti.lagrangianEnergy`: the energy `E_L(v) = FL(v)(v) - L(v)`, with
  `TauCeti.contMDiff_lagrangianEnergy`.
* `TauCeti.fiberHessian`, `TauCeti.IsRegularLagrangian`: the fibre Hessian of a Lagrangian, and
  regular Lagrangians; `TauCeti.fiberHessian_apply_comm`: the fibre Hessian is symmetric.
* `TauCeti.injective_legendreMap_of_fiberHessian_pos`,
  `TauCeti.isRegularLagrangian_of_fiberHessian_pos`: positive definite fibre Hessians make the
  Legendre map injective, and, in finite dimensions, the Lagrangian regular.
* `TauCeti.mvfderiv_lagrangianEnergy_vertical`: the derivative of the energy along the vertical
  vector at `v` with fibre direction `u` is `∂²L/∂v∂v (u, v)`.
* `TauCeti.isInvertible_mfderiv_legendreMap_iff`: the differential of `FL` is invertible exactly
  where the fibre Hessian is.
* `TauCeti.isLocalDiffeomorphAt_legendreMap_iff`, `TauCeti.isLocalDiffeomorph_legendreMap_iff`:
  `FL` is a local diffeomorphism at a tangent vector exactly when the fibre Hessian there is
  invertible, and everywhere exactly when the Lagrangian is regular, with
  `TauCeti.IsRegularLagrangian.isLocalDiffeomorph_legendreMap` for smooth `L`.
* `TauCeti.cartanForm`, `TauCeti.cartanTwoForm`: the Cartan forms `θ_L = FL^*λ` and
  `ω_L = -dθ_L = FL^*ω`.
* `TauCeti.IsRegularLagrangian.isSymplectic_cartanTwoForm`: `ω_L` is symplectic for a smooth
  regular Lagrangian.
* `TauCeti.mfderiv_legendreMap_eq_fderiv_linearLegendreMap`,
  `TauCeti.mvfderiv_lagrangianEnergy_eq_fderiv`,
  `TauCeti.eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap`: on a boundaryless manifold, the
  differentials of `FL` and `E_L`, and `ω_L`, in a tangent-bundle chart.
* `TauCeti.mechanicalLagrangian`: the Lagrangian `½ g(v, v) - V(x)`, with its Legendre map,
  energy and fibre Hessian, and its regularity for `g` invertible onto the dual, in particular
  for positive definite `g` in finite dimensions.

## References

* R. Abraham, J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.5.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 7.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

section LegendreMap

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The **Legendre map**, or fibre derivative, `FL : TM → T*M` of a Lagrangian `L : TM → 𝕜`: it
sends a tangent vector `v` at `x` to the covector at `x` given by the derivative at `v` of the
restriction of `L` to the tangent space `T_x M`. -/
def legendreMap (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[𝕜] 𝕜) v.proj
    (fderiv 𝕜 (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.snd)

/-- The Legendre map covers the identity of the base. -/
@[simp]
theorem proj_legendreMap (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    (legendreMap L v).proj = v.proj :=
  (rfl)

/-- The covector `FL(v)` is the derivative at `v` of `L` restricted to the fibre through `v`. -/
theorem legendreMap_snd (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    (legendreMap L v).snd = fderiv 𝕜 (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.snd :=
  (rfl)

/-- The Legendre transform of `v` is the covector at the base point of `v` given by the derivative
of `L` restricted to the fibre through `v`. -/
theorem legendreMap_def (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    legendreMap L v = TotalSpace.mk' (E →L[𝕜] 𝕜) v.proj
      (fderiv 𝕜 (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.snd) :=
  (rfl)

/-- **The Legendre map in a trivialization.** Read in a trivialization `e` of the tangent bundle,
the covector `FL(v)` is the derivative of `u ↦ L(e⁻¹(x, u))` at the fibre coordinate of `v`. -/
private theorem legendreMap_snd_comp_symmL [IsManifold I 1 M] (L : TangentBundle I M → 𝕜)
    {x₀ : M} {v : TangentBundle I M}
    (hv : v.proj ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ((legendreMap L v).snd ∘L (trivializationAt E (TangentSpace I) x₀).symmL 𝕜 v.proj :
        E →L[𝕜] 𝕜) =
      fderiv 𝕜 (fun u : E ↦ L (TotalSpace.mk' E v.proj
        ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜 v.proj u)))
        (trivializationAt E (TangentSpace I) x₀ v).2 := by
  set e := trivializationAt E (TangentSpace I) x₀
  set A : E ≃L[𝕜] E := e.continuousLinearEquivAt 𝕜 v.proj hv
  have hA : ((A.symm : E →L[𝕜] E) : E → E) = e.symmL 𝕜 v.proj :=
    e.symm_continuousLinearEquivAt_eq hv
  have hfun : (fun u : E ↦ L (TotalSpace.mk' E v.proj (e.symmL 𝕜 v.proj u))) =
      (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) ∘ A.symm := by
    funext u
    simp [← hA]
  have hv2 : A.symm (e v).2 = v.snd := e.symm_proj_apply v hv
  rw [hfun, A.symm.comp_right_fderiv, hv2]
  ext u
  exact congrArg (fderiv 𝕜 (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.snd)
    (congrFun hA u).symm

/-- **The Legendre map is smooth.** If the Lagrangian `L` is `C^n`, its Legendre map is `C^m`
whenever `m + 1 ≤ n`: in bundle coordinates it is the partial derivative of `L` along the fibres. -/
theorem contMDiff_legendreMap [IsManifold I 2 M] {L : TangentBundle I M → 𝕜}
    {m n : WithTop ℕ∞} (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L) (hmn : m + 1 ≤ n) :
    ContMDiff I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) m (legendreMap L) := by
  intro v₀
  set e := trivializationAt E (TangentSpace I) v₀.proj
  have hbase := TotalSpace.eventually_proj_mem_baseSet_trivializationAt v₀
  have hg := TotalSpace.contMDiffAt_trivializationAt_snd (IB := I) (n := m) v₀
  have hk : ContMDiffAt (I.tangent.prod 𝓘(𝕜, E)) I.tangent n
      (fun p : TangentBundle I M × E ↦ TotalSpace.mk' E p.1.proj (e.symmL 𝕜 p.1.proj p.2))
      (v₀, (e v₀).2) := by
    have hproj : ContMDiffAt (I.tangent.prod 𝓘(𝕜, E)) I n
        (fun p : TangentBundle I M × E ↦ p.1.proj) (v₀, (e v₀).2) :=
      (contMDiffAt_proj (TangentSpace I)).comp (v₀, (e v₀).2)
        (contMDiffAt_fst (I := I.tangent) (J := 𝓘(𝕜, E)))
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hproj,
      contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds hbase] with p hp
    rw [Trivialization.symmL_apply _ hp, Trivialization.apply_mk_symm _ hp]
  have hd := ContMDiffAt.mfderiv (fun v u ↦ L (TotalSpace.mk' E v.proj (e.symmL 𝕜 v.proj u)))
    (fun v ↦ (e v).2) ((hL _).comp _ hk) hg hmn
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_proj (TangentSpace I), hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hbase] with v hv
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  simp +unfoldPartialApp only [inTangentCoordinates, mfderiv_eq_fderiv]
  -- Tangent coordinates on a model space are trivial. The coordinate lemma is stated for linear
  -- maps between model spaces, so it applies to these tangent-space maps only up to unfolding
  -- `TangentSpace`, which `erw` performs.
  erw [inCoordinates_tangent_bundle_core_model_space (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, 𝕜))]
  ext u
  exact DFunLike.congr_fun (legendreMap_snd_comp_symmL L hv) u

/-- The **energy** `E_L(v) = FL(v)(v) - L(v)` of a Lagrangian `L`, where `FL` is its Legendre
map. -/
def lagrangianEnergy (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) : 𝕜 :=
  (legendreMap L v).snd v.snd - L v

/-- The energy is the Legendre map paired with the velocity, minus the Lagrangian. -/
theorem lagrangianEnergy_apply (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    lagrangianEnergy L v = (legendreMap L v).snd v.snd - L v :=
  (rfl)

/-- Subtracting a potential, a function of the base point only, does not change the Legendre
map. -/
@[simp]
theorem legendreMap_sub_comp_proj (L : TangentBundle I M → 𝕜) (V : M → 𝕜) :
    legendreMap (fun v ↦ L v - V v.proj) = legendreMap L := by
  funext v
  refine CotangentBundle.ext rfl fun w ↦ ?_
  rw [legendreMap_snd, legendreMap_snd]
  exact DFunLike.congr_fun
    (fderiv_sub_const (f := fun w : E ↦ L (TotalSpace.mk' E v.proj w)) (V v.proj)) w

/-- Subtracting a potential `V` from a Lagrangian adds `V` to its energy. -/
@[simp]
theorem lagrangianEnergy_sub_comp_proj (L : TangentBundle I M → 𝕜) (V : M → 𝕜)
    (v : TangentBundle I M) :
    lagrangianEnergy (fun v ↦ L v - V v.proj) v = lagrangianEnergy L v + V v.proj := by
  rw [lagrangianEnergy_apply, lagrangianEnergy_apply, legendreMap_sub_comp_proj]
  ring

/-- **The energy is smooth.** If the Lagrangian `L` is `C^n`, its energy is `C^m` whenever
`m + 1 ≤ n`. -/
theorem contMDiff_lagrangianEnergy [IsManifold I 2 M] {L : TangentBundle I M → 𝕜}
    {m n : WithTop ℕ∞} (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L) (hmn : m + 1 ≤ n) :
    ContMDiff I.tangent 𝓘(𝕜, 𝕜) m (lagrangianEnergy L) := by
  -- Apply the covector `FL(v)` to `v` as sections of bundles over `TM`, then read off the scalar.
  exact fun v ↦ ((contMDiff_legendreMap hL hmn v).clm_bundle_apply_scalar
    (v := fun v : TangentBundle I M ↦ v.snd) (contMDiff_id v)).sub
      (hL.of_le (le_self_add.trans hmn) v)

end LegendreMap

section FiberHessian

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The **fibre Hessian** of a Lagrangian `L : TM → 𝕜` at a tangent vector `v` at `x`: the second
derivative at `v` of the restriction of `L` to the tangent space `T_x M`. It is a bilinear form on
`T_x M`, the derivative at `v` of the Legendre map restricted to this fibre
(`TauCeti.fiberHessian_eq_fderiv_legendreMap`). -/
def fiberHessian (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    TangentSpace I v.proj →L[𝕜] TangentSpace I v.proj →L[𝕜] 𝕜 :=
  fderiv 𝕜 (fderiv 𝕜 (fun w : E ↦ L (TotalSpace.mk' E v.proj w))) v.snd

/-- The fibre Hessian is the second derivative of the Lagrangian restricted to a fibre. -/
theorem fiberHessian_def (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    fiberHessian L v = fderiv 𝕜 (fderiv 𝕜 (fun w : E ↦ L (TotalSpace.mk' E v.proj w))) v.snd :=
  (rfl)

/-- The fibre Hessian is the derivative of the Legendre map along the fibre: on `T_x M` the
Legendre map is the derivative of `L`, so its derivative at `v` is the fibre Hessian. -/
theorem fiberHessian_eq_fderiv_legendreMap (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    fiberHessian L v =
      fderiv 𝕜 (fun w : E ↦ ((legendreMap L (TotalSpace.mk' E v.proj w)).snd : E →L[𝕜] 𝕜)) v.snd :=
  (rfl)

/-- Subtracting a potential, a function of the base point only, does not change the fibre
Hessian. -/
@[simp]
theorem fiberHessian_sub_comp_proj (L : TangentBundle I M → 𝕜) (V : M → 𝕜) :
    fiberHessian (fun v ↦ L v - V v.proj) = fiberHessian L := by
  funext v
  rw [fiberHessian_def, fiberHessian_def]
  congr 1
  exact funext fun w ↦
    fderiv_sub_const (𝕜 := 𝕜) (f := fun w : E ↦ L (TotalSpace.mk' E v.proj w)) (V v.proj)

/-- **The fibre Hessian is symmetric**: `∂²L/∂v∂v (u, w) = ∂²L/∂v∂v (w, u)` for a Lagrangian of
class `minSmoothness 𝕜 2`, that is `C²` over `ℝ` or `ℂ`, by symmetry of second derivatives. -/
theorem fiberHessian_apply_comm [IsManifold I 1 M] {n : WithTop ℕ∞}
    (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L) (hn : minSmoothness 𝕜 2 ≤ n)
    (v : TangentBundle I M) (u w : TangentSpace I v.proj) :
    fiberHessian L v u w = fiberHessian L v w u :=
  (contMDiff_iff_contDiff.1 (hL.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id v.proj))
    ).contDiffAt.isSymmSndFDerivAt hn u w

/-- A Lagrangian `L : TM → 𝕜` is **regular** when its fibre Hessian is invertible at every
tangent vector: contraction with the fibre Hessian is an isomorphism from each tangent space onto
its dual. -/
def IsRegularLagrangian (L : TangentBundle I M → 𝕜) : Prop :=
  ∀ v : TangentBundle I M, (fiberHessian L v).IsInvertible

/-- A Lagrangian is regular exactly when its fibre Hessian is invertible at every tangent
vector. -/
theorem isRegularLagrangian_iff {L : TangentBundle I M → 𝕜} :
    IsRegularLagrangian L ↔ ∀ v : TangentBundle I M, (fiberHessian L v).IsInvertible :=
  Iff.rfl

/-- Subtracting a potential does not change whether a Lagrangian is regular. -/
@[simp]
theorem isRegularLagrangian_sub_comp_proj_iff {L : TangentBundle I M → 𝕜} {V : M → 𝕜} :
    IsRegularLagrangian (fun v ↦ L v - V v.proj) ↔ IsRegularLagrangian L := by
  simp only [isRegularLagrangian_iff, fiberHessian_sub_comp_proj]

end FiberHessian

section PositiveDefinite

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : TangentBundle I M → ℝ}

/-- **A Lagrangian with positive definite fibre Hessians has an injective Legendre map**:
`0 < ∂²L/∂v∂v (u, u)` for every tangent vector `v` and every nonzero `u` in its tangent space
forces `FL(v) ≠ FL(w)` for `v ≠ w`. No smoothness of `L` and no finite dimensionality is
needed. -/
theorem injective_legendreMap_of_fiberHessian_pos
    (hpos : ∀ (v : TangentBundle I M) (u : TangentSpace I v.proj), u ≠ 0 →
      0 < fiberHessian L v u u) :
    Function.Injective (legendreMap L) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain rfl : x = y := by simpa using congrArg TotalSpace.proj h
  have hinj := injOn_fderiv_of_fderiv_fderiv_pos (η := fun w : E ↦ L (TotalSpace.mk' E x w))
    convex_univ fun u _ w hw ↦ by
      have hu := hpos (TotalSpace.mk' E x u) w hw
      rwa [fiberHessian_def] at hu
  have hsnd := eq_of_heq (TotalSpace.ext_iff.1 h).2
  rw [legendreMap_snd, legendreMap_snd] at hsnd
  obtain rfl : a = b := hinj (mem_univ a) (mem_univ b) hsnd
  rfl

/-- **A Lagrangian with positive definite fibre Hessians is regular**, on a finite-dimensional
manifold: a bilinear form with `0 < ∂²L/∂v∂v (u, u)` for every `u ≠ 0` is invertible onto the
dual. -/
theorem isRegularLagrangian_of_fiberHessian_pos [FiniteDimensional ℝ E]
    (hpos : ∀ (v : TangentBundle I M) (u : TangentSpace I v.proj), u ≠ 0 →
      0 < fiberHessian L v u u) :
    IsRegularLagrangian L :=
  fun v ↦ ContinuousLinearMap.isInvertible_of_pos (hpos v)

end PositiveDefinite

section Differential

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {L : TangentBundle I M → 𝕜} {n : WithTop ℕ∞}

/-- In bundle charts, the differential of the Legendre map keeps the base coordinate, because the
Legendre map covers the identity of `M`. -/
theorem fst_comp_mfderiv_legendreMap (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L)
    (hn : 2 ≤ n) (v : TangentBundle I M) :
    ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜) ∘L
        mfderiv I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (legendreMap L) v =
      ContinuousLinearMap.fst 𝕜 E E := by
  have hcomp := mfderiv_comp v
    ((contMDiff_proj (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) _).mdifferentiableAt one_ne_zero)
    ((contMDiff_legendreMap (m := 1) hL (by simpa [one_add_one_eq_two] using hn) v
      ).mdifferentiableAt one_ne_zero)
  have hπ : π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) ∘ legendreMap L =
      π E (TangentSpace I) :=
    funext (proj_legendreMap L)
  rw [hπ, Bundle.mfderiv_proj, Bundle.mfderiv_proj] at hcomp
  exact hcomp.symm

/-- **The differential of the Legendre map on vertical vectors.** In bundle charts, the
differential of the Legendre map at `v` sends the vertical vector with fibre coordinate `w` to the
vertical covector with fibre coordinate the fibre Hessian `∂²L/∂v∂v` applied to `w`. It is stated
for the differential `T` read as a map between the model spaces of the charts. -/
theorem mfderiv_legendreMap_vertical (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L)
    (hn : 2 ≤ n) (v : TangentBundle I M) {T : E × E →L[𝕜] E × (E →L[𝕜] 𝕜)}
    (hT : mfderiv I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (legendreMap L) v = T)
    (w : TangentSpace I v.proj) :
    T (0, (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt 𝕜 v.proj w) =
      (0, (trivializationAt (E →L[𝕜] 𝕜) (fun x ↦ TangentSpace I x →L[𝕜] 𝕜) v.proj
        ).continuousLinearMapAt 𝕜 v.proj (fiberHessian L v w)) := by
  have hn1 : 1 + 1 ≤ n := by simpa [one_add_one_eq_two] using hn
  -- The line through `v` in its fibre, in the direction `w`.
  let γ : 𝕜 → TangentBundle I M := fun r ↦ TotalSpace.mk' E v.proj (v.snd + r • w)
  have hγ : HasMFDerivAt 𝓘(𝕜) I.tangent γ 0 ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
      ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt 𝕜 v.proj w)) :=
    TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul (F := E) (V := TangentSpace I) v.proj v.snd
        w
  have hγ0 : γ 0 = v := by simp [γ]
  -- The fibre `TangentSpace I v.proj` is `E` by definition: `a₀` and `b` are `v.2` and `w` read
  -- as vectors of `E`, so that `HasFDerivAt.hasLineDerivAt` on `E` applies to them.
  let a₀ : E := v.snd
  let b : E := w
  -- On the fibre through `v`, the Legendre map is the derivative `D` of the restricted
  -- Lagrangian, whose own derivative at `v` is the fibre Hessian `Hs`, read on `E`.
  let D : E → E →L[𝕜] 𝕜 := fderiv 𝕜 (fun u : E ↦ L (TotalSpace.mk' E v.proj u))
  let Hs : E →L[𝕜] E →L[𝕜] 𝕜 := fderiv 𝕜 D a₀
  have hD : HasFDerivAt D Hs a₀ :=
    (((contMDiff_iff_contDiff.1 (hL.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id v.proj))
      ).fderiv_right (m := 1) hn1).differentiable one_ne_zero _).hasFDerivAt
  -- `HasLineDerivAt` unfolds to the derivative at `0` along the line `r ↦ a₀ + r • b`.
  have hline : HasDerivAt (fun r : 𝕜 ↦ D (a₀ + r • b)) (Hs b) 0 := hD.hasLineDerivAt b
  -- The Legendre map sends the line to the curve of covectors `r ↦ D (a₀ + r • b)` in the fibre
  -- over `v.proj`. The step after `legendreMap_def` is `rfl` because `TangentSpace I v.proj` is
  -- `E`.
  have hcurve : legendreMap L ∘ γ =
      fun r : 𝕜 ↦ TotalSpace.mk' (E →L[𝕜] 𝕜) v.proj (D (a₀ + r • b)) := by
    funext r
    rw [Function.comp_apply, legendreMap_def]
    rfl
  -- The velocity of this curve at `0` is `(0, ∂²L/∂v∂v w)` in the bundle chart.
  have hFLγ : HasMFDerivAt 𝓘(𝕜) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (legendreMap L ∘ γ) 0
      ((ContinuousLinearMap.inr 𝕜 E (E →L[𝕜] 𝕜)).comp
        (ContinuousLinearMap.toSpanSingleton 𝕜 (Hs b))) := by
    rw [hcurve]
    exact CotangentBundle.hasMFDerivAt_mk (I := I) v.proj hline.hasFDerivAt.hasMFDerivAt
  have hTγ : HasMFDerivAt I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (legendreMap L) (γ 0) T := by
    rw [hγ0, ← hT]
    exact ((contMDiff_legendreMap (m := 1) hL hn1 v).mdifferentiableAt one_ne_zero).hasMFDerivAt
  -- Both `T` composed with the velocity of the line and the velocity of the curve of covectors
  -- are the derivative of `legendreMap L ∘ γ` at `0`.
  have hEq : T.comp ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
        ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt 𝕜 v.proj w)) =
      (ContinuousLinearMap.inr 𝕜 E (E →L[𝕜] 𝕜)).comp
        (ContinuousLinearMap.toSpanSingleton 𝕜 (Hs b)) :=
    (hTγ.comp 0 hγ).mfderiv.symm.trans hFLγ.mfderiv
  have h := DFunLike.congr_fun hEq 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.toSpanSingleton_apply] at h
  rw [CotangentBundle.continuousLinearMapAt_trivializationAt_self, fiberHessian_def]
  exact h

/-- **The derivative of the energy on vertical vectors.** The derivative of the energy along the
vertical vector at `v` with fibre direction `u` is `Hess_v(u, v)`. The vertical vector is the
velocity of the line `r ↦ v + r u` in the fibre, read in the preferred chart at `v`
(`TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul`). -/
theorem mvfderiv_lagrangianEnergy_vertical (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L)
    (hn : 2 ≤ n) (v : TangentBundle I M) (u : TangentSpace I v.proj) :
    mvfderiv I.tangent (lagrangianEnergy L) v
      ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt 𝕜 v.proj u) =
      fiberHessian L v u v.snd := by
  have hn1 : 1 + 1 ≤ n := by simpa [one_add_one_eq_two] using hn
  obtain ⟨x, a⟩ := v
  -- On the fibre over `x`, `E_L(w) = D(w)(w) - f(w)` for `f = L|_{T_x M}` and `D = df`.
  have hγ := TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul (F := E)
    (V := TangentSpace I) (IB := I) x a u
  let f : E → 𝕜 := fun w ↦ L (TotalSpace.mk' E x w)
  have hf : ContDiff 𝕜 n f :=
    contMDiff_iff_contDiff.1 (hL.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id x))
  -- The fibre `TangentSpace I x` is `E` by definition: `b` and `a₀` are `u` and `a` read as
  -- vectors of `E`, so that `fderiv` on `E` applies to them.
  let b : E := u
  let a₀ : E := a
  let D : E → E →L[𝕜] 𝕜 := fderiv 𝕜 f
  have hHess : fiberHessian L ⟨x, a⟩ = fderiv 𝕜 D a₀ := fiberHessian_def L _
  have hD : HasFDerivAt D (fderiv 𝕜 D a₀) a₀ :=
    ((hf.fderiv_right (m := 1) hn1).differentiable one_ne_zero _).hasFDerivAt
  have hc : HasDerivAt (fun r : 𝕜 ↦ a₀ + r • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const b).const_add (a₀ : E)
  have hD' : HasDerivAt (fun r : 𝕜 ↦ D (a₀ + r • b)) (fderiv 𝕜 D a₀ b) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hf' : HasDerivAt (fun r : 𝕜 ↦ f (a₀ + r • b)) (D a₀ b) 0 :=
    ((hf.differentiable (ne_bot_of_le_ne_bot two_ne_zero hn)) a₀).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hc (by simp)
  have hE : HasDerivAt (fun r : 𝕜 ↦ lagrangianEnergy L (TotalSpace.mk' E x (a + r • u)))
      (fderiv 𝕜 D a₀ b a₀) 0 := by
    have h := (hD'.clm_apply hc).sub hf'
    simp only [zero_smul, add_zero, add_sub_cancel_right] at h
    convert h using 1
    funext r
    rw [lagrangianEnergy_apply, legendreMap_snd]
    simp only [f, D, a₀, b, Pi.sub_apply]
    -- The two sides differ only in reading the fibre `TangentSpace I x` as `E`.
    rfl
  have hEd := Manifold.hasDerivAt_comp_curve (g := lagrangianEnergy L)
    (((contMDiff_lagrangianEnergy (m := 1) hL hn1) _).mdifferentiableAt one_ne_zero) hγ
  have h := hEd.unique hE
  have h0 : (TotalSpace.mk' E x (a + (0 : 𝕜) • u) : TangentBundle I M) = ⟨x, a⟩ := by simp
  rw [h0] at h
  rw [hHess]
  exact h

/-- **The differential of the Legendre map is invertible exactly where the fibre Hessian is.** In
bundle charts the differential of `FL` is block lower triangular, keeping the base coordinate and
acting on fibre coordinates by the fibre Hessian, up to the trivializations over `v.proj`. -/
theorem isInvertible_mfderiv_legendreMap_iff (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L)
    (hn : 2 ≤ n) (v : TangentBundle I M) :
    (mfderiv I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (legendreMap L) v).IsInvertible ↔
      (fiberHessian L v).IsInvertible := by
  -- Read the differential as a map between the model spaces of the charts.
  obtain ⟨T, hT⟩ : ∃ T : E × E →L[𝕜] E × (E →L[𝕜] 𝕜),
      mfderiv I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (legendreMap L) v = T := ⟨_, rfl⟩
  set eT := trivializationAt E (TangentSpace I) v.proj
  set eC := trivializationAt (E →L[𝕜] 𝕜) (fun x ↦ TangentSpace I x →L[𝕜] 𝕜) v.proj
  have hxT : v.proj ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hxC : v.proj ∈ eC.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let A : E ≃L[𝕜] E := eT.continuousLinearEquivAt 𝕜 v.proj hxT
  let B : (E →L[𝕜] 𝕜) ≃L[𝕜] (E →L[𝕜] 𝕜) := eC.continuousLinearEquivAt 𝕜 v.proj hxC
  let Hs : E →L[𝕜] E →L[𝕜] 𝕜 := fiberHessian L v
  have hfst : ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜) ∘L T = ContinuousLinearMap.fst 𝕜 E E :=
    hT ▸ fst_comp_mfderiv_legendreMap hL hn v
  -- The diagonal block of `T` is the fibre Hessian, read in the trivializations over `v.proj`.
  have hblock : ContinuousLinearMap.snd 𝕜 E (E →L[𝕜] 𝕜) ∘L T ∘L ContinuousLinearMap.inr 𝕜 E E =
      (B : (E →L[𝕜] 𝕜) →L[𝕜] (E →L[𝕜] 𝕜)) ∘L Hs ∘L (A.symm : E →L[𝕜] E) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hA : A (A.symm w) = eT.continuousLinearMapAt 𝕜 v.proj (A.symm w) :=
      congrFun (eT.coe_continuousLinearEquivAt_eq hxT) _
    have hB : B (Hs (A.symm w)) = eC.continuousLinearMapAt 𝕜 v.proj (Hs (A.symm w)) :=
      congrFun (eC.coe_continuousLinearEquivAt_eq hxC) _
    have h := mfderiv_legendreMap_vertical hL hn v hT (A.symm w)
    rw [← hA, A.apply_symm_apply] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, h, hB]
    -- `Hs` is the fibre Hessian, read as a bilinear form on the model space.
    rfl
  rw [hT]
  refine (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst).trans ?_
  rw [hblock, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]
  -- `Hs` is the fibre Hessian, read as a bilinear form on the model space.
  exact Iff.rfl

end Differential

section LocalDiffeomorph

variable {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {L : TangentBundle I M → 𝕜} {m n : WithTop ℕ∞}
  [IsManifold I.tangent m (TangentBundle I M)]
  [IsManifold (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) m (CotangentBundle I M)]

/-- **The Legendre map is a local diffeomorphism where the fibre Hessian is invertible.** For a
`C^n` Lagrangian with `m + 1 ≤ n` and `1 ≤ m`, the Legendre map is a `C^m` local diffeomorphism at
an interior tangent vector `v` exactly when the fibre Hessian at `v` is invertible. -/
theorem isLocalDiffeomorphAt_legendreMap_iff (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L)
    (hmn : m + 1 ≤ n) (hm : 1 ≤ m) {v : TangentBundle I M} (hv : I.tangent.IsInteriorPoint v) :
    IsLocalDiffeomorphAt I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) m (legendreMap L) v ↔
      (fiberHessian L v).IsInvertible := by
  have h2m : (2 : WithTop ℕ∞) ≤ m + 1 := by
    rw [← one_add_one_eq_two]
    gcongr
  have hn : 2 ≤ n := h2m.trans hmn
  rw [← isInvertible_mfderiv_legendreMap_iff hL hn v]
  exact isLocalDiffeomorphAt_iff_exists_mfderiv_eq (contMDiff_legendreMap hL hmn).contMDiffOn
    isOpen_univ (mem_univ v) hv hm

/-- **The Legendre map is a local diffeomorphism exactly for regular Lagrangians.** On a
boundaryless manifold, the Legendre map of a `C^n` Lagrangian, `m + 1 ≤ n` and `1 ≤ m`, is a
`C^m` local diffeomorphism exactly when the Lagrangian is regular. -/
theorem isLocalDiffeomorph_legendreMap_iff [BoundarylessManifold I.tangent (TangentBundle I M)]
    (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L) (hmn : m + 1 ≤ n) (hm : 1 ≤ m) :
    IsLocalDiffeomorph I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) m (legendreMap L) ↔
      IsRegularLagrangian L :=
  forall_congr' fun _ ↦
    isLocalDiffeomorphAt_legendreMap_iff hL hmn hm BoundarylessManifold.isInteriorPoint

end LocalDiffeomorph

section SmoothLocalDiffeomorph

variable {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I.tangent (TangentBundle I M)]
  {L : TangentBundle I M → 𝕜}

/-- The Legendre map of a smooth regular Lagrangian on a boundaryless manifold is a smooth local
diffeomorphism. -/
theorem IsRegularLagrangian.isLocalDiffeomorph_legendreMap
    (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L) (hreg : IsRegularLagrangian L) :
    IsLocalDiffeomorph I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ∞ (legendreMap L) :=
  (isLocalDiffeomorph_legendreMap_iff hL le_rfl (by simp)).2 hreg

end SmoothLocalDiffeomorph

section Cartan

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **Cartan one-form** `θ_L = FL^*λ` of a smooth real Lagrangian `L`: the pullback of the
Liouville form of the cotangent bundle by the Legendre map. -/
def cartanForm (L : TangentBundle I M → ℝ) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothForm I.tangent (TangentBundle I M) ℝ 1 :=
  SmoothForm.mpullback (legendreMap L) (contMDiff_legendreMap hL le_rfl)
    (CotangentBundle.liouvilleForm I M)

/-- The Cartan one-form is the pullback of the Liouville form by the Legendre map. -/
theorem cartanForm_eq_mpullback {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    cartanForm L hL =
      SmoothForm.mpullback (legendreMap L) (contMDiff_legendreMap hL le_rfl)
        (CotangentBundle.liouvilleForm I M) :=
  (rfl)

/-- The Cartan one-form evaluates a tangent vector `ξ` of `TM` at `v` by applying the covector
`FL(v)` to the image of `ξ` under the derivative of the projection `π : TM → M`. -/
@[simp]
theorem cartanForm_apply {L : TangentBundle I M → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (v : TangentBundle I M) (ξ : Fin 1 → TangentSpace I.tangent v) :
    (cartanForm L hL).val v ξ =
      (legendreMap L v).snd (mfderiv I.tangent I (π E (TangentSpace I)) v (ξ 0)) := by
  have hcomp := mfderiv_comp v
    ((contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) _).mdifferentiableAt one_ne_zero)
    ((contMDiff_legendreMap (m := ∞) hL le_rfl v).mdifferentiableAt (by simp))
  have hπ : π (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ∘ legendreMap L =
      π E (TangentSpace I) :=
    funext (proj_legendreMap L)
  rw [hπ] at hcomp
  rw [cartanForm, SmoothForm.mpullback_apply, CotangentBundle.liouvilleForm_apply]
  exact congrArg (legendreMap L v).snd (DFunLike.congr_fun hcomp (ξ 0)).symm

/-- Subtracting a potential, a function of the base point only, does not change the Cartan
one-form. -/
@[simp]
theorem cartanForm_sub_comp_proj {L : TangentBundle I M → ℝ} {V : M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (hLV : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (fun v ↦ L v - V v.proj)) :
    cartanForm (fun v ↦ L v - V v.proj) hLV = cartanForm L hL := by
  simp only [cartanForm, legendreMap_sub_comp_proj]

/-- The **Cartan two-form** `ω_L = -dθ_L` of a smooth real Lagrangian `L`. It is the pullback of
the canonical symplectic form of the cotangent bundle by the Legendre map
(`TauCeti.mpullback_legendreMap_symplecticForm`). -/
def cartanTwoForm (L : TangentBundle I M → ℝ) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothTwoForm I.tangent (TangentBundle I M) :=
  -mextDerivₗ I.tangent 1 (cartanForm L hL)

/-- The Cartan two-form is minus the exterior derivative of the Cartan one-form. -/
theorem cartanTwoForm_eq_neg_mextDerivₗ {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    cartanTwoForm L hL = -mextDerivₗ I.tangent 1 (cartanForm L hL) :=
  (rfl)

/-- Subtracting a potential, a function of the base point only, does not change the Cartan
two-form. -/
@[simp]
theorem cartanTwoForm_sub_comp_proj {L : TangentBundle I M → ℝ} {V : M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (hLV : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (fun v ↦ L v - V v.proj)) :
    cartanTwoForm (fun v ↦ L v - V v.proj) hLV = cartanTwoForm L hL := by
  rw [cartanTwoForm_eq_neg_mextDerivₗ, cartanTwoForm_eq_neg_mextDerivₗ,
    cartanForm_sub_comp_proj hL hLV]

/-- The Legendre map pulls the canonical symplectic form `ω = -dλ` of the cotangent bundle back to
the Cartan two-form: `FL^*ω = ω_L`. -/
theorem mpullback_legendreMap_symplecticForm {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothForm.mpullback (legendreMap L) (contMDiff_legendreMap hL le_rfl)
      (CotangentBundle.symplecticForm I M) = cartanTwoForm L hL := by
  rw [CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, cartanTwoForm_eq_neg_mextDerivₗ, cartanForm]

/-- **The Cartan two-form of a regular Lagrangian is symplectic.** For a smooth regular real
Lagrangian on a boundaryless manifold, the Legendre map is a local diffeomorphism, so it pulls the
canonical symplectic form `ω` of `T*M` back to a symplectic form `ω_L = FL^*ω` on `TM`. -/
theorem IsRegularLagrangian.isSymplectic_cartanTwoForm [CompleteSpace E]
    [BoundarylessManifold I.tangent (TangentBundle I M)] {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L) :
    (cartanTwoForm L hL).IsSymplectic := by
  have hω := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)
  rw [← mpullback_legendreMap_symplecticForm hL]
  exact ⟨hω.isClosed.mpullback _ _,
    hω.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph
      (hreg.isLocalDiffeomorph_legendreMap hL)⟩

end Cartan

section Mechanical

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The Lagrangian `L(v) = ½ g(v, v) - V(x)` of a mechanical system on `M`, with kinetic energy
given by a family `g` of bilinear forms on the tangent spaces and potential energy `V`. For a
Riemannian metric `g` is its `inner` field. -/
def mechanicalLagrangian (g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (V : M → ℝ) (v : TangentBundle I M) : ℝ :=
  2⁻¹ * g v.proj v.snd v.snd - V v.proj

/-- The mechanical Lagrangian is kinetic minus potential energy. -/
theorem mechanicalLagrangian_apply
    (g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (V : M → ℝ)
    (v : TangentBundle I M) :
    mechanicalLagrangian g V v = 2⁻¹ * g v.proj v.snd v.snd - V v.proj :=
  (rfl)

/-- **A mechanical Lagrangian is `C^n`** when its kinetic form `g`, as a section of the bundle
of bilinear forms on the tangent spaces, and its potential `V` are `C^n`. -/
theorem contMDiff_mechanicalLagrangian [IsManifold I 1 M] {n : WithTop ℕ∞}
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {V : M → ℝ}
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (fun x ↦ TotalSpace.mk'
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] Trivial M ℝ x)
      (E →L[ℝ] E →L[ℝ] ℝ) x (g x)))
    (hV : ContMDiff I 𝓘(ℝ) n V) :
    ContMDiff I.tangent 𝓘(ℝ) n (mechanicalLagrangian g V) := by
  have hq : ContMDiff I.tangent (I.prod 𝓘(ℝ)) n (fun v : TangentBundle I M ↦
      TotalSpace.mk' ℝ (E := Trivial M ℝ) v.proj (g v.proj v.snd v.snd)) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (hg.comp (contMDiff_proj _)) contMDiff_id
      contMDiff_id
  have hq' : ContMDiff I.tangent 𝓘(ℝ) n (fun v : TangentBundle I M ↦ g v.proj v.snd v.snd) :=
    fun v ↦ (contMDiffAt_totalSpace_iff.1 (hq v)).2
  have hhalf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (fun t : ℝ ↦ 2⁻¹ * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  rw [funext (mechanicalLagrangian_apply g V)]
  exact (hhalf.comp hq').sub (hV.comp (contMDiff_proj _))

/-- **The Legendre map of a mechanical Lagrangian** lowers the index with the kinetic form: for
symmetric `g` it sends `v` to the covector `g(v, ·)`. -/
theorem legendreMap_mechanicalLagrangian_snd
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ∀ x v w, g x v w = g x w v) (V : M → ℝ) (v : TangentBundle I M) :
    (legendreMap (mechanicalLagrangian g V) v).snd = g v.proj v.snd := by
  rw [legendreMap_snd]
  simp only [mechanicalLagrangian_apply]
  -- `g v.proj` and `v.2` are read on the model space `E`.
  set B : E →L[ℝ] E →L[ℝ] ℝ := g v.proj
  set y : E := v.snd
  refine (((B.hasFDerivAt_apply_self y).const_mul 2⁻¹).sub_const (V v.proj)).fderiv.trans ?_
  ext u
  -- Retype the right side on the model space too, so that both sides share their atoms.
  change _ = B y u
  have hB : B u y = B y u := hg v.proj u y
  simp [hB]
  ring

/-- The Legendre map of a mechanical Lagrangian, for symmetric `g`, sends a tangent vector `v` at
`x` to the covector `g(v, ·)` at `x`. -/
theorem legendreMap_mechanicalLagrangian
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ∀ x v w, g x v w = g x w v) (V : M → ℝ) (v : TangentBundle I M) :
    legendreMap (mechanicalLagrangian g V) v = TotalSpace.mk' (E →L[ℝ] ℝ) v.proj (g v.proj v.snd) :=
  TotalSpace.ext rfl (heq_of_eq (legendreMap_mechanicalLagrangian_snd hg V v))

/-- **The energy of a mechanical Lagrangian** is the total energy `½ g(v, v) + V(x)`, kinetic plus
potential. -/
@[simp]
theorem lagrangianEnergy_mechanicalLagrangian
    (g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (V : M → ℝ)
    (v : TangentBundle I M) :
    lagrangianEnergy (mechanicalLagrangian g V) v = 2⁻¹ * g v.proj v.snd v.snd + V v.proj := by
  rw [lagrangianEnergy_apply, legendreMap_snd]
  simp only [mechanicalLagrangian_apply]
  -- `g v.proj` and `v.2` are read on the model space `E`.
  set B : E →L[ℝ] E →L[ℝ] ℝ := g v.proj
  set y : E := v.snd
  have hd := (((B.hasFDerivAt_apply_self y).const_mul 2⁻¹).sub_const (V v.proj)).fderiv
  refine (congrArg (fun f : E →L[ℝ] ℝ ↦ f y - (2⁻¹ * B y y - V v.proj)) hd).trans ?_
  -- Retype the right side on the model space too, so that both sides share their atoms.
  change 2⁻¹ * (B y y + B y y) - (2⁻¹ * B y y - V v.proj) = 2⁻¹ * B y y + V v.proj
  ring

/-- The Cartan one-form of a smooth mechanical Lagrangian is `θ_L(v)(ξ) = g(v, dπ ξ)`, for
symmetric `g`. -/
theorem cartanForm_mechanicalLagrangian_apply [IsManifold I ∞ M]
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ∀ x v w, g x v w = g x w v) {V : M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (mechanicalLagrangian g V)) (v : TangentBundle I M)
    (ξ : Fin 1 → TangentSpace I.tangent v) :
    (cartanForm (mechanicalLagrangian g V) hL).val v ξ =
      g v.proj v.snd (mfderiv I.tangent I (π E (TangentSpace I)) v (ξ 0)) := by
  rw [cartanForm_apply, legendreMap_mechanicalLagrangian_snd hg]
  -- The two sides differ only in the fibre in which `g v` is typed.
  rfl

/-- **The fibre Hessian of a mechanical Lagrangian** is its kinetic form: for symmetric `g`, the
fibre Hessian at every tangent vector at `x` is `g x`. -/
theorem fiberHessian_mechanicalLagrangian
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ∀ x v w, g x v w = g x w v) (V : M → ℝ) (v : TangentBundle I M) :
    fiberHessian (mechanicalLagrangian g V) v = g v.proj := by
  -- On the fibre `T_x M`, the Legendre map is the linear map `g x`.
  have h : (fun w : E ↦ ((legendreMap (mechanicalLagrangian g V)
      (TotalSpace.mk' E v.proj w)).snd : E →L[ℝ] ℝ)) = g v.proj :=
    funext fun w ↦ legendreMap_mechanicalLagrangian_snd hg V (TotalSpace.mk' E v.proj w)
  rw [fiberHessian_eq_fderiv_legendreMap, h]
  exact (g v.proj).fderiv

/-- **A mechanical Lagrangian is regular** exactly when its kinetic form is invertible: for
symmetric `g`, its fibre Hessians are invertible exactly when each `g x` is an isomorphism from
`T_x M` onto its continuous dual. In finite dimensions this is nondegeneracy of `g`. -/
theorem isRegularLagrangian_mechanicalLagrangian_iff
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ∀ x v w, g x v w = g x w v) (V : M → ℝ) :
    IsRegularLagrangian (mechanicalLagrangian g V) ↔ ∀ x, (g x).IsInvertible := by
  simp only [isRegularLagrangian_iff, fiberHessian_mechanicalLagrangian hg]
  exact ⟨fun h x ↦ h (TotalSpace.mk' E x 0), fun h v ↦ h v.proj⟩

/-- **A mechanical Lagrangian with positive definite kinetic form is regular**, on a
finite-dimensional manifold. This covers the Lagrangian `½ |v|² - V(x)` of a Riemannian metric. -/
theorem isRegularLagrangian_mechanicalLagrangian [FiniteDimensional ℝ E]
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ∀ x v w, g x v w = g x w v) (hpos : ∀ x v, v ≠ 0 → 0 < g x v v) (V : M → ℝ) :
    IsRegularLagrangian (mechanicalLagrangian g V) :=
  (isRegularLagrangian_mechanicalLagrangian_iff hg V).2 fun x ↦
    ContinuousLinearMap.isInvertible_of_pos (hpos x)

end Mechanical

/-! ### The Legendre map in tangent-bundle charts -/

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- **The Legendre map in a tangent-bundle chart.** Read in the tangent-bundle chart at `v` and the
cotangent-bundle chart at `FL(v)`, the Legendre map is the Legendre map
`(q, u) ↦ (q, ∂_u ℓ(q, u))` of the local Lagrangian `ℓ = L ∘ (chart at v)⁻¹`. -/
theorem extChartAt_legendreMap_extChartAt_symm (L : TangentBundle I M → ℝ) (v : TangentBundle I M)
    {y : E × E} (hy : y ∈ (extChartAt I.tangent v).target) :
    extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L v)
        (legendreMap L ((extChartAt I.tangent v).symm y)) =
      linearLegendreMap (L ∘ (extChartAt I.tangent v).symm) y := by
  obtain ⟨hb, hw2⟩ := Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd v hy
  set w := (extChartAt I.tangent v).symm y
  have hy₁ : y.1 ∈ (extChartAt I v.proj).target := Bundle.fst_mem_extChartAt_target v hy
  have hwproj : w.proj = (extChartAt I v.proj).symm y.1 := Bundle.proj_extChartAt_symm v hy
  rw [CotangentBundle.extChartAt_apply]
  refine Prod.ext ?_ ?_
  · simp only [linearLegendreMap_fst, proj_legendreMap, hwproj]
    exact (extChartAt I v.proj).right_inv hy₁
  · -- The base point of `FL w` is that of `w`, by definition of the Legendre map.
    refine (legendreMap_snd_comp_symmL L hb).trans ?_
    rw [linearLegendreMap_snd, hw2]
    congr 1
    funext u
    simp only [Function.comp_apply]
    rw [Bundle.extChartAt_symm_apply_of_mem_baseSet v (hwproj ▸ hb), ← hwproj,
      Trivialization.symmL_apply _ hb]

/-- In the tangent-bundle chart at `v`, the pairing `FL(w)(w')` of the Legendre transform of a
tangent vector `w` with coordinates `y` and a tangent vector `w'` in the same fibre, with
coordinates `(y.1, u)`, is `∂_u ℓ(y)(u)`, for the local Lagrangian `ℓ = L ∘ (chart at v)⁻¹`. -/
theorem legendreMap_snd_extChartAt_symm_apply (L : TangentBundle I M → ℝ)
    (v : TangentBundle I M) {y : E × E} (hy : y ∈ (extChartAt I.tangent v).target) (u : E) :
    (legendreMap L ((extChartAt I.tangent v).symm y)).snd
        ((extChartAt I.tangent v).symm (y.1, u)).snd =
      (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm) y).2 u := by
  obtain ⟨hb, -⟩ := Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd v hy
  set w := (extChartAt I.tangent v).symm y
  have hwproj : w.proj = (extChartAt I v.proj).symm y.1 := Bundle.proj_extChartAt_symm v hy
  have h := congrArg Prod.snd (extChartAt_legendreMap_extChartAt_symm L v hy)
  rw [CotangentBundle.extChartAt_apply] at h
  rw [← h, Bundle.extChartAt_symm_apply_of_mem_baseSet v (hwproj ▸ hb), ← hwproj]
  exact congrArg (legendreMap L w).snd (Trivialization.symmL_apply _ hb u).symm

/-- In the tangent-bundle chart at `v`, the pairing `FL(w)(w)` in the energy of a tangent vector
`w` with coordinates `y` is `∂_u ℓ(y)(y.2)`, for the local Lagrangian `ℓ = L ∘ (chart at v)⁻¹`. -/
theorem legendreMap_snd_extChartAt_symm (L : TangentBundle I M → ℝ)
    (v : TangentBundle I M) {y : E × E} (hy : y ∈ (extChartAt I.tangent v).target) :
    (legendreMap L ((extChartAt I.tangent v).symm y)).snd ((extChartAt I.tangent v).symm y).snd =
      (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm) y).2 y.2 :=
  legendreMap_snd_extChartAt_symm_apply L v hy y.2

end Chart

/-! ### The differentials of `FL` and `E_L`, and `ω_L`, in tangent-bundle charts -/

section ChartDifferential

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] {L : TangentBundle I M → ℝ}

section TwiceDifferentiable

variable [IsManifold I 2 M] {n : WithTop ℕ∞}

/-- **The differential of the Legendre map in a tangent-bundle chart.** On a boundaryless
manifold, for a `C^n` Lagrangian with `2 ≤ n`, the differential of `FL` at `v`, read in the
preferred charts, is the derivative of the Legendre map of the local Lagrangian
`ℓ = L ∘ (chart at v)⁻¹` at the coordinates of `v`. -/
theorem mfderiv_legendreMap_eq_fderiv_linearLegendreMap (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) n L)
    (hn : 2 ≤ n) (v : TangentBundle I M) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) v =
      fderiv ℝ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm))
        (extChartAt I.tangent v v) := by
  have hFL := (contMDiff_legendreMap (m := 1) hL hn v).mdifferentiableAt one_ne_zero
  rw [hFL.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [extChartAt_target_mem_nhds (I := I.tangent) v] with y hy
  exact extChartAt_legendreMap_extChartAt_symm L v hy

/-- **The differential of the energy in a tangent-bundle chart.** On a boundaryless manifold, for
a `C^n` Lagrangian with `2 ≤ n`, the differential of `E_L` at `v` is the derivative of the energy
`∂_u ℓ(y)(y.2) - ℓ(y)` of the local Lagrangian `ℓ = L ∘ (chart at v)⁻¹` at the coordinates of
`v`. -/
theorem mvfderiv_lagrangianEnergy_eq_fderiv (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) n L)
    (hn : 2 ≤ n) (v : TangentBundle I M) :
    mvfderiv I.tangent (lagrangianEnergy L) v =
      fderiv ℝ (fun y ↦ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm) y).2 y.2 -
        (L ∘ (extChartAt I.tangent v).symm) y) (extChartAt I.tangent v v) := by
  have hE := (contMDiff_lagrangianEnergy (m := 1) hL hn v).mdifferentiableAt
    one_ne_zero
  rw [mvfderiv_eq_fderivWithin_extChartAt_target hE,
    fderivWithin_of_isOpen (isOpen_extChartAt_target v) (mem_extChartAt_target v)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [extChartAt_target_mem_nhds (I := I.tangent) v] with y hy
  simp only [Function.comp_apply, lagrangianEnergy_apply, legendreMap_snd_extChartAt_symm L v hy]

end TwiceDifferentiable

variable [IsManifold I ∞ M]

/-- **The Cartan two-form in a tangent-bundle chart.** On a boundaryless manifold, `ω_L` at `v` is
the pullback of the canonical symplectic form of `E × E'` by the derivative of the Legendre map of
the local Lagrangian `ℓ = L ∘ (chart at v)⁻¹`. -/
theorem eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (v : TangentBundle I M) (X W : TangentSpace I.tangent v) :
    SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X W =
      strongDualCotangentSymplecticForm
        (fderiv ℝ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm))
          (extChartAt I.tangent v v) X)
        (fderiv ℝ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm))
          (extChartAt I.tangent v v) W) := by
  rw [← mpullback_legendreMap_symplecticForm hL,
    SmoothForm.eval₂_mpullback (legendreMap L) (contMDiff_legendreMap hL le_rfl),
    CotangentBundle.eval₂_symplecticForm,
    mfderiv_legendreMap_eq_fderiv_linearLegendreMap hL (by simp)]
  -- Both sides evaluate the canonical form on the same two vectors of the model `E × E'`.
  rfl

end ChartDifferential

end TauCeti
