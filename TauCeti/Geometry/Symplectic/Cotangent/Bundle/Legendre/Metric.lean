/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular

/-!
# The Legendre transform of the mechanical Lagrangian of a metric

Let `g` be a smooth symmetric nondegenerate metric on a finite-dimensional manifold `M`, of any
signature (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), and let
`L(v) = ½ g(v, v) - V(x)` be its mechanical Lagrangian (`TauCeti.mechanicalLagrangian g V`).
This file records the basic mechanics of `L` that need neither a connection nor geodesics: `L` is
as smooth as the potential, and it is hyperregular, since its Legendre map `v ↦ g(v, ·)` is
fibrewise the invertible flat map of `g`. Its Hamiltonian `E_L ∘ FL⁻¹` is the **kinetic
Hamiltonian** `H(x, ξ) = ½ g⁻¹_x(ξ, ξ)` of `g` plus the potential, where `g⁻¹` is the inverse metric
on covectors.

For a Riemannian metric, given by the ambient Riemannian bundle instance, the Legendre map is the
inverse of the Riesz isomorphism and is isometric on fibres, so the Hamiltonian `E_L ∘ FL⁻¹` is the
covector kinetic energy `‖p‖² / 2` of `Cogeodesic.lean` plus the potential.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.kineticHamiltonian`: the kinetic Hamiltonian
  `½ g⁻¹_x(ξ, ξ)` of a nondegenerate metric, a function on the cotangent bundle.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiff_kineticHamiltonian`: the kinetic
  Hamiltonian is as smooth as the metric.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiff_mechanicalLagrangian` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiff_mechanicalLagrangian_zero`: smoothness
  of mechanical and kinetic Lagrangians.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian`:
  the mechanical Lagrangian of a nondegenerate metric is hyperregular.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.legendreMap_mechanicalLagrangian_sharp`: the
  Legendre map inverts the sharp map.
* `TauCeti.IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian_eq_add` and
  `TauCeti.IsHyperregularLagrangian.hamiltonian_eq_kineticHamiltonian`: its Hamiltonian is the
  kinetic Hamiltonian plus the potential.
* `TauCeti.kineticHamiltonian_ofRiemannianBundle`: for a Riemannian metric the kinetic Hamiltonian
  is the kinetic energy `‖p‖² / 2` of covectors.
* `TauCeti.legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual` and
  `TauCeti.norm_legendreMap_mechanicalLagrangian_ofRiemannianBundle_snd`: the Riemannian Legendre
  map inverts the Riesz isomorphism and is isometric on fibres.
* `TauCeti.IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian_ofRiemannianBundle` and
  `TauCeti.IsHyperregularLagrangian.hamiltonian_eq_kineticEnergy`: the Hamiltonian of a Riemannian
  mechanical Lagrangian is the covector kinetic energy plus the potential.

## References

* R. Abraham, J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.7.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Manifold.ContMDiffNondegenerateMetric

/-! ### The kinetic Hamiltonian -/

section KineticHamiltonian

variable [FiniteDimensional ℝ E] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- The **kinetic Hamiltonian** `H(x, ξ) = ½ g⁻¹_x(ξ, ξ)` of a nondegenerate metric `g` of any
signature, a function on the cotangent bundle. Here `g⁻¹` is the inverse metric on covectors. -/
def kineticHamiltonian (p : CotangentBundle I M) : ℝ :=
  2⁻¹ * (g p.proj).toBilinForm.dualForm (g.nondegenerate p.proj) p.snd p.snd

/-- The kinetic Hamiltonian is half the inverse metric evaluated twice on the covector. -/
theorem kineticHamiltonian_apply (p : CotangentBundle I M) :
    g.kineticHamiltonian p =
      2⁻¹ * (g p.proj).toBilinForm.dualForm (g.nondegenerate p.proj) p.snd p.snd :=
  (rfl)

/-- The kinetic Hamiltonian is half the pairing of a covector with its sharp. -/
theorem kineticHamiltonian_eq_apply_sharp (p : CotangentBundle I M) :
    g.kineticHamiltonian p = 2⁻¹ * p.snd (g.sharp p.proj p.snd) := by
  rw [kineticHamiltonian_apply, dualForm_eq_apply_sharp_sharp, apply_sharp_apply,
    ContinuousLinearMap.coe_coe]

/-- The kinetic Hamiltonian of the covector `g(v, ·)` is `½ g(v, v)`. -/
@[simp]
theorem kineticHamiltonian_mk_apply (x : M) (v : TangentSpace I x) :
    g.kineticHamiltonian (TotalSpace.mk' (E →L[ℝ] ℝ) x (g x v)) = 2⁻¹ * g x v v := by
  have hv : g.sharp x (g x v) = v := ((g.eq_sharp_iff x v _).2 fun _ ↦ rfl).symm
  rw [kineticHamiltonian_eq_apply_sharp]
  dsimp only
  rw [hv]

/-- **The kinetic Hamiltonian is as smooth as the metric.** -/
theorem contMDiff_kineticHamiltonian :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) k g.kineticHamiltonian := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- The sharp map `T*M → TM`, and its pairing with the tautological covector.
  have hsharp : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I.tangent k (fun p : CotangentBundle I M ↦
      TotalSpace.mk' E (E := TangentSpace I) p.proj ((g p.proj).inverse p.snd)) :=
    ContMDiff.clm_bundle_apply (g.isStrong.contMDiff_inverse.comp (contMDiff_proj _)) contMDiff_id
  have h := ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := ℝ) (E₂ := Trivial M ℝ)
    (ϕ := fun p : CotangentBundle I M ↦ p.snd) contMDiff_id hsharp
  have h' : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) k
      (fun p : CotangentBundle I M ↦ p.snd ((g p.proj).inverse p.snd)) :=
    fun p ↦ (contMDiffAt_totalSpace_iff.1 (h p)).2
  refine ((contDiff_const.mul contDiff_id).contMDiff.comp h' :
    ContMDiff _ _ k (fun p : CotangentBundle I M ↦ 2⁻¹ * p.snd ((g p.proj).inverse p.snd))).congr
      fun p ↦ ?_
  simp only [kineticHamiltonian_eq_apply_sharp, inverse_apply, Function.comp_apply, id_eq]

end KineticHamiltonian

/-! ### Mechanical Lagrangians -/

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A mechanical Lagrangian has the regularity of its potential, since the metric is smooth. -/
theorem contMDiff_mechanicalLagrangian {n : WithTop ℕ∞} {V : M → ℝ} (hn : n ≤ ∞)
    (hV : ContMDiff I 𝓘(ℝ) n V) :
    ContMDiff I.tangent 𝓘(ℝ) n (mechanicalLagrangian g V) :=
  TauCeti.contMDiff_mechanicalLagrangian (g.contMDiff.of_le hn) hV

/-- The kinetic Lagrangian is smooth because the metric is smooth and the potential is zero. -/
theorem contMDiff_mechanicalLagrangian_zero :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (mechanicalLagrangian g 0) :=
  g.contMDiff_mechanicalLagrangian le_rfl contMDiff_const

/-- **The mechanical Lagrangian of a nondegenerate metric is hyperregular**: its Legendre map
`v ↦ g(v, ·)` is a bijection `TM → T*M`, for every potential `V`. -/
theorem isHyperregularLagrangian_mechanicalLagrangian [FiniteDimensional ℝ E] (V : M → ℝ) :
    IsHyperregularLagrangian (mechanicalLagrangian g V) :=
  (isHyperregularLagrangian_mechanicalLagrangian_iff g.apply_comm V).2 g.isStrong.isInvertible

/-- **The Legendre map of a mechanical Lagrangian inverts the sharp map**: it sends the sharp of a
covector `p` back to `p`. -/
@[simp]
theorem legendreMap_mechanicalLagrangian_sharp [FiniteDimensional ℝ E] (V : M → ℝ)
    (p : CotangentBundle I M) :
    legendreMap (mechanicalLagrangian g V) (TotalSpace.mk' E p.proj (g.sharp p.proj p.snd)) = p :=
  (legendreMap_mechanicalLagrangian g.apply_comm V _).trans <| TotalSpace.ext rfl <| heq_of_eq <|
    ContinuousLinearMap.ext fun w ↦ g.apply_sharp_apply p.proj _ w

/-- **The Hamiltonian of the mechanical Lagrangian** `½ g(v, v) - V(x)` of a nondegenerate metric
is the kinetic Hamiltonian plus the potential. -/
theorem _root_.TauCeti.IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian_eq_add
    [FiniteDimensional ℝ E]
    {V : M → ℝ} (h : IsHyperregularLagrangian (mechanicalLagrangian g V))
    (p : CotangentBundle I M) :
    h.hamiltonian p = g.kineticHamiltonian p + V p.proj := by
  rw [h.hamiltonian_mechanicalLagrangian g.apply_comm, inverse_apply,
    kineticHamiltonian_eq_apply_sharp]

/-- The Hamiltonian of the kinetic Lagrangian `½ g(v, v)` of a nondegenerate metric is the kinetic
Hamiltonian. -/
@[simp]
theorem _root_.TauCeti.IsHyperregularLagrangian.hamiltonian_eq_kineticHamiltonian
    [FiniteDimensional ℝ E] (h : IsHyperregularLagrangian (mechanicalLagrangian g 0)) :
    h.hamiltonian = g.kineticHamiltonian := by
  funext p
  simpa using h.hamiltonian_mechanicalLagrangian_eq_add g p

end Manifold.ContMDiffNondegenerateMetric

/-! ### Riemannian mechanical Lagrangians -/

section Riemannian

open _root_.TauCeti.Manifold

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The sharp of a covector for a Riemannian metric is its Riesz dual. -/
theorem sharp_ofRiemannianBundle (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).sharp x φ =
      Riemannian.Tensor.rieszDual (I := I) x φ :=
  ((ContMDiffNondegenerateMetric.eq_sharp_iff _ _ _ _).2 fun w ↦ by
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, Riemannian.Tensor.inner_rieszDual,
      ContinuousLinearMap.coe_coe]).symm

/-- **The Legendre map of a Riemannian mechanical Lagrangian inverts the Riesz isomorphism:** it
sends the Riesz dual of a covector `p` back to `p`. -/
@[simp]
theorem legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual (V : M → ℝ)
    (p : CotangentBundle I M) :
    legendreMap (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) V)
        (TotalSpace.mk' E p.proj (Riemannian.Tensor.rieszDual (I := I) p.proj p.snd)) = p := by
  rw [← sharp_ofRiemannianBundle]
  exact (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).legendreMap_mechanicalLagrangian_sharp
    V p

/-- **The Legendre map of a Riemannian mechanical Lagrangian is isometric on fibres:** the
covector `⟪v, ·⟫` has the norm of `v`. -/
@[simp]
theorem norm_legendreMap_mechanicalLagrangian_ofRiemannianBundle_snd (V : M → ℝ)
    (v : TangentBundle I M) :
    ‖(legendreMap
      (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) V) v).snd‖ =
      ‖v.snd‖ := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  -- `v` is the Riesz dual of `⟪v, ·⟫`, and the Riesz isomorphism is isometric.
  have hv : v.snd = Riemannian.Tensor.rieszDual (I := I) v.proj (g v.proj v.snd) :=
    Riemannian.Tensor.eq_rieszDual_iff_inner_eq.2 fun w ↦
      (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M v.proj _ w).symm
  rw [legendreMap_mechanicalLagrangian g.apply_comm]
  conv_rhs => rw [hv]
  exact ((Riemannian.Tensor.rieszDual (I := I) v.proj).norm_map _).symm

/-- The kinetic Hamiltonian of a Riemannian metric is the kinetic energy `‖p‖² / 2` of
covectors. -/
@[simp]
theorem kineticHamiltonian_ofRiemannianBundle :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).kineticHamiltonian =
      CotangentBundle.kineticEnergy I M := by
  funext p
  rw [ContMDiffNondegenerateMetric.kineticHamiltonian_eq_apply_sharp, sharp_ofRiemannianBundle,
    CotangentBundle.kineticEnergy_apply, Riemannian.Tensor.norm_sq_eq_apply_rieszDual]
  ring

/-- The Hamiltonian of a Riemannian mechanical Lagrangian is covector kinetic energy plus
its potential. -/
theorem IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian_ofRiemannianBundle
    {V : M → ℝ} (h : IsHyperregularLagrangian
      (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) V))
    (p : CotangentBundle I M) :
    h.hamiltonian p = CotangentBundle.kineticEnergy I M p + V p.proj := by
  rw [h.hamiltonian_mechanicalLagrangian_eq_add, kineticHamiltonian_ofRiemannianBundle]

/-- **The Hamiltonian of the kinetic Lagrangian is the kinetic energy of covectors.** For the
Lagrangian `½ ‖v‖²` of a Riemannian metric, the Hamiltonian `E_L ∘ FL⁻¹` is `‖p‖² / 2`, for the
norm of covectors induced by the metric. -/
@[simp]
theorem IsHyperregularLagrangian.hamiltonian_eq_kineticEnergy
    (h : IsHyperregularLagrangian
      (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)) :
    h.hamiltonian = CotangentBundle.kineticEnergy I M := by
  funext p
  simp

end Riemannian

end TauCeti
