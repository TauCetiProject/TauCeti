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
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

/-!
# The Legendre transform of the mechanical Lagrangian of a metric

Let `g` be a `C^k` symmetric nondegenerate metric on a finite-dimensional manifold `M`, of any
signature (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), and let
`L(v) = ½ g(v, v) - V(x)` be its mechanical Lagrangian (`TauCeti.mechanicalLagrangian g V`).
This file records the basic mechanics of `L` that need neither a connection nor geodesics: `L` is as
smooth as the metric and the potential, and it is hyperregular, since its Legendre map `v ↦ g(v, ·)`
is fibrewise the invertible flat map of `g`. Its Hamiltonian `E_L ∘ FL⁻¹` is the **kinetic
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
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.kineticHamiltonian_eq_of_isMIntegralCurveOn`: the
  kinetic Hamiltonian is conserved along the integral curves of its Hamiltonian vector field.
* `hamiltonianVectorField_kineticHamiltonian_zeroSection`, in the same namespace: this vector field
  vanishes at the zero covectors.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiff_mechanicalLagrangian` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiff_mechanicalLagrangian_zero`: smoothness
  of mechanical and kinetic Lagrangians.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian`:
  the mechanical Lagrangian of a nondegenerate metric is hyperregular.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.legendreMap_mechanicalLagrangian_sharp`: the
  Legendre map inverts the sharp map.
* `TauCeti.IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian_eq_kineticHamiltonian_add` and
  `TauCeti.IsHyperregularLagrangian.hamiltonian_eq_kineticHamiltonian`: its Hamiltonian is the
  kinetic Hamiltonian plus the potential.
* `TauCeti.kineticHamiltonian_ofRiemannianBundle`: for a Riemannian metric the kinetic Hamiltonian
  is the kinetic energy `‖p‖² / 2` of covectors.
* `TauCeti.legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual` and
  `TauCeti.norm_legendreMap_mechanicalLagrangian_ofRiemannianBundle_snd`: the Riemannian Legendre
  map inverts the Riesz isomorphism and is isometric on fibres.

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

/-- **Conservation of the kinetic Hamiltonian**: `½ g⁻¹(ξ, ξ)` is constant along each integral curve
of its Hamiltonian vector field, on a preconnected parameter set. The metric may have any signature
and any positive smoothness, and the manifold may have a boundary. -/
theorem kineticHamiltonian_eq_of_isMIntegralCurveOn (hk : k ≠ 0)
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} (hs : IsPreconnected s)
    (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g.kineticHamiltonian (δ t) = g.kineticHamiltonian (δ t₀) :=
  (CotangentBundle.isSymplectic_symplecticForm.isNondegenerate
    |>.isHamiltonianVectorField_hamiltonianVectorField g.kineticHamiltonian)
    |>.apply_eq_of_isMIntegralCurveOn hs hδ
      (fun _ _ ↦ g.contMDiff_kineticHamiltonian.mdifferentiable hk _) ht₀ ht

/-- **Zero covectors are critical points of the kinetic Hamiltonian** `½ g⁻¹(ξ, ξ)`, which is
quadratic in `ξ`. -/
@[simp]
theorem mvfderiv_kineticHamiltonian_zeroSection (x : M) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) g.kineticHamiltonian
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x) = 0 := by
  by_cases hd : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g.kineticHamiltonian
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
  swap
  · simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hd]
  have hsmul (y : M) (ξ : TangentSpace I y →L[ℝ] ℝ) (t : ℝ) :
      g.kineticHamiltonian ⟨y, t • ξ⟩ = t ^ 2 * g.kineticHamiltonian ⟨y, ξ⟩ := by
    simp only [kineticHamiltonian_apply, ContinuousLinearMap.toLinearMap_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  ext w
  obtain ⟨⟨u, ξ⟩, rfl⟩ := (Bundle.zeroSectionTangentEquiv (I := I) x).symm.surjective w
  -- The Hamiltonian vanishes on the zero section.
  have hhor := (mvfderiv_comp_apply x hd (mdifferentiableAt_zeroSection ℝ _) u).symm
  have h0 : g.kineticHamiltonian ∘
      zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) = fun _ ↦ 0 :=
    funext fun y ↦ by simpa [zeroSection] using hsmul y 0 0
  rw [h0, mvfderiv_const, zero_apply] at hhor
  -- On the scalar line through a covector it is a multiple of `t ^ 2`.
  have hline : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun t : ℝ ↦ (⟨x, t • ξ⟩ : CotangentBundle I M)) 0 := by
    simpa only [one_smul] using (TotalSpace.hasMFDerivAt_smul_curve (IB := I)
      (⟨x, ξ⟩ : CotangentBundle I M) (hasDerivAt_id' (0 : ℝ))).mdifferentiableAt
  have hver := (mvfderiv_comp_apply_of_eq (0 : ℝ) hd hline (by simp [zeroSection]) (1 : ℝ)).symm
  have h1 : g.kineticHamiltonian ∘ (fun t : ℝ ↦ (⟨x, t • ξ⟩ : CotangentBundle I M)) =
      fun t ↦ t ^ 2 * g.kineticHamiltonian ⟨x, ξ⟩ := funext (hsmul x ξ)
  have hd1 : HasFDerivAt (fun t : ℝ ↦ t ^ 2 * g.kineticHamiltonian ⟨x, ξ⟩) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _).hasFDerivAt
  rw [h1, mvfderiv_eq_fderiv, hd1.fderiv, ContinuousLinearMap.zero_comp] at hver
  rw [Bundle.zeroSectionTangentEquiv_symm_eq, map_add, Bundle.zeroSectionTangentEquiv_symm_inr,
    hhor, zero_add, zero_apply]
  -- The right-hand side of `hver` is the zero map of `ℝ` applied to `1`.
  exact hver

/-- **The Hamiltonian vector field of `½ g⁻¹(ξ, ξ)` vanishes at the zero covectors.** -/
@[simp]
theorem hamiltonianVectorField_kineticHamiltonian_zeroSection (x : M) :
    (CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x) = 0 :=
  CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.hamiltonianVectorField_eq_zero_iff.2
    (g.mvfderiv_kineticHamiltonian_zeroSection x)

end KineticHamiltonian

/-! ### Mechanical Lagrangians -/

variable {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- A mechanical Lagrangian is `C^n` when its potential is, for `n` at most the regularity of the
metric. -/
theorem contMDiff_mechanicalLagrangian {n : ℕ∞ω} {V : M → ℝ} (hn : n ≤ k)
    (hV : ContMDiff I 𝓘(ℝ) n V) :
    ContMDiff I.tangent 𝓘(ℝ) n (mechanicalLagrangian g V) :=
  TauCeti.contMDiff_mechanicalLagrangian (g.contMDiff.of_le hn) hV

/-- The kinetic Lagrangian is as smooth as the metric. -/
theorem contMDiff_mechanicalLagrangian_zero :
    ContMDiff I.tangent 𝓘(ℝ) k (mechanicalLagrangian g 0) :=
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
theorem
  _root_.TauCeti.IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian_eq_kineticHamiltonian_add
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
  simpa using h.hamiltonian_mechanicalLagrangian_eq_kineticHamiltonian_add g p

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

end Riemannian

end TauCeti
