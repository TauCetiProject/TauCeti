/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Darboux
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Geometry.Symplectic.Hamiltonian.RadialTwist
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.Data.Set.Function
import TauCeti.Geometry.Manifold.Diffeomorph.Extend.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Dynamics.PeriodicPts.LocalPerturbation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Nondegenerate
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Making a periodic orbit of an area-preserving surface map nondegenerate

Let `(M, σ)` be a boundaryless symplectic surface, `φ : M → M` a map and `p` a periodic point of
`φ` of period `k > 0` whose linearized return map `A = d(φ^[k])_p` has determinant one, as for an
area-preserving map. The orbit is *nondegenerate in all iterates* when `p` is a nondegenerate fixed
point (`TauCeti.IsNondegenerateFixedPt`) of every iterate `φ^[k * n]`, `n > 0`, that is, when no
nonzero power of `A` has the eigenvalue `1`. This is the condition under which the periodic orbits
of an area-preserving surface map give the orbit tori, with their four-twist labels, in Taubes's
count of pseudoholomorphic curves in the product of a circle with the mapping torus of `φ`.

This file shows that the condition can be reached by composing `φ` with a symplectic
diffeomorphism `Φ` of `M` supported in an arbitrarily small neighbourhood of `p`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_isNondegenerateFixedPt_iterate`). When `φ`
preserves `σ`, so does `φ ∘ Φ`. The perturbation fixes `p` and the other points of its orbit, so
the orbit is unchanged and only its linearized return map changes. It is the transplant to `M` of
the planar construction of `TauCeti.exists_hamiltonianFlow_forall_det_one_sub_pow_ne_zero`.

In a Darboux chart at `p`, read in `ℂ` through a linear symplectomorphism, `Φ` is the
area-preserving diffeomorphism `TauCeti.exists_diffeomorph_eventuallyEq_rotation`. It rotates a
small disc about `p` by an angle `θ` near its centre and is the identity outside it; it is extended
to `M` by the identity (`PartialDiffeomorph.exists_diffeomorph_eq_symm_apply_apply`). Its
derivative at `p` is the rotation by `θ` read through a fixed identification `L` of `T_p M` with `ℂ`
(`PartialDiffeomorph.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation`,
`TauCeti.SmoothTwoForm.IsSymplectic.exists_continuousLinearEquiv_forall_exists_diffeomorph`).
Away from `p` the twist is the identity near the other points of the orbit, so the return map of
`φ ∘ Φ` at `p` is the rotation by `θ` followed by `A`, and `L` conjugates it to `B e^(iθ)` with
`det B = 1`. Only countably many angles make some nonzero power of `B e^(iθ)` have the eigenvalue
`1` (`LinearMap.countable_setOf_exists_det_one_sub_pow_mul_lmul_exp_eq_zero`), so some angle
makes the orbit nondegenerate in all iterates. This last step uses nothing about `σ`: it holds for
any twist with that derivative
(`TauCeti.exists_countable_forall_isNondegenerateFixedPt_iterate_comp`), so a family of twists
realizing every angle contains one making the orbit nondegenerate
(`TauCeti.exists_forall_isNondegenerateFixedPt_iterate_comp`).

## Main results

* `TauCeti.exists_countable_forall_isNondegenerateFixedPt_iterate_comp`: for all but countably many
  angles, a twist at `p` with the rotation by that angle as derivative makes the orbit
  nondegenerate in all iterates.
* `TauCeti.exists_forall_isNondegenerateFixedPt_iterate_comp`: among twists near `p` realizing
  every angle, one makes the orbit nondegenerate in all iterates.
* `PartialDiffeomorph.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation`: a rotation
  about `p` in a chart read in `ℂ` has as derivative at `p` the rotation read through `T_p M ≅ ℂ`.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_continuousLinearEquiv_forall_exists_diffeomorph`:
  compactly supported symplectic twists at `p` realizing every rotation of `T_p M ≅ ℂ`.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_isNondegenerateFixedPt_iterate`: a
  symplectic diffeomorphism supported near a periodic point makes its orbit nondegenerate in all
  iterates.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.2 (Darboux charts) and Chapter 11 (nondegenerate fixed points
  of symplectomorphisms).
-/

public section

noncomputable section

open Complex Filter Function Set Module
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Rotation twists make a periodic orbit nondegenerate for all but countably many angles.**
Let `p` be a periodic point of period `k > 0` of a map `φ : M → M`, whose linearized return map
`A`, the derivative of `φ^[k]` at `p`, has determinant one, and let `L` identify `T_p M` with `ℂ`.
Outside a countable set of angles `θ`, every map `Φ` fixing `p`, equal to the identity near the
other points of the orbit and with derivative at `p` the rotation by `θ` read through `L`, makes the
orbit nondegenerate in all iterates: `p` is a nondegenerate fixed point of `(φ ∘ Φ)^[k * n]` for
every `n > 0`. -/
theorem exists_countable_forall_isNondegenerateFixedPt_iterate_comp
    {φ : M → M} {p : M} {k : ℕ} (hk : 0 < k) (hp : φ^[k] p = p)
    {A : TangentSpace I p →L[ℝ] TangentSpace I p} (hA : HasMFDerivAt I I φ^[k] p A)
    (hdet : LinearMap.det (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) = 1)
    (hφ : ∀ j < k, ContinuousAt φ (φ^[j] p)) (L : TangentSpace I p ≃L[ℝ] ℂ) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ θ ∉ S, ∀ Φ : M → M, Φ p = p →
      (∀ j, 0 < j → j < k → Φ =ᶠ[𝓝 (φ^[j] p)] id) →
      HasMFDerivAt I I Φ p ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
        ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
          (L : TangentSpace I p →L[ℝ] ℂ))) →
      ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k * n] p := by
  -- The return map read in `ℂ` through `L`. No nonzero power of the rotation by `θ` followed by it
  -- has the eigenvalue `1` for all but countably many angles `θ`.
  set B : Module.End ℝ ℂ := (L.toLinearEquiv : TangentSpace I p →ₗ[ℝ] ℂ) ∘ₗ
    (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) ∘ₗ
      (L.toLinearEquiv.symm : ℂ →ₗ[ℝ] TangentSpace I p)
  have hB : LinearMap.det B = 1 := by rw [LinearMap.det_conj, hdet]
  refine ⟨_, LinearMap.countable_setOf_exists_det_one_sub_pow_mul_lmul_exp_eq_zero hB,
    fun θ hθ Φ hΦp hid hΦd n hn ↦ ?_⟩
  -- The return map of `φ ∘ Φ` at `p` is `A` composed with the derivative of `Φ`.
  have heq : (φ ∘ Φ)^[k] =ᶠ[𝓝 p] φ^[k] ∘ Φ :=
    iterate_comp_eventuallyEq_of_eventuallyEq_id hk hΦp hΦd.continuousAt hφ hid
  have hT := ((by rw [hΦp]; exact hA : HasMFDerivAt I I φ^[k] (Φ p) A).comp p
    hΦd).congr_of_eventuallyEq heq
  have hfix : IsFixedPt (φ ∘ Φ)^[k] p := by
    rw [IsFixedPt, heq.eq_of_nhds, comp_apply, hΦp, hp]
  rw [iterate_mul, isNondegenerateFixedPt_iterate_iff hT hfix]
  intro v hv
  -- `L` conjugates the return map to the rotation by `θ` followed by `B`.
  set Bθ : Module.End ℝ ℂ := B * Algebra.lmul ℝ ℂ (exp (θ * Complex.I))
  set D : TangentSpace I p →L[ℝ] TangentSpace I p :=
    A.comp ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
      ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp (L : TangentSpace I p →L[ℝ] ℂ)))
  have hD : L.toLinearEquiv.conjAlgEquiv ℝ (D : Module.End ℝ (TangentSpace I p)) = Bθ := by
    ext z
    simp [D, Bθ, B]
  have hpow (u : TangentSpace I p) : L ((D ^ n) u) = (Bθ ^ n) (L u) := by
    rw [← hD, ← map_pow, LinearEquiv.conjAlgEquiv_apply, ← ContinuousLinearMap.toLinearMap_pow]
    -- The right side is `L ((D ^ n) (L⁻¹ (L u)))` with `D ^ n` taken in continuous linear maps;
    -- `toLinearMap_pow` would turn it back into a power of linear maps, which `simp` cannot apply.
    simp [-ContinuousLinearMap.toLinearMap_pow]
  have hinj : Injective ((1 : Module.End ℝ ℂ) - Bθ ^ n) := by
    have hdet : LinearMap.det ((1 : Module.End ℝ ℂ) - Bθ ^ n) ≠ 0 := fun h ↦ hθ ⟨n, hn.ne', h⟩
    exact ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
  have hLv : L v = 0 := hinj <| by
    rw [map_zero, LinearMap.sub_apply, ← hpow, one_apply_eq_self, sub_eq_zero]
    exact congrArg L hv.symm
  simpa using hLv

/-- **A rotation twist making a periodic orbit nondegenerate in all iterates.** Let `p` be a
periodic point of period `k > 0` of a map `φ : M → M`, whose linearized return map `A`, the
derivative of `φ^[k]` at `p`, has determinant one, and let `U` be a neighbourhood of `p` containing
no other point of its orbit. Suppose that, for every angle `θ`, some map `Φ` with a property `P`
fixes `p` and every point outside a compact subset of `U`, and has derivative at `p` the rotation by
`θ` read through an identification `L` of `T_p M` with `ℂ`. Then one of these maps makes the orbit
nondegenerate in all iterates: `p` is a nondegenerate fixed point of `(φ ∘ Φ)^[k * n]` for every
`n > 0`. -/
theorem exists_forall_isNondegenerateFixedPt_iterate_comp [T2Space M] {F : Type*} [FunLike F M M]
    (P : F → Prop) {φ : M → M} {p : M} {k : ℕ} (hk : 0 < k) (hp : φ^[k] p = p)
    {A : TangentSpace I p →L[ℝ] TangentSpace I p} (hA : HasMFDerivAt I I φ^[k] p A)
    (hdet : LinearMap.det (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) = 1)
    (hφ : ∀ j < k, ContinuousAt φ (φ^[j] p)) {U : Set M}
    (horb : ∀ j, 0 < j → j < k → φ^[j] p ∉ U) (L : TangentSpace I p ≃L[ℝ] ℂ)
    (hL : ∀ θ : ℝ, ∃ Φ : F, P Φ ∧ (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      HasMFDerivAt I I Φ p ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
        ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
          (L : TangentSpace I p →L[ℝ] ℂ)))) :
    ∃ Φ : F, P Φ ∧ (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k * n] p := by
  obtain ⟨S, hS, hSn⟩ :=
    exists_countable_forall_isNondegenerateFixedPt_iterate_comp hk hp hA hdet hφ L
  obtain ⟨θ, hθ⟩ := (hS.dense_compl ℝ).nonempty
  obtain ⟨Φ, hΦP, ⟨K, hKc, hKU, hΦK⟩, hΦp, hΦd⟩ := hL θ
  refine ⟨Φ, hΦP, ⟨K, hKc, hKU, hΦK⟩, hΦp, hSn θ hθ Φ hΦp (fun j hj hjk ↦ ?_) hΦd⟩
  -- The other points of the orbit lie outside `U`, so in the open complement of `K`.
  exact eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds fun h ↦ horb j hj hjk (hKU h)) hΦK

end TauCeti

namespace PartialDiffeomorph

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]

/-- **Rotations about a point in a chart read in `ℂ`.** Let `κ` be a smooth chart of `M` with
values in `F`, centred at `p` (`κ p = 0`) and read in `ℂ` through a linear isomorphism `e`, and let
`U` be a neighbourhood of `p`. Some disc of radius `ρ` about `0` lies, in the coordinates `e ∘ κ`,
in the target of `κ` and over `U`. There is a real-linear identification `L` of `T_p M` with `ℂ`
such that every map `Φ` equal near `p` to the rotation `κ⁻¹ ∘ e⁻¹ ∘ (exp (i θ) ·) ∘ e ∘ κ` fixes
`p` and has derivative at `p` the rotation by `θ` read through `L`. -/
theorem exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation
    (κ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (e : F ≃L[ℝ] ℂ) {p : M} (hpκ : p ∈ κ.source)
    (hκp : κ p = 0) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ ρ > 0, (∀ z : ℂ, ‖z‖ < ρ → e.symm z ∈ κ.target ∧ κ.symm (e.symm z) ∈ U) ∧
      ∃ L : TangentSpace I p ≃L[ℝ] ℂ, ∀ (θ : ℝ) (Φ : M → M),
        Φ =ᶠ[𝓝 p] (fun x ↦ κ.symm (e.symm (exp (θ * Complex.I) * e (κ x)))) →
        Φ p = p ∧ HasMFDerivAt I I Φ p ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
          ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
            (L : TangentSpace I p →L[ℝ] ℂ))) := by
  have hl : κ.symm (κ p) = p := κ.toPartialEquiv.left_inv hpκ
  have hκt : κ p ∈ κ.target := κ.toPartialEquiv.map_source hpκ
  -- A disc about `0`, in the coordinates `e ∘ κ`, lying over `U`.
  obtain ⟨ρ, hρ, hρV⟩ : ∃ ρ > 0, ∀ z : ℂ, ‖z‖ < ρ →
      e.symm z ∈ κ.target ∧ κ.symm (e.symm z) ∈ U := by
    have hV : IsOpen (e.symm ⁻¹' (κ.target ∩ κ.symm ⁻¹' U)) :=
      (κ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage κ.open_target hU).preimage
        e.symm.continuous
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV 0
      ⟨by rw [map_zero, ← hκp]; exact hκt, by rw [mem_preimage, map_zero, ← hκp, hl]; exact hpU⟩
    exact ⟨ρ, hρ, fun z hz ↦ hball (by simpa using hz)⟩
  -- The identification `L = e ∘ dκ_p`, with inverse `dκ⁻¹_{κ p} ∘ e⁻¹`.
  set L : TangentSpace I p ≃L[ℝ] ℂ := (ContinuousLinearEquiv.ofContinuousLinearMap
    (mfderiv I 𝓘(ℝ, F) κ p) (mfderiv 𝓘(ℝ, F) I κ.symm (κ p))
    (ContinuousLinearMap.ext fun y ↦ by
      have h := κ.mfderiv_apply_mfderiv_symm_apply (by simp) hκt y
      rwa [hl] at h)
    (ContinuousLinearMap.ext (κ.mfderiv_symm_apply_mfderiv_apply (by simp) hpκ))).trans e
  -- `simp` and `rw` cannot apply `trans_apply` here: the middle space of `L` is the type synonym
  -- `TangentSpace 𝓘(ℝ, F) (κ p)` while `e` is stated on `F`, so the instances only agree up to
  -- unfolding. The lemmas are therefore chained as terms, with the function-valued motive in `hLs`
  -- typed on the synonym for the same reason.
  have hLa (u : TangentSpace I p) : L u = e (mfderiv I 𝓘(ℝ, F) κ p u) :=
    (ContinuousLinearEquiv.trans_apply _ _ u).trans
      (congrArg e (congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap
        (mfderiv I 𝓘(ℝ, F) κ p) _ _ _) u))
  have hLs (z : ℂ) : L.symm z = mfderiv 𝓘(ℝ, F) I κ.symm (κ p) (e.symm z) :=
    (ContinuousLinearEquiv.symm_trans_apply _ _ z).trans
      ((congrArg (fun f : TangentSpace 𝓘(ℝ, F) (κ p) ≃L[ℝ] TangentSpace I p ↦ f (e.symm z))
        (ContinuousLinearEquiv.symm_ofContinuousLinearMap (mfderiv I 𝓘(ℝ, F) κ p)
          (mfderiv 𝓘(ℝ, F) I κ.symm (κ p)) _ _)).trans
        (congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) _))
  refine ⟨ρ, hρ, hρV, L, fun θ Φ hΦ ↦ ?_⟩
  -- Near `p`, `Φ = κ⁻¹ ∘ r ∘ κ` for the rotation `r` by `θ` in the coordinates `e`, fixing `κ p`.
  have hr : e.symm (exp (θ * Complex.I) * e (κ p)) = κ p := by simp [hκp]
  have hrd : HasFDerivAt (fun y ↦ e.symm (exp (θ * Complex.I) * e y))
      (e.symm.toContinuousLinearMap.comp ((exp (θ * Complex.I) •
        ContinuousLinearMap.id ℝ ℂ).comp e.toContinuousLinearMap)) (κ p) :=
    e.symm.hasFDerivAt.comp _ ((((hasFDerivAt_id (𝕜 := ℝ) (e (κ p))).const_mul
      (exp (θ * Complex.I))).congr_fderiv (by ext; simp)).comp _ e.hasFDerivAt)
  have hs : HasMFDerivAt 𝓘(ℝ, F) I κ.symm (e.symm (exp (θ * Complex.I) * e (κ p)))
      (mfderiv 𝓘(ℝ, F) I κ.symm (κ p)) := by
    rw [hr]
    exact (κ.symm.mdifferentiableAt (by simp) hκt).hasMFDerivAt
  refine ⟨by rw [hΦ.eq_of_nhds, hr, hl], ((hs.comp p ((hasMFDerivAt_iff_hasFDerivAt.2 hrd).comp p
    (κ.mdifferentiableAt (by simp) hpκ).hasMFDerivAt)).congr_of_eventuallyEq hΦ).congr_mfderiv ?_⟩
  -- The derivative is `L⁻¹ ∘ (rotation by θ) ∘ L`, by `hLa` and `hLs`.
  ext v
  exact ((congrArg (fun z ↦ L.symm (exp (θ * Complex.I) • z)) (hLa v)).trans (hLs _)).symm

end PartialDiffeomorph

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothTwoForm

variable [IsManifold I ∞ M]

/-- The twist of `TauCeti.exists_diffeomorph_eventuallyEq_rotation`, read on a plane `E` through a
linear symplectomorphism `e` onto `ℂ`: it preserves the form, is the identity where `‖e ·‖ ≥ R`, and
near `0` it is the rotation by `θ` read through `e`. -/
private theorem exists_diffeomorph_of_symplectomorphism {ω₀ : SymplecticForm E} (e : E ≃L[ℝ] ℂ)
    (he : ∀ v w, stdComplexSymplecticForm (e v) (e w) = ω₀ v w) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ∃ ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ y u v, ω₀ (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) = ω₀ u v) ∧
      (∀ y, R ≤ ‖e y‖ → ψ y = y) ∧
      ⇑ψ =ᶠ[𝓝 0] fun y ↦ e.symm (exp (θ * Complex.I) * e y) := by
  obtain ⟨ψ₀, hψ₀σ, -, hψ₀id, hψ₀rot⟩ := exists_diffeomorph_eventuallyEq_rotation hR θ
  have hψ₀d : Differentiable ℝ ψ₀ :=
    (contMDiff_iff_contDiff.1 ψ₀.contMDiff).differentiable (by simp)
  refine ⟨e.toDiffeomorph.trans (ψ₀.trans e.symm.toDiffeomorph), fun y u v ↦ ?_,
    fun y hy ↦ by simp [hψ₀id _ hy], ?_⟩
  · have hd : fderiv ℝ ((e.symm ∘ ψ₀) ∘ e) y = e.symm.toContinuousLinearMap.comp
        ((fderiv ℝ ψ₀ (e y)).comp e.toContinuousLinearMap) :=
      (e.symm.hasFDerivAt.comp y ((hψ₀d (e y)).hasFDerivAt.comp y e.hasFDerivAt)).fderiv
    simp only [Diffeomorph.coe_trans, ContinuousLinearEquiv.coe_toDiffeomorph]
    rw [hd]
    calc ω₀ _ _ = stdComplexSymplecticForm (fderiv ℝ ψ₀ (e y) (e u))
          (fderiv ℝ ψ₀ (e y) (e v)) := by
          rw [← he]
          simp
      _ = ω₀ u v := by rw [hψ₀σ, he]
  · have he0 : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    filter_upwards [he0.eventually hψ₀rot] with y hy
    simp [hy, mul_comm]

variable [BoundarylessManifold I M] [T2Space M]

omit [BoundarylessManifold I M] in
/-- The twist by `θ` of a small disc about `κ p = 0` in Darboux coordinates `e ∘ κ`, extended to
`M` by the identity. -/
private theorem exists_diffeomorph_of_darbouxChart {σ : SmoothTwoForm I M}
    {κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {ω₁ : SymplecticForm E}
    (hκσ : ∀ x ∈ κ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = ω₁ (mvfderiv I κ x v) (mvfderiv I κ x w))
    {e : E ≃L[ℝ] ℂ} (he : ∀ v w, stdComplexSymplecticForm (e v) (e w) = ω₁ v w)
    {p : M} (hpκ : p ∈ κ.source) (hκp : κ p = 0) {U : Set M} {ρ : ℝ} (hρ : 0 < ρ)
    (hρV : ∀ w : ℂ, ‖w‖ < ρ → e.symm w ∈ κ.target ∧ κ.symm (e.symm w) ∈ U) (θ : ℝ) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M,
      (∀ x v w, σ.eval₂ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = σ.eval₂ x v w) ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧
      ⇑Φ =ᶠ[𝓝 p] fun x ↦ κ.symm (e.symm (exp (θ * Complex.I) * e (κ x))) := by
  -- The twist by `θ` of the disc `C` of radius `ρ / 2` in the coordinates `e`, moved to `M`.
  obtain ⟨ψ, hψσ, hψid, hψrot⟩ := exists_diffeomorph_of_symplectomorphism e he (half_pos hρ) θ
  set C : Set E := e ⁻¹' Metric.closedBall 0 (ρ / 2)
  have hCc : IsCompact C := e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 _)
  have hCV (y : E) (hy : y ∈ C) : e.symm (e y) ∈ κ.target ∧ κ.symm (e.symm (e y)) ∈ U :=
    hρV (e y) (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) (half_lt_self hρ))
  have hCt : C ⊆ κ.target := fun y hy ↦ by simpa using (hCV y hy).1
  have hψC (y : E) (hy : y ∉ C) : ψ y = y :=
    hψid y (le_of_lt (not_le.1 (by simpa [C] using hy)))
  have hψt (y : E) (hy : y ∈ κ.target) : ψ y ∈ κ.target :=
    (ψ.injective.apply_mem_iff_of_eq_self hψC hCt y).2 hy
  obtain ⟨Φ, hΦs, hΦC⟩ := κ.exists_diffeomorph_eq_symm_apply_apply ψ hCc hCt hψC
  have hKc : IsCompact (κ.symm '' C) :=
    hCc.image_of_continuousOn (κ.symm.contMDiffOn.continuousOn.mono hCt)
  have hΦid (x : M) (hx : x ∉ κ.symm '' C) : ⇑Φ =ᶠ[𝓝 x] id :=
    eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hx) hΦC
  refine ⟨Φ, eval₂_mfderiv_eq_of_darbouxChart hκσ hψσ hψt hΦs
    fun x hx ↦ hΦid x fun h ↦ hx ?_, ⟨κ.symm '' C, hKc, ?_, hΦC⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h
    exact κ.toPartialEquiv.map_target (hCt hy)
  · rintro _ ⟨y, hy, rfl⟩
    simpa using (hCV y hy).2
  · -- Near `p`, `Φ = κ⁻¹ ∘ ψ ∘ κ`, and `ψ` is the rotation by `θ` near `κ p = 0`.
    have hκ0 : Tendsto κ (𝓝 p) (𝓝 0) :=
      hκp ▸ κ.contMDiffOn.continuousOn.continuousAt (κ.open_source.mem_nhds hpκ)
    filter_upwards [κ.open_source.mem_nhds hpκ, hκ0.eventually hψrot] with x hx hxr
    rw [hΦs x hx, hxr]

/-- **Symplectic twists of a surface at a point.** Let `(M, σ)` be a boundaryless symplectic
surface, `p` a point and `U` a neighbourhood of `p`. There is a real-linear identification `L` of
`T_p M` with `ℂ` such that, for every angle `θ`, some diffeomorphism `Φ` of `M` preserving `σ`
fixes `p` and every point outside a compact subset of `U`, and has derivative at `p` the rotation
by `θ` read through `L`. -/
theorem IsSymplectic.exists_continuousLinearEquiv_forall_exists_diffeomorph
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2) {p : M} {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ L : TangentSpace I p ≃L[ℝ] ℂ, ∀ θ : ℝ, ∃ Φ : M ≃ₘ⟮I, I⟯ M,
      (∀ x v w, σ.eval₂ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = σ.eval₂ x v w) ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      HasMFDerivAt I I Φ p ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
        ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
          (L : TangentSpace I p →L[ℝ] ℂ))) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- Darboux coordinates `κ` at `p`, read in `ℂ` through a linear symplectomorphism `e`.
  obtain ⟨κ, ω₁, hpκ, hκp, hκσ⟩ := hσ.exists_darbouxChart p
  obtain ⟨e₀, he₀⟩ := ω₁.exists_isSymplectomorphism stdComplexSymplecticForm
    (by rw [hE, Complex.finrank_real_complex])
  set e : E ≃L[ℝ] ℂ := e₀.toContinuousLinearEquiv
  have he (v w : E) : stdComplexSymplecticForm (e v) (e w) = ω₁ v w := he₀.apply v w
  obtain ⟨ρ, hρ, hρV, L, hL⟩ :=
    κ.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation e hpκ hκp hU hpU
  refine ⟨L, fun θ ↦ ?_⟩
  obtain ⟨Φ, hΦσ, hΦK, hΦrot⟩ := exists_diffeomorph_of_darbouxChart hκσ he hpκ hκp hρ hρV θ
  exact ⟨Φ, hΦσ, hΦK, hL θ Φ hΦrot⟩

/-- **Making a periodic orbit nondegenerate in all iterates by a symplectic twist.** Let
`(M, σ)` be a boundaryless symplectic surface and `p` a periodic point of period `k > 0` of a map
`φ : M → M`, whose linearized return map `A`, the derivative of `φ^[k]` at `p`, has determinant
one, as for an area-preserving map. Let `U` be a neighbourhood of `p` containing no other point of
its orbit. Then some diffeomorphism `Φ` of `M` preserving `σ`, fixing `p` and every point outside a
compact subset of `U`, makes the orbit nondegenerate in all iterates: `p` is a nondegenerate fixed
point of `(φ ∘ Φ)^[k * n]` for every `n > 0`. Since `Φ` preserves `σ`, the perturbed map `φ ∘ Φ`
is area preserving whenever `φ` is. -/
theorem IsSymplectic.exists_diffeomorph_isNondegenerateFixedPt_iterate
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2)
    {φ : M → M} {p : M} {k : ℕ} (hk : 0 < k) (hp : φ^[k] p = p)
    {A : TangentSpace I p →L[ℝ] TangentSpace I p} (hA : HasMFDerivAt I I φ^[k] p A)
    (hdet : LinearMap.det (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) = 1)
    (hφ : ∀ j < k, ContinuousAt φ (φ^[j] p)) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (horb : ∀ j, 0 < j → j < k → φ^[j] p ∉ U) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M,
      (∀ x v w, σ.eval₂ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = σ.eval₂ x v w) ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k * n] p := by
  obtain ⟨L, hL⟩ := hσ.exists_continuousLinearEquiv_forall_exists_diffeomorph hE hU hpU
  exact exists_forall_isNondegenerateFixedPt_iterate_comp
    (fun Φ : M ≃ₘ⟮I, I⟯ M ↦ ∀ x v w,
      σ.eval₂ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = σ.eval₂ x v w)
    hk hp hA hdet hφ horb L hL

end SmoothTwoForm

end TauCeti
