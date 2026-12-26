/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# The zeroth-order coefficient of the linearized Floer operator in a frame

Let `u` be a map from the `(s, t)`-plane to a manifold `M`, let `D_u` be the linearized Floer
operator along `u` (`TauCeti.SmoothTwoForm.floerLinearization`), and let `Φ z : F → T_{u z} M` be a
frame of `u^* TM` modelled on a finite-dimensional space `F`. This file defines the zeroth-order
coefficient of `D_u` in the frame,

`C z v = (Φ z)⁻¹ (D_u (Φ v) z)`,

where `Φ v` is the field along `u` with constant coefficient `v`, as a continuous linear map
`C z : F → F` (`TauCeti.SmoothTwoForm.floerFrameCoeff`). For a frame carrying the complex structure
of `F` to `J` along `u`, the linearized operator on fields `Φ ζ` is

`D_u (Φ ζ) = Φ (∂_s ζ + i ∂_t ζ + C ζ)`

(`TauCeti.SmoothTwoForm.floerLinearization_apply_eq_apply_floerFrameCoeff`), a real
Cauchy–Riemann operator on maps into the fixed vector space `F`.

Along a filter on which the frame converges to an isomorphism `Φ₀`, the coefficient `C` converges
to `C₀` as soon as every `D_u (Φ v)` converges to `Φ₀ (C₀ v)`
(`TauCeti.SmoothTwoForm.tendsto_floerFrameCoeff_of_tendsto_floerLinearization`); this gives both its
continuity and its limits along the ends.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (unitary trivializations of real Cauchy–Riemann operators).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the linearized operator in a unitary trivialization).
-/

public noncomputable section

open Bundle CovariantDerivative Filter
open TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
  (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)

section Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The zeroth-order coefficient at `z` of the linearized Floer operator `D_u` in a frame `Φ` along
`u`: the linear map `v ↦ (Φ z)⁻¹ (D_u (Φ v) z)`, where `Φ v` is the field along `u` with constant
coefficient `v`. The linear map is defined by its values on a basis of `F`; see
`TauCeti.SmoothTwoForm.apply_floerFrameCoeff` for its values on all vectors, for a differentiable
frame. -/
def floerFrameCoeff (Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)) (z : ℝ × ℝ) : F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).constr ℝ fun i ↦
    (Φ z).inverse (ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w (Module.finBasis ℝ F i)) z))

variable {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {z : ℝ × ℝ}

/-- The zeroth-order coefficient on a vector of the basis `Module.finBasis ℝ F`, for a frame
which is invertible at `z`. No differentiability of the frame is needed. -/
theorem apply_floerFrameCoeff_finBasis (hΦ : (Φ z).IsInvertible)
    (i : Fin (Module.finrank ℝ F)) :
    Φ z (ω.floerFrameCoeff cov J Ks Kt u Φ z (Module.finBasis ℝ F i)) =
      ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w (Module.finBasis ℝ F i)) z := by
  rw [floerFrameCoeff, LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_basis,
    hΦ.self_apply_inverse]

/-- The zeroth-order coefficient at `z` depends on the Floer data only through their values at `z`
and on the frame only through its germ at `z`. -/
theorem floerFrameCoeff_congr {J' : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {Ks' Kt' : ℝ × ℝ → M → ℝ} {Φ' : ∀ w, F →L[ℝ] TangentSpace I (u w)} (hJ : J z = J' z)
    (hKs : Ks z = Ks' z) (hKt : Kt z = Kt' z) (hΦ : ∀ᶠ w in 𝓝 z, Φ w = Φ' w) :
    ω.floerFrameCoeff cov J Ks Kt u Φ z = ω.floerFrameCoeff cov J' Ks' Kt' u Φ' z := by
  have h (v : F) : ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w v) z =
      ω.floerLinearization cov J' Ks' Kt' u (fun w ↦ Φ' w v) z := by
    rw [ω.floerLinearization_congr_of_eventuallyEq cov J Ks Kt u (hΦ.mono fun w hw ↦ by rw [hw]),
      floerLinearization_def, floerLinearization_def, hJ, hKs, hKt]
  simp only [floerFrameCoeff, h, hΦ.self_of_nhds]

/-- **The zeroth-order coefficient converges with the linearized operator.** Let `Φ` be a frame
along `u` which converges in the tangent bundle, along a filter `l`, to an isomorphism
`Φ₀ : F → T_{y₀} M`. If for every vector `v` the field `D_u (Φ v)` converges to `Φ₀ (C₀ v)`, then
the zeroth-order coefficient of `D_u` in the frame converges to `C₀`. -/
theorem tendsto_floerFrameCoeff_of_tendsto_floerLinearization {l : Filter (ℝ × ℝ)} {y₀ : M}
    {Φ₀ : F →L[ℝ] TangentSpace I y₀} (hΦ₀ : Φ₀.IsInvertible)
    (hΦ : ∀ v, Tendsto (fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) l (𝓝 ⟨y₀, Φ₀ v⟩))
    {C₀ : F →L[ℝ] F} (hD : ∀ v, Tendsto (fun w ↦ (⟨u w,
      ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w v) w⟩ : TangentBundle I M)) l
        (𝓝 ⟨y₀, Φ₀ (C₀ v)⟩)) :
    Tendsto (ω.floerFrameCoeff cov J Ks Kt u Φ) l (𝓝 C₀) := by
  let b := Module.finBasis ℝ F
  -- On the basis, `Φ w (C w b i) = D_u (Φ b i) w` converges to `Φ₀ (C₀ b i)`.
  have hb (i : Fin (Module.finrank ℝ F)) :
      Tendsto (fun w ↦ ω.floerFrameCoeff cov J Ks Kt u Φ w (b i)) l (𝓝 (C₀ (b i))) := by
    refine tendsto_of_tendsto_mk_apply (F := E) hΦ₀ hΦ ((hD (b i)).congr' ?_)
    filter_upwards [eventually_isInvertible_of_tendsto_mk_apply (F := E) hΦ₀ hΦ] with w hw
    exact congrArg (TotalSpace.mk' E (u w))
      (ω.apply_floerFrameCoeff_finBasis cov J Ks Kt u hw i).symm
  refine ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun v ↦ ?_
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ ↦ (hb i).const_smul _

/-- **The zeroth-order coefficient in a frame.** For a frame `Φ` along `u` which is invertible at
`z` and differentiable along the two coordinate curves through `z`, the coefficient `C z` satisfies
`Φ z (C z v) = D_u (Φ v) z` for every vector `v`. -/
theorem apply_floerFrameCoeff (hΦ : (Φ z).IsInvertible)
    (hΦs : ∀ v, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ Φ (s, z.2) v) (u z)) z.1)
    (hΦt : ∀ v, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ Φ (z.1, t) v) (u z)) z.2) (v : F) :
    Φ z (ω.floerFrameCoeff cov J Ks Kt u Φ z v) =
      ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w v) z := by
  -- Both sides are linear in `v`, and they agree on the basis.
  let L : F →ₗ[ℝ] TangentSpace I (u z) :=
    { toFun := fun v ↦ ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w v) z
      map_add' := fun v w ↦
        (congrArg (fun ξ ↦ ω.floerLinearization cov J Ks Kt u ξ z)
          (funext fun y ↦ map_add (Φ y) v w)).trans
            (ω.floerLinearization_add cov J Ks Kt u _ _ z (hΦs v) (hΦs w) (hΦt v) (hΦt w))
      map_smul' := fun c v ↦
        (congrArg (fun ξ ↦ ω.floerLinearization cov J Ks Kt u ξ z)
          (funext fun y ↦ map_smul (Φ y) c v)).trans
            (ω.floerLinearization_smul cov J Ks Kt u _ z c) }
  exact LinearMap.congr_fun ((Module.finBasis ℝ F).ext (f₁ := ((Φ z).comp
    (ω.floerFrameCoeff cov J Ks Kt u Φ z)).toLinearMap) (f₂ := L)
      fun i ↦ ω.apply_floerFrameCoeff_finBasis cov J Ks Kt u hΦ i) v

end Real

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {z : ℝ × ℝ}

/-- **The linearized Floer operator in a complex frame.** Let `Φ` be a frame along `u`, modelled on
a finite-dimensional complex space, which is invertible at `z`, carries `i` to `J` there, and is
differentiable along the two coordinate curves through `z`. For a map `ζ` into `F` differentiable
along these curves,

`D_u (Φ ζ) = Φ (∂_s ζ + i ∂_t ζ + C ζ)`

at `z`, with `C` the zeroth-order coefficient `TauCeti.SmoothTwoForm.floerFrameCoeff`. -/
theorem floerLinearization_apply_eq_apply_floerFrameCoeff (hΦ : (Φ z).IsInvertible)
    (hΦs : ∀ v, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ Φ (s, z.2) v) (u z)) z.1)
    (hΦt : ∀ v, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ Φ (z.1, t) v) (u z)) z.2)
    (hJ : ∀ v, J z (u z) (Φ z v) = Φ z (Complex.I • v)) {ζ : ℝ × ℝ → F}
    (hζs : DifferentiableAt ℝ (fun s ↦ ζ (s, z.2)) z.1)
    (hζt : DifferentiableAt ℝ (fun t ↦ ζ (z.1, t)) z.2) :
    ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w (ζ w)) z =
      Φ z (deriv (fun s ↦ ζ (s, z.2)) z.1 + Complex.I • deriv (fun t ↦ ζ (z.1, t)) z.2 +
        ω.floerFrameCoeff cov J Ks Kt u Φ z (ζ z)) := by
  rw [ω.floerLinearization_apply_apply cov J Ks Kt u z Φ hΦs hΦt hζs hζt, map_add, map_add,
    ω.apply_floerFrameCoeff cov J Ks Kt u hΦ hΦs hΦt, hJ]
  abel

end Complex

end TauCeti.SmoothTwoForm
