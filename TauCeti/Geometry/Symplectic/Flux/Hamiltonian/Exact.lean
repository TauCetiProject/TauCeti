/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian

/-!
# Hamiltonian isotopies of exact symplectic manifolds are exact

Let `θ` be a one-form on a manifold `M` and `σ = -dθ`, so that `(M, σ, θ)` is an exact symplectic
manifold when `σ` is nondegenerate. If a diffeotopy `φ_t` has a Hamiltonian `F` for `σ`, read
along the motion (`TauCeti.Diffeotopy.HasHamiltonian`), then every map `φ_t` changes `θ` by an
exact form, with a primitive depending smoothly on the time: there is a smooth function `g` on the
cylinder `M × [0, 1]` with

`φ_t^* θ = θ + d g_t`,  `g_t = g (·, t)`,

for every `t` (`TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_timeSlice_eq_add_mextDerivₗ`).
It vanishes at time `0`, and at every time over each point which no `φ_t` moves and at which `F`
vanishes at every time. At time `1` this says that the final diffeomorphism changes `θ` by an
exact form (`TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_final_eq_add_mextDerivₗ`). So when
the diffeotopy and its Hamiltonian are supported in a compact set, `φ₁^* θ - θ` is the differential
of a compactly supported function
(`TauCeti.Diffeotopy.HasHamiltonian.mpullback_final_sub_mem_exactCompactlySupportedForms`).

The primitive is the integral along the trajectories

`g (x, t) = ∫₀ᵗ (θ(X_u (φ_u x)) - F (x, u)) du`,

where `X_u` is the velocity field of the diffeotopy (`TauCeti.Diffeotopy.velocity`), so that its
time derivative is `θ(X_t (φ_t x)) - F (x, t)`. In terms of `H_t = F_t ∘ φ_t⁻¹` this is the
classical `d/dt (φ_t^* θ) = φ_t^* (L_{X_t} θ) = d ((θ(X_t) - H_t) ∘ φ_t)`. The one-form `θ` on
the velocity along a trajectory is interval integrable in time
(`TauCeti.Diffeotopy.intervalIntegrable_apply_velocity`). A primitive smooth in the time, with
this time derivative, is what the action of a moving exact Lagrangian `φ_t(L)` needs, for instance
in the energy identity of continuation strips between such Lagrangians.

Neither closedness nor nondegeneracy of `σ` is used beyond `σ = -dθ`.

Consequently every element of the Hamiltonian group `Ham(M, σ)` pulls `θ` back to `θ` plus an
exact form (`TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup`), and every
element of the compactly supported Hamiltonian group `Ham_c(M, σ)` to `θ` plus the differential of
a compactly supported function
(`SmoothForm.mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup`, in the
namespace `TauCeti`).
Hamiltonian diffeomorphisms of an exact symplectic manifold are thus exact symplectomorphisms;
this is what makes Hamiltonian images of exact Lagrangians exact
(`TauCeti.Geometry.Symplectic.Lagrangian.Hamiltonian`), so that the actions of the generators
`L ∩ φ(L)` of their Floer complex are defined.

## Main results

* `TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_timeSlice_eq_add_mextDerivₗ`:
  `φ_t^* θ = θ + d g_t` for a smooth function `g` on `M × [0, 1]`, vanishing at time `0` and where
  the diffeotopy and its Hamiltonian do, and given by `g (x, t) = ∫₀ᵗ (θ(X_u (φ_u x)) - F (x, u))`.
* `TauCeti.Diffeotopy.intervalIntegrable_apply_velocity`: a continuous one-form on the velocity
  along a trajectory is interval integrable in time.
* `TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_final_eq_add_mextDerivₗ`: `φ₁^* θ = θ + d g`
  for a function `g` vanishing where the diffeotopy and its Hamiltonian do.
* `TauCeti.Diffeotopy.HasHamiltonian.mpullback_final_sub_mem_exactForms`,
  `TauCeti.Diffeotopy.HasHamiltonian.mpullback_final_sub_mem_exactCompactlySupportedForms`:
  `φ₁^* θ - θ` is exact, and compactly supported exact for compactly supported data.
* `TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup`,
  `SmoothForm.mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup`:
  the same for the elements of `Ham(M, σ)` and `Ham_c(M, σ)`, in the namespace `TauCeti`.

## Implementation notes

The primitive is `g = g₁ - g₂` with

`g₁ (x, t) = ∫₀¹ θ(∂ₛ φ_{s t} x) ds = ∫₀ᵗ θ(∂ᵤ φ_u x) du`,
`g₂ (x, t) = ∫₀¹ t F (x, s t) ds = ∫₀ᵗ F (x, u) du`.

In terms of the velocity field `X_u` and the Hamiltonian `H_u = F_u ∘ φ_u⁻¹` with
`ι_{X_u} σ = dH_u`, the integrand of `g` is `(θ(X_u) - H_u) ∘ φ_u`. Both `g₁` and `g₂` are homotopy
operators (`TauCeti.homotopyOperator`) of forms on `(M × [0, 1]) × [0, 1]`, pulled back along the
time rescaling `((x, t), s) ↦ (x, s t)`, so they are smooth on the cylinder. On the slice
`M × {t}` they are the homotopy operators of the pullbacks of `θ` along `(x, s) ↦ φ_{s t} x` and of
the one-form `F dt` (`TauCeti.smulTimeForm`) along `(x, s) ↦ (x, s t)`
(`TauCeti.homotopyOperator_mpullback_prodMap_id_of_isSmoothForm`). The homotopy formula for
`ψ (x, s) = φ_{s t} x`, whose ends are the identity and `φ_t`, gives
`φ_t^* θ - θ = d g₁ - h (ψ^* σ)` on the slice. The defining identity of `F` makes the integrand of
`h (ψ^* σ)` minus that of `h (c^* d (F dt))`, for `c (x, s) = (x, s t)`, and since `F dt` vanishes
on time slices, the cochain-homotopy identity turns `h (ψ^* σ)` into `d g₂`
(`TauCeti.Diffeotopy.HasHamiltonian.homotopyOperator_mpullback_cylinderMap_comp_eq`). The rescaling
multiplies the unit time vector by `t`, so the substitution `u = s t` turns both homotopy operators
into integrals over `[0, t]`, which gives the integral formula for `g`.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Sections 3.1 and 10.2 (Hamiltonian isotopies and the flux of an exact
  symplectic form).
* Paul Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 7a.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {σ : SmoothForm J M ℝ 2} {θ : SmoothForm J M ℝ 1}

namespace Diffeotopy

variable {Φ : Diffeotopy J ∞ M} {F : M × unitInterval → ℝ}

/-! ### Exactness at every time -/

omit [IsManifold J ∞ M] in
/-- The time rescaling `(x, s) ↦ (x, s t)` of the cylinder `M × [0, 1]` is smooth. -/
private theorem contMDiff_prodMap_id_mul_const (t : unitInterval) :
    ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
      (Prod.map (id : M → M) fun s : unitInterval ↦ s * t) :=
  contMDiff_id.prodMap contMDiff_mul_right

/-- **The time slices of a Hamiltonian isotopy of an exact symplectic manifold, one at a time.**
If `σ = -dθ` and `F` is a Hamiltonian of `φ_t`, then `φ_t^* θ = θ + d g₁ - d g₂` for the homotopy
operators `g₁` of the pullback of `θ` along `(x, s) ↦ φ_{s t} x` and `g₂` of the pullback of `F dt`
along `(x, s) ↦ (x, s t)`. -/
private theorem mpullback_timeSlice_eq (hθ : σ = -mextDerivₗ J 1 θ) (h : Φ.HasHamiltonian σ F)
    (t : unitInterval) :
    (SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff θ).val =
      θ.val + (mextDeriv (homotopyOperator (mpullback (J.prod (𝓡∂ 1)) J
          (Φ.cylinderMap ∘ Prod.map id fun s : unitInterval ↦ s * t) θ.val)) -
        mextDeriv (homotopyOperator (mpullback (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
          (Prod.map id fun s : unitInterval ↦ s * t) (smulTimeForm J F)))) := by
  have : IsManifold J ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := ∞) (by simp)
  have hψ : ContMDiff (J.prod (𝓡∂ 1)) J ∞
      (Φ.cylinderMap ∘ Prod.map id fun s : unitInterval ↦ s * t) :=
    Φ.contMDiff_cylinderMap.comp (contMDiff_prodMap_id_mul_const t)
  -- The homotopy formula for `(x, s) ↦ φ_{s t} x`, whose ends are `φ_t` and the identity.
  have key := mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv
    (hψ.of_le (by simp)) (θ.isSmoothForm.of_le (by simp))
  have h₁ : (fun y ↦ (Φ.cylinderMap ∘ Prod.map id fun s : unitInterval ↦ s * t) (y, 1)) =
      Φ.timeSlice t :=
    funext fun y ↦ by simp [cylinderMap_apply, timeSlice_apply]
  have h₀ : (fun y ↦ (Φ.cylinderMap ∘ Prod.map id fun s : unitInterval ↦ s * t) (y, 0)) = id :=
    funext fun y ↦ by simp [cylinderMap_apply, apply_zero]
  have hdθ : mextDeriv θ.val = -σ.val := by
    rw [hθ, Submodule.coe_neg, mextDerivₗ_apply, neg_neg]
  rw [h₁, h₀, mpullback_id, hdθ, ← neg_one_smul ℝ σ.val, mpullback_smul, homotopyOperator_smul,
    h.homotopyOperator_mpullback_cylinderMap_comp_eq t, neg_one_smul] at key
  rw [SmoothForm.coe_mpullback, eq_add_of_sub_eq' key.symm, sub_eq_add_neg]

omit [IsManifold J ∞ M] in
/-- The time rescaling `((x, t), s) ↦ (x, s t)` of the cylinder `M × [0, 1]` is smooth. -/
private theorem contMDiff_rescale :
    ContMDiff ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
      fun p : (M × unitInterval) × unitInterval ↦ (p.1.1, p.2 * p.1.2) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_snd.mul (contMDiff_snd.comp contMDiff_fst))

/-- For a smooth one-form `β` on `M × [0, 1]`, the homotopy operator of its pullback along the time
rescaling `((x, t), s) ↦ (x, s t)` is a smooth function `g` on `M × [0, 1]`, whose restriction to
each slice `M × {t}` is the homotopy operator of the pullback of `β` along `(x, s) ↦ (x, s t)`. -/
private theorem exists_homotopyOperator_mpullback_rescale
    {β : RoughForm (J.prod (𝓡∂ 1)) (M × unitInterval) ℝ 1}
    (hβ : IsSmoothForm (J.prod (𝓡∂ 1)) ∞ β) :
    ∃ g : SmoothForm (J.prod (𝓡∂ 1)) (M × unitInterval) ℝ 0,
      g.val = homotopyOperator (mpullback ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
        (fun p : (M × unitInterval) × unitInterval ↦ (p.1.1, p.2 * p.1.2)) β) ∧
      ∀ t, (SmoothForm.mpullback (fun x ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const) g).val =
        homotopyOperator (mpullback (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
          (Prod.map id fun s : unitInterval ↦ s * t) β) := by
  have : IsManifold (J.prod (𝓡∂ 1)) ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) (M × unitInterval) :=
    IsManifold.of_le (n := ∞) (by simp)
  have hR := contMDiff_rescale (J := J) (M := M)
  have hRβ := hβ.mpullback (hR.of_le (by simp))
  refine ⟨⟨_, (IsSmoothForm.homotopyOperator hRβ).mem_smoothBundleForms⟩, rfl, fun t ↦ ?_⟩
  have hι : MDifferentiable J (J.prod (𝓡∂ 1)) fun x : M ↦ (x, t) :=
    mdifferentiable_id.prodMk mdifferentiable_const
  -- `(x, s) ↦ ((x, t), s)` followed by the rescaling is `(x, s) ↦ (x, s t)`.
  rw [SmoothForm.coe_mpullback, ← homotopyOperator_mpullback_prodMap_id_of_isSmoothForm hι
    (hRβ.of_le (by simp)),
    ← mpullback_comp (hι.prodMap mdifferentiable_id) (hR.mdifferentiable (by simp))]
  rfl

/-- The homotopy operator of the pullback of a one-form `β` on `M × [0, 1]` along the time rescaling
`(x, s) ↦ (x, s t)` is, at `x`, the integral over `u ∈ [0, t]` of `β (x, u)` on the unit time
vector `∂ₜ`: the rescaling multiplies `∂ₜ` by `t`, and the substitution `u = s t` absorbs it. -/
private theorem homotopyOperator_mpullback_rescale_apply
    {β : RoughForm (J.prod (𝓡∂ 1)) (M × unitInterval) ℝ 1}
    (hβ : IsSmoothForm (J.prod (𝓡∂ 1)) 0 β) (x : M) (t : unitInterval) :
    homotopyOperator (mpullback (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
        (Prod.map id fun s : unitInterval ↦ s * t) β) x 0 =
      ∫ u in (0 : ℝ)..t, β (x, projIcc 0 1 zero_le_one u)
        ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one u))] := by
  have hmul : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) fun s : unitInterval ↦ s * t :=
    (contMDiff_mul_right (n := 1)).mdifferentiable one_ne_zero
  have hc : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) 1
      (Prod.map (id : M → M) fun s : unitInterval ↦ s * t) :=
    contMDiff_id.prodMap contMDiff_mul_right
  refine (homotopyOperator_apply_apply (hβ.mpullback hc) x 0).trans ?_
  set B : ℝ → ℝ := fun u ↦ β (x, projIcc 0 1 zero_le_one u)
    ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u))) :
      TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one u))] with hB
  -- On `[0, 1]` the integrand is `t * B (s t)`.
  have key : ∀ s ∈ uIcc (0 : ℝ) 1, mpullback (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
        (Prod.map id fun s : unitInterval ↦ s * t) β (x, projIcc 0 1 zero_le_one s)
        (Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s)))
          fun i ↦ (((0 : Fin 0 → E) i : E), (0 : EuclideanSpace ℝ (Fin 1)))) =
      (t : ℝ) * B (s * t) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hp : projIcc 0 1 zero_le_one (s * t) = projIcc 0 1 zero_le_one s * t := by
      ext
      rw [Set.Icc.coe_mul, projIcc_of_mem _ hs,
        projIcc_of_mem _ ⟨mul_nonneg hs.1 t.property.1,
          by nlinarith [hs.1, hs.2, t.property.1, t.property.2]⟩]
    simp only [hB]
    rw [hp, mpullback_apply]
    -- The rescaling sends `∂ₜ` to `t ∂ₜ`.
    have hd₀ : mfderiv (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) (Prod.map id fun s : unitInterval ↦ s * t)
        (x, projIcc 0 1 zero_le_one s)
        (((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one s)) =
        (t : ℝ) • (((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s * t))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one s * t)) := by
      rw [mfderiv_prodMap mdifferentiableAt_id (hmul _), mfderiv_id]
      exact Prod.ext (smul_zero _).symm (unitInterval.mfderiv_mul_const_one _ t)
    have hv : (fun i ↦ mfderiv (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1))
        (Prod.map id fun s : unitInterval ↦ s * t) (x, projIcc 0 1 zero_le_one s)
        (Matrix.vecCons (((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one s))
          (fun i ↦ (((0 : Fin 0 → E) i : E), (0 : EuclideanSpace ℝ (Fin 1)))) i)) =
        Fin.cons ((t : ℝ) • (((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s * t))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one s * t))) ![] := by
      funext i
      fin_cases i
      exact hd₀
    rw [hv]
    exact (ContinuousAlternatingMap.cons_smul _ _ _ _).trans rfl
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_right, zero_mul, one_mul]

/-- A continuous one-form `β` on `M × [0, 1]`, evaluated on the unit time vector `∂ₜ` along the
segment `u ↦ (x, u)`, is interval integrable on `[0, t]`. -/
private theorem intervalIntegrable_apply_unitTime
    {β : RoughForm (J.prod (𝓡∂ 1)) (M × unitInterval) ℝ 1}
    (hβ : IsSmoothForm (J.prod (𝓡∂ 1)) 0 β) (x : M) (t : unitInterval) :
    IntervalIntegrable (fun u ↦ β (x, projIcc 0 1 zero_le_one u)
      ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u))) :
        TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one u))])
      MeasureTheory.volume 0 t := by
  -- The vectors `(0 i, 0)`, for `i : Fin 0`, form the empty family.
  have hf : (fun u ↦ β (x, projIcc 0 1 zero_le_one u)
      ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u))) :
        TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one u))]) =
      fun u ↦ β (x, projIcc 0 1 zero_le_one u)
        (Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u)))
          fun i ↦ (((0 : Fin 0 → E) i : E), (0 : EuclideanSpace ℝ (Fin 1)))) :=
    funext fun u ↦ congrArg (β _) (congrArg _ (Subsingleton.elim _ _))
  rw [hf]
  refine (intervalIntegrable_homotopyOperator_integrand_apply hβ x 0).mono_set ?_
  rw [uIcc_of_le t.property.1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl t.property.2

/-- On the unit time vector `∂ₜ` at `(x, u)`, the pullback of a one-form `θ` along the motion
`(x, u) ↦ φ_u x` is `θ` on the velocity `X_u (φ_u x) = ∂ₜ φ_u x` of the trajectory of `x`. -/
private theorem mpullback_cylinderMap_apply_unitTime (θ : SmoothForm J M ℝ 1) (x : M) (u : ℝ) :
    mpullback (J.prod (𝓡∂ 1)) J Φ.cylinderMap θ.val (x, projIcc 0 1 zero_le_one u)
        ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one u))] =
      θ.val (Φ (projIcc 0 1 zero_le_one u, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x))) := by
  rw [mpullback_apply, Diffeotopy.velocity_apply, cylinderMap_apply]
  -- The family `![(0, ∂ₜ)]` has the single vector `(0, ∂ₜ)`.
  refine congrArg _ (funext fun i ↦ ?_)
  rw [Subsingleton.elim i 0]
  rfl

omit [IsManifold J ∞ M] in
/-- On the unit time vector `∂ₜ` at `(x, u)`, the one-form `F dt` is `F (x, u)`. -/
private theorem smulTimeForm_apply_unitTime (F : M × unitInterval → ℝ) (x : M) (u : ℝ) :
    smulTimeForm J F (x, projIcc 0 1 zero_le_one u)
        ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one u))] =
      F (x, projIcc 0 1 zero_le_one u) := by
  rw [smulTimeForm_apply]
  have h1 : mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) (projIcc 0 1 zero_le_one u)
      (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u)) = 1 :=
    mfderiv_subtypeVal_Icc_one _
  exact (congrArg (F (x, projIcc 0 1 zero_le_one u) * ·) h1).trans (mul_one _)

/-- A continuous one-form `θ` evaluated on the velocity `X_u (φ_u x) = ∂ₜ φ_u x` along the
trajectory of `x` under a diffeotopy `φ_u` is interval integrable over the times `u ∈ [0, 1]`. -/
theorem intervalIntegrable_apply_velocity (θ : SmoothForm J M ℝ 1) (x : M) :
    IntervalIntegrable (fun u ↦ θ.val (Φ (projIcc 0 1 zero_le_one u, x))
      (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x))))
      MeasureTheory.volume 0 1 := by
  have hθ₀ : IsSmoothForm (J.prod (𝓡∂ 1)) 0 (mpullback (J.prod (𝓡∂ 1)) J Φ.cylinderMap θ.val) :=
    θ.isSmoothForm.mpullback (Φ.contMDiff_cylinderMap.of_le (by simp)) |>.of_le (by simp)
  simpa only [mpullback_cylinderMap_apply_unitTime, Set.Icc.coe_one] using
    intervalIntegrable_apply_unitTime hθ₀ x 1

/-- **Hamiltonian isotopies of exact symplectic manifolds are exact at every time, with a primitive
depending smoothly on time.** If `σ = -dθ` and the diffeotopy `φ_t` has a Hamiltonian `F` for `σ`,
read along the motion, then there is a smooth function `g` on the cylinder `M × [0, 1]` with
`φ_t^* θ = θ + d g_t` for every time `t`, where `g_t = g (·, t)`. It vanishes at time `0`, and at
every time over each point `x` which no `φ_t` moves and at which `F (x, t) = 0` for all `t`. It is
`g (x, t) = ∫₀ᵗ (θ(X_u (φ_u x)) - F (x, u)) du` for the velocity field `X_u` of the diffeotopy. -/
theorem HasHamiltonian.exists_mpullback_timeSlice_eq_add_mextDerivₗ (hθ : σ = -mextDerivₗ J 1 θ)
    (h : Φ.HasHamiltonian σ F) :
    ∃ g : SmoothForm (J.prod (𝓡∂ 1)) (M × unitInterval) ℝ 0,
      (∀ x, g.val (x, 0) = 0) ∧
      (∀ x, (∀ t, Φ (t, x) = x) → (∀ t, F (x, t) = 0) → ∀ t, g.val (x, t) = 0) ∧
      (∀ t, SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff θ =
        θ + mextDerivₗ J 0 (SmoothForm.mpullback (fun x ↦ (x, t))
          (contMDiff_id.prodMk contMDiff_const) g)) ∧
      ∀ x (t : unitInterval), g.val (x, t) 0 =
        ∫ u in (0 : ℝ)..t, (θ.val (Φ (projIcc 0 1 zero_le_one u, x))
            (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x))) -
          F (x, projIcc 0 1 zero_le_one u)) := by
  have hcyl := Φ.contMDiff_cylinderMap.mdifferentiable (by simp)
  have hR := (contMDiff_rescale (J := J) (M := M)).mdifferentiable (by simp)
  -- `g = g₁ - g₂`, with `g₁ (x, t) = ∫₀¹ θ(∂ₛ φ_{s t} x) ds` and `g₂ (x, t) = ∫₀¹ t F (x, s t) ds`.
  obtain ⟨g₁, hg₁, hs₁⟩ := exists_homotopyOperator_mpullback_rescale
    (θ.isSmoothForm.mpullback (Φ.contMDiff_cylinderMap.of_le (by simp)))
  obtain ⟨g₂, hg₂, hs₂⟩ :=
    exists_homotopyOperator_mpullback_rescale (isSmoothForm_smulTimeForm h.contMDiff)
  rw [← mpullback_comp hR hcyl] at hg₁
  refine ⟨g₁ - g₂, fun x ↦ ?_, fun x hΦx hFx t ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_⟩
  · -- At time `0` both homotopy operators integrate pullbacks along maps constant in `s`.
    rw [Submodule.coe_sub, Pi.sub_apply, hg₁, hg₂,
      homotopyOperator_mpullback_apply_eq_zero (y := x) (fun s ↦ by simp [cylinderMap_apply]),
      homotopyOperator_mpullback_apply_eq_zero (y := (x, 0)) (fun s ↦ by simp), sub_zero]
  · -- Over such a point the motion is constant and `F dt` vanishes at every time.
    rw [Submodule.coe_sub, Pi.sub_apply, hg₁, hg₂, homotopyOperator_mpullback_apply_eq_zero
      (y := x) (fun s ↦ by simp [cylinderMap_apply, hΦx]), zero_sub, neg_eq_zero]
    refine homotopyOperator_apply_eq_zero fun s v ↦ ?_
    rw [mpullback_apply, smulTimeForm_apply, hFx, zero_mul]
  · -- On the slice `M × {t}` these are the homotopy operators of
    -- `TauCeti.Diffeotopy.mpullback_timeSlice_eq`.
    refine Subtype.ext ?_
    rw [map_sub, map_sub, Submodule.coe_add, Submodule.coe_sub, mextDerivₗ_apply,
      mextDerivₗ_apply, hs₁, hs₂, ← mpullback_comp
        ((contMDiff_prodMap_id_mul_const t).mdifferentiable (by simp)) hcyl]
    exact mpullback_timeSlice_eq hθ h t
  -- The value of `gᵢ` at `(x, t)` is that of its slice at time `t`, the homotopy operator of the
  -- rescaled pullback, which is an integral over `[0, t]`.
  have hslice (g' : SmoothForm (J.prod (𝓡∂ 1)) (M × unitInterval) ℝ 0) :
      g'.val (x, t) 0 = (SmoothForm.mpullback (fun x ↦ (x, t))
        (contMDiff_id.prodMk contMDiff_const) g').val x 0 := by
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  have hθ₀ : IsSmoothForm (J.prod (𝓡∂ 1)) 0 (mpullback (J.prod (𝓡∂ 1)) J Φ.cylinderMap θ.val) :=
    θ.isSmoothForm.mpullback (Φ.contMDiff_cylinderMap.of_le (by simp)) |>.of_le (by simp)
  have hF₀ : IsSmoothForm (J.prod (𝓡∂ 1)) 0 (smulTimeForm J F) :=
    (isSmoothForm_smulTimeForm h.contMDiff).of_le (by simp)
  rw [Submodule.coe_sub, Pi.sub_apply, sub_apply, hslice, hslice, hs₁,
    hs₂, homotopyOperator_mpullback_rescale_apply hθ₀, homotopyOperator_mpullback_rescale_apply hF₀,
    ← intervalIntegral.integral_sub (intervalIntegrable_apply_unitTime hθ₀ x t)
      (intervalIntegrable_apply_unitTime hF₀ x t)]
  exact intervalIntegral.integral_congr fun u _ ↦ congrArg₂ (· - ·)
    (mpullback_cylinderMap_apply_unitTime θ x u) (smulTimeForm_apply_unitTime F x u)

/-- **Hamiltonian isotopies of exact symplectic manifolds are exact.** If `σ = -dθ` and the
diffeotopy `φ_t` has a Hamiltonian `F` for `σ`, read along the motion, then `φ₁^* θ = θ + d g` for
a smooth function `g` vanishing at every point `x` which no `φ_t` moves and at which `F (x, t) = 0`
for all `t`. This is the time `1` case of
`TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_timeSlice_eq_add_mextDerivₗ`. -/
theorem HasHamiltonian.exists_mpullback_final_eq_add_mextDerivₗ (hθ : σ = -mextDerivₗ J 1 θ)
    (h : Φ.HasHamiltonian σ F) :
    ∃ g : SmoothForm J M ℝ 0,
      (∀ x, (∀ t, Φ (t, x) = x) → (∀ t, F (x, t) = 0) → g.val x = 0) ∧
        SmoothForm.mpullback Φ.final Φ.final.contMDiff θ = θ + mextDerivₗ J 0 g := by
  obtain ⟨g, -, hg0, hg, -⟩ := h.exists_mpullback_timeSlice_eq_add_mextDerivₗ hθ
  exact ⟨SmoothForm.mpullback (fun x ↦ (x, 1)) (contMDiff_id.prodMk contMDiff_const) g,
    fun x hΦx hFx ↦ by
      rw [SmoothForm.coe_mpullback]
      exact mpullback_apply_eq_zero (f := fun y : M ↦ (y, 1)) (hg0 x hΦx hFx 1),
    (SmoothForm.mpullback_congr _ _ (congrArg DFunLike.coe Φ.final_def) θ).trans (hg 1)⟩

/-- **Hamiltonian isotopies of exact symplectic manifolds are exact.** If `σ = -dθ` and the
diffeotopy `φ_t` has a Hamiltonian for `σ`, read along the motion, then `φ₁^* θ - θ` is exact. -/
theorem HasHamiltonian.mpullback_final_sub_mem_exactForms (hθ : σ = -mextDerivₗ J 1 θ)
    (h : Φ.HasHamiltonian σ F) :
    SmoothForm.mpullback Φ.final Φ.final.contMDiff θ - θ ∈ exactForms J M 1 := by
  obtain ⟨g, -, hg⟩ := h.exists_mpullback_final_eq_add_mextDerivₗ hθ
  rw [exactForms_succ, hg, add_sub_cancel_left]
  exact LinearMap.mem_range_self _ g

/-- **Compactly supported Hamiltonian isotopies of exact symplectic manifolds are exact with
compact support.** If `σ = -dθ`, every `φ_t` is the identity outside a compact set `K` and the
diffeotopy has a Hamiltonian for `σ`, read along the motion, vanishing at every time outside a
compact set `L`, then `φ₁^* θ - θ` is compactly supported exact, although `θ` itself need not be
compactly supported. -/
theorem HasHamiltonian.mpullback_final_sub_mem_exactCompactlySupportedForms [R1Space M]
    (hθ : σ = -mextDerivₗ J 1 θ) (h : Φ.HasHamiltonian σ F) {K L : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) (hL : IsCompact L)
    (hFL : ∀ x ∉ L, ∀ t, F (x, t) = 0) :
    SmoothForm.mpullback Φ.final Φ.final.contMDiff θ - θ ∈
      exactCompactlySupportedForms J M 1 := by
  obtain ⟨g, hg0, hg⟩ := h.exists_mpullback_final_eq_add_mextDerivₗ hθ
  rw [exactCompactlySupportedForms_succ, hg, add_sub_cancel_left]
  refine Submodule.mem_map_of_mem ((mem_compactlySupportedForms J).mpr
    (HasCompactSupport.intro (hK.union hL) fun x hx ↦ ?_))
  rw [mem_union, not_or] at hx
  exact hg0 x (fun t ↦ hΦK t hx.1) (hFL x hx.2)

end Diffeotopy

namespace SmoothForm

/-- **Hamiltonian diffeomorphisms of exact symplectic manifolds are exact.** If `σ = -dθ`, every
element `φ` of the Hamiltonian group `Ham(M, σ)` pulls `θ` back to `θ` plus an exact form. -/
theorem mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup (hθ : σ = -mextDerivₗ J 1 θ)
    {φ : M ≃ₘ⟮J, J⟯ M} (hφ : φ ∈ hamiltonianGroup σ) :
    SmoothForm.mpullback φ φ.contMDiff θ - θ ∈ exactForms J M 1 := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_hamiltonianGroup.1 hφ
  obtain ⟨F, hF⟩ := hΦ.exists_hasHamiltonian
  exact hF.mpullback_final_sub_mem_exactForms hθ

/-- **Compactly supported Hamiltonian diffeomorphisms of exact symplectic manifolds are exact with
compact support.** If `σ = -dθ`, every element `φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)` pulls `θ` back to `θ` plus the differential of a compactly supported function. -/
theorem mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup [R1Space M]
    (hθ : σ = -mextDerivₗ J 1 θ) {φ : M ≃ₘ⟮J, J⟯ M} (hφ : φ ∈ compactHamiltonianGroup σ) :
    SmoothForm.mpullback φ φ.contMDiff θ - θ ∈ exactCompactlySupportedForms J M 1 := by
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, -, ⟨F, L, hF, hL, hFL⟩, rfl⟩ := mem_compactHamiltonianGroup.1 hφ
  exact hF.mpullback_final_sub_mem_exactCompactlySupportedForms hθ hK hΦK hL hFL

end SmoothForm

end TauCeti
