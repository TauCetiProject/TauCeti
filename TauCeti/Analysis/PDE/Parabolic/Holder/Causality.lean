/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Solvability

/-!
# The Cauchy and terminal-value problems on a shorter horizon

On `ℝⁿ = EuclideanSpace ℝ ι` let

`P u = ∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu - c u`

have coefficients `aⁱʲ`, `bⁱ`, `c` in `C_b^{α,α/2}(ℝⁿ × [0, T'])`, with `0 < α < 1` and `a`
uniformly elliptic, and let `0 < T ≤ T'`. This file compares the Cauchy problem
`P u = f`, `u(·, 0) = g` on the slab `ℝⁿ × [0, T']` with the same problem on the shorter slab
`ℝⁿ × [0, T]`, where the coefficients are restricted.

* **Causality.** The solution on `ℝⁿ × [0, T]` is the restriction of the solution on
  `ℝⁿ × [0, T']`: the values of `u` up to time `T` depend on the forcing only up to time `T`
  (`TauCeti.ParabolicC2HolderSpace.restrictL_euclideanInitialDataCLE_symm_apply`).
* **Monotonicity of the Schauder constant in the horizon.** Extending a forcing from
  `[0, T]` to `[0, T']` by holding it constant after time `T` does not increase its
  `C_b^{α,α/2}` norm. With causality, the solution operator on the shorter slab therefore has
  operator norm at most that of the solution operator on the longer slab
  (`TauCeti.ParabolicC2HolderSpace.norm_euclideanInitialDataCLE_symm_mono`), and every constant
  `K` in the Schauder estimate `‖u‖_{2+α,par} ≤ K (‖P u‖_{α,par} + ‖u(·, 0)‖_{2,α})` on the longer
  slab is valid on the shorter one
  (`TauCeti.ParabolicC2HolderSpace.norm_le_of_forall_norm_le_euclideanParabolicOperatorL`).
  The same holds for a constant valid uniformly over all coefficients with a given ellipticity
  constant and a given bound on their Hölder norms, the form of
  `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanInitialDataCLE_symm_le`
  (`TauCeti.ParabolicC2HolderSpace.norm_euclideanInitialDataCLE_symm_le_of_forall_norm_le`):
  the best such constant is a nondecreasing function of the horizon. When `λ ≤ K`, no constant is
  uniform over all horizons:
  `TauCeti.ParabolicC2HolderSpace.not_exists_forall_norm_le_euclideanParabolicOperatorL` shows this
  for the a-priori-estimate form, over coefficients that also have an upper ellipticity bound
  `Λ ≥ λ`.
* **The terminal-value problem.** The same monotonicity holds for the uniform bound on the
  solution operators of the terminal-value problems `P_back u = f`, `u(·, T) = g` for the
  backward operator `P_back u = ∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u`
  (`TauCeti.ParabolicC2HolderSpace.norm_euclideanTerminalDataCLE_symm_le_of_forall_norm_le`).
  Under time reversal `R (x, s) = (x, T - s)` the terminal-value solution operator has the norm of
  the Cauchy solution operator with the reversed coefficients
  (`norm_euclideanTerminalDataCLE_symm_eq_norm_euclideanInitialDataCLE_symm`, in the same
  namespace). Reversal maps the class of coefficients with a given ellipticity constant and a
  given bound on their Hölder norms onto itself, so on each horizon a uniform bound for one
  problem is a uniform bound for the other, and the monotonicity passes from the Cauchy problem
  to the terminal-value problem.

The extension holding the forcing constant after time `T` is precomposition with the clamping
map `TauCeti.ParabolicSpaceTime.slabProjIcc`, `(x, t) ↦ (x, min t T)`, which is `1`-Lipschitz
for the parabolic distance and keeps the norm
(`TauCeti.HolderSpace.norm_compLipschitzL_slabProjIcc`). The solution with the forcing `f` on
`ℝⁿ × [0, T]` is the restriction of the solution with this extended forcing
(`TauCeti.ParabolicC2HolderSpace.euclideanInitialDataCLE_symm_apply_eq_restrictL`).

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 4
  (the Schauder estimates for the Cauchy problem on a finite horizon).
-/

public section
noncomputable section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal

namespace ParabolicC2HolderSpace

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {T T' : ℝ≥0}
  {hα₀ : 0 < α} {hα₁ : α < 1} {hT : (0 : ℝ) < T} {hT' : (0 : ℝ) < T'}

/-- **Causality of the Cauchy problem.** Let `0 < T ≤ T'` and let the coefficients `aⁱʲ`, `bⁱ`,
`c` on `ℝⁿ × [0, T]` be the restrictions of `a'ⁱʲ`, `b'ⁱ`, `c'` on `ℝⁿ × [0, T']`. The solution of
`P u = f`, `u(·, 0) = g` on `ℝⁿ × [0, T]`, with `f` the restriction of a forcing `f'` on
`ℝⁿ × [0, T']`, is the restriction of the solution of `P' u' = f'`, `u'(·, 0) = g` on
`ℝⁿ × [0, T']`. The ellipticity hypothesis `ha` on the restricted coefficients follows from `ha'`;
it is an argument because the isomorphism on `ℝⁿ × [0, T]` takes it. -/
theorem restrictL_euclideanInitialDataCLE_symm_apply (hTT' : (T : ℝ) ≤ T')
    {a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (ha' : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hra : ∀ i j, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (a' i j) = a i j)
    (hrb : ∀ i, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (b' i) = b i)
    (hrc : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) c' = c)
    (f' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    restrictL le_rfl hTT' hT ((euclideanInitialDataCLE hα₀ hα₁ hT' a' b' c' ha').symm (f', g)) =
      (euclideanInitialDataCLE hα₀ hα₁ hT a b c ha).symm
        (HolderSpace.compLipschitzL _ (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) f',
          g) := by
  obtain rfl : (fun i j ↦ HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (a' i j)) = a :=
    funext₂ hra
  obtain rfl : (fun i ↦ HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (b' i)) = b :=
    funext hrb
  subst hrc
  rw [eq_comm, ContinuousLinearEquiv.symm_apply_eq, euclideanInitialDataCLE_apply,
    euclideanParabolicOperatorL_restrictL,
    euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply]
  refine Prod.ext rfl (CkHolderSpace.ext fun x ↦ ?_)
  simp [spatialTraceL_apply]

/-- **The solution on a shorter horizon is a restriction.** Let `0 < T ≤ T'` and let the
coefficients `aⁱʲ`, `bⁱ`, `c` on `ℝⁿ × [0, T]` be the restrictions of `a'ⁱʲ`, `b'ⁱ`, `c'` on
`ℝⁿ × [0, T']`. The solution of `P u = f`, `u(·, 0) = g` on `ℝⁿ × [0, T]` is the restriction of the
solution on `ℝⁿ × [0, T']` whose forcing is `f` held constant in time after `T`. As in
`restrictL_euclideanInitialDataCLE_symm_apply`, `ha` follows from `ha'` and is an argument because
the isomorphism on `ℝⁿ × [0, T]` takes it. -/
theorem euclideanInitialDataCLE_symm_apply_eq_restrictL (hTT' : (T : ℝ) ≤ T')
    {a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (ha' : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hra : ∀ i j, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (a' i j) = a i j)
    (hrb : ∀ i, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (b' i) = b i)
    (hrc : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) c' = c)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanInitialDataCLE hα₀ hα₁ hT a b c ha).symm (f, g) =
      restrictL le_rfl hTT' hT ((euclideanInitialDataCLE hα₀ hα₁ hT' a' b' c' ha').symm
        (HolderSpace.compLipschitzL _ (lipschitzWith_slabProjIcc (a := 0) (b := T')
          T.coe_nonneg) f, g)) := by
  rw [restrictL_euclideanInitialDataCLE_symm_apply hTT' ha' ha hra hrb hrc,
    HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc]

/-- **The solution operator grows with the horizon.** Let `0 < T ≤ T'` and let the coefficients
`aⁱʲ`, `bⁱ`, `c` on `ℝⁿ × [0, T]` be the restrictions of `a'ⁱʲ`, `b'ⁱ`, `c'` on `ℝⁿ × [0, T']`.
The solution operator `(f, g) ↦ u` of the Cauchy problem on `ℝⁿ × [0, T]` has operator norm at
most that of the solution operator on `ℝⁿ × [0, T']`. As in
`restrictL_euclideanInitialDataCLE_symm_apply`, `ha` follows from `ha'` and is an argument because
the isomorphism on `ℝⁿ × [0, T]` takes it. -/
theorem norm_euclideanInitialDataCLE_symm_mono (hTT' : (T : ℝ) ≤ T')
    {a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (ha' : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hra : ∀ i j, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (a' i j) = a i j)
    (hrb : ∀ i, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (b' i) = b i)
    (hrc : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) c' = c) :
    ‖(euclideanInitialDataCLE hα₀ hα₁ hT a b c ha).symm.toContinuousLinearMap‖ ≤
      ‖(euclideanInitialDataCLE hα₀ hα₁ hT' a' b' c' ha').symm.toContinuousLinearMap‖ := by
  set S' := (euclideanInitialDataCLE hα₀ hα₁ hT' a' b' c' ha').symm.toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S') fun d ↦ ?_
  obtain ⟨f, g⟩ := d
  -- Extend the forcing to `ℝⁿ × [0, T']`, constant in time after `T`.
  set f' := HolderSpace.compLipschitzL _
    (lipschitzWith_slabProjIcc (E := EuclideanSpace ℝ ι) (a := 0) (b := T') T.coe_nonneg) f
  have hd : ‖((f', g) : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ ×
      CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)‖ ≤ ‖(f, g)‖ := by
    simp only [Prod.norm_def]
    exact max_le_max (HolderSpace.norm_compLipschitzL_apply_le _ f) le_rfl
  have h₁ : (euclideanInitialDataCLE hα₀ hα₁ hT a b c ha).symm.toContinuousLinearMap (f, g) =
      restrictL le_rfl hTT' hT (S' (f', g)) := by
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      euclideanInitialDataCLE_symm_apply_eq_restrictL hTT' ha' ha hra hrb hrc]
  have h₂ := norm_restrictL_le (le_refl (0 : ℝ)) hTT' hT (S' (f', g))
  have h₃ := S'.le_opNorm (f', g)
  rw [h₁]
  refine le_trans ?_ (h₃.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg S')))
  -- `h₂` and the goal reach the norm of the solution space through different instance paths,
  -- which `le_trans` fails to unify, as in `exists_norm_euclideanInitialDataCLE_symm_sub_le`.
  convert h₂ using 1

/-- **A Schauder constant for a longer horizon is valid for a shorter one.** Let `0 < T ≤ T'`
and let the coefficients `aⁱʲ`, `bⁱ`, `c` on `ℝⁿ × [0, T]` be the restrictions of `a'ⁱʲ`, `b'ⁱ`,
`c'` on `ℝⁿ × [0, T']`, with `a'` uniformly elliptic. If every `u'` on `ℝⁿ × [0, T']` satisfies
`‖u'‖_{2+α,par} ≤ K (‖P' u'‖_{α,par} + ‖u'(·, 0)‖_{2,α})`, then every `u` on `ℝⁿ × [0, T]`
satisfies `‖u‖_{2+α,par} ≤ K (‖P u‖_{α,par} + ‖u(·, 0)‖_{2,α})`. -/
theorem norm_le_of_forall_norm_le_euclideanParabolicOperatorL (hα₀ : 0 < α)
    (hTT' : (T : ℝ) ≤ T') {K : ℝ}
    {a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ}
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (ha' : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ)
    (hra : ∀ i j, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (a' i j) = a i j)
    (hrb : ∀ i, HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) (b' i) = b i)
    (hrc : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) c' = c)
    (hK : ∀ u' : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT',
      ‖u'‖ ≤ K * (‖euclideanParabolicOperatorL hα₁.le a' b' c' u'‖ +
        ‖spatialTraceL ⟨0, left_mem_Icc.2 hT'.le⟩ u'‖))
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) :
    ‖u‖ ≤ K * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
      ‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u‖) := by
  -- The restricted coefficients are uniformly elliptic with the same constant.
  have ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ :=
    ha'.imp fun _ h ↦
      ⟨h.1, funext₂ hra ▸ mul_norm_sq_le_toQuadraticForm'_compLipschitzL _ h.2⟩
  set e := euclideanInitialDataCLE hα₀ hα₁ hT a b c ha
  set f := euclideanParabolicOperatorL hα₁.le a b c u
  set g := spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u
  -- By causality, `u` is the restriction of the solution `u'` whose forcing is `f` held constant
  -- in time after `T`.
  set u' := (euclideanInitialDataCLE hα₀ hα₁ hT' a' b' c' ha').symm
    (HolderSpace.compLipschitzL _ (lipschitzWith_slabProjIcc (E := EuclideanSpace ℝ ι)
      (a := 0) (b := T') T.coe_nonneg) f, g)
  have hu : u = restrictL le_rfl hTT' hT u' :=
    ((e.symm_apply_apply u).symm.trans (by rw [euclideanInitialDataCLE_apply])).trans
      (euclideanInitialDataCLE_symm_apply_eq_restrictL hTT' ha' ha hra hrb hrc f g)
  calc ‖u‖ ≤ ‖u'‖ := hu ▸ norm_restrictL_le _ _ _ _
    _ ≤ K * (‖euclideanParabolicOperatorL hα₁.le a' b' c' u'‖ +
        ‖spatialTraceL ⟨0, left_mem_Icc.2 hT'.le⟩ u'‖) := hK u'
    _ = K * (‖f‖ + ‖g‖) := by
        rw [euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply,
          spatialTraceL_euclideanInitialDataCLE_symm_apply,
          HolderSpace.norm_compLipschitzL_slabProjIcc _ (slab_subset_slab le_rfl hTT')]

/-- **The uniform Schauder constant is nondecreasing in the horizon.** Let `0 < T ≤ T'`, `λ > 0`
and `K`. If `C` bounds the solution operators of the Cauchy problems on `ℝⁿ × [0, T']` for all
coefficients with ellipticity constant `λ` and Hölder norms at most `K`, then `C` bounds the
solution operators on `ℝⁿ × [0, T]` for all such coefficients. -/
theorem norm_euclideanInitialDataCLE_symm_le_of_forall_norm_le (hTT' : (T : ℝ) ≤ T')
    {lam K C : ℝ} (hlam : 0 < lam)
    (h : ∀ (a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ)
        (b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ)
        (c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ)
        (ha' : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a' i j‖ ≤ K) → (∀ i, ‖b' i‖ ≤ K) → ‖c'‖ ≤ K →
        ‖(euclideanInitialDataCLE hα₀ hα₁ hT' a' b' c'
          ⟨lam, hlam, ha'⟩).symm.toContinuousLinearMap‖ ≤ C)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hak : ∀ i j, ‖a i j‖ ≤ K) (hbk : ∀ i, ‖b i‖ ≤ K) (hck : ‖c‖ ≤ K) :
    ‖(euclideanInitialDataCLE hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩).symm.toContinuousLinearMap‖ ≤
      C := by
  -- Extend the coefficients to `ℝⁿ × [0, T']`, constant in time after `T`.
  have hL := lipschitzWith_slabProjIcc (E := EuclideanSpace ℝ ι) (a := 0) (b := T') T.coe_nonneg
  have ha' := mul_norm_sq_le_toQuadraticForm'_compLipschitzL hL ha
  exact (norm_euclideanInitialDataCLE_symm_mono hTT' ⟨lam, hlam, ha'⟩ ⟨lam, hlam, ha⟩
    (fun i j ↦ HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ (a i j))
    (fun i ↦ HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ (b i))
    (HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ c)).trans
    (h _ _ _ ha' (fun i j ↦ (HolderSpace.norm_compLipschitzL_apply_le hL _).trans (hak i j))
      (fun i ↦ (HolderSpace.norm_compLipschitzL_apply_le hL _).trans (hbk i))
      ((HolderSpace.norm_compLipschitzL_apply_le hL _).trans hck))

/-- **The uniform Schauder constant of the terminal-value problem is nondecreasing in the
horizon.** Let `0 < T ≤ T'`, `λ > 0` and `K`. If `C` bounds the solution operators of the
terminal-value problems `P_back u = f`, `u(·, T') = g` on `ℝⁿ × [0, T']` for all coefficients with
ellipticity constant `λ` and Hölder norms at most `K`, then `C` bounds the solution operators of
the terminal-value problems on `ℝⁿ × [0, T]` for all such coefficients. -/
theorem norm_euclideanTerminalDataCLE_symm_le_of_forall_norm_le (hTT' : (T : ℝ) ≤ T')
    {lam K C : ℝ} (hlam : 0 < lam)
    (h : ∀ (a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ)
        (b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ)
        (c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ)
        (ha' : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a' i j‖ ≤ K) → (∀ i, ‖b' i‖ ≤ K) → ‖c'‖ ≤ K →
        ‖(euclideanTerminalDataCLE hα₀ hα₁ hT' a' b' c'
          ⟨lam, hlam, ha'⟩).symm.toContinuousLinearMap‖ ≤ C)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hak : ∀ i j, ‖a i j‖ ≤ K) (hbk : ∀ i, ‖b i‖ ≤ K) (hck : ‖c‖ ≤ K) :
    ‖(euclideanTerminalDataCLE hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩).symm.toContinuousLinearMap‖ ≤
      C := by
  -- Time reversal `R` about `T` on `ℝⁿ × [0, T]` and `R'` about `T'` on `ℝⁿ × [0, T']`.
  have hR := (slabTimeReverse (E := EuclideanSpace ℝ ι) (T : ℝ) (sub_self (T : ℝ)).symm
    (sub_zero (T : ℝ)).symm).isometry.lipschitzWith
  have hR' := (slabTimeReverse (E := EuclideanSpace ℝ ι) (T' : ℝ) (sub_self (T' : ℝ)).symm
    (sub_zero (T' : ℝ)).symm).isometry.lipschitzWith
  -- The terminal-value problem with coefficients `a` is the Cauchy problem with `a ∘ R`, and the
  -- Cauchy problem on `ℝⁿ × [0, T']` with coefficients `a'` is the terminal-value problem with
  -- `a' ∘ R'`, since `R' ∘ R'` is the identity. So the Cauchy form of monotonicity applies.
  rw [norm_euclideanTerminalDataCLE_symm_eq_norm_euclideanInitialDataCLE_symm]
  refine norm_euclideanInitialDataCLE_symm_le_of_forall_norm_le (hT' := hT') hTT' hlam
    (fun a' b' c' ha' hak' hbk' hck' ↦ ?_) _ _ _
    (mul_norm_sq_le_toQuadraticForm'_compLipschitzL hR ha)
    (fun i j ↦ (HolderSpace.norm_compLipschitzL_apply_le hR _).trans (hak i j))
    (fun i ↦ (HolderSpace.norm_compLipschitzL_apply_le hR _).trans (hbk i))
    ((HolderSpace.norm_compLipschitzL_apply_le hR _).trans hck)
  have hC := h _ _ _ (mul_norm_sq_le_toQuadraticForm'_compLipschitzL hR' ha')
    (fun i j ↦ (HolderSpace.norm_compLipschitzL_apply_le hR' _).trans (hak' i j))
    (fun i ↦ (HolderSpace.norm_compLipschitzL_apply_le hR' _).trans (hbk' i))
    ((HolderSpace.norm_compLipschitzL_apply_le hR' _).trans hck')
  rw [norm_euclideanTerminalDataCLE_symm_eq_norm_euclideanInitialDataCLE_symm] at hC
  -- Reversing the coefficients twice gives them back.
  have hRR (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ) :
      HolderSpace.compLipschitzL _ hR' (HolderSpace.compLipschitzL _ hR' f) = f :=
    HolderSpace.ext fun p ↦ by simp
  convert hC using 5 <;> simp only [hRR]

end ParabolicC2HolderSpace

end TauCeti
