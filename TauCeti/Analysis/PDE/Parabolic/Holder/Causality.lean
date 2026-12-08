/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Solvability

/-!
# The Cauchy problem on a shorter horizon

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
  the best such constant is a nondecreasing function of the horizon. By
  `TauCeti.ParabolicC2HolderSpace.not_exists_forall_norm_le_euclideanParabolicOperatorL` it is
  not bounded.

The extension holding the forcing constant after time `T` is precomposition with the clamping
map `TauCeti.ParabolicSpaceTime.slabProjIcc`, `(x, t) ↦ (x, min t T)`, which is `1`-Lipschitz
for the parabolic distance.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 4
  (the Schauder estimates for the Cauchy problem on a finite horizon).
-/

public section
noncomputable section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal

namespace ParabolicSpaceTime

variable {E : Type*}

/-- Clamping the time coordinate into `[a', b']` maps the slab `E × [a, b]` to `E × [a', b']`, by
`(x, t) ↦ (x, projIcc a' b' t)`. -/
def slabProjIcc {a b a' b' : ℝ} (h : a' ≤ b') (p : slab (E := E) a b) : slab (E := E) a' b' :=
  slabMk (p : ParabolicSpaceTime E).space (projIcc a' b' h (p : ParabolicSpaceTime E).time)

@[simp]
theorem slabProjIcc_slabMk {a b a' b' : ℝ} (h : a' ≤ b') (x : E) (t : Icc a b) :
    slabProjIcc h (slabMk x t) = slabMk x (projIcc a' b' h t) := by
  rw [slabProjIcc, space_slabMk, time_slabMk]

/-- Clamping time into `[a', b']` fixes the points of the slab `E × [a', b']`. -/
@[simp]
theorem slabProjIcc_inclusion {a b a' b' : ℝ} (h : a' ≤ b') (hs : slab (E := E) a' b' ⊆ slab a b)
    (p : slab (E := E) a' b') : slabProjIcc h (inclusion hs p) = p := by
  rw [← slabMk_space_slabTime p, inclusion_slabMk, slabProjIcc_slabMk]
  exact congrArg (slabMk _) (projIcc_val h (slabTime p))

/-- Clamping the time coordinate is `1`-Lipschitz for the parabolic distance. -/
theorem lipschitzWith_slabProjIcc [PseudoEMetricSpace E] {a b a' b' : ℝ} (h : a' ≤ b') :
    LipschitzWith 1 (slabProjIcc (E := E) (a := a) (b := b) h) := by
  refine LipschitzWith.of_edist_le fun p q ↦ ?_
  rw [← slabMk_space_slabTime p, ← slabMk_space_slabTime q, slabProjIcc_slabMk,
    slabProjIcc_slabMk, edist_slabMk, edist_slabMk]
  gcongr
  simpa [Subtype.edist_eq] using
    (LipschitzWith.projIcc h).edist_le_mul (slabTime p : ℝ) (slabTime q)

end ParabolicSpaceTime

/-- Holding a bounded Hölder map on `E × [a', b']` constant in time outside `[a', b']`, and then
restricting it back to `E × [a', b']`, gives the original map. -/
@[simp]
theorem HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc {α : ℝ≥0}
    {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b a' b' : ℝ} (h : a' ≤ b') (hs : slab (E := E) a' b' ⊆ slab a b)
    (f : HolderSpace α (slab (E := E) a' b') F) :
    HolderSpace.compLipschitzL _ (LipschitzWith.inclusion hs)
        (HolderSpace.compLipschitzL _ (lipschitzWith_slabProjIcc (a := a) (b := b) h) f) = f :=
  HolderSpace.ext fun p ↦ by simp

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
  have hf : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) f' = f :=
    HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ f
  have hd : ‖((f', g) : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T') ℝ ×
      CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)‖ ≤ ‖(f, g)‖ := by
    simp only [Prod.norm_def]
    exact max_le_max (HolderSpace.norm_compLipschitzL_apply_le _ f) le_rfl
  have h₁ : (euclideanInitialDataCLE hα₀ hα₁ hT a b c ha).symm.toContinuousLinearMap (f, g) =
      restrictL le_rfl hTT' hT (S' (f', g)) := by
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      restrictL_euclideanInitialDataCLE_symm_apply hTT' ha' ha hra hrb hrc, hf]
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
    ha'.imp fun _ h ↦ ⟨h.1, fun p ξ ↦ by
      simpa [← hra, HolderSpace.compLipschitzL_apply] using h.2 (inclusion _ p) ξ⟩
  set e := euclideanInitialDataCLE hα₀ hα₁ hT a b c ha
  set f := euclideanParabolicOperatorL hα₁.le a b c u
  set g := spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u
  set f' := HolderSpace.compLipschitzL _
    (lipschitzWith_slabProjIcc (E := EuclideanSpace ℝ ι) (a := 0) (b := T') T.coe_nonneg) f
  set u' := (euclideanInitialDataCLE hα₀ hα₁ hT' a' b' c' ha').symm (f', g)
  have hf : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab le_rfl hTT')) f' = f :=
    HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ f
  -- The extended forcing has the same norm as `f`.
  have hnorm : ‖f'‖ = ‖f‖ := le_antisymm (HolderSpace.norm_compLipschitzL_apply_le _ f)
    (hf ▸ HolderSpace.norm_compLipschitzL_apply_le _ f')
  -- By causality, `u` is the restriction of the solution `u'` with the extended forcing.
  have hu : u = restrictL le_rfl hTT' hT u' := by
    rw [restrictL_euclideanInitialDataCLE_symm_apply hTT' ha' ha hra hrb hrc, hf]
    exact (e.symm_apply_apply u).symm.trans (by rw [euclideanInitialDataCLE_apply])
  calc ‖u‖ ≤ ‖u'‖ := hu ▸ norm_restrictL_le _ _ _ _
    _ ≤ K * (‖euclideanParabolicOperatorL hα₁.le a' b' c' u'‖ +
        ‖spatialTraceL ⟨0, left_mem_Icc.2 hT'.le⟩ u'‖) := hK u'
    _ = K * (‖f‖ + ‖g‖) := by
        rw [euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply,
          spatialTraceL_euclideanInitialDataCLE_symm_apply, hnorm]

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
  have ha' : ∀ p (ξ : EuclideanSpace ℝ ι), lam * ‖ξ‖ ^ 2 ≤
      (Matrix.of fun i j ↦ HolderSpace.compLipschitzL _ hL (a i j) p).toQuadraticForm' ξ :=
    fun p ξ ↦ by simpa [HolderSpace.compLipschitzL_apply] using ha (slabProjIcc _ p) ξ
  exact (norm_euclideanInitialDataCLE_symm_mono hTT' ⟨lam, hlam, ha'⟩ ⟨lam, hlam, ha⟩
    (fun i j ↦ HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ (a i j))
    (fun i ↦ HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ (b i))
    (HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc _ _ c)).trans
    (h _ _ _ ha' (fun i j ↦ (HolderSpace.norm_compLipschitzL_apply_le hL _).trans (hak i j))
      (fun i ↦ (HolderSpace.norm_compLipschitzL_apply_le hL _).trans (hbk i))
      ((HolderSpace.norm_compLipschitzL_apply_le hL _).trans hck))

end ParabolicC2HolderSpace

end TauCeti
