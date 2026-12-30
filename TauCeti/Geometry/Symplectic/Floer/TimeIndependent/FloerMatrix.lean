/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Boundary.Square
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Smul
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Symplectic.Complex.ImInner.ConstantOrbit
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.MorseSmale
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.SmallMultiple
import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit
import TauCeti.Geometry.Symplectic.Hamiltonian.SmallPeriodicOrbit

/-!
# The Floer matrix of a small autonomous Morse Hamiltonian

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫` and the constant almost complex structure `i`, and let `H : F → ℝ` be a smooth
autonomous Hamiltonian such that `∇(-H)` is globally Lipschitz. This file identifies, for small
`ε > 0`, the mod-two Floer matrix of `εH` with the mod-two Morse boundary of `-H`.

Let `K` be a compact set containing the gradient lines of `H` between points of `K`, and suppose
that the critical points of `H` in `K` are nondegenerate. For all sufficiently small `ε > 0`:

* **Generators.** The one-periodic orbits of `εH` in `K` are the constant loops at the critical
  points of `H` in `K`, by Yorke's bound for the periods. The degree of the constant loop at `p` is
  `ind_p(H) - n`, where `n` is the complex dimension of `F`
  (`TauCeti.SymplecticForm.floerDegree_eq_morseIndex_sub_finrank`).
* **Regularity.** These orbits are nondegenerate. If the negative gradient flow of `-H` is
  Morse–Smale, then the linearized Floer operator of every connecting trajectory of `εH` in `K` is
  onto (`TauCeti.SymplecticForm.exists_pos_forall_isNondegenerateFixedPt_and_surjective`). So `H`,
  scaled by `ε`, and the constant structure `i` are regular data for the Floer matrix, without a
  perturbation depending on time.
* **Differential.** The connecting trajectories of `εH` in `K` do not depend on `t`, so modulo
  translation they are the gradient lines of `H`. The entry of the Floer matrix at the constant
  loops at `p` and `q` is the number modulo two of gradient lines of `H` from `p` to `q` if
  `ind_q(H) = ind_p(H) + 1`, and zero otherwise
  (`TauCeti.SymplecticForm.exists_pos_forall_floerMatrix_const_mul_eq_ite`).

If the sublevel sets of `-H` are compact, `K = {-H ≤ c}` contains the gradient lines of `H` between
its points. The Floer matrix of `εH` in `K` is then the matrix of the Morse boundary of `-H` on the
critical points in `K`
(`TauCeti.SymplecticForm.exists_pos_forall_floerMatrix_submatrix_eq_morseBoundaryCoeff`). The
function is `-H` because a time-independent solution of the Floer equation runs along `∇H`, and the
matrix is read by rows, from the negative end of a trajectory to its positive end. The Morse
boundary of `-H` lowers the index of `-H`, so it raises that of `H`, in accordance with the
cohomological grading of the Floer matrix. The bound for `ε` depends on `H` and `K`.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 10.
-/

public section

open Filter Function Set Topology
open scoped Gradient Manifold NNReal RealInnerProductSpace

namespace TauCeti.SymplecticForm

section ConstantOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The constant loop at a critical point of `-H` in `K`, as a one-periodic orbit of `cH` in `K`. -/
def morseCriticalPointOrbit (ω : SymplecticForm E) (H : E → ℝ) (K : Set E) (c : ℝ)
    (p : {p : MorseCriticalPoint (-H) // (p : E) ∈ K}) :
    ω.periodicOrbitsIn (fun _ y ↦ c * H y) K :=
  ⟨fun _ ↦ p.val, mem_periodicOrbitsIn.2 ⟨fun _ ↦ rfl, fun t ↦ by
    have hp : ω.hamiltonianVectorField H p.val = 0 :=
      (ω.hamiltonianVectorField_eq_zero_iff H _).2
        (isNondegenerateCriticalPoint_neg.1 p.val.property).fderiv_eq_zero
    rw [hamiltonianVectorField_const_mul, hp, smul_zero]
    exact hasDerivAt_const t _, fun _ ↦ p.property⟩⟩

variable {ω : SymplecticForm E} {H : E → ℝ} {K : Set E} {c : ℝ}

/-- The orbit at a critical point is the constant loop. -/
@[simp]
theorem coe_morseCriticalPointOrbit (p : {p : MorseCriticalPoint (-H) // (p : E) ∈ K}) :
    (ω.morseCriticalPointOrbit H K c p).val = fun _ ↦ (p.val : E) :=
  (rfl)

/-- Different critical points have different constant orbits. -/
theorem injective_morseCriticalPointOrbit : Injective (ω.morseCriticalPointOrbit H K c) :=
  fun _ _ h ↦ Subtype.ext <| Subtype.ext <| congrFun (congrArg Subtype.val h) 0

end ConstantOrbit

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : F → ℝ} {K : Set F} {L : ℝ≥0}

/-- **The degree of a constant orbit.** Let `p` be a nondegenerate critical point of the autonomous
`C²` Hamiltonian `H` with `‖dX_H(p)‖ < 2π`, for the symplectic form `ω = Im ⟪·, ·⟫`. The degree of
the constant orbit at `p` in the Floer complex is `ind_p(H) - n`, where `n` is the complex dimension
of `F`. -/
theorem floerDegree_eq_morseIndex_sub_finrank (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) ↦ H)) {p : F} (hp : IsNondegenerateCriticalPoint H p)
    (h2π : ‖fderiv ℝ (ω.hamiltonianVectorField H) p‖ < 2 * Real.pi)
    {x : ω.periodicOrbitsIn (fun _ ↦ H) K} (hx : x.val = fun _ ↦ p) :
    floerDegree hH x = (morseIndex H p : ℤ) - Module.finrank ℂ F := by
  rw [floerDegree_def, ω.orbitConleyZehnderIndex_congr hH (periodicOrbitsIn.continuous x) hH
    continuous_const rfl hx, orbitConleyZehnderIndex_const_eq_morseIndex_sub_finrank hω hH
    hp.hessianQuadraticForm_nondegenerate h2π]
  exact_mod_cast Int.floor_intCast ((morseIndex H p : ℤ) - Module.finrank ℂ F)

/-- The degree of a constant orbit goes up by one from `p` to `q` exactly when the Morse index of
`-H` goes down by one. -/
private theorem floerDegree_eq_add_one_iff (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) ↦ H)) {p q : F}
    (hp : IsNondegenerateCriticalPoint H p) (hq : IsNondegenerateCriticalPoint H q)
    (hp' : ‖fderiv ℝ (ω.hamiltonianVectorField H) p‖ < 2 * Real.pi)
    (hq' : ‖fderiv ℝ (ω.hamiltonianVectorField H) q‖ < 2 * Real.pi)
    {x y : ω.periodicOrbitsIn (fun _ ↦ H) K} (hx : x.val = fun _ ↦ p) (hy : y.val = fun _ ↦ q) :
    floerDegree hH y = floerDegree hH x + 1 ↔ morseIndex (-H) p = morseIndex (-H) q + 1 := by
  rw [floerDegree_eq_morseIndex_sub_finrank hω hH hp hp' hx,
    floerDegree_eq_morseIndex_sub_finrank hω hH hq hq' hy]
  have h₁ := hp.morseIndex_neg_add_morseIndex_eq_finrank
  have h₂ := hq.morseIndex_neg_add_morseIndex_eq_finrank
  omega

/-- **The Floer matrix counts gradient lines.** Let `H` be a smooth autonomous Hamiltonian on `F`
with `∇(-H)` globally Lipschitz, for `ω = Im ⟪·, ·⟫` and the constant almost complex structure `i`.
Let `p` and `q` be nondegenerate critical points of `H` at which `‖dX_H‖ < 2π`. Suppose that the
gradient lines of `H` from `p` to `q` lie in `K` and that the connecting trajectories in `K` from
`p` to `q` do not depend on `t`. Then the entry of the Floer matrix of `H` at the constant orbits at
`p` and `q` is the number modulo two of gradient lines of `H` from `p` to `q` if
`ind_p(-H) = ind_q(-H) + 1`, and zero otherwise. -/
theorem floerMatrix_eq_ite_ncard_morseTrajectorySlice (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hH₂ : ContDiff ℝ 2 (uncurry fun (_ : ℝ) ↦ H))
    (hf : LipschitzWith L (∇ (-H))) {p q : F}
    (hp : IsNondegenerateCriticalPoint H p) (hq : IsNondegenerateCriticalPoint H q)
    (hp' : ‖fderiv ℝ (ω.hamiltonianVectorField H) p‖ < 2 * Real.pi)
    (hq' : ‖fderiv ℝ (ω.hamiltonianVectorField H) q‖ < 2 * Real.pi)
    (hK : Flow.unstableSet (negativeGradientFlow (-H) hf) p ∩
      Flow.stableSet (negativeGradientFlow (-H) hf) q ⊆ K)
    (hu : ∀ u, ω.IsConnectingTrajectory (fun _ ↦ H)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) K (fun _ ↦ p) (fun _ ↦ q) u →
        ∀ z, u z = u (z.1, 0))
    {x y : ω.periodicOrbitsIn (fun _ ↦ H) K} (hx : x.val = fun _ ↦ p) (hy : y.val = fun _ ↦ q) :
    ω.floerMatrix (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) K hH₂ x y =
      if morseIndex (-H) p = morseIndex (-H) q + 1 then
        ((morseTrajectorySlice hf p q).ncard : ZMod 2) else 0 := by
  have hiff := floerDegree_eq_add_one_iff hω hH₂ hp hq hp' hq' hx hy
  split_ifs with h
  · have hpq : p ≠ q := by
      rintro rfl
      omega
    rw [floerMatrix_apply_of_floerDegree_eq (hiff.2 h), hx, hy, ← Nat.card_coe_set_eq,
      Nat.card_congr (morseTrajectorySliceEquivConnectingModuliSpace
        (ω.apply_ofComplexModule_eq_inner hω) hH hf hK hpq hu)]
  · exact floerMatrix_apply_of_floerDegree_ne (mt hiff.1 h)

/-- **Time-independent trajectories of a Morse–Smale function are regular.** Let `H` be an
autonomous `C²` Hamiltonian on `F` with `∇(-H)` globally Lipschitz, for `ω = Im ⟪·, ·⟫` and the
constant almost complex structure `i`, and let `K` be a closed set on which `‖dX_H‖ ≤ a < 2π` and in
which the critical points of `H` are nondegenerate. If the negative gradient flow of `-H` is
Morse–Smale, then the linearized Floer operator of every connecting trajectory in `K` that does not
depend on `t` is onto. -/
theorem IsConnectingTrajectory.surjective_floerSobolevOperator_of_isMorseSmale
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ 2 H) (hf : LipschitzWith L (∇ (-H)))
    (hM : HasNondegenerateCriticalPointsOn H K) (hMS : IsMorseSmale (-H) hf) (hK : IsClosed K)
    {a : ℝ} (ha : a < 2 * Real.pi) (haK : ∀ y ∈ K, ‖fderiv ℝ (ω.hamiltonianVectorField H) y‖ ≤ a)
    {x₀ x₁ : ℝ → F} {u : ℝ × ℝ → F}
    (h : ω.IsConnectingTrajectory (fun _ ↦ H) (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) K
      x₀ x₁ u) (hu : ∀ z, u z = u (z.1, 0)) :
    Surjective (ω.floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ ↦ H) u) := by
  have hg := ω.apply_ofComplexModule_eq_inner hω
  have hflow := h.eq_negativeGradientFlow hg hf hu
  obtain ⟨hyu, hys⟩ := h.apply_zero_mem_unstableSet_inter_stableSet hg hf hu 0
  -- The ends are critical points of `H` in `K`.
  have hcrit {p : F} (hpK : p ∈ K) (hp : ∀ t, negativeGradientFlow (-H) hf t p = p) :
      IsNondegenerateCriticalPoint H p :=
    hasNondegenerateCriticalPointsOn_iff.1 hM hpK (by
      simpa [gradient_neg, gradient] using (forall_negativeGradientFlow_eq_self_iff (-H) hf p).1 hp)
  have hp := hcrit (h.left_mem hK 0) (Flow.fixed_of_mem_unstableSet hyu)
  have hq := hcrit (h.right_mem hK 0) (Flow.fixed_of_mem_stableSet hys)
  rw [funext hflow]
  refine (surjective_floerSobolevOperator_negativeGradientFlow_iff hω hH hf hp hq hyu hys ha
    fun s ↦ haK _ ?_).2 (hMS.transverse_at hp.neg hq.neg ⟨hyu, hys⟩)
  rw [← hflow (s, 0)]
  exact h.mem _

/-! ### Small multiples of an autonomous Hamiltonian -/

/-- The data of `εH` for small `|ε|`: its one-periodic orbits in the compact set `K` are constant,
the linearization of its vector field is below the first nonzero frequency `2π` on `K`, and its
connecting trajectories in `K` do not depend on `t`. -/
private theorem exists_pos_forall_small (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hK : IsCompact K) :
    ∃ ε₀ > (0 : ℝ), ∀ ⦃ε : ℝ⦄, |ε| < ε₀ →
      (∀ ⦃x : ℝ → F⦄, Periodic x 1 →
        (∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ ε * H y) (x t)) t) →
        (∀ t, x t ∈ K) → x = fun _ ↦ x 0) ∧
      (∃ a < 2 * Real.pi, ∀ y ∈ K,
        ‖fderiv ℝ (ω.hamiltonianVectorField fun y ↦ ε * H y) y‖ ≤ a) ∧
      ∀ ⦃x₀ x₁ : ℝ → F⦄ ⦃u : ℝ × ℝ → F⦄, ω.IsConnectingTrajectory (fun _ y ↦ ε * H y)
        (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) K x₀ x₁ u →
          ∀ z, u z = u (z.1, 0) := by
  have hH₂ : ContDiff ℝ 2 H := hH.of_le (by simp)
  obtain ⟨ε₁, hε₁, h₁⟩ :=
    exists_pos_forall_eq_const_of_periodic_hamiltonianVectorField_const_mul (ω := ω) hH₂
      hK.isBounded
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_pos_forall_eq_comp_fst_of_isComplexLinearMap
    (ω.apply_ofComplexModule_eq_inner hω) (hH.of_le (by simp)) hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((ω.contDiff_hamiltonianVectorField (n := 1)
    (by simpa only [one_add_one_eq_two] using hH₂)).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨min (min ε₁ ε₂) (1 / (|M| + 1)), by positivity, fun ε hε ↦ ⟨h₁ (hε.trans_le
    ((min_le_left _ _).trans (min_le_left _ _))), ⟨1, by linarith [Real.pi_gt_three],
      fun y hy ↦ ?_⟩, fun x₀ x₁ u hu z ↦ congrFun (h₂ (hε.trans_le
    ((min_le_left _ _).trans (min_le_right _ _))) (hu.contDiff_nat 3) hu.periodic hu.mem
      hu.isComplexLinearMap hu.lintegral_floerEnergyDensity_ne_top) z⟩⟩
  rw [hamiltonianVectorField_const_mul', fderiv_const_smul_field, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs]
  have hεM : |ε| * (|M| + 1) < 1 := (lt_div_iff₀ (by positivity)).1 (hε.trans_le (min_le_right _ _))
  nlinarith [abs_nonneg ε, (hM y hy).trans (le_abs_self M)]

/-- The gradient flow of `-εH` for `ε > 0` is that of `-H` at speed `ε`: the gradient is Lipschitz,
the gradient lines between two points and their intersections with the middle level are the same,
and so is the Morse–Smale condition. -/
private theorem exists_lipschitzWith_gradient_neg_const_mul (hf : LipschitzWith L (∇ (-H))) {ε : ℝ}
    (hε : 0 < ε) : ∃ (L' : ℝ≥0) (hf' : LipschitzWith L' (∇ (-fun y ↦ ε * H y))),
      (IsMorseSmale (-H) hf → IsMorseSmale (-fun y ↦ ε * H y) hf') ∧
      ∀ p q, Flow.unstableSet (negativeGradientFlow _ hf') p ∩
          Flow.stableSet (negativeGradientFlow _ hf') q =
        Flow.unstableSet (negativeGradientFlow _ hf) p ∩
          Flow.stableSet (negativeGradientFlow _ hf) q ∧
        morseTrajectorySlice hf' p q = morseTrajectorySlice hf p q := by
  have h : (-fun y ↦ ε * H y) = ε • (-H) := by
    ext y
    simp
  rw [h]
  have hf' : LipschitzWith (‖ε‖₊ * L) (∇ (ε • (-H))) := by
    have he : ∇ (ε • (-H)) = (ε • ·) ∘ ∇ (-H) := funext fun y ↦ by simp [gradient_const_smul]
    rw [he]
    exact (lipschitzWith_smul ε).comp hf
  refine ⟨_, hf', (isMorseSmale_const_smul_iff hε.ne' hf hf').2, fun p q ↦ ⟨?_,
    morseTrajectorySlice_const_smul hε hf hf' p q⟩⟩
  rw [negativeGradientFlow_const_smul ε hf hf', Flow.unstableSet_timeChange _ hε,
    Flow.stableSet_timeChange _ hε]

/-- The rest points of `εH` for `ε ≠ 0` are critical points of `H`. -/
private theorem fderiv_eq_zero_of_hasDerivAt_const {ε : ℝ} (hε : ε ≠ 0) {p : F}
    (h : HasDerivAt (fun _ : ℝ ↦ p) (ω.hamiltonianVectorField (fun y ↦ ε * H y) p) 0) :
    fderiv ℝ H p = 0 := by
  have h0 := h.unique (hasDerivAt_const _ _)
  rwa [hamiltonianVectorField_const_mul, smul_eq_zero_iff_right hε,
    ω.hamiltonianVectorField_eq_zero_iff] at h0

/-- **A small Morse–Smale Hamiltonian is regular.** Let `H` be a smooth autonomous Hamiltonian on
`F` with `∇(-H)` globally Lipschitz, for `ω = Im ⟪·, ·⟫` and the constant almost complex structure
`i`, and let `K` be a compact set in which the critical points of `H` are nondegenerate. For all
sufficiently small `ε > 0`, the one-periodic orbits of `εH` in `K` are nondegenerate, and, if the
negative gradient flow of `-H` is Morse–Smale, the linearized Floer operator of every connecting
trajectory of `εH` in `K` is onto. -/
theorem exists_pos_forall_isNondegenerateFixedPt_and_surjective
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hf : LipschitzWith L (∇ (-H))) (hK : IsCompact K)
    (hM : HasNondegenerateCriticalPointsOn H K) :
    ∃ ε₀ > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ →
      (∀ {L' : ℝ≥0} (hL : LipschitzWith L' (ω.timeDependentHamiltonianSuspension
        fun _ y ↦ ε * H y)) (x : ℝ → F), Periodic x 1 →
        (∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ ε * H y) (x t)) t) →
        (∀ t, x t ∈ K) →
        IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow _ hL 0 1) (x 0)) ∧
      (IsMorseSmale (-H) hf → ∀ x₀ x₁ u, ω.IsConnectingTrajectory (fun _ y ↦ ε * H y)
        (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) K x₀ x₁ u →
        Surjective (ω.floerSobolevOperator 2
          (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun _ y ↦ ε * H y) u)) := by
  have hH₂ : ContDiff ℝ 2 H := hH.of_le (by simp)
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_forall_small hω hH hK
  obtain ⟨ε₂, hε₂, h₂⟩ :=
    ω.exists_pos_forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_iff hH₂ hK
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεlt ↦ ?_⟩
  rw [← abs_of_pos hε] at hεlt
  obtain ⟨hconst, ⟨a, ha, haK⟩, hind⟩ := h₁ (hεlt.trans_le (min_le_left _ _))
  refine ⟨fun hL x hper hx hxK ↦ ?_, fun hMS x₀ x₁ u hu ↦ ?_⟩
  · have hx0 := hx 0
    rw [hconst hper hx hxK] at hx0
    have hcrit := fderiv_eq_zero_of_hasDerivAt_const hε.ne' hx0
    exact (h₂ ε (abs_pos.2 hε.ne') (hεlt.trans_le (min_le_right _ _)) hL _ (hxK 0) hcrit).2
      (hasNondegenerateCriticalPointsOn_iff.1 hM (hxK 0) hcrit)
  · obtain ⟨L', hf', hMS', -⟩ := exists_lipschitzWith_gradient_neg_const_mul hf hε
    refine hu.surjective_floerSobolevOperator_of_isMorseSmale hω (contDiff_const.mul hH₂) hf'
      (hasNondegenerateCriticalPointsOn_iff.2 fun p hp hcrit ↦ ?_) (hMS' hMS) hK.isClosed ha haK
      (hind hu)
    refine (isNondegenerateCriticalPoint_const_smul_iff hε.ne').2
      (hasNondegenerateCriticalPointsOn_iff.1 hM hp ?_)
    exact fderiv_eq_zero_of_hasDerivAt_const (ω := ω) hε.ne'
      (ω.hasDerivAt_const_hamiltonianVectorField hcrit 0)

/-- **The Floer matrix of a small autonomous Morse Hamiltonian counts gradient lines.** Let `H` be a
smooth autonomous Hamiltonian on `F` with `∇(-H)` globally Lipschitz, for `ω = Im ⟪·, ·⟫` and the
constant almost complex structure `i`. Let `K` be a compact set in which the critical points of `H`
are nondegenerate and which contains the gradient lines of `H` between points of `K`. For all
sufficiently small `ε > 0`, the critical points of `H` in `K` are in bijection with the one-periodic
orbits of `εH` in `K`, as constant loops, and the entry of the Floer matrix of `εH` at critical
points `p` and `q` is the number modulo two of gradient lines of `H` from `p` to `q` if
`ind_p(-H) = ind_q(-H) + 1`, and zero otherwise. -/
theorem exists_pos_forall_floerMatrix_const_mul_eq_ite (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hf : LipschitzWith L (∇ (-H))) (hK : IsCompact K)
    (hM : HasNondegenerateCriticalPointsOn H K)
    (hconf : ∀ p ∈ K, ∀ q ∈ K, Flow.unstableSet (negativeGradientFlow (-H) hf) p ∩
      Flow.stableSet (negativeGradientFlow (-H) hf) q ⊆ K) :
    ∃ ε₀ > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → Bijective (ω.morseCriticalPointOrbit H K ε) ∧
      ∀ (hεH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) y ↦ ε * H y)) p q,
        ω.floerMatrix (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) K hεH
            (ω.morseCriticalPointOrbit H K ε p) (ω.morseCriticalPointOrbit H K ε q) =
          if morseIndex (-H) p.val = morseIndex (-H) q.val + 1 then
            ((morseTrajectorySlice hf (p.val : F) q.val).ncard : ZMod 2) else 0 := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_small hω hH hK
  refine ⟨ε₀, hε₀, fun ε hε hεlt ↦ ?_⟩
  obtain ⟨hconst, ⟨a, ha, haK⟩, hind⟩ := h (by rwa [abs_of_pos hε])
  refine ⟨⟨injective_morseCriticalPointOrbit, fun x ↦ ?_⟩, fun hεH p q ↦ ?_⟩
  · have hx := hconst (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x)
    have hx0 := periodicOrbitsIn.hasDerivAt x 0
    rw [hx] at hx0
    exact ⟨⟨⟨x.val 0, (hasNondegenerateCriticalPointsOn_iff.1 hM (periodicOrbitsIn.apply_mem x 0)
      (fderiv_eq_zero_of_hasDerivAt_const hε.ne' hx0)).neg⟩, periodicOrbitsIn.apply_mem x 0⟩,
      Subtype.ext hx.symm⟩
  · obtain ⟨L', hf', -, hflow⟩ := exists_lipschitzWith_gradient_neg_const_mul hf hε
    have hcrit (p : {p : MorseCriticalPoint (-H) // (p : F) ∈ K}) :
        IsNondegenerateCriticalPoint (fun y ↦ ε * H y) p.val :=
      (isNondegenerateCriticalPoint_const_smul_iff hε.ne').2
        (isNondegenerateCriticalPoint_neg.1 p.val.property)
    have hindex (p : F) : morseIndex (-fun y ↦ ε * H y) p = morseIndex (-H) p := by
      rw [← morseIndex_smul_of_pos hε (-H)]
      congr 1
      ext y
      simp
    rw [floerMatrix_eq_ite_ncard_morseTrajectorySlice hω (contDiff_const.mul hH) hεH hf' (hcrit p)
      (hcrit q) ((haK _ p.property).trans_lt ha) ((haK _ q.property).trans_lt ha)
      ((hflow _ _).1 ▸ hconf _ p.property _ q.property) (fun u hu ↦ hind hu)
      (coe_morseCriticalPointOrbit p) (coe_morseCriticalPointOrbit q), hindex, hindex,
      (hflow _ _).2]

/-- **The Floer matrix of a small autonomous Morse Hamiltonian is a Morse boundary.** Let `H` be a
smooth autonomous Hamiltonian on `F` such that `∇(-H)` is globally Lipschitz, the critical points of
`-H` are nondegenerate, its sublevel sets are compact and its negative gradient flow is
Morse–Smale. Let `c` be a real number. For all sufficiently small `ε > 0`, the one-periodic orbits
of `εH` in `{-H ≤ c}` are the constant loops at the critical points of `-H` there, and the mod-two
Floer matrix of `εH` in `{-H ≤ c}`, for `ω = Im ⟪·, ·⟫` and the constant almost complex structure
`i`, is the matrix of the mod-two Morse boundary of `-H` on these critical points. -/
theorem exists_pos_forall_floerMatrix_submatrix_eq_morseBoundaryCoeff
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hH₂ : ContDiff ℝ 2 (-H)) (hf : LipschitzWith L (∇ (-H)))
    (hM : HasNondegenerateCriticalPointsOn (-H) univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | (-H) z ≤ c}) (hMS : IsMorseSmale (-H) hf) (c : ℝ) :
    ∃ ε₀ > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ →
      Bijective (ω.morseCriticalPointOrbit H {z | (-H) z ≤ c} ε) ∧
      ∀ hεH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) y ↦ ε * H y),
        (ω.floerMatrix (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) {z | (-H) z ≤ c}
          hεH).submatrix (ω.morseCriticalPointOrbit H _ ε) (ω.morseCriticalPointOrbit H _ ε) =
        Matrix.of fun p q ↦ morseBoundaryCoeff hH₂ hf hM hcompact hMS p.val q.val := by
  have hd : Differentiable ℝ (-H) := hH₂.differentiable (by norm_num)
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_floerMatrix_const_mul_eq_ite hω hH hf (hcompact c)
    (hasNondegenerateCriticalPointsOn_iff.2 fun p _ hp ↦ isNondegenerateCriticalPoint_neg.1
      (hasNondegenerateCriticalPointsOn_iff.1 hM (mem_univ p) (by simpa using hp)))
    -- `-H` is at most `(-H) p` on the unstable set of `p`.
    fun p hp q _ y hy ↦ ((isNegativeGradient_negativeGradientFlow (-H) hf
      ).value_ge_of_mem_unstableSet hy.1 (fun _ ↦ hd.differentiableAt)
        hd.continuous.continuousAt).trans hp
  refine ⟨ε₀, hε₀, fun ε hε hεlt ↦ ⟨(h hε hεlt).1, fun hεH ↦ ?_⟩⟩
  ext p q
  rw [Matrix.submatrix_apply, (h hε hεlt).2 hεH p q, Matrix.of_apply]
  split_ifs with hind
  · exact (morseBoundaryCoeff_eq_ncard hH₂ hf hM hcompact hMS hind).symm
  · exact (morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hH₂ hf hM hcompact hMS _ _ hind).symm

end TauCeti.SymplecticForm
