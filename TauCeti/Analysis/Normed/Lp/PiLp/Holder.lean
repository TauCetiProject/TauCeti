/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Hölder's inequality and its norming form for finite `Lᵖ` sums

For Hölder conjugate exponents `p` and `q` and finitely many scalars, the pairing
`∑ i, x i * y i` of `x : PiLp p` and `y : PiLp q` is bounded by `‖x‖ * ‖y‖`
(`PiLp.norm_sum_mul_le`). Conversely the unit ball of `PiLp q` norms `PiLp p`: every `x` is
paired to its norm by some `y` of norm at most one (`PiLp.exists_sum_mul_eq_norm`). Both
statements include the endpoint exponents `1` and `∞`.

These are the finite forms of the isometric duality between sequence spaces. The proofs
transfer to `lp` along `lpPiLpₗᵢ`: the bound is the finite Hölder inequality
`lp.sum_norm_mul_norm_le` for `lp`, and the norming statement combines the Hahn–Banach theorem
with the bound `ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single` on the coordinates of
a functional on `lp`.

The coordinate values of a linear functional on `PiLp p` bounded by `A` times the norm have `ℓ^q`
norm at most `A` (`PiLp.norm_toLp_apply_single_le`). The dual form
`PiLp.exists_norm_le_vecMul_eq` factors a functional through a finite matrix:
if `a ↦ b ⬝ᵥ a` is bounded by `A` times the `ℓᵖ` norm of `T *ᵥ a`, then `b = c ᵥ* T` for
coefficients `c` of `ℓ^q` norm at most `A`. It extends the functional from the range of `T` by
the Hahn–Banach theorem and reads off the coefficients of the extension.
-/

public section

noncomputable section

open scoped ENNReal Matrix

namespace PiLp

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]

/-- **Hölder's inequality** for finite sums of scalars, at Hölder conjugate exponents `p` and
`q`, including `p = 1` and `p = ∞`. -/
theorem norm_sum_mul_le (x : PiLp p fun _ : ι ↦ 𝕜) (y : PiLp q fun _ : ι ↦ 𝕜) :
    ‖∑ i, x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have h := lp.sum_norm_mul_norm_le ((lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm x)
    ((lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm y) Finset.univ
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  calc ‖∑ i, x i * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
    _ ≤ ‖x‖ * ‖y‖ := h

/-- The unit ball of `PiLp q` norms `PiLp p` for Hölder conjugate exponents `p` and `q`:
every `x` is paired to its norm by some `y` of norm at most one. -/
theorem exists_sum_mul_eq_norm (x : PiLp p fun _ : ι ↦ 𝕜) :
    ∃ y : PiLp q (fun _ : ι ↦ 𝕜), ‖y‖ ≤ 1 ∧ ∑ i, x i * y i = (‖x‖ : 𝕜) := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  let e := lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜 (p := p)
  let f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := g.comp (e : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] _)
  let y : PiLp q (fun _ : ι ↦ 𝕜) := WithLp.toLp q fun i ↦ g (single p i 1)
  refine ⟨y, ?_, ?_⟩
  · have hfy (i : ι) : (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm y i = f (lp.single p i 1) := by
      have hsingle : e (lp.single p i 1) = single p i 1 := by
        rw [← lpPiLpₗᵢ_symm_single (𝕜 := 𝕜)]
        exact e.apply_symm_apply _
      simp only [f, ContinuousLinearMap.comp_apply, coe_lpPiLpₗᵢ_symm, y,
        LinearIsometryEquiv.coe_coe'', hsingle]
    rw [← (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm.norm_map y]
    exact (ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single f _ hfy).trans
      ((g.opNorm_comp_linearIsometryEquiv e).trans_le hg)
  · rw [← hgx, ← g.sum_comp_piLpSingleCLM x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : single p i (x i) = x i • single (β := fun _ : ι ↦ 𝕜) p i 1 := by
      rw [← single_smul, smul_eq_mul, mul_one]
    rw [ContinuousLinearMap.comp_apply, singleCLM_apply, hsingle, map_smul, smul_eq_mul,
      PiLp.toLp_apply]

/-- If a linear functional `g` on `PiLp p` satisfies `‖g v‖ ≤ A * ‖v‖`, its coordinate values
`g eᵢ` form a vector of `ℓ^q` norm at most `A`, for Hölder conjugate exponents `p` and `q`;
compare `ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single` for `lp`. -/
theorem norm_toLp_apply_single_le [DecidableEq ι] (g : PiLp p (fun _ : ι ↦ 𝕜) →ₗ[𝕜] 𝕜) {A : ℝ}
    (hA : 0 ≤ A) (hg : ∀ v, ‖g v‖ ≤ A * ‖v‖) :
    ‖WithLp.toLp q fun i ↦ g (single p i 1)‖ ≤ A := by
  have : q.HolderConjugate p := .symm
  obtain ⟨y, hy, hyc⟩ := exists_sum_mul_eq_norm (p := q) (q := p)
    (WithLp.toLp q fun i ↦ g (single p i 1))
  have hval : (‖WithLp.toLp q fun i ↦ g (single p i 1)‖ : 𝕜) = g y := by
    conv_rhs => rw [← univ_sum_single y]
    rw [← hyc, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : single p i (y i) = y i • single (β := fun _ : ι ↦ 𝕜) p i 1 := by
      rw [← single_smul, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, smul_eq_mul, PiLp.toLp_apply, mul_comm]
  calc ‖WithLp.toLp q fun i ↦ g (single p i 1)‖
      = RCLike.re (g y) := by rw [← hval, RCLike.ofReal_re]
    _ ≤ ‖g y‖ := RCLike.re_le_norm _
    _ ≤ A * ‖y‖ := hg y
    _ ≤ A := mul_le_of_le_one_right hA hy

/-- **Factorization of a functional through a finite matrix.** If the functional
`a ↦ b ⬝ᵥ a` is bounded by `A` times the `ℓᵖ` norm of `T *ᵥ a`, then `b = c ᵥ* T` for some
coefficients `c` whose `ℓ^q` norm is at most `A`, for Hölder conjugate exponents `p` and `q`.
Conversely Hölder's inequality `PiLp.norm_sum_mul_le` shows that every such `c` gives the bound. -/
theorem exists_norm_le_vecMul_eq {κ : Type*} [Fintype κ] (T : Matrix κ ι 𝕜) (b : ι → 𝕜)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ a, ‖b ⬝ᵥ a‖ ≤ A * ‖WithLp.toLp p (T *ᵥ a)‖) :
    ∃ c : κ → 𝕜, ‖WithLp.toLp q c‖ ≤ A ∧ c ᵥ* T = b := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let L : (ι → 𝕜) →ₗ[𝕜] PiLp p (fun _ : κ ↦ 𝕜) :=
    (WithLp.linearEquiv p 𝕜 (κ → 𝕜)).symm.toLinearMap ∘ₗ T.mulVecLin
  have hL (a : ι → 𝕜) : L a = WithLp.toLp p (T *ᵥ a) := rfl
  let φ : (ι → 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun a := b ⬝ᵥ a
      map_add' := dotProduct_add b
      map_smul' c a := dotProduct_smul c b a }
  -- The functional `φ` vanishes on the kernel of `L`, so it descends to the range of `L`.
  have hker : LinearMap.ker L ≤ LinearMap.ker φ := fun a ha ↦ by
    rw [LinearMap.mem_ker] at ha ⊢
    simpa [φ, ← hL, ha] using h a
  let f : Module.Dual 𝕜 (LinearMap.range L) :=
    (LinearMap.ker L).liftQ φ hker ∘ₗ L.quotKerEquivRange.symm.toLinearMap
  have hf (a : ι → 𝕜) : f ⟨L a, LinearMap.mem_range_self L a⟩ = b ⬝ᵥ a := by
    simp [f, LinearMap.quotKerEquivRange_symm_apply_image, φ]
  -- Extend `f` to all of `PiLp p` by Hahn–Banach, keeping the bound `A * ‖v‖`.
  obtain ⟨g, hg, hgle⟩ := Module.Dual.exists_extension_of_le_seminorm (LinearMap.range L) f
    (p := A.toNNReal • normSeminorm 𝕜 (PiLp p fun _ : κ ↦ 𝕜)) (by
      rintro ⟨_, a, rfl⟩
      refine (le_of_eq (congrArg norm (hf a))).trans ?_
      simpa [hL, NNReal.smul_def, hA] using h a)
  have hg' (v : PiLp p fun _ : κ ↦ 𝕜) : ‖g v‖ ≤ A * ‖v‖ := by
    simpa [NNReal.smul_def, hA] using hgle v
  refine ⟨fun l ↦ g (single p l 1), norm_toLp_apply_single_le g hA hg', funext fun i ↦ ?_⟩
  have hcol : g (L (Pi.single i 1)) = b i := by
    rw [hg ⟨L (Pi.single i 1), LinearMap.mem_range_self L _⟩, hf, dotProduct_single_one]
  rw [← hcol, ← univ_sum_single (L (Pi.single i 1)), map_sum, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsingle : single p l (L (Pi.single i 1) l) =
      T l i • single (β := fun _ : κ ↦ 𝕜) p l 1 := by
    rw [← single_smul, smul_eq_mul, mul_one, hL, PiLp.toLp_apply, Matrix.mulVec_single_one,
      Matrix.col_apply]
  rw [hsingle, map_smul, smul_eq_mul, mul_comm]

end PiLp
