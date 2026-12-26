/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Dual
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Operator.Norming

/-!
# Duality for dependent ℓᵖ sums

For Hölder conjugate exponents `p` and `q` with `q < ∞`, the continuous dual of
`lp E q` is the `lp` sum of the continuous duals of the normed spaces `E i`.
The pairing is the bilinear series `∑' i, φ i (x i)`, also over complex scalars.
Neither completeness of the fibres nor countability of the index type is needed.

The isometric embedding `lp.strongDualPairing` is built from Mathlib's `lp.dualPairing`
and also works at `q = ∞`. Evaluate the pairing with `lp.strongDualPairing_apply`, or
with `lp.strongDualPairing_apply_single` on coordinate vectors. For `q < ∞`, it is the
equivalence `lp.strongDualEquiv`, evaluated by `lp.strongDualEquiv_apply` and
`lp.strongDualEquiv_apply_single`. Recover the representing family of a functional with
`lp.strongDualEquiv_symm_apply`, which restricts it to each summand. A family supported in one
coordinate `i`, with entry `g`, corresponds to the functional `g ∘ evalᵢ`
(`lp.strongDualEquiv_lp_single` and `lp.strongDualEquiv_symm_comp_evalCLM`). The norm identity
`ContinuousLinearMap.norm_rpow_eq_tsum_norm_comp_lp_single_rpow` computes the norm of a
functional from these restrictions. A finite family of functionals pairs with a family of
vectors with at most the product of their conjugate `PiLp` norms (`PiLp.norm_sum_apply_le`).
Conversely, for a finite family of functionals, a bound on its pairings with all vectors bounds
its conjugate `PiLp` norm, without norm attainment
(`PiLp.ofReal_norm_toLp_le_of_enorm_sum_apply_le` and
`PiLp.norm_toLp_le_of_norm_sum_apply_le`). The coordinate estimates build on the scalar duality
estimates in `TauCeti.Analysis.Normed.Lp.Dual`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, Proposition 1.3.3.
-/

public section

noncomputable section

open Filter
open scoped ENNReal Topology

namespace PiLp

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [Fintype ι]
  {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- **Hölder's inequality** for the pairing of a finite family of functionals with a family of
vectors: it is bounded by the product of their norms in conjugate `PiLp` spaces, including
the exponents `1` and `∞`, over any nontrivially normed field. -/
theorem norm_sum_apply_le (f : ∀ i, StrongDual 𝕜 (E i)) (x : ∀ i, E i) :
    ‖∑ i, f i (x i)‖ ≤ ‖WithLp.toLp q f‖ * ‖WithLp.toLp p x‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have h := lp.sum_norm_mul_norm_le
    ((lpPiLpₗᵢ (fun i ↦ StrongDual 𝕜 (E i)) 𝕜).symm (WithLp.toLp q f))
    ((lpPiLpₗᵢ E 𝕜).symm (WithLp.toLp p x)) Finset.univ
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (f i).le_opNorm (x i)).trans ?_)
  simpa only [coe_lpPiLpₗᵢ_symm, PiLp.toLp_apply] using h

end PiLp

variable {𝕜 ι : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

namespace ContinuousLinearMap

variable [DecidableEq ι] {p q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Restricting a continuous linear map on a dependent ℓ^q sum to a coordinate summand
does not increase its norm. -/
theorem norm_comp_lp_single_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : lp E q →L[𝕜] F) (i : ι) :
    ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ≤ ‖f‖ := by
  refine (f.comp _).opNorm_le_bound (norm_nonneg f) fun x ↦ ?_
  simpa [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ q))] using
    f.le_opNorm (lp.single q i x)

/-- The finite sums of `p`-th powers of the norms of a functional's coordinate
restrictions are bounded by the `p`-th power of its norm. -/
theorem sum_norm_comp_lp_single_rpow_le (hp : p ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (s : Finset ι) :
    ∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal ≤
      ‖f‖ ^ p.toReal := by
  let L i := f.comp (lp.singleContinuousLinearMap 𝕜 E q i)
  choose v hv hlim using fun i ↦ (L i).exists_seq_norm_apply_tendsto_opNorm
  have hbound n : ∑ i ∈ s, ‖L i (v i n)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
    let T := lp.mapCLM q (fun i ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (v i n))
      zero_le_one (fun i ↦ by simpa using hv i n)
    have hT : ‖T‖ ≤ 1 := lp.norm_mapCLM_le _ _ _ _
    have hnorm : ‖f.comp T‖ ≤ ‖f‖ :=
      (f.opNorm_comp_le T).trans (mul_le_of_le_one_right (norm_nonneg f) hT)
    have h := (f.comp T).sum_norm_lp_single_rpow_le hp s
    simp only [coe_comp, Function.comp_apply, T, lp.mapCLM_single,
      toSpanSingleton_apply, one_smul] at h
    simp only [L, coe_comp, Function.comp_apply, lp.singleContinuousLinearMap_apply]
    exact h.trans (Real.rpow_le_rpow (norm_nonneg _) hnorm ENNReal.toReal_nonneg)
  exact le_of_tendsto (tendsto_finsetSum s fun i _ ↦
    (hlim i).rpow_const (Or.inr ENNReal.toReal_nonneg)) (Filter.Eventually.of_forall hbound)

/-- The coordinate restrictions of a functional on a dependent ℓ^q sum form an ℓᵖ
family, for conjugate exponents. -/
theorem memℓp_comp_lp_single (f : StrongDual 𝕜 (lp E q)) :
    Memℓp (fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact memℓp_infty ⟨‖f‖, Set.forall_mem_range.mpr f.norm_comp_lp_single_le⟩
  · exact memℓp_gen' (f.sum_norm_comp_lp_single_rpow_le hp)

/-- An ℓᵖ family equal to the coordinate restrictions of a functional on a dependent
ℓ^q sum has norm bounded by that functional's norm. -/
theorem norm_le_opNorm_of_forall_eq_comp_lp_single (f : StrongDual 𝕜 (lp E q))
    (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p)
    (ha : ∀ i, a i = f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) : ‖a‖ ≤ ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact lp.norm_le_of_forall_le (norm_nonneg f) fun i ↦ ha i ▸ f.norm_comp_lp_single_le i
  · refine lp.norm_le_of_forall_sum_le
      (ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp) (norm_nonneg f) ?_
    simpa only [ha] using f.sum_norm_comp_lp_single_rpow_le hp

end ContinuousLinearMap

namespace lp

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

omit [Fact (1 ≤ q)] in
/-- Summing coordinate functionals over a coordinate vector evaluates the functional at
that coordinate. -/
private theorem tsum_apply_single [DecidableEq ι] (a : ∀ i, StrongDual 𝕜 (E i)) (i : ι)
    (x : E i) : ∑' j, a j (lp.single q i x j) = a i x := by
  simp only [lp.single_apply]
  simp_rw [Pi.apply_single (fun j ↦ a j) (fun j ↦ (a j).map_zero)]
  exact tsum_pi_single _ _

variable (𝕜 E p q) in
/-- The coordinate evaluation pairing embeds the ℓᵖ sum of continuous duals isometrically
into the continuous dual of the dependent ℓ^q sum, including both conjugate endpoints. -/
def strongDualPairing :
    lp (fun i ↦ StrongDual 𝕜 (E i)) p →ₗᵢ[𝕜] StrongDual 𝕜 (lp E q) := by
  classical
  have hid i : ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))‖ ≤ ((1 : NNReal) : ℝ) := by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le
  let P := dualPairing p q (fun i ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))) hid
  have hP (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) i :
      (P a).comp (singleContinuousLinearMap 𝕜 E q i) = a i := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, singleContinuousLinearMap_apply,
      P, dualPairing_apply, ContinuousLinearMap.id_apply]
    exact tsum_apply_single (fun j ↦ a j) i x
  have hnorm a : ‖P a‖ = ‖a‖ := by
    refine le_antisymm ?_
      ((P a).norm_le_opNorm_of_forall_eq_comp_lp_single a fun i ↦ (hP a i).symm)
    exact (P.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg a)
      (norm_dualPairing _ hid))
  exact { P.toLinearMap with norm_map' := hnorm }

/-- The isometric sequence dual pairing is the series of coordinate evaluations. -/
theorem strongDualPairing_apply (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (x : lp E q) :
    strongDualPairing 𝕜 E p q a x = ∑' i, a i (x i) := by
  simp only [strongDualPairing, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
    dualPairing_apply, ContinuousLinearMap.id_apply]

/-- Pairing with a coordinate vector evaluates its coordinate functional. -/
@[simp]
theorem strongDualPairing_apply_single [DecidableEq ι]
    (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (i : ι) (x : E i) :
    strongDualPairing 𝕜 E p q a (lp.single q i x) = a i x := by
  rw [strongDualPairing_apply]
  exact tsum_apply_single (fun j ↦ a j) i x

variable (𝕜 E p q) in
/-- The duality between the ℓᵖ sum of continuous duals and the continuous dual of
the dependent ℓ^q sum, for conjugate exponents with `q < ∞`.
At `q = 1`, its domain consists of all uniformly bounded families of functionals. -/
def strongDualEquiv (hq : q ≠ ∞) :
    lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q) := by
  classical
  refine LinearIsometryEquiv.ofSurjective (strongDualPairing 𝕜 E p q)
    (Function.RightInverse.surjective
      (g := fun f ↦ ⟨fun i ↦ f.comp (singleContinuousLinearMap 𝕜 E q i),
        f.memℓp_comp_lp_single⟩) fun f ↦ ?_)
  exact ext_continuousLinearMap hq fun i ↦ ContinuousLinearMap.ext fun x ↦ by
    simp only [lp.coe_mk, ContinuousLinearMap.comp_apply, singleContinuousLinearMap_apply,
      strongDualPairing_apply_single]

/-- The duality equivalence acts by the bilinear series of coordinate evaluations. -/
theorem strongDualEquiv_apply (hq : q ≠ ∞)
    (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (x : lp E q) :
    strongDualEquiv 𝕜 E p q hq a x = ∑' i, a i (x i) := by
  simp only [strongDualEquiv, LinearIsometryEquiv.coe_ofSurjective, strongDualPairing_apply]

/-- For scalar fibres, the dependent duality agrees with scalar sequence duality
under the coordinatewise multiplication maps. -/
theorem strongDualEquiv_mapCLM_mul (hq : q ≠ ∞) (a : lp (fun _ : ι ↦ 𝕜) p) :
    strongDualEquiv 𝕜 (fun _ : ι ↦ 𝕜) p q hq
      (mapCLM p (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) zero_le_one
        (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) a) =
      dualEquiv 𝕜 ι p q hq a := by
  ext x
  simp [strongDualEquiv_apply, dualEquiv_apply]

variable [DecidableEq ι]

/-- Pairing with a coordinate vector evaluates the corresponding coordinate functional. -/
@[simp]
theorem strongDualEquiv_apply_single (hq : q ≠ ∞)
    (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (i : ι) (x : E i) :
    strongDualEquiv 𝕜 E p q hq a (lp.single q i x) = a i x := by
  rw [strongDualEquiv_apply]
  exact tsum_apply_single (fun j ↦ a j) i x

/-- The inverse duality equivalence restricts a functional to a coordinate summand. -/
@[simp]
theorem strongDualEquiv_symm_apply (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) (i : ι) :
    (strongDualEquiv 𝕜 E p q hq).symm f i =
      f.comp (singleContinuousLinearMap 𝕜 E q i) := by
  ext x
  have h := congrArg (fun g : StrongDual 𝕜 (lp E q) ↦ g (lp.single q i x))
    ((strongDualEquiv 𝕜 E p q hq).apply_symm_apply f)
  rw [strongDualEquiv_apply_single] at h
  simpa only [ContinuousLinearMap.comp_apply, singleContinuousLinearMap_apply] using h

/-- A family supported in the coordinate `i`, with entry `g`, corresponds to the functional
`g ∘ evalᵢ`. -/
@[simp]
theorem strongDualEquiv_lp_single (hq : q ≠ ∞) (i : ι) (g : StrongDual 𝕜 (E i)) :
    strongDualEquiv 𝕜 E p q hq (lp.single p i g) = g.comp (evalCLM 𝕜 E q i) := by
  refine ext_continuousLinearMap hq fun j ↦ ContinuousLinearMap.ext fun x ↦ ?_
  by_cases hij : j = i
  · subst hij
    simp [evalCLM_apply]
  · simp [evalCLM_apply, Ne.symm hij]

/-- Composing a functional `g` on `E i` with the coordinate evaluation at `i` corresponds to the
family supported in the coordinate `i`, with entry `g`. -/
@[simp]
theorem strongDualEquiv_symm_comp_evalCLM (hq : q ≠ ∞) (i : ι) (g : StrongDual 𝕜 (E i)) :
    (strongDualEquiv 𝕜 E p q hq).symm (g.comp (evalCLM 𝕜 E q i)) = lp.single p i g :=
  (strongDualEquiv 𝕜 E p q hq).symm_apply_eq.2 (strongDualEquiv_lp_single hq i g).symm

end lp

namespace ContinuousLinearMap

variable [DecidableEq ι] {p q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- For finite conjugate exponents, the `p`-th power of a functional's norm is
the sum of the `p`-th powers of the norms of its coordinate restrictions. -/
theorem norm_rpow_eq_tsum_norm_comp_lp_single_rpow (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) :
    ‖f‖ ^ p.toReal =
      ∑' i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [← (lp.strongDualEquiv 𝕜 E p q hq).symm.norm_map f,
    lp.norm_rpow_eq_tsum (ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp)]
  simp only [lp.strongDualEquiv_symm_apply]

end ContinuousLinearMap

namespace PiLp

variable [Fintype ι] {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- A bound on the pairings of a finite family of functionals with every vector bounds the
family's norm in the conjugate `PiLp` space. The bound may be infinite. -/
theorem ofReal_norm_toLp_le_of_enorm_sum_apply_le {K : ℝ≥0∞} (f : ∀ i, StrongDual 𝕜 (E i))
    (h : ∀ x : ∀ i, E i, ‖∑ i, f i (x i)‖ₑ ≤ K * ENNReal.ofReal ‖WithLp.toLp p x‖) :
    ENNReal.ofReal ‖WithLp.toLp q f‖ ≤ K := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let a : lp (fun i ↦ StrongDual 𝕜 (E i)) q := Equiv.lpPiLp.symm (WithLp.toLp q f)
  let P := lp.strongDualPairing 𝕜 E q p
  have ha (i : ι) : a i = f i := congrFun (coe_equiv_lpPiLp_symm _) i
  have hnorm : ‖P a‖ = ‖WithLp.toLp q f‖ := by
    rw [P.norm_map, ← equiv_lpPiLp_norm a]
    exact congrArg norm (Equiv.apply_symm_apply Equiv.lpPiLp _)
  rw [← hnorm, ofReal_norm]
  refine (P a).opENorm_le_bound fun x ↦ ?_
  rw [lp.strongDualPairing_apply, tsum_fintype]
  simp only [ha]
  simpa only [← coe_equiv_lpPiLp x, WithLp.toLp_ofLp, equiv_lpPiLp_norm, ofReal_norm] using
    h x

/-- A nonnegative real bound on the pairings of a finite family of functionals with every
vector bounds the family's norm in the conjugate `PiLp` space. -/
theorem norm_toLp_le_of_norm_sum_apply_le {K : ℝ} (hK : 0 ≤ K) (f : ∀ i, StrongDual 𝕜 (E i))
    (h : ∀ x : ∀ i, E i, ‖∑ i, f i (x i)‖ ≤ K * ‖WithLp.toLp p x‖) :
    ‖WithLp.toLp q f‖ ≤ K := by
  rw [← ENNReal.ofReal_le_ofReal_iff hK]
  refine ofReal_norm_toLp_le_of_enorm_sum_apply_le (p := p) f fun x ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (h x)

end PiLp
