/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Dynamic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The Lie algebra of the dynamic unipotent subgroup

Let `G` be a subgroup of `GL m ℝ` with Lie algebra `𝔤`, and `X` a real matrix. The dynamic unipotent
subgroup `N = G.dynamicUnipotent X` consists of the `u ∈ G` with `exp (-t X) * u * exp (t X) → 1`
as `t → ∞`. This file proves that its Lie algebra consists of the `Z ∈ 𝔤` with
`exp (-t X) * Z * exp (t X) → 0`, and that `exp` maps this Lie algebra onto `N` when `G` is closed
and contains every `exp (t X)`. No connectedness of `G` or symmetry of `X` is assumed.

The logarithm series commutes with conjugation. So for `u ∈ N` the logarithm of
`exp (-t X) * u * exp (t X)`, which for large `t` lies in `𝔤`, is the conjugate of `log u`; hence
`log u` lies in `𝔤`, and its conjugates tend to `log 1 = 0`.

## Main results

* `Matrix.exp_neg_smul_mul_mul_exp_smul_of_commutator_eq_smul`: conjugation by `exp (-t X)`
  multiplies an eigenvector of `ad X` of eigenvalue `c` by `e^{-t c}`.
* `Subgroup.mem_linearLieAlgebra_dynamicUnipotent_iff`: the Lie algebra of `N`.
* `Subgroup.mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul`: a nonzero eigenvector
  of `ad X` in `𝔤` lies in the Lie algebra of `N` exactly when its eigenvalue is positive.
* `Subgroup.mem_dynamicUnipotent_iff_exists_expUnit`: `N` is the image under `exp` of its Lie
  algebra.
* `Subgroup.conj_mem_dynamicUnipotent_iff`: conjugation by `g ∈ G` carries the group of `X` to that
  of `g * X * g⁻¹`; `Subgroup.dynamicUnipotent_smul` is the same as an equality of subgroups.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §7.
-/

public section

noncomputable section

open Matrix Filter Topology Pointwise

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Conjugation by `exp (-t X)` scales the eigenvectors of `ad X`**: if `X * Z - Z * X = c • Z`,
then `exp (-t X) * Z * exp (t X) = e^{-t c} Z`. -/
theorem Matrix.exp_neg_smul_mul_mul_exp_smul_of_commutator_eq_smul {X Z : Matrix m m ℝ} {c : ℝ}
    (h : X * Z - Z * X = c • Z) (t : ℝ) :
    NormedSpace.exp ((-t) • X) * Z * NormedSpace.exp (t • X) = Real.exp (-t * c) • Z := by
  have hsemi : SemiconjBy Z (c • 1 + X) X := by
    rw [SemiconjBy, mul_add, mul_smul_comm, mul_one, ← h, sub_add_cancel]
  have h1 : SemiconjBy Z ((-t) • (c • 1 + X)) ((-t) • X) := by
    rw [SemiconjBy, mul_smul_comm, hsemi.eq, smul_mul_assoc]
  have h2 : NormedSpace.exp ((-t) • (c • (1 : Matrix m m ℝ) + X)) =
      Real.exp (-t * c) • NormedSpace.exp ((-t) • X) := by
    rw [smul_add, smul_smul, add_comm]
    exact NormedSpace.exp_add_real_smul_one (A := Matrix m m ℝ) _ _
  rw [← h1.exp_right.eq, h2, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_smul,
    Matrix.exp_neg_mul_exp, mul_one]

namespace Subgroup

variable {G : Subgroup (GL m ℝ)} {X Z : Matrix m m ℝ} {g u : GL m ℝ}

/-- The conjugates `exp (-t X) * A * exp (t X)`, written with units. -/
private theorem conj_expUnit_eq (X A : Matrix m m ℝ) (t : ℝ) :
    ((TauCeti.expUnit ((-t) • X) : GL m ℝ) : Matrix m m ℝ) * A *
      ((TauCeti.expUnit ((-t) • X))⁻¹ : GL m ℝ) =
        NormedSpace.exp ((-t) • X) * A * NormedSpace.exp (t • X) := by
  rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, TauCeti.expUnit_coe, neg_smul, neg_neg]

/-- The logarithm commutes with conjugation by a unit. -/
private theorem log_units_conj (g : GL m ℝ) (A : Matrix m m ℝ) :
    NormedSpace.log ((g : Matrix m m ℝ) * A * (g⁻¹ : GL m ℝ)) =
      (g : Matrix m m ℝ) * NormedSpace.log A * (g⁻¹ : GL m ℝ) := by
  let σ := MulSemiringAction.toRingEquiv (ConjAct (GL m ℝ)) (Matrix m m ℝ) (ConjAct.toConjAct g)
  have hσ (B : Matrix m m ℝ) : σ B = (g : Matrix m m ℝ) * B * (g⁻¹ : GL m ℝ) :=
    ConjAct.units_smul_def _ _
  have hσ' (B : Matrix m m ℝ) : σ.symm B = ((g⁻¹ : GL m ℝ) : Matrix m m ℝ) * B * g := by
    rw [RingEquiv.symm_apply_eq, hσ]
    simp [mul_assoc]
  have h := σ.map_log_of_continuous (by simp only [funext hσ]; fun_prop)
    (by simp only [funext hσ']; fun_prop) A
  rw [← hσ, ← hσ, h]

/-- The logarithms of a family of matrices tending to `1` tend to `0`. -/
private theorem tendsto_log_of_tendsto_one {f : ℝ → Matrix m m ℝ} (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun t ↦ NormedSpace.log (f t)) atTop (𝓝 0) := by
  have h := (NormedSpace.analyticAt_log_one ℝ (Matrix m m ℝ)).continuousAt.tendsto.comp hf
  rwa [NormedSpace.log_one] at h

/-- For `u ∈ N`, the conjugates of `log u` tend to `0`. -/
private theorem tendsto_conj_log (hu : u ∈ G.dynamicUnipotent X) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • X) * NormedSpace.log (u : Matrix m m ℝ) *
      NormedSpace.exp (t • X)) atTop (𝓝 0) := by
  refine (tendsto_log_of_tendsto_one (mem_dynamicUnipotent.1 hu).2).congr fun t ↦ ?_
  rw [← conj_expUnit_eq, log_units_conj, conj_expUnit_eq]

/-- If the conjugates `exp (-t X) * Z * exp (t X)` of `Z ∈ 𝔤` tend to `0`, then `exp Z` lies in the
dynamic unipotent subgroup of `X`. -/
private theorem expUnit_mem_dynamicUnipotent (hZ : Z ∈ G.linearLieAlgebra)
    (h : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • X) * Z * NormedSpace.exp (t • X))
      atTop (𝓝 0)) : TauCeti.expUnit Z ∈ G.dynamicUnipotent X := by
  refine mem_dynamicUnipotent.2 ⟨by simpa using mem_linearLieAlgebra_iff.1 hZ 1, ?_⟩
  refine (((NormedSpace.exp_continuous (𝔸 := Matrix m m ℝ)).tendsto' 0 1
    NormedSpace.exp_zero).comp h).congr fun t ↦ ?_
  rw [Function.comp_apply, ← conj_expUnit_eq, ← TauCeti.expUnit_coe, TauCeti.expUnit_units_conj,
    Units.val_mul, Units.val_mul, conj_expUnit_eq]

/-- **The Lie algebra of the dynamic unipotent subgroup** of `X` in `G` consists of the `Z` in the
Lie algebra of `G` with `exp (-t X) * Z * exp (t X) → 0` as `t → ∞`. -/
theorem mem_linearLieAlgebra_dynamicUnipotent_iff :
    Z ∈ (G.dynamicUnipotent X).linearLieAlgebra ↔ Z ∈ G.linearLieAlgebra ∧
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • X) * Z * NormedSpace.exp (t • X))
        atTop (𝓝 0) := by
  constructor
  · intro hZ
    refine ⟨mem_linearLieAlgebra_iff.2 fun t ↦
      dynamicUnipotent_le G X (mem_linearLieAlgebra_iff.1 hZ t), ?_⟩
    -- For small `s > 0`, `s • Z` is the logarithm of `exp (s • Z) ∈ N`.
    have h0 : Tendsto (fun s : ℝ ↦ s • Z) (𝓝 0) (𝓝 0) := tendsto_id.zero_smul_const Z
    obtain ⟨s, hs, hs0⟩ :=
      (h0.eventually (NormedSpace.eventually_log_exp (Matrix m m ℝ))).exists_gt
    have h := tendsto_conj_log (mem_linearLieAlgebra_iff.1 hZ s)
    rw [TauCeti.expUnit_coe, hs0] at h
    simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using h.const_smul s⁻¹
  · rintro ⟨hZ, h⟩
    refine mem_linearLieAlgebra_iff.2 fun s ↦
      expUnit_mem_dynamicUnipotent (smul_mem_linearLieAlgebra s hZ) ?_
    simpa using h.const_smul s

/-- **Eigenvectors of `ad X` in the Lie algebra of the dynamic unipotent subgroup**: a nonzero `Z`
in the Lie algebra of `G` with `X * Z - Z * X = c • Z` lies in the Lie algebra of
`G.dynamicUnipotent X` if and only if `c > 0`. Such eigenvectors span that Lie algebra when `X` is
symmetric and lies in the Lie algebra of `G`, but need not in general. -/
theorem mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul
    (hZ : Z ∈ G.linearLieAlgebra) (hZ0 : Z ≠ 0) {c : ℝ} (h : X * Z - Z * X = c • Z) :
    Z ∈ (G.dynamicUnipotent X).linearLieAlgebra ↔ 0 < c := by
  rw [mem_linearLieAlgebra_dynamicUnipotent_iff, and_iff_right hZ]
  simp only [exp_neg_smul_mul_mul_exp_smul_of_commutator_eq_smul h]
  constructor
  · intro hlim
    by_contra! hc
    -- For `c ≤ 0` the norms `e^{-t c} ‖Z‖`, `t ≥ 0`, are at least `‖Z‖ > 0`.
    refine absurd (ge_of_tendsto hlim.norm ((eventually_ge_atTop 0).mono fun t ht ↦ ?_))
      (not_le.2 (by simpa using hZ0 : ‖(0 : Matrix m m ℝ)‖ < ‖Z‖))
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg Z) (Real.one_le_exp (by nlinarith))
  · intro hc
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hc)
    simpa using h1.smul_const Z

/-- **The dynamic unipotent subgroup is the exponential of its Lie algebra.** Let `G` be a closed
subgroup of `GL m ℝ` containing `exp (t X)` for every real `t`. Then `G.dynamicUnipotent X` is the
set of the `exp Z` with `Z` in its Lie algebra. In particular it is connected, whether or not `G`
is. -/
theorem mem_dynamicUnipotent_iff_exists_expUnit (hG : IsClosed (G : Set (GL m ℝ)))
    (hX : X ∈ G.linearLieAlgebra) :
    u ∈ G.dynamicUnipotent X ↔
      ∃ Z ∈ (G.dynamicUnipotent X).linearLieAlgebra, TauCeti.expUnit Z = u := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hXt (t : ℝ) : TauCeti.expUnit ((-t) • X) ∈ G := mem_linearLieAlgebra_iff.1 hX (-t)
    let c (t : ℝ) : G := ⟨TauCeti.expUnit ((-t) • X) * u * (TauCeti.expUnit ((-t) • X))⁻¹,
      G.mul_mem (G.mul_mem (hXt t) (mem_dynamicUnipotent.1 hu).1) (G.inv_mem (hXt t))⟩
    have hc (t : ℝ) : ((c t : GL m ℝ) : Matrix m m ℝ) =
        ((TauCeti.expUnit ((-t) • X) : GL m ℝ) : Matrix m m ℝ) * u *
          ((TauCeti.expUnit ((-t) • X))⁻¹ : GL m ℝ) := by
      simp only [c, Units.val_mul]
    have hcm : Tendsto (fun t ↦ ((c t : GL m ℝ) : Matrix m m ℝ)) atTop (𝓝 1) :=
      (mem_dynamicUnipotent.1 hu).2.congr fun t ↦ by rw [hc, conj_expUnit_eq]
    have hclim : Tendsto c atTop (𝓝 1) :=
      tendsto_subtype_rng.2 (Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.2 hcm)
    obtain ⟨t, ht, hte⟩ :=
      ((hclim.eventually (eventually_log_mem_linearLieAlgebra_of_isClosed hG)).and
        (hcm.eventually (NormedSpace.eventually_exp_log (Matrix m m ℝ)))).exists
    rw [hc, log_units_conj] at ht hte
    have hlog : NormedSpace.log (u : Matrix m m ℝ) ∈ G.linearLieAlgebra := by
      have h := conj_mem_linearLieSubalgebra (G.inv_mem (hXt t)) (mem_linearLieSubalgebra_iff.2 ht)
      rw [← mem_linearLieSubalgebra_iff]
      simpa only [inv_inv, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using h
    refine ⟨_, mem_linearLieAlgebra_dynamicUnipotent_iff.2 ⟨hlog, tendsto_conj_log hu⟩, ?_⟩
    refine Units.ext ?_
    rw [← TauCeti.expUnit_coe, TauCeti.expUnit_units_conj, Units.val_mul, Units.val_mul] at hte
    exact (Units.mul_left_inj _).1 ((Units.mul_right_inj _).1 (by simpa only [mul_assoc] using hte))
  · rintro ⟨Z, hZ, rfl⟩
    simpa using mem_linearLieAlgebra_iff.1 hZ 1

/-- **Conjugation of dynamic unipotent subgroups**: for `g ∈ G`, `g * u * g⁻¹` lies in the dynamic
unipotent subgroup of `g * X * g⁻¹` in `G` if and only if `u` lies in that of `X`. -/
theorem conj_mem_dynamicUnipotent_iff (hg : g ∈ G) :
    g * u * g⁻¹ ∈ G.dynamicUnipotent ((g : Matrix m m ℝ) * X * (g⁻¹ : GL m ℝ)) ↔
      u ∈ G.dynamicUnipotent X := by
  have hexp (t : ℝ) : NormedSpace.exp (t • ((g : Matrix m m ℝ) * X * (g⁻¹ : GL m ℝ))) =
      (g : Matrix m m ℝ) * NormedSpace.exp (t • X) * (g⁻¹ : GL m ℝ) := by
    rw [← NormedSpace.exp_units_conj, mul_smul_comm, smul_mul_assoc]
  have hconj (t : ℝ) : NormedSpace.exp ((-t) • ((g : Matrix m m ℝ) * X * (g⁻¹ : GL m ℝ))) *
      ((g * u * g⁻¹ : GL m ℝ) : Matrix m m ℝ) *
        NormedSpace.exp (t • ((g : Matrix m m ℝ) * X * (g⁻¹ : GL m ℝ))) =
      (g : Matrix m m ℝ) * (NormedSpace.exp ((-t) • X) * u * NormedSpace.exp (t • X)) *
        (g⁻¹ : GL m ℝ) := by
    rw [hexp, hexp, Units.val_mul, Units.val_mul]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [mem_dynamicUnipotent, mem_dynamicUnipotent,
    G.mul_mem_cancel_right (G.inv_mem hg), G.mul_mem_cancel_left hg]
  refine and_congr_right fun _ ↦ ?_
  simp only [hconj]
  -- Conjugation by `g` is a homeomorphism fixing `1`.
  constructor <;> intro h
  · have h' := (h.const_mul ((g⁻¹ : GL m ℝ) : Matrix m m ℝ)).mul_const (g : Matrix m m ℝ)
    simpa [mul_assoc] using h'
  · have h' := (h.const_mul (g : Matrix m m ℝ)).mul_const ((g⁻¹ : GL m ℝ) : Matrix m m ℝ)
    simpa [mul_assoc] using h'

/-- **Transport of dynamic unipotent subgroups**: for `g ∈ G`, the dynamic unipotent subgroup of
`g * X * g⁻¹` is the conjugate by `g` of that of `X`. -/
theorem dynamicUnipotent_smul (hg : g ∈ G) :
    G.dynamicUnipotent (ConjAct.toConjAct g • X) =
      ConjAct.toConjAct g • G.dynamicUnipotent X := by
  ext u
  have h := conj_mem_dynamicUnipotent_iff (X := X) (u := g⁻¹ * u * g) hg
  rw [show g * (g⁻¹ * u * g) * g⁻¹ = u by group] at h
  rw [mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul,
    inv_inv, ← h, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]

end Subgroup
