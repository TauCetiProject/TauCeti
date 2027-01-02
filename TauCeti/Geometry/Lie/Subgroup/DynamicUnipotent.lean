/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Dynamic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Geometry.Lie.Subgroup.Conjugation

/-!
# The Lie algebras of the dynamic unipotent and Levi subgroups

Let `G` be a subgroup of `GL m ℝ` with Lie algebra `𝔤`, and `X` a real matrix. The dynamic unipotent
subgroup `N = G.dynamicUnipotent X` consists of the `u ∈ G` with `exp (-t X) * u * exp (t X) → 1`
as `t → ∞`. This file proves that its Lie algebra consists of the `Z ∈ 𝔤` with
`exp (-t X) * Z * exp (t X) → 0`, and that `exp` maps this Lie algebra onto `N` when `G` is closed
and normalized by every `exp (t X)`. No connectedness of `G` or symmetry of `X` is assumed.

The logarithm series commutes with conjugation. So for `u ∈ N` the logarithm of
`exp (-t X) * u * exp (t X)`, which for large `t` lies in `𝔤`, is the conjugate of `log u`; hence
`log u` lies in `𝔤`, and its conjugates tend to `log 1 = 0`.

## Main results

* `Subgroup.mem_linearLieAlgebra_dynamicUnipotent_iff`: the Lie algebra of `N`.
* `Subgroup.mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul`: a nonzero eigenvector
  of `ad X` in `𝔤` lies in the Lie algebra of `N` exactly when its eigenvalue is positive.
* `Subgroup.expUnit_smul_mem_dynamicUnipotent`: the eigenvectors of `ad X` in `𝔤` with positive
  eigenvalue exponentiate into `N`.
* `Subgroup.mem_linearLieAlgebra_dynamicLevi_iff`: the Lie algebra of the dynamic Levi subgroup of
  `X`, the group of the elements of `G` commuting with `X`, is the centralizer of `X` in `𝔤`.
* `Subgroup.expUnit_smul_mem_dynamicLevi_of_commute`: the elements of `𝔤` commuting with `X`
  exponentiate into the dynamic Levi subgroup of `X`.
* `Subgroup.commute_of_dynamicParabolic_le`: for symmetric `X` and `Y`, an inclusion of dynamic
  parabolic subgroups gives an inclusion of the centralizers of `X` and `Y` in `𝔤`.
* `Subgroup.mem_linearLieAlgebra_dynamicParabolic_iff_of_commutator_eq_smul`: a nonzero eigenvector
  of `ad X` in `𝔤` lies in the Lie algebra of the dynamic parabolic subgroup of `X` exactly when its
  eigenvalue is non-negative.
* `Subgroup.mem_dynamicUnipotent_iff_exists_expUnit`: `N` is the image under `exp` of its Lie
  algebra, for closed `G` normalized by every `exp (t X)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §7.
-/

public section

noncomputable section

open Matrix Filter Topology

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : Type*} [Fintype m] [DecidableEq m]

namespace Subgroup

variable {G : Subgroup (GL m ℝ)} {X Z : Matrix m m ℝ} {u : GL m ℝ}

/-- The conjugates `exp (-t X) * A * exp (t X)`, written with units. -/
private theorem conj_expUnit_eq (X A : Matrix m m ℝ) (t : ℝ) :
    ((TauCeti.expUnit ((-t) • X) : GL m ℝ) : Matrix m m ℝ) * A *
      ((TauCeti.expUnit ((-t) • X))⁻¹ : GL m ℝ) =
        NormedSpace.exp ((-t) • X) * A * NormedSpace.exp (t • X) := by
  simpa only [neg_smul, neg_neg] using TauCeti.expUnit_conj_eq ((-t) • X) A

/-- For `u ∈ N`, the conjugates of `log u` tend to `0`. -/
private theorem tendsto_conj_log (hu : u ∈ G.dynamicUnipotent X) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • X) * NormedSpace.log (u : Matrix m m ℝ) *
      NormedSpace.exp (t • X)) atTop (𝓝 0) := by
  refine (NormedSpace.tendsto_log_of_tendsto_one ℝ (mem_dynamicUnipotent.1 hu).2).congr
    fun t ↦ ?_
  rw [← conj_expUnit_eq, NormedSpace.log_units_conj, conj_expUnit_eq]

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
  simp only [TauCeti.Lie.exp_neg_smul_mul_mul_exp_smul_of_commutator_eq_smul h]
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

/-- For `c > 0`, an element `Z` of the Lie algebra of `G` with `X * Z - Z * X = c • Z`
exponentiates into the dynamic unipotent subgroup of `X`. -/
theorem expUnit_smul_mem_dynamicUnipotent (hZ : Z ∈ G.linearLieAlgebra) {c : ℝ} (hc : 0 < c)
    (h : X * Z - Z * X = c • Z) (t : ℝ) : TauCeti.expUnit (t • Z) ∈ G.dynamicUnipotent X := by
  rcases eq_or_ne Z 0 with rfl | hZ0
  · simp only [smul_zero, TauCeti.expUnit_zero, one_mem]
  · exact mem_linearLieAlgebra_iff.1
      ((mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul hZ hZ0 h).2 hc) t

/-- **The Lie algebra of the dynamic Levi subgroup** of `X` in `G`, the group of the elements of `G`
commuting with `X`, is the centralizer of `X` in the Lie algebra of `G`. -/
@[simp]
theorem mem_linearLieAlgebra_dynamicLevi_iff :
    Z ∈ (G.dynamicLevi X).linearLieAlgebra ↔ Z ∈ G.linearLieAlgebra ∧ Commute Z X := by
  simp only [mem_linearLieAlgebra_iff, mem_dynamicLevi, forall_and, TauCeti.expUnit_coe]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ (TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ (h t).symm).symm,
      fun h t ↦ (h.smul_left t).exp_left⟩

/-- An element `Z` of the Lie algebra of `G` commuting with `X` exponentiates into the dynamic Levi
subgroup of `X`. -/
theorem expUnit_smul_mem_dynamicLevi_of_commute (hZ : Z ∈ G.linearLieAlgebra) (h : Commute Z X)
    (t : ℝ) : TauCeti.expUnit (t • Z) ∈ G.dynamicLevi X :=
  mem_linearLieAlgebra_iff.1 (mem_linearLieAlgebra_dynamicLevi_iff.2 ⟨hZ, h⟩) t

/-- For symmetric `X` and `Y` and `G` stable under the inverse transpose, if the dynamic parabolic
subgroup of `X` lies in that of `Y`, then every element of the Lie algebra of `G` commuting with `X`
commutes with `Y`. The converse fails in general, for instance for `G = O(1, 1)`. -/
theorem commute_of_dynamicParabolic_le {Y : Matrix m m ℝ}
    (hG : ∀ g ∈ G, GeneralLinearGroup.inverseTranspose g ∈ G) (hX : X.IsSymm) (hY : Y.IsSymm)
    (h : G.dynamicParabolic X ≤ G.dynamicParabolic Y) (hZ : Z ∈ G.linearLieAlgebra)
    (hZX : Commute Z X) : Commute Z Y := by
  refine (TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ ?_).symm
  rw [← TauCeti.expUnit_coe]
  exact (mem_dynamicLevi.1 (dynamicLevi_le_of_dynamicParabolic_le hG hX hY h
    (expUnit_smul_mem_dynamicLevi_of_commute hZ hZX t))).2.symm

/-- **Eigenvectors of `ad X` in the Lie algebra of the dynamic parabolic subgroup**: a nonzero `Z`
in the Lie algebra of `G` with `X * Z - Z * X = c • Z` lies in the Lie algebra of
`G.dynamicParabolic X` if and only if `c ≥ 0`. -/
theorem mem_linearLieAlgebra_dynamicParabolic_iff_of_commutator_eq_smul
    (hZ : Z ∈ G.linearLieAlgebra) (hZ0 : Z ≠ 0) {c : ℝ} (h : X * Z - Z * X = c • Z) :
    Z ∈ (G.dynamicParabolic X).linearLieAlgebra ↔ 0 ≤ c := by
  constructor
  · intro hZQ
    by_contra! hc
    -- For `c < 0`, every `exp (t Z)` lies in the intersection `1` with the group `N` of `-X`.
    have h1 : (-X) * Z - Z * (-X) = (-c) • Z := by rw [neg_smul, ← h, neg_mul, mul_neg]; abel
    have h2 (t : ℝ) : TauCeti.expUnit (t • Z) = 1 := by
      rw [← mem_bot, ← dynamicParabolic_inf_dynamicUnipotent_neg G X]
      exact mem_inf.2 ⟨mem_linearLieAlgebra_iff.1 hZQ t,
        expUnit_smul_mem_dynamicUnipotent hZ (neg_pos.2 hc) h1 t⟩
    have h3 : Commute X Z := TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ by
      rw [← TauCeti.expUnit_coe, h2, Units.val_one]
      exact Commute.one_right X
    rw [h3.eq, sub_self, eq_comm, smul_eq_zero] at h
    exact h.elim hc.ne hZ0
  · intro hc
    refine mem_linearLieAlgebra_iff.2 fun t ↦ ?_
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul, sub_eq_zero] at h
      exact dynamicLevi_le_dynamicParabolic G X
        (expUnit_smul_mem_dynamicLevi_of_commute hZ ((commute_iff_eq _ _).2 h.symm) t)
    · exact dynamicUnipotent_le_dynamicParabolic G X (expUnit_smul_mem_dynamicUnipotent hZ hc h t)

/-- **The dynamic unipotent subgroup is the exponential of its Lie algebra.** Let `G` be a closed
subgroup of `GL m ℝ` normalized by `exp (t X)` for every real `t`, for instance one containing
them. Then `G.dynamicUnipotent X` is the set of the `exp Z` with `Z` in its Lie algebra. In
particular it is connected, whether or not `G` is. -/
theorem mem_dynamicUnipotent_iff_exists_expUnit (hG : IsClosed (G : Set (GL m ℝ)))
    (hX : X ∈ (normalizer (G : Set (GL m ℝ))).linearLieAlgebra) :
    u ∈ G.dynamicUnipotent X ↔
      ∃ Z ∈ (G.dynamicUnipotent X).linearLieAlgebra, TauCeti.expUnit Z = u := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hXt (t : ℝ) : TauCeti.expUnit ((-t) • X) ∈ normalizer (G : Set (GL m ℝ)) :=
      mem_linearLieAlgebra_iff.1 hX (-t)
    let c (t : ℝ) : G := ⟨TauCeti.expUnit ((-t) • X) * u * (TauCeti.expUnit ((-t) • X))⁻¹,
      (mem_normalizer_iff.1 (hXt t) u).1 (mem_dynamicUnipotent.1 hu).1⟩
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
    rw [hc, NormedSpace.log_units_conj] at ht hte
    have hlog : NormedSpace.log (u : Matrix m m ℝ) ∈ G.linearLieAlgebra := by
      rwa [← toConjAct_smul_mem_linearLieAlgebra_iff (hXt t), ConjAct.units_smul_def,
        ConjAct.ofConjAct_toConjAct]
    refine ⟨_, mem_linearLieAlgebra_dynamicUnipotent_iff.2 ⟨hlog, tendsto_conj_log hu⟩, ?_⟩
    refine Units.ext ?_
    rw [← TauCeti.expUnit_coe, TauCeti.expUnit_units_conj, Units.val_mul, Units.val_mul] at hte
    exact (Units.mul_left_inj _).1 ((Units.mul_right_inj _).1 (by simpa only [mul_assoc] using hte))
  · rintro ⟨Z, hZ, rfl⟩
    simpa using mem_linearLieAlgebra_iff.1 hZ 1

end Subgroup
