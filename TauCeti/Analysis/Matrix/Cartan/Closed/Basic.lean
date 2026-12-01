/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Group.Submonoid.Units
public import TauCeti.Algebra.Star.Unitary.Basic
public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Exponential.Mostow
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The Cartan decomposition of a closed matrix group stable under conjugate transpose

Let `H` be a closed subgroup of `GL(n, 𝕜)`, for `𝕜 = ℝ` or `ℂ`, that is stable under the
conjugate transpose `g ↦ gᴴ` (the transpose when `𝕜 = ℝ`) and has finitely many connected
components. Then the polar factors of each `g ∈ H` lie in `H`: writing `g = k * exp X` with `k`
unitary and `X` Hermitian, both `k` and the whole line `t ↦ exp (t X)` lie in `H`. Consequently
`(k, X) ↦ k * exp X` is a homeomorphism from the product of `K_H = H ∩ U(n)` and the Hermitian
part `𝔭_H` of the Lie algebra of `H` onto `H`, and `K_H` is a maximal compact subgroup of `H`.
This is the global Cartan decomposition `H = K_H exp 𝔭_H` of a matrix group stable under the
Cartan involution `g ↦ (gᴴ)⁻¹`.

The point is the line through a positive element. If `p = exp X ∈ H` with `X` Hermitian, the
identity component `H₀` contains some power `p ^ m`, so it suffices to treat a connected `H`. Let
`𝔥` be the Lie algebra `{Y | ∀ t, exp (t Y) ∈ H}` of the closed subgroup `H`, a real Lie
subalgebra stable under `Y ↦ Yᴴ`.

* Conjugation by `p` preserves `𝔥`, hence so does the commutator with `X`, by Mostow's lemma
  `Matrix.IsHermitian.commutator_mem_of_exp_mul_mul_exp_neg_mem`.
* Split `X = X₁ + Z` orthogonally for the real inner product `re (trace (A * Bᴴ))`, with
  `X₁ ∈ 𝔥` and `Z ⊥ 𝔥` both Hermitian. The commutator of `Z` with `Y ∈ 𝔥` lies in `𝔥` and is
  orthogonal to `𝔥`, so `Z` commutes with `𝔥`; in particular `exp Z = exp (-X₁) * p ∈ H`.
* Let `P_c = cfc ({c}.indicator 1) Z` be the spectral projections of `Z`. On the centralizer of
  `Z` the function `Λ g = ∑ c, c * log ‖det (P_c * g + 1 - P_c)‖` is a continuous homomorphism to
  `ℝ`, and
  `Λ (exp (t Y)) = t * re (trace (Z * Y))` for `Y` commuting with `Z`. It vanishes on the
  exponential lines of `𝔥`, so its kernel, a closed subgroup whose Lie algebra contains `𝔥`,
  contains the connected group `H` (`TauCeti.Lie.le_of_lieSubalgebraOfSubgroup_le`). Hence
  `0 = Λ (exp Z) = re (trace (Z * Z))`, so `Z = 0` and `X = X₁ ∈ 𝔥`.

The finiteness of the component group is needed: the powers of `diag (2, 1/2)` form a closed
subgroup of `GL(2, ℝ)` stable under transpose, which contains no other point of the line
`diag (2 ^ t, 2 ^ (-t))`.

## Main results

* `Subgroup.exists_mem_coe_eq_exp_smul_of_isClosed`: the line through a positive element `exp X` of
  `H` lies in `H`; `Subgroup.exists_mem_coe_eq_exp_smul_of_pow_mem_connectedComponentOfOne` needs
  only a positive power of `exp X` in the identity component instead of finitely many components.
* `Subgroup.toUnits_polarUnitary_mem_of_isClosed`,
  `Subgroup.inv_toUnits_polarUnitary_mul_mem_of_isClosed` and
  `Subgroup.mul_inv_toUnits_polarUnitary_mem_of_isClosed`: the unitary and positive polar factors
  of an element of `H` lie in `H`.
* `Subgroup.expUnit_smul_mem_of_isClosed`: the same line statement in the form of the hypothesis
  of `Subgroup.cartanHomeomorph`.
* `Subgroup.forall_exists_mem_coe_eq_exp_smul_iff_mem_linearLieSubalgebra`: the Hermitian `X`
  whose exponential line lies in `H` are the Hermitian elements of the Lie algebra
  `Subgroup.linearLieSubalgebra H`.
* `Subgroup.hermitianLieSubmodule`: the Hermitian part `𝔭_H` of the Lie algebra of `H`, a real
  subspace of the matrices, with `Subgroup.mem_hermitianLieSubmodule_iff` describing it for closed
  `H` as the Hermitian `X` with `exp (t X) ∈ H` for every real `t`.
* `Subgroup.cartanHomeomorphOfIsClosed`: the homeomorphism `K_H × 𝔭_H ≃ₜ H`,
  `(k, X) ↦ k * exp X`, with `val_cartanHomeomorphOfIsClosed_apply`.
* `Subgroup.existsUnique_unitary_mul_exp_of_isClosed`: every `g ∈ H` is uniquely `k * exp X` with
  `k ∈ K_H` and `X ∈ 𝔭_H`.
* `Subgroup.connectedSpace_iff_connectedSpace_unitaryPart`: `H` is connected exactly when `K_H` is.
* `Subgroup.maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed`: `K_H`, as the subgroup
  `(unitarySubgroup (GL n 𝕜)).subgroupOf H` of `H`, is a maximal compact subgroup of `H`; it has the
  same image in `GL n 𝕜` as `Subgroup.unitaryPart H`
  (`Subgroup.map_subtype_unitarySubgroup_subgroupOf`).
* `Matrix.GeneralLinearGroup.centralizerSpectralChar`: the continuous character on the units of
  the centralizer of a Hermitian matrix `Z` whose value at `exp M` (for `M` commuting with `Z`)
  is `Multiplicative.ofAdd (Re tr(Z * M))`.
* `Subgroup.IsSelfAdjointLinearGroup`: closed subgroup of `GL n 𝕜` stable under `star` with
  finitely many connected components, characterized over `ℝ` via the transpose by
  `Subgroup.isSelfAdjointLinearGroup_iff_transpose`.
* `Subgroup.subgroupOfCartanHomeomorphOfIsClosed`: the Cartan decomposition `K_H × 𝔭_H ≃ₜ H` with
  its compact factor `K_H` the subgroup `(unitarySubgroup (GL n 𝕜)).subgroupOf H` of `H`, and
  `Subgroup.restrictStarInv_mul_subgroupOfCartanHomeomorphOfIsClosed`: the Cartan involution
  `h ↦ (hᴴ)⁻¹` of `H` sends `k * exp X` to `k * (exp X)⁻¹`.

## References

* G. D. Mostow, *Self-adjoint groups*, Annals of Mathematics (2) 62 (1955), 44–55.
* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I, Section 17, and Chapter VII, Section 2.
-/

public section

noncomputable section

open scoped MatrixOrder

open NormedSpace

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]


/-! In the rest of the file, `Matrix n n 𝕜` carries the `ℓ²` operator norm, a complete normed
`ℝ`-algebra, so that its group of units has the Lie group structure and exponential of
`TauCeti.expUnit`. -/

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### A character of the centralizer of a Hermitian matrix -/

section Character

variable {Z : Matrix n n 𝕜} (hZ : Z.IsHermitian)

/-- A matrix commuting with `Z` commutes with its spectral projections. -/
private theorem commute_cfc_indicator {g : Matrix n n 𝕜} (hg : Commute g Z) (c : ℝ) :
    Commute g (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z) :=
  (Commute.cfc_real hg.symm _).symm

omit hZ in
private theorem isIdempotentElem_cfc_indicator (c : ℝ) :
    IsIdempotentElem (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z) :=
  (TauCeti.isStarProjection_cfc_indicator Z {c}).isIdempotentElem

omit hZ in
/-- The character `Λ g = ∑ c, c * log ‖det (P_c * g + 1 - P_c)‖` of the centralizer of `Z`, where
`P_c = cfc ({c}.indicator 1) Z` are the spectral projections of `Z`. -/
private def charFun (g : Matrix n n 𝕜) : ℝ :=
  ∑ c ∈ Finset.univ.image hZ.eigenvalues,
    c * Real.log ‖(cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * g + 1 -
      cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z).det‖

private theorem det_cfc_indicator_mul_ne_zero {g : GL n 𝕜} (hg : Commute (g : Matrix n n 𝕜) Z)
    (c : ℝ) :
    (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * g + 1 -
      cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z).det ≠ 0 :=
  (isUnit_det_mul_add_one_sub (isIdempotentElem_cfc_indicator (Z := Z) c) g.isUnit
    (commute_cfc_indicator hg c).symm).ne_zero

private theorem charFun_mul {g h : GL n 𝕜} (hg : Commute (g : Matrix n n 𝕜) Z)
    (hh : Commute (h : Matrix n n 𝕜) Z) :
    charFun hZ ((g : Matrix n n 𝕜) * h) = charFun hZ g + charFun hZ h := by
  simp only [charFun, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← (isIdempotentElem_cfc_indicator c).mul_add_one_sub_mul_mul_add_one_sub
      (commute_cfc_indicator hg c).symm, det_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 (det_cfc_indicator_mul_ne_zero hg c))
      (norm_ne_zero_iff.2 (det_cfc_indicator_mul_ne_zero hh c))]

private theorem charFun_exp {M : Matrix n n 𝕜} (hM : Commute M Z) :
    charFun hZ (NormedSpace.exp M) = RCLike.re (Z * M).trace := by
  have h (c : ℝ) : cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * NormedSpace.exp M + 1 -
      cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z =
      NormedSpace.exp (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * M) :=
    ((isIdempotentElem_cfc_indicator c).exp_mul (commute_cfc_indicator hM c).symm).symm
  simp only [charFun, h, det_exp, RCLike.norm_exp, Real.log_exp]
  conv_rhs => rw [← hZ.sum_smul_cfc_indicator]
  simp only [Finset.sum_mul, trace_sum, map_sum, smul_mul_assoc, trace_smul, RCLike.smul_re]

/-- The character `charFun` vanishes at the identity. -/
private theorem charFun_one : charFun hZ 1 = 0 := by
  simp only [charFun, Matrix.mul_one, add_sub_cancel_left, det_one, norm_one, Real.log_one,
    mul_zero, Finset.sum_const_zero]

private theorem continuousOn_charFun :
    ContinuousOn (fun g : GL n 𝕜 ↦ charFun hZ g) {g : GL n 𝕜 | Commute (g : Matrix n n 𝕜) Z} := by
  simp only [charFun]
  refine continuousOn_finsetSum _ fun c _ ↦ ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.log ?_ fun g hg ↦
    norm_ne_zero_iff.2 (det_cfc_indicator_mul_ne_zero hg c)
  exact (((continuous_const.mul Units.continuous_val).add continuous_const).sub
    continuous_const).matrix_det.norm.continuousOn

/-- The continuous character `g ↦ ∏ c, ‖det (P_c * g + 1 - P_c)‖ ^ c` (packaged into
`Multiplicative ℝ` via `log`) on the units of the centralizer of a Hermitian matrix `Z`, where
`P_c` are the spectral projections of `Z`. At `exp M` (for `M` commuting with `Z`) it evaluates
to `Multiplicative.ofAdd (Re tr(Z * M))`. -/
def centralizerSpectralChar :
    ContinuousMonoidHom (Submonoid.centralizer {Z}).units (Multiplicative ℝ) where
  toFun g := Multiplicative.ofAdd (charFun hZ (g : GL n 𝕜))
  map_one' := by rw [OneMemClass.coe_one, Units.val_one, charFun_one, ofAdd_zero]
  map_mul' g h := by
    rw [← ofAdd_add, ← charFun_mul hZ (Submonoid.mem_units_centralizer_singleton_iff.1 g.property)
      (Submonoid.mem_units_centralizer_singleton_iff.1 h.property), Subgroup.coe_mul, Units.val_mul]
  continuous_toFun := continuous_ofAdd.comp <|
    (continuousOn_charFun hZ).comp_continuous continuous_subtypeVal fun g ↦
      Submonoid.mem_units_centralizer_singleton_iff.1 g.property

/-- Evaluating `centralizerSpectralChar` at `expUnit M` (for `M` commuting with `Z`) recovers
`Re tr(Z * M)`. -/
@[simp]
theorem toAdd_centralizerSpectralChar_expUnit {M : Matrix n n 𝕜} (hM : Commute M Z) :
    Multiplicative.toAdd (centralizerSpectralChar hZ
      ⟨TauCeti.expUnit M, Submonoid.mem_units_centralizer_singleton_iff.2
        (by rw [TauCeti.expUnit_coe]; exact hM.exp_left)⟩) =
      RCLike.re (Z * M).trace := by
  simp only [centralizerSpectralChar, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, toAdd_ofAdd, TauCeti.expUnit_coe]
  exact charFun_exp hZ hM

/-- The kernel of the character `charFun` on the centralizer of `Z`, as a subgroup of
`GL n 𝕜`. -/
private def charSubgroup : Subgroup (GL n 𝕜) :=
  (centralizerSpectralChar hZ).toMonoidHom.ker.map (Submonoid.centralizer {Z}).units.subtype

private theorem mem_charSubgroup {g : GL n 𝕜} :
    g ∈ charSubgroup hZ ↔ Commute (g : Matrix n n 𝕜) Z ∧ charFun hZ g = 0 := by
  simp only [charSubgroup, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  refine ⟨?_, fun h ↦ ⟨⟨g, Submonoid.mem_units_centralizer_singleton_iff.2 h.1⟩, ?_, rfl⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Submonoid.mem_units_centralizer_singleton_iff.1 x.property, ?_⟩
    simpa [centralizerSpectralChar] using hx
  · simpa [centralizerSpectralChar] using h.2

private theorem isClosed_charSubgroup : IsClosed (charSubgroup hZ : Set (GL n 𝕜)) := by
  -- Commuting with `Z` is the preimage of the centralizer of `{Z}`, which is closed.
  have hC : IsClosed {g : GL n 𝕜 | Commute (g : Matrix n n 𝕜) Z} := by
    convert (Set.isClosed_centralizer {Z}).preimage Units.continuous_val using 1
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  have hset : (charSubgroup hZ : Set (GL n 𝕜)) =
      {g : GL n 𝕜 | Commute (g : Matrix n n 𝕜) Z} ∩ (fun g : GL n 𝕜 ↦ charFun hZ g) ⁻¹' {0} :=
    Set.ext fun _ ↦ mem_charSubgroup hZ
  rw [hset]
  exact (continuousOn_charFun hZ).preimage_isClosed_of_isClosed hC isClosed_singleton

end Character

/-! ### The Lie algebra of a closed subgroup in matrix coordinates -/

section LieAlgebra

variable {H : Subgroup (GL n 𝕜)}

/-- The Lie algebra of a subgroup is closed under the commutator. -/
private theorem commutator_mem_lieAlg {Y W : Matrix n n 𝕜}
    (hY : Y ∈ H.linearLieSubalgebra) (hW : W ∈ H.linearLieSubalgebra) :
    Y * W - W * Y ∈ H.linearLieSubalgebra := by
  simpa only [Ring.lie_def] using H.linearLieSubalgebra.lie_mem hY hW

end LieAlgebra

/-! ### The line through a positive element -/

section Line

variable {H : Subgroup (GL n 𝕜)}

/-- **The character argument.** Let `H` be a closed connected subgroup and `Z` a Hermitian matrix
commuting with the Lie algebra of `H` and orthogonal to it. If `exp Z ∈ H` then `Z = 0`. -/
private theorem eq_zero_of_expUnit_mem (hH : IsClosed (H : Set (GL n 𝕜)))
    (hconn : IsPreconnected (H : Set (GL n 𝕜))) {Z : Matrix n n 𝕜} (hZ : Z.IsHermitian)
    (hcomm : ∀ Y ∈ H.linearLieSubalgebra, Commute Y Z)
    (horth : ∀ Y ∈ H.linearLieSubalgebra, RCLike.re (Z * Y).trace = 0)
    (hZH : TauCeti.expUnit Z ∈ H) : Z = 0 := by
  have hle : H ≤ charSubgroup hZ :=
    Subgroup.le_of_linearLieSubalgebra_le hH hconn (isClosed_charSubgroup hZ) fun Y hY ↦
      (Subgroup.mem_linearLieSubalgebra_iff (isClosed_charSubgroup hZ)).2 <|
        Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦
        (mem_charSubgroup hZ).2
          ⟨by rw [TauCeti.expUnit_coe]; exact ((hcomm Y hY).smul_left t).exp_left, by
            rw [TauCeti.expUnit_coe, charFun_exp hZ ((hcomm Y hY).smul_left t), mul_smul_comm,
              trace_smul, RCLike.smul_re, horth Y hY, mul_zero]⟩
  have h := ((mem_charSubgroup hZ).1 (hle hZH)).2
  rw [TauCeti.expUnit_coe, charFun_exp hZ (Commute.refl Z)] at h
  refine re_trace_mul_conjTranspose_self_eq_zero_iff.1 ?_
  rwa [hZ.eq]

/-- **The line through a positive element of a closed connected group.** Let `H` be a closed
connected subgroup of `GL n 𝕜` stable under the conjugate transpose. If `exp X ∈ H` for a
Hermitian `X`, then `X` lies in the Lie algebra of `H`. -/
private theorem mem_lieAlg_of_isPreconnected (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hconn : IsPreconnected (H : Set (GL n 𝕜)))
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) (hXH : TauCeti.expUnit X ∈ H) :
    X ∈ H.linearLieSubalgebra := by
  -- Mostow's lemma: the commutator with `X` preserves the Lie algebra.
  have hXcomm (Y : Matrix n n 𝕜) (hY : Y ∈ H.linearLieSubalgebra.toSubmodule) :
      X * Y - Y * X ∈ H.linearLieSubalgebra.toSubmodule := by
    refine hX.commutator_mem_of_exp_mul_mul_exp_neg_mem (fun Y hY ↦ ?_) hY
    have := H.conj_mem_linearLieSubalgebra hXH hY
    rwa [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, TauCeti.expUnit_coe] at this
  obtain ⟨X₁, hX₁, -, Z, hZ, rfl, horth⟩ :=
    hX.exists_add_orthogonal (V := H.linearLieSubalgebra.toSubmodule) fun _ ↦
      Subgroup.star_mem_linearLieSubalgebra hH hstar
  -- `Z` commutes with the Lie algebra: the commutator lies in it and is orthogonal to it.
  have hcomm (Y : Matrix n n 𝕜) (hY : Y ∈ H.linearLieSubalgebra) : Commute Y Z := by
    set A := Z * Y - Y * Z
    have hA : A ∈ H.linearLieSubalgebra := by
      have :=
        H.linearLieSubalgebra.sub_mem (hXcomm Y hY) (commutator_mem_lieAlg hX₁ hY)
      convert this using 1
      simp only [A]
      noncomm_ring
    -- Cyclicity of the trace moves the commutator with `Y` from `Z` to `W`.
    have htr (W : Matrix n n 𝕜) : (A * W).trace = (Z * (Y * W - W * Y)).trace := by
      simp only [A, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm Y, Matrix.mul_assoc]
    have hAorth (W : Matrix n n 𝕜) (hW : W ∈ H.linearLieSubalgebra) :
        RCLike.re (A * W).trace = 0 := by
      rw [htr]
      exact horth _ (commutator_mem_lieAlg hY hW)
    have h0 := re_trace_mul_conjTranspose_self_eq_zero_iff.1
      (hAorth _ (Subgroup.star_mem_linearLieSubalgebra hH hstar hA))
    exact (sub_eq_zero.1 h0).symm
  -- Hence `exp Z = exp (-X₁) * exp X` lies in `H`, and the character argument gives `Z = 0`.
  have hZH : TauCeti.expUnit Z ∈ H := by
    have : TauCeti.expUnit Z = (TauCeti.expUnit X₁)⁻¹ * TauCeti.expUnit (X₁ + Z) := by
      rw [← TauCeti.expUnit_neg, ← TauCeti.expUnit_add_of_commute
        ((Commute.refl X₁).neg_left.add_right (hcomm X₁ hX₁).neg_left), neg_add_cancel_left]
    rw [this]
    have hX₁H := Subgroup.mem_linearLieAlgebra_iff.1 ((H.mem_linearLieSubalgebra_iff hH).1 hX₁) 1
    rw [one_smul] at hX₁H
    exact H.mul_mem (H.inv_mem hX₁H) hXH
  rw [eq_zero_of_expUnit_mem hH hconn hZ hcomm horth hZH, add_zero]
  exact hX₁

/-- **The line through a positive element.** Let `H` be a closed subgroup of `GL n 𝕜` stable
under the conjugate transpose. If `exp X ∈ H` for a Hermitian `X` and some positive power of
`exp X` lies in the identity component of `H`, then `X` lies in the Lie algebra of `H`. -/
private theorem mem_lieAlg_of_pow_mem (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    (hXH : TauCeti.expUnit X ∈ H)
    (hm : ∃ m : ℕ, 0 < m ∧
      (⟨TauCeti.expUnit X, hXH⟩ : H) ^ m ∈ Subgroup.connectedComponentOfOne H) :
    X ∈ H.linearLieSubalgebra := by
  -- Pass to the identity component, which is closed, connected and stable under `star`.
  set H₀ := H.ambientConnectedComponentOfOne
  have hstar₀ (g : GL n 𝕜) (hg : g ∈ H₀) : star g ∈ H₀ :=
    H.mapsTo_ambientConnectedComponentOfOne continuous_star (fun g hg ↦ hstar g hg) (star_one _)
      hg
  obtain ⟨m, hm, hmem⟩ := hm
  -- `exp (m X) = (exp X) ^ m` lies in the identity component.
  have hpow : TauCeti.expUnit ((m : ℝ) • X) ∈ H₀ := by
    rw [TauCeti.expUnit_natCast_smul]
    exact Subgroup.mem_ambientConnectedComponentOfOne.2 ⟨_, hmem, rfl⟩
  have hmX : ((m : ℝ) • X).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hX.eq]
  have h :=
    (Subgroup.mem_linearLieSubalgebra_iff (H.isClosed_ambientConnectedComponentOfOne hH)).1
    (mem_lieAlg_of_isPreconnected (H.isClosed_ambientConnectedComponentOfOne hH) hstar₀
      H.isPreconnected_ambientConnectedComponentOfOne hmX hpow)
  refine (H.mem_linearLieSubalgebra_iff hH).2 <| Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦ ?_
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have := H.ambientConnectedComponentOfOne_le (Subgroup.mem_linearLieAlgebra_iff.1 h (t / m))
  rwa [smul_smul, div_mul_cancel₀ t hm'] at this

end Line

end Matrix.GeneralLinearGroup

/-! ### The Cartan decomposition -/

namespace Subgroup

open Matrix Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {H : Subgroup (GL n 𝕜)}

/-- A unit whose matrix is `exp x` is the unit exponential of `x`. -/
private theorem eq_expUnit_of_coe_eq {x : Matrix n n 𝕜} {g : GL n 𝕜}
    (hgx : (g : Matrix n n 𝕜) = NormedSpace.exp x) : g = TauCeti.expUnit x :=
  Units.ext (by rw [TauCeti.expUnit_coe, hgx])

/-- **The line through a positive element.** Let `H` be a closed subgroup of `GL n 𝕜`, for
`𝕜 = ℝ` or `ℂ`, stable under the conjugate transpose. If `H` contains `g = exp X` for a Hermitian
matrix `X`, and some positive power of `g` lies in the identity component of `H`, then `H`
contains `exp (t X)` for every real `t`. -/
theorem exists_mem_coe_eq_exp_smul_of_pow_mem_connectedComponentOfOne
    (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H) {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) {g : GL n 𝕜} (hg : g ∈ H) (hgX : (g : Matrix n n 𝕜) = NormedSpace.exp X)
    (hm : ∃ m : ℕ, 0 < m ∧ (⟨g, hg⟩ : H) ^ m ∈ Subgroup.connectedComponentOfOne H) (t : ℝ) :
    ∃ h ∈ H, (h : Matrix n n 𝕜) = NormedSpace.exp (t • X) := by
  obtain rfl := eq_expUnit_of_coe_eq hgX
  exact H.mem_linearLieAlgebra_iff_forall_exp.1
    ((H.mem_linearLieSubalgebra_iff hH).1 (mem_lieAlg_of_pow_mem hH hstar hX hg hm)) t

/-- **The line through a positive element.** Let `H` be a closed subgroup of `GL n 𝕜`, for
`𝕜 = ℝ` or `ℂ`, stable under the conjugate transpose and with finitely many connected components.
If `H` contains `exp X` for a Hermitian matrix `X`, then it contains `exp (t X)` for every real
`t`. -/
theorem exists_mem_coe_eq_exp_smul_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) {g : GL n 𝕜} (hg : g ∈ H) (hgX : (g : Matrix n n 𝕜) = NormedSpace.exp X)
    (t : ℝ) : ∃ h ∈ H, (h : Matrix n n 𝕜) = NormedSpace.exp (t • X) :=
  haveI := hfin
  exists_mem_coe_eq_exp_smul_of_pow_mem_connectedComponentOfOne hH hstar hX hg hgX
    (TauCeti.exists_pow_mem_connectedComponentOfOne _) t

/-- The exponential-line condition of the domain of `Subgroup.cartanHomeomorphOfIsClosed`, written
through the matrix exponential, is membership in the Lie algebra
`Subgroup.linearLieSubalgebra H` of a closed subgroup `H` of `GL n 𝕜`, for the
`ℓ²` operator norm on matrices. -/
theorem forall_exists_mem_coe_eq_exp_smul_iff_mem_linearLieSubalgebra
    (hH : IsClosed (H : Set (GL n 𝕜))) (X : Matrix n n 𝕜) :
    (∀ t : ℝ, ∃ h ∈ H, (h : Matrix n n 𝕜) = NormedSpace.exp (t • X)) ↔
      X ∈ H.linearLieSubalgebra := by
  rw [H.mem_linearLieSubalgebra_iff hH, mem_linearLieAlgebra_iff_forall_exp]

variable (H) in
/-- The Hermitian part `𝔭_H` of the Lie algebra of a subgroup `H` of `GL n 𝕜`: the Hermitian
matrices of `Subgroup.linearLieSubalgebra H`. For a closed `H` these are the Hermitian matrices
whose exponential line lies in `H` (`Subgroup.mem_hermitianLieSubmodule_iff`). -/
def hermitianLieSubmodule : Submodule ℝ (Matrix n n 𝕜) :=
  selfAdjoint.submodule ℝ (Matrix n n 𝕜) ⊓ H.linearLieSubalgebra.toSubmodule

/-- A matrix lies in `𝔭_H` exactly when it is Hermitian and lies in the Lie algebra of `H`. -/
@[simp]
theorem mem_hermitianLieSubmodule {X : Matrix n n 𝕜} :
    X ∈ H.hermitianLieSubmodule ↔ IsSelfAdjoint X ∧ X ∈ H.linearLieSubalgebra :=
  Iff.rfl

/-- For a closed subgroup `H` of `GL n 𝕜`, a matrix lies in the Hermitian part `𝔭_H` of the Lie
algebra of `H` exactly when it is Hermitian and its whole exponential line lies in `H`. -/
theorem mem_hermitianLieSubmodule_iff (hH : IsClosed (H : Set (GL n 𝕜))) {X : Matrix n n 𝕜} :
    X ∈ H.hermitianLieSubmodule ↔
      X.IsHermitian ∧ ∀ t : ℝ, ∃ h ∈ H, (h : Matrix n n 𝕜) = NormedSpace.exp (t • X) := by
  rw [mem_hermitianLieSubmodule, forall_exists_mem_coe_eq_exp_smul_iff_mem_linearLieSubalgebra hH,
    ← Matrix.isHermitian_iff_isSelfAdjoint]

/-- For a closed subgroup `H` of `GL n 𝕜`, a matrix lies in the Hermitian part `𝔭_H` of the Lie
algebra of `H` exactly when it is Hermitian and the unit exponentials of its real multiples lie in
`H`. -/
theorem mem_hermitianLieSubmodule_iff_forall_expUnit_mem (hH : IsClosed (H : Set (GL n 𝕜)))
    {X : Matrix n n 𝕜} :
    X ∈ H.hermitianLieSubmodule ↔ X.IsHermitian ∧ ∀ t : ℝ, TauCeti.expUnit (t • X) ∈ H := by
  rw [mem_hermitianLieSubmodule, H.mem_linearLieSubalgebra_iff hH, mem_linearLieAlgebra_iff,
    ← Matrix.isHermitian_iff_isSelfAdjoint]

/-- The Hermitian part of the Lie algebra of the whole group `GL n 𝕜` is the space of all
Hermitian matrices. -/
@[simp]
theorem hermitianLieSubmodule_top :
    (⊤ : Subgroup (GL n 𝕜)).hermitianLieSubmodule = selfAdjoint.submodule ℝ (Matrix n n 𝕜) :=
  le_antisymm (fun _ hX ↦ (mem_hermitianLieSubmodule.1 hX).1) fun X hX ↦
    (mem_hermitianLieSubmodule_iff isClosed_univ).2 ⟨Matrix.isHermitian_iff_isSelfAdjoint.2 hX,
      fun t ↦ ⟨TauCeti.expUnit (t • X), mem_top _, TauCeti.expUnit_coe _⟩⟩

/-- For a closed subgroup `H` of `GL n 𝕜` stable under the conjugate transpose and with finitely
many connected components, the line through a Hermitian `x` with `exp x ∈ H` lies in `H`: the line
hypothesis of `Subgroup.cartanHomeomorph`. -/
theorem expUnit_smul_mem_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (x : Matrix n n 𝕜)
    (hx : IsSelfAdjoint x) (hxH : TauCeti.expUnit x ∈ H) (t : ℝ) :
    TauCeti.expUnit (t • x) ∈ H :=
  mem_linearLieAlgebra_iff.1 (mem_linearLieAlgebra_iff_forall_exp.2
    (exists_mem_coe_eq_exp_smul_of_isClosed hH hstar hfin hx.isHermitian hxH
      (TauCeti.expUnit_coe x))) t

/-- The domain `K_H × 𝔭_H` of `Subgroup.cartanHomeomorphOfIsClosed`, with `K_H` the unitary part
of `H` and `𝔭_H` the Hermitian part of its Lie algebra, is the domain of
`Subgroup.cartanHomeomorph`, written through subtypes and the unit exponential. The identification
keeps the values of both factors. -/
private def cartanDomainHomeomorph (hH : IsClosed (H : Set (GL n 𝕜))) :
    H.unitaryPart × H.hermitianLieSubmodule ≃ₜ
      {k : unitaryGroup n 𝕜 // Unitary.toUnits k ∈ H} ×
        {x : selfAdjoint (Matrix n n 𝕜) // ∀ t : ℝ, TauCeti.expUnit (t • (x : Matrix n n 𝕜)) ∈ H} :=
  ((Homeomorph.refl _).subtype fun _ ↦ by simp).prodCongr
    { toFun X := ⟨⟨X, (mem_hermitianLieSubmodule.1 X.property).1⟩,
        mem_linearLieAlgebra_iff.1
          ((H.mem_linearLieSubalgebra_iff hH).1 (mem_hermitianLieSubmodule.1 X.property).2)⟩
      invFun x := ⟨x, mem_hermitianLieSubmodule.2 ⟨x.val.property,
        (H.mem_linearLieSubalgebra_iff hH).2 (mem_linearLieAlgebra_iff.2 x.property)⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }

/-- `cartanDomainHomeomorph` keeps the value of the unitary factor. -/
@[simp]
private theorem coe_cartanDomainHomeomorph_apply_fst (hH : IsClosed (H : Set (GL n 𝕜)))
    (p : H.unitaryPart × H.hermitianLieSubmodule) :
    ((cartanDomainHomeomorph hH p).1 : unitaryGroup n 𝕜) = p.1 := by
  simp [cartanDomainHomeomorph]

/-- `cartanDomainHomeomorph` keeps the value of the Hermitian factor. -/
@[simp]
private theorem coe_cartanDomainHomeomorph_apply_snd (hH : IsClosed (H : Set (GL n 𝕜)))
    (p : H.unitaryPart × H.hermitianLieSubmodule) :
    (((cartanDomainHomeomorph hH p).2 : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) = p.2 :=
  rfl

/-- The inverse of `cartanDomainHomeomorph` keeps the value of the unitary factor. -/
@[simp]
private theorem coe_cartanDomainHomeomorph_symm_apply_fst (hH : IsClosed (H : Set (GL n 𝕜)))
    (q : {k : unitaryGroup n 𝕜 // Unitary.toUnits k ∈ H} ×
      {x : selfAdjoint (Matrix n n 𝕜) // ∀ t : ℝ, TauCeti.expUnit (t • (x : Matrix n n 𝕜)) ∈ H}) :
    (((cartanDomainHomeomorph hH).symm q).1 : unitaryGroup n 𝕜) = q.1 := by
  simp [cartanDomainHomeomorph]

/-- The inverse of `cartanDomainHomeomorph` keeps the value of the Hermitian factor. -/
@[simp]
private theorem coe_cartanDomainHomeomorph_symm_apply_snd (hH : IsClosed (H : Set (GL n 𝕜)))
    (q : {k : unitaryGroup n 𝕜 // Unitary.toUnits k ∈ H} ×
      {x : selfAdjoint (Matrix n n 𝕜) // ∀ t : ℝ, TauCeti.expUnit (t • (x : Matrix n n 𝕜)) ∈ H}) :
    (((cartanDomainHomeomorph hH).symm q).2 : Matrix n n 𝕜) =
      ((q.2 : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) :=
  rfl

variable (H) in
/-- **The Cartan decomposition of a closed matrix group stable under the conjugate transpose.**
Let `H` be a closed subgroup of `GL n 𝕜`, for `𝕜 = ℝ` or `ℂ`, stable under the conjugate transpose
and with finitely many connected components. Then `(k, X) ↦ k * exp X` is a homeomorphism from the
product of the unitary part `K_H` of `H` (its orthogonal elements when `𝕜 = ℝ`), a subgroup of the
unitary group, and the Hermitian part `𝔭_H` of the Lie algebra of `H`, a real subspace of the
matrices, onto `H`.

It is `Subgroup.cartanHomeomorph`, whose line hypothesis is
`Subgroup.exists_mem_coe_eq_exp_smul_of_isClosed`. Neither factor depends on a choice of norm on
matrices: `𝔭_H` is the space of Hermitian `X` with `exp (t X) ∈ H` for all real `t`
(`Subgroup.mem_hermitianLieSubmodule_iff`). -/
def cartanHomeomorphOfIsClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    H.unitaryPart × H.hermitianLieSubmodule ≃ₜ H :=
  (cartanDomainHomeomorph hH).trans
    (H.cartanHomeomorph hstar (expUnit_smul_mem_of_isClosed hH hstar hfin))

/-- The Cartan decomposition of `H` sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem val_cartanHomeomorphOfIsClosed_apply (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    (p : H.unitaryPart × H.hermitianLieSubmodule) :
    ((H.cartanHomeomorphOfIsClosed hH hstar hfin p : GL n 𝕜) : Matrix n n 𝕜) =
      ((p.1 : unitaryGroup n 𝕜) : Matrix n n 𝕜) *
        NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  simp [cartanHomeomorphOfIsClosed]

/-- The unitary factor of the Cartan decomposition of `g ∈ H` is the polar unitary factor of
`g`. -/
@[simp]
theorem coe_cartanHomeomorphOfIsClosed_symm_apply_fst (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (g : H) :
    (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).1 : unitaryGroup n 𝕜) =
      (g : GL n 𝕜).polarUnitary := by
  simp [cartanHomeomorphOfIsClosed]

/-- The Hermitian factor of the Cartan decomposition of `g ∈ H` is the logarithm of `√(gᴴ g)`. -/
@[simp]
theorem coe_cartanHomeomorphOfIsClosed_symm_apply_snd (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (g : H) :
    (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜) =
      cfc Real.log (CFC.sqrt (star ((g : GL n 𝕜) : Matrix n n 𝕜) * (g : GL n 𝕜))) := by
  simp [cartanHomeomorphOfIsClosed, CFC.log]

/-- **The global Cartan decomposition** `H = K_H exp 𝔭_H` of a closed subgroup `H` of `GL n 𝕜`
stable under the conjugate transpose, with finitely many connected components: every `g ∈ H`
factors uniquely as `k * exp X` with `k` in the unitary part `K_H` of `H` and `X` in the Hermitian
part `𝔭_H` of its Lie algebra. -/
theorem existsUnique_unitary_mul_exp_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {g : GL n 𝕜}
    (hg : g ∈ H) :
    ∃! p : H.unitaryPart × H.hermitianLieSubmodule,
      (g : Matrix n n 𝕜) =
        ((p.1 : unitaryGroup n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  refine (existsUnique_congr fun p ↦ ?_).1
    ((H.cartanHomeomorphOfIsClosed hH hstar hfin).bijective.existsUnique ⟨g, hg⟩)
  rw [Subtype.ext_iff, Units.ext_iff, val_cartanHomeomorphOfIsClosed_apply, eq_comm]

/-- **`H` is connected exactly when its unitary part `K_H` is**: the Cartan decomposition
identifies `H` with `K_H × 𝔭_H`, and the vector space `𝔭_H` is connected. -/
theorem connectedSpace_iff_connectedSpace_unitaryPart (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    ConnectedSpace H ↔ ConnectedSpace H.unitaryPart := by
  let e := H.cartanHomeomorphOfIsClosed hH hstar hfin
  constructor
  · intro _
    exact (Prod.fst_surjective.comp e.symm.surjective).connectedSpace
      (continuous_fst.comp e.symm.continuous)
  · intro _
    have : ConnectedSpace H.hermitianLieSubmodule :=
      connectedSpace_iff_univ.2 (convex_univ.isConnected Set.univ_nonempty)
    exact e.surjective.connectedSpace e.continuous

/-- The unitary polar factor of an element of a closed subgroup `H` of `GL n 𝕜` stable under the
conjugate transpose, with finitely many connected components, lies in `H`. -/
theorem toUnits_polarUnitary_mem_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {g : GL n 𝕜}
    (hg : g ∈ H) : Unitary.toUnits g.polarUnitary ∈ H := by
  have h := ((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm ⟨g, hg⟩).1.property
  rwa [mem_unitaryPart, coe_cartanHomeomorphOfIsClosed_symm_apply_fst] at h

/-- The positive polar factor `g u⁻¹` of an element `g = (g u⁻¹) u` of a closed subgroup `H` of
`GL n 𝕜` stable under the conjugate transpose, with finitely many connected components, lies in
`H`; its matrix is `√(g gᴴ)` (`Matrix.GeneralLinearGroup.coe_mul_inv_toUnits_polarUnitary`). -/
theorem mul_inv_toUnits_polarUnitary_mem_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {g : GL n 𝕜}
    (hg : g ∈ H) : g * (Unitary.toUnits g.polarUnitary)⁻¹ ∈ H :=
  H.mul_mem hg (H.inv_mem (toUnits_polarUnitary_mem_of_isClosed hH hstar hfin hg))

/-- The positive polar factor `u⁻¹ g` of an element `g = u (u⁻¹ g)` of a closed subgroup `H` of
`GL n 𝕜` stable under the conjugate transpose, with finitely many connected components, lies in
`H`. This is the factor `exp X` of the Cartan decomposition `g = u * exp X`; its matrix is
`√(gᴴ g)`. -/
theorem inv_toUnits_polarUnitary_mul_mem_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {g : GL n 𝕜}
    (hg : g ∈ H) : (Unitary.toUnits g.polarUnitary)⁻¹ * g ∈ H :=
  H.mul_mem (H.inv_mem (toUnits_polarUnitary_mem_of_isClosed hH hstar hfin hg)) hg

/-- **The unitary elements form a maximal compact subgroup** of a closed subgroup `H` of
`GL n 𝕜` stable under the conjugate transpose, with finitely many connected components. -/
theorem maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed
    (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) :
    Maximal (fun K : Subgroup H ↦ IsCompact (K : Set H))
      ((unitarySubgroup (GL n 𝕜)).subgroupOf H) :=
  maximal_isCompact_unitarySubgroup_subgroupOf
    (fun _ hg ↦ toUnits_polarUnitary_mem_of_isClosed hH hstar hfin hg) hH

/-! ### The Cartan decomposition with a subgroup of `H` as compact factor -/

section SubgroupOf

variable (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
  (hfin : Finite (ConnectedComponents H))

variable (H) in
/-- **The Cartan decomposition of a closed matrix group, with compact factor a subgroup of `H`.**
For `H` closed, stable under the conjugate transpose and with finitely many connected components,
`(k, X) ↦ k * exp X` is a homeomorphism from the product of the unitary elements
`K_H = (unitarySubgroup (GL n 𝕜)).subgroupOf H` of `H` and the Hermitian part `𝔭_H` of the Lie
algebra of `H` onto `H`. It is `Subgroup.cartanHomeomorphOfIsClosed` with `K_H` viewed in `H`. -/
def subgroupOfCartanHomeomorphOfIsClosed :
    (unitarySubgroup (GL n 𝕜)).subgroupOf H × H.hermitianLieSubmodule ≃ₜ H :=
  (H.unitarySubgroupSubgroupOfContinuousMulEquiv.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
    (H.cartanHomeomorphOfIsClosed hH hstar hfin)

/-- The Cartan decomposition of `H` sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem val_subgroupOfCartanHomeomorphOfIsClosed_apply
    (p : (unitarySubgroup (GL n 𝕜)).subgroupOf H × H.hermitianLieSubmodule) :
    ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin p : GL n 𝕜) : Matrix n n 𝕜) =
      (((p.1 : H) : GL n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  simp [subgroupOfCartanHomeomorphOfIsClosed]

/-- The unitary factor of the Cartan decomposition of `g ∈ H`, with compact factor a subgroup of
`H`, is the polar unitary factor of `g`. -/
@[simp]
theorem val_subgroupOfCartanHomeomorphOfIsClosed_symm_apply_fst (g : H) :
    ((((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin).symm g).1 : H) : GL n 𝕜) =
      Unitary.toUnits (g : GL n 𝕜).polarUnitary := by
  simp [subgroupOfCartanHomeomorphOfIsClosed, ContinuousMulEquiv.toHomeomorph_eq_coe]

/-- The Hermitian factor of the Cartan decomposition of `g ∈ H`, with compact factor a subgroup of
`H`, is the logarithm of `√(gᴴ g)`. -/
@[simp]
theorem coe_subgroupOfCartanHomeomorphOfIsClosed_symm_apply_snd (g : H) :
    (((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜) =
      cfc Real.log (CFC.sqrt (star ((g : GL n 𝕜) : Matrix n n 𝕜) * (g : GL n 𝕜))) := by
  simp [subgroupOfCartanHomeomorphOfIsClosed]

/-- The Cartan decomposition of `H` is `k` times its value at `(1, X)`. -/
theorem subgroupOfCartanHomeomorphOfIsClosed_apply_eq_mul
    (p : (unitarySubgroup (GL n 𝕜)).subgroupOf H × H.hermitianLieSubmodule) :
    H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin p =
      p.1 * H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, p.2) := by
  refine Subtype.ext (Units.ext ?_)
  simp

/-- The Cartan involution `h ↦ (hᴴ)⁻¹` of `H` sends `k * exp X` to `k * (exp X)⁻¹`. -/
theorem restrictStarInv_mul_subgroupOfCartanHomeomorphOfIsClosed
    (k : (unitarySubgroup (GL n 𝕜)).subgroupOf H) (X : H.hermitianLieSubmodule) :
    H.restrictStarInv hstar (k * H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X)) =
      k * (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X))⁻¹ := by
  have hk : H.restrictStarInv hstar k = k := (restrictStarInv_eq_self_iff hstar _).2 k.property
  have he : star ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X) : H) : GL n 𝕜) =
      (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X) : H) :=
    Units.ext <| by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.IsHermitian.exp (mem_hermitianLieSubmodule.1 X.property).1).eq
  rw [map_mul, hk]
  congr 1
  exact Subtype.ext (by rw [coe_restrictStarInv_apply, he, coe_inv])

end SubgroupOf

omit [RCLike 𝕜] [Fintype n] [DecidableEq n] in
/-- A **self-adjoint closed linear group**: a closed subgroup `H` of `GL n 𝕜` (for `𝕜 = ℝ` or
`ℂ`) that is stable under the conjugate transpose `g ↦ gᴴ` (`star`) and has finitely many
connected components. -/
@[mk_iff]
structure IsSelfAdjointLinearGroup (H : Subgroup (GL n 𝕜)) : Prop where
  isClosed : IsClosed (H : Set (GL n 𝕜))
  star_mem : ∀ g ∈ H, star g ∈ H
  finite_connectedComponents : Finite (ConnectedComponents H)

/-- Over `ℝ`, a subgroup of `GL n ℝ` is a self-adjoint closed linear group iff it is closed,
stable under matrix transpose, and has finitely many connected components. -/
theorem isSelfAdjointLinearGroup_iff_transpose {H : Subgroup (GL n ℝ)} :
    H.IsSelfAdjointLinearGroup ↔
      IsClosed (H : Set (GL n ℝ)) ∧
        (∀ g ∈ H, ∃ h ∈ H, (h : Matrix n n ℝ) = (g : Matrix n n ℝ)ᵀ) ∧
        Finite (ConnectedComponents H) := by
  rw [isSelfAdjointLinearGroup_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun g _ ↦ ?_
  constructor
  · intro hstar
    exact ⟨star g, hstar, by
      rw [Units.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩
  · rintro ⟨h, hh, hcoe⟩
    have hEq : star g = h := Units.ext <| by
      rw [Units.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hcoe]
    rwa [hEq]

end Subgroup
