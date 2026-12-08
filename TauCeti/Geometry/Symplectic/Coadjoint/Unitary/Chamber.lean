/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.Chamber
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.RootPlane
import Mathlib.Data.Matrix.Basis
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# The centre of `U(n)` and its closed Weyl chambers

Let `𝔲(n) = TauCeti.unitaryLieAlgebra ι` be the Lie algebra of skew-Hermitian matrices, with
centre `𝔷 = iℝ · 1` (`TauCeti.mem_center_unitaryLieAlgebra_iff`) and derived algebra
`[𝔲(n), 𝔲(n)] = 𝔰𝔲(n)`, the traceless matrices
(`TauCeti.mem_derivedSeries_one_unitaryLieAlgebra_iff`). The trace pairing
`⟨H, X⟩ = -i tr(H X)` identifies the Hermitian matrices with `𝔲(n)*`
(`TauCeti.unitaryTracePairingEquiv`). This file computes how this pairing and the roots of the
diagonal torus see the centre, and what that means for the closed Weyl chambers.

* **The centre is orthogonal to `𝔰𝔲(n)`.** A Hermitian `H` pairs to zero with every element of
  `𝔰𝔲(n)` exactly when it is a real scalar matrix `c · 1`
  (`TauCeti.unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff`), and it pairs to zero with
  the centre exactly when it is traceless
  (`TauCeti.unitaryTracePairing_mem_dualAnnihilator_center_iff`), since
  `⟨H, i s · 1⟩ = s tr H` (`TauCeti.unitaryTracePairing_apply_of_coe_eq_smul_one`). So under the
  pairing the dual of the centre is the line `ℝ · 1` of real scalars and the dual of `𝔰𝔲(n)` is the
  space of traceless Hermitian matrices. For the converse direction, if `⟨H, ·⟩` vanishes on
  `𝔰𝔲(n)`, then `⟨H, [X, Y]⟩ = ⟨[H, X], Y⟩ = 0` for all `X, Y ∈ 𝔲(n)`, where `[H, X]` is Hermitian,
  so `H` commutes with `𝔲(n)` and hence with every matrix.
* **The roots vanish on the centre.** The roots `α_(j k)(i diag(θ)) = θ_j - θ_k` of the diagonal
  torus `𝔱` vanish at every central element of `𝔱` (`TauCeti.unitaryRoot_eq_zero_of_mem_center`).
* **The chamber of `𝔱` is not pointed.** For a strictly decreasing `θ₀`, the closed chamber of
  `X₀ = i diag(θ₀)`, the set of points of `𝔱` at which no root has the sign opposite to its sign at
  `X₀`, consists of the `i diag(θ)` with `θ` decreasing
  (`TauCeti.mem_closedChamber_unitaryRoot_iff`). It contains the whole central line `iℝ · 1`.
  More generally, for every `X₀ ∈ 𝔱` at which no root vanishes, the lines through `0` in its
  closed chamber are exactly the central directions
  (`TauCeti.IsRootPlaneDecomposition.lineal_closedChamber` applied to
  `TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`). In particular, for `n ≥ 1` the closed
  chamber of any element of `𝔱` is not pointed (`TauCeti.not_salient_closedChamber_unitaryRoot`).
  Restricted to the semisimple part `𝔱 ∩ 𝔰𝔲(n)`, the traceless diagonal matrices, the closed
  chamber is pointed (`TauCeti.salient_closedChamber_domRestrict_unitaryRoot`). This is why the
  centre is carried as an unrestricted factor beside the chamber of the semisimple part, as in
  `TauCeti.IsRootPlaneDecomposition.centerProdChamberCoadjointOrbitHomeomorph`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV (the unitary groups) and Chapter V, § 2.
-/

public section

open Matrix Module Complex ComplexConjugate LieAlgebra

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The centre and the derived algebra under the trace pairing -/

/-- **The trace pairing with a central element**: for `X = i s · 1` in the centre of `𝔲(n)`,
`⟨H, X⟩ = -i tr(H (i s · 1)) = s tr H`. -/
theorem unitaryTracePairing_apply_of_coe_eq_smul_one (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ))
    {X : unitaryLieAlgebra ι} {s : ℝ} (hX : (X : Matrix ι ι ℂ) = ((s : ℂ) * I) • 1) :
    unitaryTracePairing ι H X = s * ((H : Matrix ι ι ℂ).trace).re := by
  rw [unitaryTracePairing_apply, hX, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
    show -I * ((s : ℂ) * I * (H : Matrix ι ι ℂ).trace) = s * (H : Matrix ι ι ℂ).trace by
      ring_nf; rw [I_sq]; ring, re_ofReal_mul]

/-- The central element `i s · 1` of `𝔲(n)` is `i diag(s, …, s)`. -/
private theorem coe_unitaryTorusLieMap_const (s : ℝ) :
    (unitaryTorusLieMap ι (fun _ ↦ s) : Matrix ι ι ℂ) = ((s : ℂ) * I) • 1 := by
  rw [coe_unitaryTorusLieMap_apply, smul_one_eq_diagonal, mul_comm]

/-- **The covectors vanishing on the centre are the traceless Hermitian matrices.** A Hermitian
matrix `H` pairs to zero with the centre `iℝ · 1` of `𝔲(n)` exactly when `tr H = 0`. So under the
trace pairing the dual of `𝔰𝔲(n)` is the space of traceless Hermitian matrices. -/
theorem unitaryTracePairing_mem_dualAnnihilator_center_iff
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTracePairing ι H ∈ (center ℝ (unitaryLieAlgebra ι)).toSubmodule.dualAnnihilator ↔
      (H : Matrix ι ι ℂ).trace = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h ↦ ?_, fun h X hX ↦ ?_⟩
  · -- Pair with the central element `i · 1`.
    have hc : unitaryTorusLieMap ι (fun _ ↦ 1) ∈ center ℝ (unitaryLieAlgebra ι) :=
      mem_center_unitaryLieAlgebra_iff.mpr ⟨1, by
        rw [coe_unitaryTorusLieMap_const, ofReal_one]⟩
    have h1 := h _ hc
    rw [unitaryTracePairing_apply_of_coe_eq_smul_one H (coe_unitaryTorusLieMap_const 1),
      one_mul] at h1
    -- The trace of the Hermitian matrix `H` is real.
    have hstar : star (H : Matrix ι ι ℂ).trace = (H : Matrix ι ι ℂ).trace := by
      rw [← trace_conjTranspose,
        (H.property : IsSelfAdjoint (H : Matrix ι ι ℂ)).isHermitian.eq]
    exact Complex.ext h1 (conj_eq_iff_im.mp hstar)
  · obtain ⟨s, hs⟩ := mem_center_unitaryLieAlgebra_iff.mp hX
    rw [unitaryTracePairing_apply_of_coe_eq_smul_one H hs, h, zero_re, mul_zero]

/-- **The covectors vanishing on `𝔰𝔲(n)` are the real scalar matrices.** A Hermitian matrix `H`
pairs to zero with every element of the derived algebra `[𝔲(n), 𝔲(n)] = 𝔰𝔲(n)` exactly when
`H = c · 1` for a real number `c`. So the centre `iℝ · 1` of `𝔲(n)`, read through the trace pairing
as the line `ℝ · 1`, is orthogonal to `𝔰𝔲(n)`, and nothing else is. -/
theorem unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTracePairing ι H ∈
        (derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.dualAnnihilator ↔
      ∃ c : ℝ, (H : Matrix ι ι ℂ) = (c : ℂ) • 1 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ X hX ↦ ?_⟩
  · -- For `X ∈ 𝔲(n)`, `⟨[H, X], Y⟩ = ⟨H, [X, Y]⟩ = 0` for every `Y`, so `[H, X] = 0`.
    have hH : (H : Matrix ι ι ℂ)ᴴ = H :=
      (H.property : IsSelfAdjoint (H : Matrix ι ι ℂ)).isHermitian.eq
    have hcomm (X : unitaryLieAlgebra ι) : (H : Matrix ι ι ℂ) * X = X * H := by
      -- `[H, X]` is Hermitian, since `Xᴴ = -X`.
      have hK : IsSelfAdjoint ((H : Matrix ι ι ℂ) * X - X * H) := by
        rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_mul,
          conjTranspose_mul, hH, conjTranspose_coe_unitaryLieAlgebra, Matrix.neg_mul,
          Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
      let K : selfAdjoint.submodule ℝ (Matrix ι ι ℂ) := ⟨_, hK⟩
      have hK0 : unitaryTracePairing ι K = 0 := by
        ext Y
        have hY := h ⁅X, Y⁆ (lie_mem_derivedSeries_one X Y)
        rw [unitaryTracePairing_apply] at hY
        simp only [LieSubalgebra.coe_bracket, Ring.lie_def] at hY
        rw [LinearMap.zero_apply, unitaryTracePairing_apply, ← hY]
        -- `tr((H X - X H) Y) = tr(H (X Y - Y X))`, by cyclicity of the trace.
        congr 2
        simp only [K, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
        rw [trace_mul_comm (X : Matrix ι ι ℂ), Matrix.mul_assoc]
      exact sub_eq_zero.mp
        (congrArg Subtype.val ((map_eq_zero_iff _ unitaryTracePairing_injective).mp hK0))
    -- So `H` commutes with every skew-Hermitian matrix, hence with every matrix: it is scalar.
    obtain ⟨z, hz⟩ := mem_range_scalar_of_commute_single fun _ _ _ ↦
      commute_of_forall_mem_skewAdjoint_commute
        (fun Y hY ↦ (hcomm ⟨Y, mem_unitaryLieAlgebra_iff.mpr (skewAdjoint.mem_iff.mp hY)⟩).symm) _
    refine ⟨z.re, ?_⟩
    rw [← hz, scalar_apply, ← smul_one_eq_diagonal]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exact Subsingleton.elim _ _
    -- A Hermitian scalar matrix has a real diagonal entry.
    have hzi := congrFun (congrFun hH i) i
    rw [← hz, conjTranspose_apply, scalar_apply, diagonal_apply_eq] at hzi
    rw [conj_eq_iff_re.mp hzi]
  · rw [unitaryTracePairing_apply, hc, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      (mem_derivedSeries_one_unitaryLieAlgebra_iff).mp hX, smul_zero, mul_zero, zero_re]

/-! ### The roots on the centre -/

/-- **The roots vanish on the centre.** Every root `α_(j k)(i diag(θ)) = θ_j - θ_k` of the
diagonal torus of `𝔲(n)` vanishes at the central elements `i s · 1` of the torus. -/
theorem unitaryRoot_eq_zero_of_mem_center (j k : ι) {X : unitaryTorusLieSubspace ι}
    (hX : (X : unitaryLieAlgebra ι) ∈ center ℝ (unitaryLieAlgebra ι)) :
    unitaryRoot j k X = 0 := by
  obtain ⟨θ, hθ⟩ := X.property
  obtain ⟨s, hs⟩ := mem_center_unitaryLieAlgebra_iff.mp hX
  have hX' : X = ⟨unitaryTorusLieMap ι θ, LinearMap.mem_range_self _ θ⟩ := Subtype.ext hθ.symm
  -- Every diagonal entry `i θ_a` of `X` is `i s`.
  have hθs (a : ι) : θ a = s := by
    have h := congrArg Complex.im (congrFun (congrFun hs a) a)
    rw [← hθ] at h
    simpa [coe_unitaryTorusLieMap_apply] using h
  rw [hX', unitaryRoot_mk, hθs j, hθs k, sub_self]

/-! ### The closed Weyl chamber of the diagonal torus -/

section LinearOrder

variable [LinearOrder ι]

/-- **The closed Weyl chamber of `U(n)` consists of the decreasing diagonals.** For a strictly
decreasing `θ₀`, the closed chamber of `i diag(θ₀)` for the positive roots of the diagonal torus
contains `i diag(θ)` exactly when `θ` is decreasing. In particular it contains every central
element `i s · 1`, the case of a constant `θ`. -/
theorem mem_closedChamber_unitaryRoot_iff {θ₀ : ι → ℝ} (hθ₀ : StrictAnti θ₀) (θ : ι → ℝ) :
    (⟨unitaryTorusLieMap ι θ, LinearMap.mem_range_self _ θ⟩ : unitaryTorusLieSubspace ι) ∈
        closedChamber (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryRoot p.val.1 p.val.2)
          ⟨unitaryTorusLieMap ι θ₀, LinearMap.mem_range_self _ θ₀⟩ ↔
      Antitone θ := by
  simp only [mem_closedChamber, unitaryRoot_mk, Subtype.forall, Prod.forall]
  refine ⟨fun h j k hjk ↦ hjk.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ ?_,
    fun h j k hjk ↦ mul_nonneg (sub_nonneg.mpr (h hjk.le)) (sub_nonneg.mpr (hθ₀ hjk).le)⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (h j k hlt) (sub_pos.mpr (hθ₀ hlt)))

/-- **A closed Weyl chamber of `U(n)` in the whole torus is not pointed.** For `n ≥ 1`, the closed
chamber of any element `X₀` of the diagonal torus contains a line through `0`: every root vanishes
on the central line `iℝ · 1`, so the chamber contains it. -/
theorem not_salient_closedChamber_unitaryRoot [Nonempty ι] (X₀ : unitaryTorusLieSubspace ι) :
    ¬(closedChamber (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryRoot p.val.1 p.val.2) X₀ :
      ConvexCone ℝ (unitaryTorusLieSubspace ι)).Salient := by
  -- The central element `z = i · 1` of the torus is nonzero, and `z` and `-z` lie in the chamber.
  let z : unitaryTorusLieSubspace ι :=
    ⟨unitaryTorusLieMap ι (fun _ ↦ 1), LinearMap.mem_range_self _ _⟩
  have hz : (z : unitaryLieAlgebra ι) ∈ center ℝ (unitaryLieAlgebra ι) :=
    mem_center_unitaryLieAlgebra_iff.mpr ⟨1, by rw [coe_unitaryTorusLieMap_const, ofReal_one]⟩
  have hz0 : z ≠ 0 := fun h ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := congrFun (congrFun (congrArg
      (fun x : unitaryTorusLieSubspace ι ↦ ((x : unitaryLieAlgebra ι) : Matrix ι ι ℂ)) h) i) i
    simp [z] at hi
  exact fun hs ↦ hs z
    (mem_closedChamber_of_forall_eq_zero fun _ ↦ unitaryRoot_eq_zero_of_mem_center _ _ hz) hz0
    (mem_closedChamber_of_forall_eq_zero fun _ ↦ by
      rw [map_neg, unitaryRoot_eq_zero_of_mem_center _ _ hz, neg_zero])

/-- **The closed Weyl chamber of `SU(n)` is pointed.** On the semisimple part of the diagonal
torus, the traceless diagonal matrices `𝔱 ∩ 𝔰𝔲(n)`, the closed chamber of the restricted roots at
an element where no root vanishes contains no line through `0`. -/
theorem salient_closedChamber_domRestrict_unitaryRoot
    {X₀ : (derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.comap
      (unitaryTorusLieSubspace ι).subtype}
    (hX₀ : ∀ p : {p : ι × ι // p.1 < p.2}, unitaryRoot p.val.1 p.val.2 X₀ ≠ 0) :
    (closedChamber (fun p : {p : ι × ι // p.1 < p.2} ↦ (unitaryRoot p.val.1 p.val.2).domRestrict
        ((derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.comap
          (unitaryTorusLieSubspace ι).subtype)) X₀ :
      ConvexCone ℝ ((derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.comap
        (unitaryTorusLieSubspace ι).subtype)).Salient :=
  isRootPlaneDecomposition_unitaryLieAlgebra.salient_closedChamber_domRestrict
    (unitaryLieAlgebra ι).isSymm_reTraceForm.isRefl
    (unitaryLieAlgebra ι).posDef_reTraceForm.anisotropic
    lieInvariant_reTraceForm_unitaryLieAlgebra hX₀

end LinearOrder

end TauCeti
