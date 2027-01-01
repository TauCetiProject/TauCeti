/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.LinearAlgebra.End.RangePow

/-!
# Stable kernel and range splittings for compact operators

For a compact operator `K` on a normed space over a complete nontrivially normed field and a
nonzero scalar `μ`, the kernels and ranges of powers of `K - μ • 1` stabilise.
Their stable values are topological complements. This is the closed-subspace splitting
underlying the nilpotent and invertible parts of Riesz--Schauder theory; in particular,
`Submodule.projectionL` and `Submodule.prodEquivOfIsTopCompl` supply bounded coordinate
projections and a bounded direct-sum equivalence without choosing an arbitrary complement.

The ascending kernel chain stabilises by the ascending-chain criterion
`IsCompactOperator.exists_succ_eq_of_ascending_chain`, and the descending range chain by
`IsCompactOperator.exists_range_pow_succ_eq_one_sub`; both come from `Compact.RieszTheory`.

The finite-dimensional stable kernel also computes the kernel and cokernel dimensions of
`1 - K` (`IsCompactOperator.finrank_quotient_range_one_sub_eq_finrank_ker`). This gives the
finite-rank decomposition `IsCompactOperator.exists_sub_add_eq` over any complete nontrivially
normed field, without requiring the ambient space to be complete.

For `μ ≠ 0` the stable kernel of the powers of `K - μ • 1` is the algebraic eigenspace
`maxGenEigenspace K μ` (`IsCompactOperator.exists_forall_maxGenEigenspace_eq_ker_pow`), so this
eigenspace is finite dimensional (`IsCompactOperator.finiteDimensional_maxGenEigenspace`).

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd edition, Springer, 1990, Chapter VII,
  Section 7 (Corollary 7.8 and Theorem 7.9).
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, proof of Theorem 4.15, pp. 53–55.
-/

public section

open Module Submodule

namespace IsCompactOperator

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {K : X →L[𝕜] X}

/-- The kernels of powers of a compact perturbation of the identity eventually stabilise.
Completeness of the ambient space is not needed for this assertion. -/
theorem exists_ker_pow_succ_eq_one_sub (hK : IsCompactOperator K) :
    ∃ p : ℕ, LinearMap.ker (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ (p + 1)) =
      LinearMap.ker (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p) := by
  let A : X →L[𝕜] X := 1 - K
  let V (n : ℕ) := LinearMap.ker ((A : X →ₗ[𝕜] X) ^ n)
  have hclosed (n : ℕ) : IsClosed (V n : Set X) := by
    simpa only [ContinuousLinearMap.toLinearMap_pow] using (A ^ n).isClosed_ker
  -- `K - 1 • 1 = -A` carries `V (n + 1)` into `V n`.
  have hstep (n : ℕ) (x : X) (hx : x ∈ V (n + 1)) : K x - (1 : 𝕜) • x ∈ V n := by
    have hAx : A x ∈ V n := by
      simpa only [V, LinearMap.mem_ker, pow_succ, _root_.mul_apply_eq_comp,
        ContinuousLinearMap.coe_coe] using hx
    simpa only [A, _root_.sub_apply, one_apply_eq_self, one_smul, neg_sub] using (V n).neg_mem hAx
  have hmono (n : ℕ) : V n ≤ V (n + 1) := by
    simpa only [V, LinearMap.iterateKer_coe] using
      (A : X →ₗ[𝕜] X).iterateKer.monotone (Nat.le_succ n)
  exact hK.exists_succ_eq_of_ascending_chain (μ := fun _ ↦ (1 : 𝕜)) one_pos (fun _ ↦ norm_one.ge)
    hmono (fun n ↦ (hclosed n).preimage continuous_subtypeVal) hstep

variable [CompleteSpace 𝕜]

/-- **The stable Riesz splitting at `1`.** For a compact operator `K`, the kernels and ranges
of powers of `1 - K` are constant from some stage onward, and their stable values are
topological complements. The assertion includes the zero space and the invertible case,
where the stable kernel can be zero. -/
theorem exists_stable_ker_range_pow_one_sub (hK : IsCompactOperator K) :
    ∃ p : ℕ,
      (∀ n, p ≤ n →
        LinearMap.ker (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) =
          LinearMap.ker (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p) ∧
        LinearMap.range (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) =
          LinearMap.range (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p)) ∧
      (LinearMap.ker (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p)).IsTopCompl
        (LinearMap.range (((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p)) := by
  let A : X →L[𝕜] X := 1 - K
  let f : X →ₗ[𝕜] X := A
  obtain ⟨a, ha⟩ := hK.exists_ker_pow_succ_eq_one_sub
  obtain ⟨b, hb⟩ := hK.exists_range_pow_succ_eq_one_sub
  have hk (n : ℕ) (hn : a ≤ n) : LinearMap.ker (f ^ n) = LinearMap.ker (f ^ a) := by
    simpa only [Nat.add_sub_of_le hn] using (End.ker_pow_constant ha.symm (n - a)).symm
  have hr (n : ℕ) (hn : b ≤ n) : LinearMap.range (f ^ n) = LinearMap.range (f ^ b) := by
    simpa only [Nat.add_sub_of_le hn] using
      LinearMap.range_pow_add_eq_of_range_pow_succ_eq hb (n - b)
  let p := max a b
  have hap : a ≤ p := le_max_left _ _
  have hbp : b ≤ p := le_max_right _ _
  have hstable (n : ℕ) (hn : p ≤ n) :
      LinearMap.ker (f ^ n) = LinearMap.ker (f ^ p) ∧
      LinearMap.range (f ^ n) = LinearMap.range (f ^ p) :=
    ⟨(hk n (hap.trans hn)).trans (hk p hap).symm,
      (hr n (hbp.trans hn)).trans (hr p hbp).symm⟩
  have hdisj : Disjoint (LinearMap.ker (f ^ p)) (LinearMap.range (f ^ p)) := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (p + p)) := by
      simpa only [LinearMap.mem_ker, pow_add, _root_.mul_apply_eq_comp] using hx
    rw [(hstable (p + p) (Nat.le_add_right p p)).1] at hy
    exact LinearMap.mem_ker.mp hy
  have hcod : Codisjoint (LinearMap.ker (f ^ p)) (LinearMap.range (f ^ p)) :=
    LinearMap.codisjoint_ker_pow_range_pow_of_range_pow_succ_eq
      (hstable (p + 1) (Nat.le_succ p)).2
  have hc : IsCompl (LinearMap.ker (f ^ p)) (LinearMap.range (f ^ p)) := ⟨hdisj, hcod⟩
  have := hK.finiteDimensional_ker_pow_one_sub p
  exact ⟨p, hstable,
    (hc.symm.isTopCompl_of_isClosed_of_finiteDimensional (hK.isClosed_range_pow_one_sub p)).symm⟩

/-- A compact perturbation of the identity has kernel and cokernel of the same dimension,
even when the ambient normed space is not complete. -/
theorem finrank_quotient_range_one_sub_eq_finrank_ker (hK : IsCompactOperator K) :
    finrank 𝕜 (X ⧸ LinearMap.range ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X)) =
      finrank 𝕜 (LinearMap.ker ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  obtain ⟨p, hp, hc⟩ := hK.exists_stable_ker_range_pow_one_sub
  have := hK.finiteDimensional_ker_pow_one_sub p
  exact LinearMap.finrank_quotient_range_eq_finrank_ker_of_isCompl_pow
    ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) hc.isCompl
    (hp (p + 1) (Nat.le_succ p)).1 (hp (p + 1) (Nat.le_succ p)).2

/-- **Kress's finite-rank modification.** Let `K` be compact, let `β` vanish on the range of
`1 - K` with a linear right inverse `ρ`, and let `ι : ker (1 - K) →ₗ W` be injective. Then every
`b` is `x - K x + ρ (ι φ)` for some `x` and some fixed point `φ` of `K`. The decomposition is
from Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, proof of Theorem 4.15,
pp. 53–55, where it is obtained by a finite-rank modification and Riesz's theorem. The proof
here uses the stable Riesz splitting and the kernel/cokernel dimension count. -/
theorem exists_sub_add_eq {W : Type*} [AddCommGroup W] [Module 𝕜 W] (hK : IsCompactOperator K)
    (β : X →ₗ[𝕜] W) (hβ : ∀ x, β (x - K x) = 0) (ρ : W →ₗ[𝕜] X) (hρ : ∀ w, β (ρ w) = w)
    (ι : LinearMap.ker ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X) →ₗ[𝕜] W) (hι : Function.Injective ι)
    (b : X) :
    ∃ (x : X) (φ : LinearMap.ker ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X)), x - K x + ρ (ι φ) = b := by
  let Q := LinearMap.range ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have : FiniteDimensional 𝕜 (X ⧸ Q) := hK.finiteDimensional_quotient_range_one_sub
  have : FiniteDimensional 𝕜 (LinearMap.ker ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X)) :=
    hK.finiteDimensional_ker_one_sub
  let βq : X ⧸ Q →ₗ[𝕜] W := Q.liftQ β (by rintro _ ⟨x, rfl⟩; exact hβ x)
  -- A quotient lift evaluated on Q.mkQ x is β x.
  have hβq : Function.Surjective βq := fun w ↦ ⟨Q.mkQ (ρ w), hρ w⟩
  have : FiniteDimensional 𝕜 W := Module.Finite.of_surjective βq hβq
  have hdim : finrank 𝕜 (X ⧸ Q) =
      finrank 𝕜 (LinearMap.ker ((1 - K : X →L[𝕜] X) : X →ₗ[𝕜] X)) :=
    hK.finrank_quotient_range_one_sub_eq_finrank_ker
  have hle := LinearMap.finrank_le_finrank_of_injective hι
  have hge := LinearMap.finrank_le_finrank_of_surjective hβq
  have heq : finrank 𝕜 (X ⧸ Q) = finrank 𝕜 W := by omega
  have hβinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hβq
  have hιsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim.symm.trans heq)).mp hι
  obtain ⟨φ, hφ⟩ := hιsurj (β b)
  have hz : Q.mkQ (b - ρ (ι φ)) = 0 := hβinj (by simpa [βq, hρ] using sub_eq_zero.mpr hφ.symm)
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  exact ⟨x, φ, by simpa only [ContinuousLinearMap.coe_coe, _root_.sub_apply,
    one_apply_eq_self] using (eq_sub_iff_add_eq.mp hx)⟩

/-- **The stable Riesz splitting at a nonzero scalar.** The kernels and ranges of powers of
`K - μ • 1` stabilise and are topological complements. No eigenvalue hypothesis is needed:
if `μ` lies in the resolvent, the kernel summand is zero. -/
theorem exists_stable_ker_range_pow_sub_smul (hK : IsCompactOperator K) {μ : 𝕜} (hμ : μ ≠ 0) :
    ∃ p : ℕ,
      (∀ n, p ≤ n →
        LinearMap.ker (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) =
          LinearMap.ker (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p) ∧
        LinearMap.range (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) =
          LinearMap.range (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p)) ∧
      (LinearMap.ker (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p)).IsTopCompl
        (LinearMap.range (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ p)) := by
  have hscale : (K - μ • 1 : X →L[𝕜] X) = (-μ) • (1 - μ⁻¹ • K) := by
    simp [smul_smul, hμ, sub_eq_add_neg, add_comm]
  have hk (n : ℕ) :
      LinearMap.ker (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) =
        LinearMap.ker (((1 - μ⁻¹ • K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) := by
    rw [hscale, ContinuousLinearMap.toLinearMap_smul, smul_pow,
      LinearMap.ker_smul _ _ (pow_ne_zero _ (neg_ne_zero.mpr hμ))]
  have hr (n : ℕ) :
      LinearMap.range (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) =
        LinearMap.range (((1 - μ⁻¹ • K : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) := by
    rw [hscale, ContinuousLinearMap.toLinearMap_smul, smul_pow,
      LinearMap.range_smul _ _ (pow_ne_zero _ (neg_ne_zero.mpr hμ))]
  have hs : IsCompactOperator (μ⁻¹ • K : X →L[𝕜] X) := hK.smul μ⁻¹
  obtain ⟨p, hp, hc⟩ := hs.exists_stable_ker_range_pow_one_sub
  refine ⟨p, fun n hn ↦ ?_, ?_⟩
  · simpa only [hk, hr] using hp n hn
  · simpa only [hk, hr] using hc

/-- **The algebraic eigenspace of a compact operator at a nonzero scalar is a stable power
kernel.** From some power on, the generalized eigenspace `maxGenEigenspace K μ` is the kernel of
the powers of `K - μ • 1`. -/
theorem exists_forall_maxGenEigenspace_eq_ker_pow (hK : IsCompactOperator K) {μ : 𝕜}
    (hμ : μ ≠ 0) :
    ∃ p : ℕ, ∀ n, p ≤ n → End.maxGenEigenspace (K : X →ₗ[𝕜] X) μ =
      LinearMap.ker (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) := by
  obtain ⟨p, hp, -⟩ := hK.exists_stable_ker_range_pow_sub_smul hμ
  -- Write `↑(K - μ • 1)` as `↑K - μ • 1`, the form `End.genEigenspace_nat` uses.
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_one] at hp ⊢
  refine ⟨p, fun n hn ↦ le_antisymm ?_ (End.genEigenspace_nat.ge.trans
    (End.genEigenspace_le_maximal _ μ n))⟩
  rw [← End.iSup_genEigenspace_eq]
  refine iSup_le fun k ↦ ((End.genEigenspace _ μ).monotone
    (Nat.cast_le.mpr (le_max_left k n))).trans ?_
  rw [End.genEigenspace_nat]
  exact ((hp _ (hn.trans (le_max_right k n))).1.trans (hp n hn).1.symm).le

/-- **The algebraic eigenspace of a compact operator at a nonzero scalar is finite dimensional.**
The generalized eigenspace `maxGenEigenspace K μ` is the stable kernel of the powers of
`K - μ • 1`, a finite stage of the generalized eigenspace. -/
theorem finiteDimensional_maxGenEigenspace (hK : IsCompactOperator K) {μ : 𝕜}
    (hμ : μ ≠ 0) : FiniteDimensional 𝕜 (End.maxGenEigenspace (K : X →ₗ[𝕜] X) μ) := by
  obtain ⟨p, hp⟩ := hK.exists_forall_maxGenEigenspace_eq_ker_pow hμ
  rw [(hp p le_rfl).trans End.genEigenspace_nat.symm]
  exact hK.finiteDimensional_genEigenspace_nat hμ p

/-- A compact operator has a bounded idempotent commuting with it whose range is the stable
kernel of powers of `K - μ • 1` and whose kernel is the stable range. These are the coordinate
projections of the Riesz splitting, not necessarily orthogonal projections. -/
theorem exists_projection_ker_range_pow_sub_smul (hK : IsCompactOperator K) {μ : 𝕜}
    (hμ : μ ≠ 0) :
    ∃ (p : ℕ) (P : X →L[𝕜] X), IsIdempotentElem P ∧ Commute P K ∧
      ∀ n, p ≤ n →
        P.range = LinearMap.ker (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) ∧
        P.ker = LinearMap.range (((K - μ • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ n) := by
  obtain ⟨p, hp, hc⟩ := hK.exists_stable_ker_range_pow_sub_smul hμ
  let f : X →ₗ[𝕜] X := K - μ • 1
  let M := LinearMap.ker (f ^ p)
  let N := LinearMap.range (f ^ p)
  let P := M.projectionL N hc
  have hP : IsIdempotentElem P := Submodule.isIdempotentElem_projectionL hc
  have hPM : P.range = M := Submodule.range_projectionL hc
  have hPN : P.ker = N := Submodule.ker_projectionL hc
  have hcomm : Commute (K : X →ₗ[𝕜] X) f :=
    (Commute.refl _).sub_right ((Commute.one_right _).smul_right μ)
  have happly (x : X) : (f ^ p) (K x) = K ((f ^ p) x) :=
    LinearMap.congr_fun (hcomm.pow_right p).eq.symm x
  have hPK : Commute P K := by
    rw [ContinuousLinearMap.IsIdempotentElem.commute_iff hP, hPM, hPN]
    constructor
    · intro x hx
      simp only [M, Submodule.mem_comap, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe] at hx ⊢
      rw [happly, hx, map_zero]
    · rintro x ⟨y, rfl⟩
      exact ⟨K y, happly y⟩
  refine ⟨p, P, hP, hPK, fun n hn ↦ ?_⟩
  exact ⟨hPM.trans (hp n hn).1.symm, hPN.trans (hp n hn).2.symm⟩

end IsCompactOperator
