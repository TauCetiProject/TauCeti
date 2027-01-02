/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfBump
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Besov spaces on open sets by restriction

For an open set `Ω` of a finite-dimensional real inner product space `E`, the Besov space
`B^s_{p,q}(Ω)` consists of the restrictions to `Ω` of the elements of `B^s_{p,q}(E)`, with the norm

`‖u‖ = inf {‖U‖ : U ∈ B^s_{p,q}(E), U = u on Ω}`.

Equality on `Ω` is equality as distributions on `Ω`, that is, on real smooth functions of compact
support in `Ω`. So `B^s_{p,q}(Ω)` is the quotient of the Banach space `B^s_{p,q}(E)` by the closed
subspace of elements that vanish on `Ω`, and we define it as this quotient. For `s = 1`, `q = 1` and
`Ω` a ball it is the space `ℓ¹W^{1,p}(Ω)` of Oh and Tataru.

The norm is an infimum over all extensions. An extension by zero cannot replace it, since it need
not lie in the Besov space on `E`.

## Main declarations

* `TauCeti.BesovSpace.vanishingOn`: the closed subspace of `B^s_{p,q}(E)` of the elements that
  vanish on `Ω`.
* `TauCeti.BesovSpaceOn`: the space `B^s_{p,q}(Ω)`, a Banach space.
* `TauCeti.BesovSpaceOn.restrict`: the restriction `B^s_{p,q}(E) → B^s_{p,q}(Ω)`. It is surjective,
  and two elements have the same restriction exactly when they agree as distributions on `Ω`
  (`TauCeti.BesovSpaceOn.restrict_eq_restrict_iff`). Its kernel is `TauCeti.BesovSpace.vanishingOn`
  (`TauCeti.BesovSpaceOn.ker_restrict`).
* `TauCeti.BesovSpaceOn.norm_eq_iInf` and `TauCeti.BesovSpaceOn.exists_restrict_eq_and_norm_lt`:
  the norm is the infimum of the norms of the extensions.
* `TauCeti.BesovSpaceOn.toDistribution`: the injective map to distributions on `Ω`.
* `TauCeti.BesovSpaceOn.restrictOfLE`: restriction to a smaller open set, of norm at most `1`. It
  restricts the distributions (`TauCeti.BesovSpaceOn.toDistribution_restrictOfLE`).
* `TauCeti.BesovSpaceOn.bumpEquiv`: the spaces built from two bump functions contain the same
  distributions on `Ω`, with equivalent norms. The change of bump function commutes with
  restriction to a smaller open set (`TauCeti.BesovSpaceOn.restrictOfLE_bumpEquiv`).
* `TauCeti.BesovSpaceOn.exists_iInf_norm_weightedDyadicBlocks_le_and_norm_le`: every smooth dyadic
  partition gives an equivalent norm.

## References

* H. Triebel, *Theory of Function Spaces*, Section 2.3.2 (the spaces on `ℝⁿ`) and Chapter 3
  (the spaces on domains).
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal SchwartzMap Distributions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

section VanishingOn

variable (F) (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (Ω : Opens E)

/-- The elements of `B^s_{p,q}(E)` that vanish on the open set `Ω` as distributions. -/
def BesovSpace.vanishingOn : Submodule ℂ (BesovSpace F φ s p q) :=
  LinearMap.ker
    (TemperedDistribution.toDistribution Ω ∘ₗ (BesovSpace.toDistrCLM F φ s p q).toLinearMap)

variable {F φ s p q Ω} in
/-- `u` lies in `vanishingOn` exactly when its restriction to `Ω` is the zero distribution. -/
@[simp]
theorem BesovSpace.mem_vanishingOn_iff {u : BesovSpace F φ s p q} :
    u ∈ BesovSpace.vanishingOn F φ s p q Ω ↔
      TemperedDistribution.toDistribution Ω u.toDistr = 0 := by
  simp [vanishingOn]

/-- The elements that vanish on `Ω` form a closed subspace, since evaluation on a test function is
continuous on `B^s_{p,q}(E)`. -/
instance BesovSpace.isClosed_vanishingOn :
    IsClosed (BesovSpace.vanishingOn F φ s p q Ω : Set (BesovSpace F φ s p q)) := by
  have h : (BesovSpace.vanishingOn F φ s p q Ω : Set (BesovSpace F φ s p q)) =
      ⋂ f : 𝓓(Ω, ℝ), {u | u.toDistr
        (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM f)) = 0} := by
    ext u
    simp [DFunLike.ext_iff]
  rw [h]
  refine isClosed_iInter fun f ↦ isClosed_eq ?_ continuous_const
  let ψ : 𝓢(E, ℂ) := TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM f)
  have hψ : Continuous fun u : 𝓢'(E, F) ↦ u ψ := continuous_eval_const ψ
  exact hψ.comp BesovSpace.continuous_toDistr

/-- **The Besov space on an open set.** The space `B^s_{p,q}(Ω)` of the restrictions to `Ω` of the
elements of `B^s_{p,q}(E)`, as the quotient of `B^s_{p,q}(E)` by the elements that vanish on `Ω`.
Its norm is the quotient norm, the infimum of the norms of the extensions
(`TauCeti.BesovSpaceOn.norm_eq_iInf`), and it is a Banach space. -/
abbrev BesovSpaceOn : Type _ :=
  BesovSpace F φ s p q ⧸ BesovSpace.vanishingOn F φ s p q Ω

end VanishingOn

namespace BesovSpaceOn

section Basic

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {Ω Ω' : Opens E}

variable (F φ s p q Ω) in
/-- The restriction map `B^s_{p,q}(E) → B^s_{p,q}(Ω)`. -/
def restrict : BesovSpace F φ s p q →L[ℂ] BesovSpaceOn F φ s p q Ω :=
  (BesovSpace.vanishingOn F φ s p q Ω).mkQL

/-- The restriction of `u` is its class in the quotient. -/
theorem restrict_apply (u : BesovSpace F φ s p q) :
    restrict F φ s p q Ω u = Submodule.Quotient.mk u := by
  rw [restrict, Submodule.mkQL_apply, Submodule.mkQ_apply]

/-- Every element of `B^s_{p,q}(Ω)` has an extension in `B^s_{p,q}(E)`. -/
theorem restrict_surjective : Function.Surjective (restrict F φ s p q Ω) := by
  rw [restrict, Submodule.coe_mkQL]
  exact (BesovSpace.vanishingOn F φ s p q Ω).mkQ_surjective

/-- Two elements of `B^s_{p,q}(E)` have the same restriction to `Ω` exactly when they agree there
as distributions. -/
theorem restrict_eq_restrict_iff {u v : BesovSpace F φ s p q} :
    restrict F φ s p q Ω u = restrict F φ s p q Ω v ↔
      TemperedDistribution.toDistribution Ω u.toDistr =
        TemperedDistribution.toDistribution Ω v.toDistr := by
  rw [← sub_eq_zero (a := TemperedDistribution.toDistribution Ω u.toDistr), ← map_sub,
    ← BesovSpace.toDistr_sub, ← BesovSpace.mem_vanishingOn_iff, restrict_apply, restrict_apply]
  exact Submodule.Quotient.eq _

/-- An element of `B^s_{p,q}(E)` restricts to zero on `Ω` exactly when it vanishes there as a
distribution. -/
@[simp]
theorem restrict_eq_zero_iff {u : BesovSpace F φ s p q} :
    restrict F φ s p q Ω u = 0 ↔ TemperedDistribution.toDistribution Ω u.toDistr = 0 := by
  rw [restrict_apply, Submodule.Quotient.mk_eq_zero, BesovSpace.mem_vanishingOn_iff]

variable (F φ s p q Ω) in
/-- The kernel of the restriction to `Ω` is the subspace of elements that vanish on `Ω`. -/
@[simp]
theorem ker_restrict : (restrict F φ s p q Ω).ker = BesovSpace.vanishingOn F φ s p q Ω := by
  ext u
  simp

/-- Restriction does not increase the norm. -/
theorem norm_restrict_apply_le (u : BesovSpace F φ s p q) : ‖restrict F φ s p q Ω u‖ ≤ ‖u‖ := by
  rw [restrict_apply]
  exact Submodule.Quotient.norm_mk_le _ u

/-- Every element of `B^s_{p,q}(Ω)` has an extension whose norm is as close as desired to its
own. -/
theorem exists_restrict_eq_and_norm_lt (x : BesovSpaceOn F φ s p q Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : BesovSpace F φ s p q, restrict F φ s p q Ω u = x ∧ ‖u‖ < ‖x‖ + ε := by
  simpa only [restrict_apply] using Submodule.Quotient.norm_mk_lt x hε

/-- The norm on `B^s_{p,q}(Ω)` is the infimum of the norms of the extensions to `E`. -/
theorem norm_eq_iInf (x : BesovSpaceOn F φ s p q Ω) :
    ‖x‖ = ⨅ u : {u : BesovSpace F φ s p q // restrict F φ s p q Ω u = x}, ‖u.val‖ := by
  have h := (BesovSpace.vanishingOn F φ s p q Ω).isQuotient_toNormedAddGroupHom_mkQL.norm_eq_iInf x
  rw [restrict]
  rwa [ContinuousLinearMap.coe_toNormedAddGroupHom] at h

/-- A bound `‖f u‖ ≤ C ‖u‖` on `B^s_{p,q}(E)` passes to `B^s_{p,q}(Ω)` when the left side depends
only on the restriction. -/
theorem le_mul_norm_of_forall_restrict_eq {x : BesovSpaceOn F φ s p q Ω} {a C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : BesovSpace F φ s p q, restrict F φ s p q Ω u = x → a ≤ C * ‖u‖) :
    a ≤ C * ‖x‖ := by
  obtain ⟨u₀, hu₀⟩ := restrict_surjective x
  have : Nonempty {u : BesovSpace F φ s p q // restrict F φ s p q Ω u = x} := ⟨⟨u₀, hu₀⟩⟩
  rw [norm_eq_iInf, Real.mul_iInf_of_nonneg hC]
  exact le_ciInf fun u ↦ h u u.property

variable (F φ s p q Ω) in
/-- The distribution on `Ω` of an element of `B^s_{p,q}(Ω)`. -/
def toDistribution : BesovSpaceOn F φ s p q Ω →ₗ[ℂ] 𝓓'(Ω, F) :=
  (BesovSpace.vanishingOn F φ s p q Ω).liftQ
    (TemperedDistribution.toDistribution Ω ∘ₗ (BesovSpace.toDistrCLM F φ s p q).toLinearMap) le_rfl

/-- The distribution of `restrict u` is the restriction to `Ω` of the distribution of `u`. -/
@[simp]
theorem toDistribution_restrict (u : BesovSpace F φ s p q) :
    toDistribution F φ s p q Ω (restrict F φ s p q Ω u) =
      TemperedDistribution.toDistribution Ω u.toDistr := by
  rw [restrict_apply, toDistribution]
  exact (Submodule.liftQ_apply _ _ u).trans (by simp)

variable (F φ s p q Ω) in
/-- An element of `B^s_{p,q}(Ω)` is determined by its distribution on `Ω`. -/
theorem toDistribution_injective : Function.Injective (toDistribution F φ s p q Ω) := by
  intro x y h
  obtain ⟨u, rfl⟩ := restrict_surjective x
  obtain ⟨v, rfl⟩ := restrict_surjective y
  exact restrict_eq_restrict_iff.2 (by simpa using h)

/-- A distribution on `Ω` comes from `B^s_{p,q}(Ω)` exactly when it is the restriction of an element
of `B^s_{p,q}(E)`. -/
theorem mem_range_toDistribution_iff {T : 𝓓'(Ω, F)} :
    T ∈ LinearMap.range (toDistribution F φ s p q Ω) ↔
      ∃ u : 𝓢'(E, F), u.MemBesov φ s p q ∧ TemperedDistribution.toDistribution Ω u = T := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := restrict_surjective x
    exact ⟨u.toDistr, u.memBesov_toDistr, (toDistribution_restrict u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨restrict F φ s p q Ω hu.toBesovSpace, by simp⟩

/-! ### Smaller open sets -/

/-- An element that vanishes on `Ω` restricts to zero on a smaller open set. -/
private theorem vanishingOn_le_ker_restrict (h : Ω' ≤ Ω) :
    BesovSpace.vanishingOn F φ s p q Ω ≤ (restrict F φ s p q Ω').ker := by
  intro u hu
  rw [BesovSpace.mem_vanishingOn_iff] at hu
  rw [ker_restrict, BesovSpace.mem_vanishingOn_iff,
    ← TemperedDistribution.restrictCLM_toDistribution h, hu, map_zero]

variable (F φ s p q) in
/-- Restriction from `B^s_{p,q}(Ω)` to `B^s_{p,q}(Ω')` for open sets `Ω' ⊆ Ω`. -/
def restrictOfLE (h : Ω' ≤ Ω) : BesovSpaceOn F φ s p q Ω →L[ℂ] BesovSpaceOn F φ s p q Ω' :=
  (BesovSpace.vanishingOn F φ s p q Ω).liftQL (restrict F φ s p q Ω')
    (vanishingOn_le_ker_restrict h)

@[simp]
theorem restrictOfLE_restrict (h : Ω' ≤ Ω) (u : BesovSpace F φ s p q) :
    restrictOfLE F φ s p q h (restrict F φ s p q Ω u) = restrict F φ s p q Ω' u := by
  rw [restrictOfLE, restrict_apply (Ω := Ω), Submodule.liftQL_apply, Submodule.liftQ_apply,
    ContinuousLinearMap.coe_coe]

/-- The distribution of the restriction to a smaller open set is the restriction of the
distribution. -/
@[simp]
theorem toDistribution_restrictOfLE (h : Ω' ≤ Ω) (x : BesovSpaceOn F φ s p q Ω) :
    toDistribution F φ s p q Ω' (restrictOfLE F φ s p q h x) =
      Distribution.restrictCLM (toDistribution F φ s p q Ω x) := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  simp [TemperedDistribution.restrictCLM_toDistribution h]

/-- Restriction to the same open set is the identity. -/
@[simp]
theorem restrictOfLE_refl (x : BesovSpaceOn F φ s p q Ω) :
    restrictOfLE F φ s p q le_rfl x = x := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  simp

/-- Restricting twice is restricting to the smaller open set. -/
@[simp]
theorem restrictOfLE_restrictOfLE {Ω'' : Opens E} (h : Ω' ≤ Ω) (h' : Ω'' ≤ Ω')
    (x : BesovSpaceOn F φ s p q Ω) :
    restrictOfLE F φ s p q h' (restrictOfLE F φ s p q h x) =
      restrictOfLE F φ s p q (h'.trans h) x := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  simp

/-- Restriction to a smaller open set does not increase the norm. -/
theorem norm_restrictOfLE_apply_le (h : Ω' ≤ Ω) (x : BesovSpaceOn F φ s p q Ω) :
    ‖restrictOfLE F φ s p q h x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  refine le_mul_norm_of_forall_restrict_eq zero_le_one fun u hu ↦ ?_
  rw [← hu, restrictOfLE_restrict, one_mul]
  exact norm_restrict_apply_le u

end Basic

/-! ### Independence of the dyadic decomposition -/

section Independence

variable {φ φ' : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {Ω : Opens E}

variable (F φ φ' s p q Ω) in
/-- **Independence of the bump function.** The spaces `B^s_{p,q}(Ω)` built from two bump functions
consist of the same distributions on `Ω`, with equivalent norms. -/
def bumpEquiv : BesovSpaceOn F φ s p q Ω ≃L[ℂ] BesovSpaceOn F φ' s p q Ω :=
  (BesovSpace.bumpEquiv F φ φ' s p q).quotientEquiv _ _ <| by
    ext u
    obtain ⟨v, rfl⟩ := (BesovSpace.bumpEquiv F φ φ' s p q).surjective u
    simp

@[simp]
theorem bumpEquiv_restrict (u : BesovSpace F φ s p q) :
    bumpEquiv F φ φ' s p q Ω (restrict F φ s p q Ω u) =
      restrict F φ' s p q Ω (BesovSpace.bumpEquiv F φ φ' s p q u) := by
  rw [restrict_apply, restrict_apply]
  exact ContinuousLinearEquiv.quotientEquiv_mk _ _ _ _ u

@[simp]
theorem toDistribution_bumpEquiv (x : BesovSpaceOn F φ s p q Ω) :
    toDistribution F φ' s p q Ω (bumpEquiv F φ φ' s p q Ω x) = toDistribution F φ s p q Ω x := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  simp

/-- Changing the bump function commutes with restriction to a smaller open set. -/
@[simp]
theorem restrictOfLE_bumpEquiv {Ω' : Opens E} (h : Ω' ≤ Ω) (x : BesovSpaceOn F φ s p q Ω) :
    restrictOfLE F φ' s p q h (bumpEquiv F φ φ' s p q Ω x) =
      bumpEquiv F φ φ' s p q Ω' (restrictOfLE F φ s p q h x) := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  simp

@[simp]
theorem bumpEquiv_symm :
    (bumpEquiv F φ φ' s p q Ω).symm = bumpEquiv F φ' φ s p q Ω := by
  refine ContinuousLinearEquiv.ext <| funext fun x ↦ ?_
  rw [ContinuousLinearEquiv.symm_apply_eq]
  exact toDistribution_injective F φ' s p q Ω (by simp)

/-- **Independence of the dyadic partition.** For a smooth dyadic partition `ψ`, the infimum over
all extensions `u` of the norms of the sequences `(2^{js} ψⱼ(D) u)ⱼ` in `ℓ^q(ℕ, Lᵖ)` is equivalent
to the norm of `B^s_{p,q}(Ω)`. The constant depends neither on `p` and `q` nor on `Ω`. -/
theorem exists_iInf_norm_weightedDyadicBlocks_le_and_norm_le {ψ : ℕ → E → ℝ}
    (hψ : IsDyadicPartition ψ) (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {Ω : Opens E}
      (x : BesovSpaceOn F φ s p q Ω),
      ⨅ u : {u : BesovSpace F φ s p q // restrict F φ s p q Ω u = x},
          ‖BesovSpace.weightedDyadicBlocks hψ.toIsDyadicFamily u.val‖ ≤ C * ‖x‖ ∧
        ‖x‖ ≤ C * ⨅ u : {u : BesovSpace F φ s p q // restrict F φ s p q Ω u = x},
          ‖BesovSpace.weightedDyadicBlocks hψ.toIsDyadicFamily u.val‖ := by
  obtain ⟨C, hC, h⟩ :=
    BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le (F := F) hψ φ s
  refine ⟨C, hC, fun {p q} _ _ {Ω} x ↦ ⟨?_, ?_⟩⟩
  · refine le_mul_norm_of_forall_restrict_eq hC fun u hu ↦ ?_
    have hbdd : BddBelow (Set.range fun u : {u : BesovSpace F φ s p q //
        restrict F φ s p q Ω u = x} ↦
          ‖BesovSpace.weightedDyadicBlocks hψ.toIsDyadicFamily u.val‖) :=
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    exact (ciInf_le hbdd ⟨u, hu⟩).trans (h u).1
  · obtain ⟨u₀, hu₀⟩ := restrict_surjective x
    have : Nonempty {u : BesovSpace F φ s p q // restrict F φ s p q Ω u = x} := ⟨⟨u₀, hu₀⟩⟩
    rw [Real.mul_iInf_of_nonneg hC]
    refine le_ciInf fun u ↦ ?_
    exact (congrArg norm u.property).symm.trans_le ((norm_restrict_apply_le _).trans (h u.val).2)

end Independence

end BesovSpaceOn

end TauCeti
