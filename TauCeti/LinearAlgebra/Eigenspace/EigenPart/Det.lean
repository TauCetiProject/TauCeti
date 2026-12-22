/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Weights
public import TauCeti.LinearAlgebra.Determinant.InvariantSum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.FixedSubmodule

/-!
# Determinants of positive diagonal actions

For a diagonalizable map the determinant on an invariant subspace factors
into determinants on the parts with weights below and above one. Positive
eigenvalues in an ordered field give a positive determinant.
Suppose that the action fixes `T` pointwise. For a nonnegative weight `r ≠ 1`,
determinant one on the sum of `T` and the part of `S` of weight `r` forces that
part to vanish. This test needs no eigenbasis.

If a smaller invariant subspace contains the part below one, the two determinants
control the part above one. The comparison requires no choice of eigenbasis.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5, pp. 372–376,
  and Propositions 8.2–8.3, pp. 377–380, for the transverse comparison. See
  Lemmas 10.1–10.2, pp. 386–387, for the determinant argument.
-/

public section

open Module LinearMap

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F : Module.End K V} {D : Submodule K V}

section Spanning

variable [FiniteDimensional K V] (h : (⨆ r : K, F.eigenspace r) = ⊤)

include h

/-- A partition of the weights factors the determinant on an invariant subspace. -/
theorem det_restrict_eq_mul_of_partition (hd : ∀ x ∈ D, F x ∈ D)
    (p q : K → Prop) (hi : ∀ r, p r → ¬q r) (hs : ∀ r, p r ∨ q r) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd p)) *
        LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd q)) :=
  det_restrict_eq_mul _ _ (F.disjoint_eigenPart D hi) (eigenPart_sup_eigenPart_eq h hd hs)

/-- The parts with weights below and above one account for the full determinant.
The part of weight one contributes a factor of one. -/
theorem det_restrict_eq_mul_eigenPart [LinearOrder K] (hd : ∀ x ∈ D, F x ∈ D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd (· < 1))) *
        LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd (1 < ·))) := by
  let W := F.eigenPart D (1 ≤ ·)
  have hw : ∀ x ∈ W, F x ∈ W := eigenPart_mem_invtSubmodule hd _
  have he : F.eigenPart W (1 < ·) = F.eigenPart D (1 < ·) :=
    F.eigenPart_eigenPart_of_imp D (p := (1 ≤ ·)) (q := (1 < ·)) (fun _ h ↦ h.le)
  have hf : F.restrict (eigenPart_mem_invtSubmodule hw (· ≤ 1)) = 1 := by
    have hl : F.eigenPart W (· ≤ 1) ≤ F.eigenspace 1 := by
      dsimp only [W]
      rw [eigenPart_eigenPart]
      refine (F.eigenPart_mono D (p := fun r ↦ 1 ≤ r ∧ r ≤ 1) (q := (· = 1))
        (fun _ hr ↦ le_antisymm hr.2 hr.1)).trans ?_
      rw [eigenPart_eq_inf_eigenspace]
      exact inf_le_right
    exact restrict_eq_one_of_forall_apply_eq (le_eigenspace_one_iff.mp hl)
  rw [det_restrict_eq_mul_of_partition h hd (· < 1) (1 ≤ ·) (fun _ hh ↦ hh.not_ge)
      (fun _ ↦ lt_or_ge _ _),
    det_restrict_eq_mul_of_partition h hw (· ≤ 1) (1 < ·) (fun _ hh ↦ hh.not_gt)
      (fun _ ↦ le_or_gt _ _),
    hf, map_one, one_mul]
  exact congrArg (_ * ·) (det_restrict_congr (eigenPart_mem_invtSubmodule hw (1 < ·))
    (eigenPart_mem_invtSubmodule hd (1 < ·)) he)

end Spanning

/-- On a single weight the restriction acts by that scalar. -/
theorem restrict_eigenPart_eq_smul_one {r : K}
    (hp : ∀ x ∈ F.eigenPart D (· = r), F x ∈ F.eigenPart D (· = r)) :
    F.restrict hp =
      r • (1 : End K (F.eigenPart D (· = r))) := by
  exact LinearMap.ext fun x ↦ Subtype.ext (apply_eq_smul_of_mem_eigenPart x.property)

/-- If the eigenspaces span and all eigenvalues are positive, the determinant
on each invariant subspace is positive. -/
theorem det_restrict_pos [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V]
    (h : (⨆ r : K, F.eigenspace r) = ⊤) (hpos : ∀ r, F.HasEigenvalue r → 0 < r)
    (hd : ∀ x ∈ D, F x ∈ D) : 0 < LinearMap.det (F.restrict hd) := by
  classical
  -- At each step the remaining subspace has eigenvalues only in the smaller set.
  suffices ∀ t : Finset K, (∀ r ∈ t, 0 < r) → ∀ {U : Submodule K V} (hu : ∀ x ∈ U, F x ∈ U),
      (∀ r : K, ∀ x ∈ U, x ∈ F.eigenspace r → x ≠ 0 → r ∈ t) →
        0 < LinearMap.det (F.restrict hu) by
    refine this F.finite_hasEigenvalue.toFinset ?_ hd ?_
    · exact fun r hr ↦ hpos r (F.finite_hasEigenvalue.mem_toFinset.mp hr)
    · intro r x _ he hx
      exact F.finite_hasEigenvalue.mem_toFinset.mpr
        (hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.mpr ⟨he, hx⟩))
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ U hu hz
    have hb : U ≤ ⊥ := by
      refine le_of_forall_mem_eigenspace (le_top.trans h.ge) hu ?_
      intro r x hx he
      rw [Submodule.mem_bot]
      by_contra hne
      exact Finset.notMem_empty r (hz r x hx he hne)
    have he : F.restrict hu = 1 := by
      refine restrict_eq_one_of_forall_apply_eq (F := F) (D := U) ?_
      intro x hx
      have hx₀ := hb hx
      rw [Submodule.mem_bot] at hx₀
      rw [hx₀, map_zero]
    rw [he, map_one]
    exact one_pos
  | @insert r t _ ih =>
    intro hp U hu hz
    rw [det_restrict_eq_mul_of_partition h hu (· = r) (· ≠ r)
      (fun _ h ↦ not_not.mpr h) (fun _ ↦ eq_or_ne _ _),
      restrict_eigenPart_eq_smul_one (F := F) (D := U) (r := r)
        (eigenPart_mem_invtSubmodule hu _), LinearMap.det_smul, map_one, mul_one]
    have hpt : ∀ s ∈ t, 0 < s := fun s hs ↦ hp s (Finset.mem_insert_of_mem hs)
    refine mul_pos (pow_pos (hp r (Finset.mem_insert_self r t)) _) (ih hpt _ ?_)
    intro s x hx he hne
    refine (Finset.mem_insert.mp (hz s x (F.eigenPart_le U _ hx) he hne)).resolve_left ?_
    intro hsr
    exact hne (eq_zero_of_mem_eigenPart_of_mem_eigenspace hx he (not_not.mpr hsr))

/-- Let `F` fix `T` pointwise. If its determinant on the sum of `T` and the part of `S`
of nonnegative weight `r ≠ 1` is one, that part vanishes. -/
theorem eigenPart_eq_bot_of_det_restrict_eq_one [LinearOrder K] [IsStrictOrderedRing K]
    [FiniteDimensional K V] {S T : Submodule K V} {r : K}
    (hf : ∀ v ∈ T, F v = v) (hr : r ≠ 1) (hr0 : 0 ≤ r)
    (he : LinearMap.det (F.restrict (invtSubmodule.sup_mem (f := F) (p := T)
      (fun v hv ↦ show F v ∈ T from (hf v hv).symm ▸ hv)
      (F.eigenPart_single_mem_invtSubmodule S r))) = 1) :
    F.eigenPart S (· = r) = ⊥ := by
  have hat : ∀ v ∈ T, F v ∈ T := fun v hv ↦ (hf v hv).symm ▸ hv
  have hp := F.eigenPart_single_mem_invtSubmodule S r
  have hi : Disjoint T (F.eigenPart S (· = r)) := by
    rw [eigenPart_eq_inf_eigenspace]
    exact (disjoint_eigenspace_of_forall_apply_eq hf hr).mono_right inf_le_right
  rw [det_restrict_eq_mul hat hp hi rfl] at he
  simp only [restrict_eq_one_of_forall_apply_eq hf, restrict_eigenPart_eq_smul_one hp,
    LinearMap.det_smul, map_one, one_mul, mul_one] at he
  by_contra hne
  have : Nontrivial (F.eigenPart S (· = r)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  exact hr ((pow_eq_one_iff_of_nonneg hr0 finrank_pos.ne').mp he)

section Comparison

variable [FiniteDimensional K V] {A : Submodule K V}

private theorem det_restrict_sup_span_singleton (hd : ∀ y ∈ D, F y ∈ D)
    {x : V} {r : K} (hx : x ∉ D) (he : x ∈ F.eigenspace r) :
    ∃ h : ∀ y ∈ D ⊔ K ∙ x, F y ∈ D ⊔ K ∙ x,
      LinearMap.det (F.restrict h) = LinearMap.det (F.restrict hd) * r := by
  have h0 : x ≠ 0 := by rintro rfl; exact hx D.zero_mem
  have hm (y) (hy : y ∈ K ∙ x) : F y = r • y :=
    mem_eigenspace_iff.mp ((Submodule.span_singleton_le_iff_mem x _).mpr he hy)
  have h₁ (y) (hy : y ∈ K ∙ x) : F y ∈ K ∙ x := by
    rw [hm y hy]
    exact Submodule.smul_mem _ _ hy
  have h₂ : F.restrict h₁ = r • (1 : End K (K ∙ x)) :=
    LinearMap.ext fun y ↦ Subtype.ext (hm _ y.property)
  refine ⟨invtSubmodule.sup_mem (f := F) (p := D) (q := K ∙ x) hd h₁, ?_⟩
  rw [det_restrict_eq_mul hd h₁ ((Submodule.disjoint_span_singleton' h0).mpr hx) rfl,
    h₂, LinearMap.det_smul, map_one, finrank_span_singleton h0, pow_one, mul_one]

variable [LinearOrder K] [IsStrictOrderedRing K]
  (hs : A ≤ ⨆ r : K, F.eigenspace r) (ha : ∀ x ∈ A, F x ∈ A)
  (hd : ∀ x ∈ D, F x ∈ D) (hda : D ≤ A) (hn : F.eigenPart A (· < 1) ≤ D)

include hs hda hn

/-- Let `D ≤ A` be invariant subspaces. Suppose the eigenspaces span `A` and `D` contains
the part of `A` with eigenvalues below one. If the determinant on `D` is nonnegative,
then the determinant on `A` is at least as large. -/
theorem det_restrict_le_of_eigenPart_le (hp : 0 ≤ LinearMap.det (F.restrict hd)) :
    LinearMap.det (F.restrict hd) ≤ LinearMap.det (F.restrict ha) := by
  suffices ∀ n : ℕ, finrank K A ≤ finrank K D + n →
      LinearMap.det (F.restrict hd) ≤ LinearMap.det (F.restrict ha) from
    this (finrank K A) (Nat.le_add_left _ _)
  intro n
  induction n generalizing D with
  | zero =>
    intro h
    have he := Submodule.eq_of_le_of_finrank_le hda (by simpa using h)
    exact (det_restrict_congr hd ha he).le
  | succ n ih =>
    intro h
    by_cases he : A ≤ D
    · exact (det_restrict_congr hd ha (le_antisymm hda he)).le
    by_contra! hlt
    apply he
    refine le_of_forall_mem_eigenspace hs ha ?_
    intro r x hx hw
    by_contra hx'
    have hr : 1 ≤ r :=
      le_of_not_gt fun hr ↦ hx' (hn (mem_eigenPart_of_mem_eigenspace hx hw hr))
    obtain ⟨hb, heq⟩ := det_restrict_sup_span_singleton hd hx' hw
    have hdb : D < D ⊔ K ∙ x := lt_of_le_of_ne le_sup_left fun he' ↦
      hx' ((Submodule.span_singleton_le_iff_mem x D).mp (he' ▸ le_sup_right))
    have hdim := Submodule.finrank_lt_finrank_of_lt hdb
    have hba := sup_le hda ((Submodule.span_singleton_le_iff_mem x A).mpr hx)
    have hl := ih hb hba (hn.trans le_sup_left)
      (by rw [heq]; exact mul_nonneg hp (zero_le_one.trans hr)) (by omega)
    rw [heq] at hl
    exact hlt.not_ge ((le_mul_of_one_le_right hp hr).trans hl)

/-- Under the same inclusion of the part below one, a positive determinant on `D` at least
as large as that on `A` forces `D` to contain the part of `A` above one as well. -/
theorem eigenPart_le_of_det_restrict_le (hp : 0 < LinearMap.det (F.restrict hd))
    (hle : LinearMap.det (F.restrict ha) ≤ LinearMap.det (F.restrict hd)) :
    F.eigenPart A (1 < ·) ≤ D := by
  refine le_of_forall_mem_eigenspace ((F.eigenPart_le A _).trans hs)
    (eigenPart_mem_invtSubmodule ha _) ?_
  intro r x hx hw
  by_contra hx'
  have hr : 1 < r := by
    by_contra h
    exact hx' ((eq_zero_of_mem_eigenPart_of_mem_eigenspace hx hw h).symm ▸ D.zero_mem)
  obtain ⟨hb, heq⟩ := det_restrict_sup_span_singleton hd hx' hw
  have hA := F.eigenPart_le A (1 < ·) hx
  have hba := sup_le hda ((Submodule.span_singleton_le_iff_mem x A).mpr hA)
  have hl := det_restrict_le_of_eigenPart_le hs ha hb hba (hn.trans le_sup_left)
    (by rw [heq]; exact mul_nonneg hp.le (zero_le_one.trans hr.le))
  rw [heq] at hl
  exact (lt_mul_of_one_lt_right hp hr).not_ge (hl.trans hle)

end Comparison

end Module.End
