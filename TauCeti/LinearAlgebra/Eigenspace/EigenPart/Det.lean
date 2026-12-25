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

variable [FiniteDimensional K D] (h : D ≤ ⨆ r : K, F.eigenspace r)

include h

/-- A partition of the weights factors the determinant on an invariant subspace. -/
theorem det_restrict_eq_mul_of_partition (hd : ∀ x ∈ D, F x ∈ D)
    (p q : K → Prop) (hi : ∀ r, p r → ¬q r) (hs : ∀ r, p r ∨ q r) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd p)) *
        LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd q)) := by
  have := Submodule.finiteDimensional_of_le (F.eigenPart_le D p)
  have := Submodule.finiteDimensional_of_le (F.eigenPart_le D q)
  exact det_restrict_eq_mul _ _ (F.disjoint_eigenPart D hi) (eigenPart_sup_eigenPart_eq h hd hs)

/-- The parts with weights below and above one account for the full determinant.
The part of weight one contributes a factor of one. -/
theorem det_restrict_eq_mul_eigenPart [LinearOrder K] (hd : ∀ x ∈ D, F x ∈ D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd (· < 1))) *
        LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd (1 < ·))) := by
  let W := F.eigenPart D (1 ≤ ·)
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le (F.eigenPart_le D _)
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
    det_restrict_eq_mul_of_partition ((F.eigenPart_le D _).trans h) hw (· ≤ 1) (1 < ·)
      (fun _ hh ↦ hh.not_gt)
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

/-- An invariant subspace in the span of the eigenspaces of a map with positive
spectrum has positive restricted determinant in finite dimension. -/
theorem det_restrict_pos [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K D]
    (h : D ≤ ⨆ r : K, F.eigenspace r) (hpos : ∀ r, F.HasEigenvalue r → 0 < r)
    (hd : ∀ x ∈ D, F x ∈ D) : 0 < LinearMap.det (F.restrict hd) := by
  classical
  -- At each step the remaining subspace has eigenvalues only in the smaller set.
  suffices ∀ t : Finset K, (∀ r ∈ t, 0 < r) → ∀ {U : Submodule K V}, U ≤ D →
      ∀ (hu : ∀ x ∈ U, F x ∈ U),
      (∀ r : K, ∀ x ∈ U, x ∈ F.eigenspace r → x ≠ 0 → r ∈ t) →
        0 < LinearMap.det (F.restrict hu) by
    have hs := finite_hasEigenvalue (F.restrict hd)
    refine this hs.toFinset ?_ le_rfl hd ?_
    · intro r hr
      obtain ⟨x, hx, hx₀⟩ := (hs.mem_toFinset.mp hr).exists_hasEigenvector
      apply hpos r
      apply hasEigenvalue_of_hasEigenvector (x := (x : V))
      rw [hasEigenvector_iff, mem_eigenspace_iff]
      exact ⟨congrArg Subtype.val (mem_eigenspace_iff.mp hx), fun e ↦ hx₀ (Subtype.ext e)⟩
    · intro r x hx he hn
      apply hs.mem_toFinset.mpr
      apply hasEigenvalue_of_hasEigenvector (x := (⟨x, hx⟩ : D))
      rw [hasEigenvector_iff, mem_eigenspace_iff]
      exact ⟨Subtype.ext (mem_eigenspace_iff.mp he), fun e ↦ hn (congrArg Subtype.val e)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ U hU hu hz
    have hb : U ≤ ⊥ := by
      refine le_of_forall_mem_eigenspace (hU.trans h) hu ?_
      intro r x hx he
      rw [Submodule.mem_bot]
      by_contra hne
      exact Finset.notMem_empty r (hz r x hx he hne)
    have : Subsingleton U := Submodule.subsingleton_iff_eq_bot.mpr (bot_unique hb)
    rw [Subsingleton.elim (F.restrict hu) 1, map_one]
    exact one_pos
  | @insert r t _ ih =>
    intro hp U hU hu hz
    have := Submodule.finiteDimensional_of_le hU
    have := Submodule.finiteDimensional_of_le (F.eigenPart_le U (· = r))
    rw [det_restrict_eq_mul_of_partition (hU.trans h) hu (· = r) (· ≠ r)
      (fun _ h ↦ not_not.mpr h) (fun _ ↦ eq_or_ne _ _),
      restrict_eigenPart_eq_smul_one (F := F) (D := U) (r := r)
        (eigenPart_mem_invtSubmodule hu _), LinearMap.det_smul, map_one, mul_one]
    have hpt : ∀ s ∈ t, 0 < s := fun s hs ↦ hp s (Finset.mem_insert_of_mem hs)
    refine mul_pos (pow_pos (hp r (Finset.mem_insert_self r t)) _)
      (ih hpt ((F.eigenPart_le U _).trans hU) _ ?_)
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

variable {A : Submodule K V} [FiniteDimensional K A]

variable [LinearOrder K] [IsStrictOrderedRing K]
  (hs : A ≤ ⨆ r : K, F.eigenspace r) (ha : ∀ x ∈ A, F x ∈ A)
  (hd : ∀ x ∈ D, F x ∈ D) (hda : D ≤ A) (hn : F.eigenPart A (· < 1) ≤ D)

include hs hda hn

/-- Let `D ≤ A` be invariant subspaces. Suppose the eigenspaces span `A` and `D` contains
the part of `A` with eigenvalues below one. If the determinant on `D` is nonnegative,
then the determinant on `A` is at least as large. -/
theorem det_restrict_le_of_eigenPart_le (hp : 0 ≤ LinearMap.det (F.restrict hd)) :
    LinearMap.det (F.restrict hd) ≤ LinearMap.det (F.restrict ha) := by
  let : WellFoundedGT (Set.Iic A) :=
    A.mapIic.symm.strictMono.wellFoundedGT
  suffices ∀ B : Set.Iic A, ∀ hb : ∀ x ∈ B.val, F x ∈ B.val,
      F.eigenPart A (· < 1) ≤ B.val → 0 ≤ LinearMap.det (F.restrict hb) →
      LinearMap.det (F.restrict hb) ≤ LinearMap.det (F.restrict ha) from
    this ⟨D, hda⟩ hd hn hp
  intro B
  induction B using WellFoundedGT.induction with
  | _ B ih =>
    intro hb hn' hp'
    by_cases he : A ≤ B.val
    · exact (det_restrict_congr hb ha (le_antisymm B.property he)).le
    by_contra! hlt
    apply he
    refine le_of_forall_mem_eigenspace hs ha ?_
    intro r x hx hw
    by_contra hx'
    have hr : 1 ≤ r :=
      le_of_not_gt fun hr ↦ hx' (hn' (mem_eigenPart_of_mem_eigenspace hx hw hr))
    have : FiniteDimensional K B.val := Submodule.finiteDimensional_of_le B.property
    obtain ⟨hc, heq⟩ := det_restrict_sup_span_singleton hb hx' hw
    have hca := sup_le B.property ((Submodule.span_singleton_le_iff_mem x A).mpr hx)
    have hl := ih ⟨_, hca⟩ (Submodule.lt_sup_iff_notMem.mpr hx') hc (hn'.trans le_sup_left)
      (by rw [heq]; exact mul_nonneg hp' (zero_le_one.trans hr))
    rw [heq] at hl
    exact hlt.not_ge ((le_mul_of_one_le_right hp' hr).trans hl)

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
  have : FiniteDimensional K D := Submodule.finiteDimensional_of_le hda
  obtain ⟨hb, heq⟩ := det_restrict_sup_span_singleton hd hx' hw
  have hA := F.eigenPart_le A (1 < ·) hx
  have hba := sup_le hda ((Submodule.span_singleton_le_iff_mem x A).mpr hA)
  have hl := det_restrict_le_of_eigenPart_le hs ha hb hba (hn.trans le_sup_left)
    (by rw [heq]; exact mul_nonneg hp.le (zero_le_one.trans hr.le))
  rw [heq] at hl
  exact (lt_mul_of_one_lt_right hp hr).not_ge (hl.trans hle)

end Comparison

end Module.End
