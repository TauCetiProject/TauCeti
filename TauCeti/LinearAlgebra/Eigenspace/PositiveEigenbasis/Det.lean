/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis.Weights
public import TauCeti.LinearAlgebra.Determinant.InvariantSum

/-!
# Determinants of positive diagonal actions

For a diagonalizable map the determinant on an invariant subspace factors
into determinants on the parts with weights below and above one. Positive
eigenvalues in an ordered field give a positive determinant.
Suppose that the action has an eigenbasis with positive eigenvalues and fixes
`T` pointwise. For a weight `r ≠ 1`, determinant one on the sum of `T` and the part
of `S` of weight `r` forces that part to vanish.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5, pp. 372–376,
  and Propositions 8.2–8.3, pp. 377–380, for the transverse comparison. See
  Lemmas 10.1–10.2, pp. 386–387, for the determinant argument.
-/

public section

open Module LinearMap

namespace Module.End

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F : Module.End K V} {D : Submodule K V}

/-- A restriction to a subspace of fixed vectors is the identity. -/
private theorem restrict_eq_one_of_forall_apply_eq (hd : ∀ x ∈ D, F x ∈ D)
    (hf : ∀ x ∈ D, F x = x) : F.restrict hd = 1 :=
  LinearMap.ext fun x ↦ Subtype.ext (hf x x.property)

section Spanning

variable [FiniteDimensional K V] (h : (⨆ r : K, F.eigenspace r) = ⊤)

include h

/-- A partition of the weights factors the determinant on an invariant subspace. -/
theorem det_restrict_eq_mul_of_partition (hd : ∀ x ∈ D, F x ∈ D)
    (p q : K → Prop) (hi : ∀ r, p r → ¬q r) (hs : ∀ r, p r ∨ q r) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd p)) *
        LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd q)) :=
  det_restrict_eq_mul _ _ hd (F.disjoint_eigenPart D hi) (eigenPart_sup_eigenPart_eq h hd hs)

/-- The parts with weights below and above one account for the full determinant.
The part of weight one contributes a factor of one. -/
theorem det_restrict_eq_mul_eigenPart [LinearOrder K] (hd : ∀ x ∈ D, F x ∈ D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd (· < 1))) *
        LinearMap.det (F.restrict (eigenPart_mem_invtSubmodule hd (1 < ·))) := by
  let W := F.eigenPart D (1 ≤ ·)
  have hw : ∀ x ∈ W, F x ∈ W := eigenPart_mem_invtSubmodule hd _
  have he : F.eigenPart W (1 < ·) = F.eigenPart D (1 < ·) := by
    have hl : (⨆ (r : K) (_ : 1 < r), F.eigenspace r) ≤
        ⨆ (r : K) (_ : 1 ≤ r), F.eigenspace r :=
      iSup₂_le fun r hr ↦ le_iSup₂_of_le r hr.le le_rfl
    simp only [W, eigenPart_def, inf_assoc, inf_eq_right.mpr hl]
  have hf : F.restrict (eigenPart_mem_invtSubmodule hw (· ≤ 1)) = 1 := by
    have hl : F.eigenPart W (· ≤ 1) ≤ F.eigenspace 1 := by
      apply le_of_eigenvectors h (eigenPart_mem_invtSubmodule hw _)
      intro r x hx hx'
      rcases lt_trichotomy r 1 with hr | hr | hr
      · rw [eq_zero_of_mem_eigenPart_of_mem_eigenspace (F.eigenPart_le W _ hx) hx' hr.not_ge]
        exact Submodule.zero_mem _
      · rwa [← hr]
      · rw [eq_zero_of_mem_eigenPart_of_mem_eigenspace hx hx' hr.not_ge]
        exact Submodule.zero_mem _
    exact restrict_eq_one_of_forall_apply_eq _ fun x hx ↦
      (mem_eigenspace_iff.mp (hl hx)).trans (one_smul K x)
  rw [det_restrict_eq_mul_of_partition h hd (· < 1) (1 ≤ ·) (fun _ hh ↦ hh.not_ge)
      (fun _ ↦ lt_or_ge _ _),
    det_restrict_eq_mul_of_partition h hw (· ≤ 1) (1 < ·) (fun _ hh ↦ hh.not_gt)
      (fun _ ↦ le_or_gt _ _),
    hf, map_one, one_mul]
  exact congrArg (_ * ·) (det_restrict_congr (eigenPart_mem_invtSubmodule hw (1 < ·))
    (eigenPart_mem_invtSubmodule hd (1 < ·)) he)

end Spanning

/-- On a single weight the restriction acts by that scalar. -/
theorem restrict_eigenPart_eq_smul_one (hd : ∀ x ∈ D, F x ∈ D) (r : K) :
    F.restrict (eigenPart_mem_invtSubmodule hd (· = r)) =
      r • (1 : End K (F.eigenPart D (· = r))) := by
  refine LinearMap.ext fun x ↦ Subtype.ext (mem_eigenspace_iff.mp ?_)
  exact ((F.eigenPart_eq_inf_eigenspace D r).le x.property).2

namespace PositiveEigenbasis

variable [LinearOrder K] [IsStrictOrderedRing K] (C : PositiveEigenbasis F ι)

include C

/-- Positive weights give a positive determinant on each invariant subspace. -/
theorem det_restrict_pos [Finite ι] (hd : ∀ x ∈ D, F x ∈ D) :
    0 < LinearMap.det (F.restrict hd) := by
  classical
  have := Module.Finite.of_basis C.b
  let := Fintype.ofFinite ι
  suffices ∀ t : Finset ι, ∀ {U : Submodule K V} (hu : ∀ x ∈ U, F x ∈ U),
      (∀ x ∈ U, ∀ i ∉ t, C.b.repr x i = 0) → 0 < LinearMap.det (F.restrict hu) from
    this Finset.univ hd (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro U hu hz
    have he : F.restrict hu = 1 := by
      apply restrict_eq_one_of_forall_apply_eq
      intro x hx
      have hx0 : x = 0 := C.b.forall_coord_eq_zero_iff.mp fun i ↦
        hz x hx i (Finset.notMem_empty _)
      rw [hx0, map_zero]
    rw [he, map_one]
    exact one_pos
  | @insert i t _ ih =>
    intro U hu hz
    rw [det_restrict_eq_mul_of_partition C.iSup_eigenspace_eq_top hu (· = C.scale i)
      (· ≠ C.scale i) (fun _ h ↦ not_not.mpr h) (fun _ ↦ eq_or_ne _ _),
      restrict_eigenPart_eq_smul_one hu, LinearMap.det_smul, map_one, mul_one]
    refine mul_pos (pow_pos (C.scale_pos i) _) (ih _ ?_)
    intro x hx j hj
    by_cases he : j = i
    · subst j
      exact (C.mem_eigenPart_iff.mp hx).2 i (not_not.mpr rfl)
    · exact hz x (F.eigenPart_le U _ hx) j (Finset.mem_insert.not.mpr (not_or.mpr ⟨he, hj⟩))

variable {S T : Submodule K V} {r : K}
  (hf : ∀ v ∈ T, F v = v) (hr : r ≠ 1)

include hf hr

/-- Suppose that `F` has an eigenbasis with positive eigenvalues and fixes `T`
pointwise. If its determinant on the sum of `T` and the part of `S` of weight
`r ≠ 1` is one, that part vanishes. -/
theorem eigenPart_eq_bot_of_det_restrict_eq_one [FiniteDimensional K V]
    (hs : ∀ v ∈ S, F v ∈ S)
    (hd : ∀ v ∈ T ⊔ F.eigenPart S (· = r), F v ∈ T ⊔ F.eigenPart S (· = r))
    (he : LinearMap.det (F.restrict hd) = 1) : F.eigenPart S (· = r) = ⊥ := by
  have hat : ∀ v ∈ T, F v ∈ T := fun v hv ↦ (hf v hv).symm ▸ hv
  have ht' := restrict_eq_one_of_forall_apply_eq hat hf
  rw [det_restrict_eq_mul hat (eigenPart_mem_invtSubmodule hs (· = r)) hd
    (disjoint_eigenPart_eq hf hr) rfl,
    ht', restrict_eigenPart_eq_smul_one hs, LinearMap.det_smul,
    map_one, map_one, one_mul, mul_one] at he
  by_contra hne
  have : Nontrivial (F.eigenPart S (· = r)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  exact hr ((pow_eq_one_iff_of_nonneg (C.pos_of_eigenPart_ne_bot hne).le finrank_pos.ne').mp he)

end PositiveEigenbasis

end Module.End
