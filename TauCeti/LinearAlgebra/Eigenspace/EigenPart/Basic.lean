/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Order.SupIndep

/-!
# Parts of a subspace selected by eigenvalues

`Module.End.eigenPart` intersects a subspace with the sum of the eigenspaces
for a chosen set of eigenvalues. This construction works for every endomorphism.

When the eigenspaces span a finite-dimensional space, each partition of the
eigenvalues splits every invariant subspace. For a map diagonal in a basis,
`Module.Basis.iSup_eigenspace_eq_top` gives the spanning hypothesis.
`Module.Basis.mem_eigenPart_iff` tests membership using coordinates.

For the transverse return argument, apply
`TauCeti.isSemisimple_of_iSup_eigenspace_eq_top` to the spanning identity.
Then apply `Module.End.IsSemisimple.exists_equivariant_retraction`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5, pp. 372–376,
  Propositions 8.2–8.3, pp. 377–380, and §10, pp. 386–387.
-/

public noncomputable section

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F : End K V} {D : Submodule K V}

/-- The part of `D` in the sum of the eigenspaces whose eigenvalues satisfy `p`. -/
def eigenPart (F : End K V) (D : Submodule K V) (p : K → Prop) : Submodule K V :=
  D ⊓ ⨆ (r : K) (_ : p r), F.eigenspace r

/-- The formula for a part as an intersection of subspaces. -/
theorem eigenPart_def (F : End K V) (D : Submodule K V) (p : K → Prop) :
    F.eigenPart D p = D ⊓ ⨆ (r : K) (_ : p r), F.eigenspace r := (rfl)

/-- Membership requires both the subspace condition and the eigenspace sum condition. -/
@[simp] theorem mem_eigenPart_iff {p : K → Prop} {x : V} :
    x ∈ F.eigenPart D p ↔ x ∈ D ∧ x ∈ ⨆ (r : K) (_ : p r), F.eigenspace r :=
  Submodule.mem_inf

/-- Every part of a subspace lies in that subspace. -/
theorem eigenPart_le (F : End K V) (D : Submodule K V) (p : K → Prop) :
    F.eigenPart D p ≤ D := inf_le_left

/-- Enlarging the set of allowed eigenvalues enlarges the part. -/
theorem eigenPart_mono (F : End K V) (D : Submodule K V) {p q : K → Prop}
    (h : ∀ r, p r → q r) : F.eigenPart D p ≤ F.eigenPart D q :=
  inf_le_inf_left _ (iSup₂_le fun r hr ↦ le_iSup₂_of_le r (h r hr) le_rfl)

/-- Selecting two parts in succession keeps the weights that pass both tests. -/
theorem eigenPart_eigenPart (F : End K V) (D : Submodule K V) (p q : K → Prop) :
    F.eigenPart (F.eigenPart D p) q = F.eigenPart D (fun r ↦ p r ∧ q r) := by
  rw [eigenPart_def, eigenPart_def, eigenPart_def, inf_assoc]
  simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using
    congrArg (D ⊓ ·) (F.eigenspaces_iSupIndep.biSup_inf_biSup {r | p r} {r | q r})

/-- A stronger second condition makes the first condition redundant. -/
theorem eigenPart_eigenPart_of_imp (F : End K V) (D : Submodule K V) {p q : K → Prop}
    (h : ∀ r, q r → p r) : F.eigenPart (F.eigenPart D p) q = F.eigenPart D q := by
  rw [eigenPart_eigenPart]
  exact congrArg (F.eigenPart D) (funext fun r ↦ propext (and_iff_right_of_imp (h r)))

/-- An eigenvector in `D` belongs to each part that contains its eigenvalue. -/
theorem mem_eigenPart_of_mem_eigenspace {p : K → Prop} {r : K} {x : V} (hx : x ∈ D)
    (he : x ∈ F.eigenspace r) (hr : p r) : x ∈ F.eigenPart D p :=
  ⟨hx, Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr he)⟩

/-- The part for one weight is the intersection with its eigenspace. -/
theorem eigenPart_eq_inf_eigenspace (F : End K V) (D : Submodule K V) (r : K) :
    F.eigenPart D (· = r) = D ⊓ F.eigenspace r := by
  simp [eigenPart]

/-- If all eigenvalues are positive, a nonzero part of weight `r` forces `0 < r`. -/
theorem pos_of_eigenPart_ne_bot [LT K] (hpos : ∀ r, F.HasEigenvalue r → 0 < r)
    {r : K} (hne : F.eigenPart D (· = r) ≠ ⊥) : 0 < r := by
  apply hpos r
  rw [hasEigenvalue_iff]
  intro hr
  apply hne
  rw [eigenPart_eq_inf_eigenspace, hr, inf_bot_eq]

/-- The endomorphism acts by the scalar `r` on its part of weight `r`. -/
theorem apply_eq_smul_of_mem_eigenPart {r : K} {x : V} (hx : x ∈ F.eigenPart D (· = r)) :
    F x = r • x :=
  mem_eigenspace_iff.mp ((F.eigenPart_eq_inf_eigenspace D r).le hx).2

/-- The part of weight `r` is invariant even if `D` is not invariant. -/
theorem eigenPart_single_mem_invtSubmodule (F : End K V) (D : Submodule K V) (r : K) :
    F.eigenPart D (· = r) ∈ F.invtSubmodule := by
  rw [mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [apply_eq_smul_of_mem_eigenPart hx]
  exact Submodule.smul_mem _ _ hx

/-- Each part of an invariant subspace is invariant. -/
theorem eigenPart_mem_invtSubmodule (hd : ∀ x ∈ D, F x ∈ D) (p : K → Prop) :
    F.eigenPart D p ∈ F.invtSubmodule := by
  let W := ⨆ (r : K) (_ : p r), F.eigenspace r
  have hw : W ≤ W.comap F := by
    refine iSup₂_le fun r hr x hx ↦ ?_
    rw [Submodule.mem_comap, mem_eigenspace_iff.mp hx]
    exact W.smul_mem r (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr hx))
  exact fun x hx ↦ ⟨hd x hx.1, hw hx.2⟩

/-- Disjoint sets of weights give disjoint parts. -/
theorem disjoint_eigenPart (F : End K V) (D : Submodule K V) {p q : K → Prop}
    (h : ∀ r, p r → ¬q r) : Disjoint (F.eigenPart D p) (F.eigenPart D q) := by
  have hpq : Disjoint {r | p r} {r | q r} := Set.disjoint_left.mpr fun _ ↦ h _
  exact (F.eigenspaces_iSupIndep.disjoint_biSup_biSup hpq).mono inf_le_right inf_le_right

/-- If a part excludes a weight, it has zero intersection with that eigenspace. -/
theorem eq_zero_of_mem_eigenPart_of_mem_eigenspace {p : K → Prop} {r : K} {x : V}
    (hx : x ∈ F.eigenPart D p) (he : x ∈ F.eigenspace r) (hr : ¬p r) : x = 0 :=
  Submodule.disjoint_def.mp (F.eigenspaces_iSupIndep.disjoint_biSup
    (y := {a | p a}) hr) x he hx.2

section Spanning

/-- Suppose an invariant subspace lies in the sum of the eigenspaces.
To prove that it lies in `U`, it suffices to test its eigenvectors. -/
theorem le_of_forall_mem_eigenspace (h : D ≤ ⨆ r : K, F.eigenspace r)
    (hd : ∀ x ∈ D, F x ∈ D) {U : Submodule K V}
    (he : ∀ r : K, ∀ x ∈ D, x ∈ F.eigenspace r → x ∈ U) : D ≤ U := by
  intro x hx
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (h hx)
  obtain ⟨v, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let T : End K (V ⧸ D) := D.mapQ D F (fun _ hy ↦ hd _ hy)
  have hmem (r : K) (_ : r ∈ s) : D.mkQ (v r) ∈ T.eigenspace r := by
    apply mem_eigenspace_iff.mpr
    change D.mkQ (F (v r)) = r • D.mkQ (v r)
    rw [mem_eigenspace_iff.mp (v r).property, map_smul]
  have hzero : ∑ r ∈ s, D.mkQ (v r) = 0 := by
    rw [← map_sum]
    exact (Submodule.Quotient.mk_eq_zero D).mpr hx
  have hv := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp T.eigenspaces_iSupIndep
    s _ hmem hzero
  exact U.sum_mem fun r hr ↦
    he r _ ((Submodule.Quotient.mk_eq_zero D).mp (hv r hr)) (v r).property

variable (h : (⨆ r : K, F.eigenspace r) = ⊤)

include h

/-- If the two predicates cover the field, their parts span the invariant subspace. -/
theorem eigenPart_sup_eigenPart_eq (hd : ∀ x ∈ D, F x ∈ D) {p q : K → Prop}
    (hc : ∀ r, p r ∨ q r) : F.eigenPart D p ⊔ F.eigenPart D q = D := by
  refine le_antisymm (sup_le inf_le_left inf_le_left)
    (le_of_forall_mem_eigenspace (le_top.trans h.ge) hd ?_)
  intro r x hx he
  rcases hc r with hr | hr
  · exact Submodule.mem_sup_left (mem_eigenPart_of_mem_eigenspace hx he hr)
  · exact Submodule.mem_sup_right (mem_eigenPart_of_mem_eigenspace hx he hr)

end Spanning

end Module.End

namespace Module.Basis

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F : Module.End K V} {D : Submodule K V}
  (b : Module.Basis ι K V) {a : ι → K} (hf : ∀ i, F (b i) = a i • b i)

include hf

/-- A vector lies in a part if it lies in `D` and its other coordinates vanish. -/
theorem mem_eigenPart_iff {p : K → Prop} {x : V} :
    x ∈ F.eigenPart D p ↔ x ∈ D ∧ ∀ i, ¬p (a i) → b.repr x i = 0 := by
  have hu : (⋃ r : K, ⋃ _ : p r, {i | a i = r}) = {i | p (a i)} := by
    ext i
    simp
  rw [Module.End.mem_eigenPart_iff]
  simp_rw [b.eigenspace_eq_span_image hf, ← Submodule.span_iUnion,
    ← Set.image_iUnion]
  rw [hu, b.mem_span_image]
  exact and_congr_right fun _ ↦ by simp [Set.subset_def, not_imp_comm]

/-- The coordinate test for containment of an invariant subspace. -/
theorem le_of_forall_repr_eq_zero [Finite ι] (hd : ∀ x ∈ D, F x ∈ D) {U : Submodule K V}
    (he : ∀ r : K, ∀ x ∈ D, (∀ i, a i ≠ r → b.repr x i = 0) → x ∈ U) : D ≤ U := by
  have := Module.Finite.of_basis b
  exact Module.End.le_of_forall_mem_eigenspace
      (le_top.trans (b.iSup_eigenspace_eq_top hf).ge) hd fun r x hx hy ↦
    he r x hx ((b.mem_eigenspace_iff_of_apply_eq_smul hf).mp hy)

end Module.Basis
