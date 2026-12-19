/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Diagonal actions and positive eigenbases

`Module.End.eigenPart` intersects a subspace with the sum of the eigenspaces
for a chosen set of eigenvalues. This construction works for every endomorphism.

When the eigenspaces span a finite-dimensional space, each partition of the
eigenvalues splits every invariant subspace. A `Module.End.Eigenbasis` gives
the spanning hypothesis. A `Module.End.PositiveEigenbasis` also requires each
eigenvalue on the basis to be positive.

The equivariant retraction for the transverse return argument follows by applying
`Module.End.IsSemisimple.exists_equivariant_retraction` to `C.isSemisimple`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5, pp. 372–376,
  Propositions 8.2–8.3, pp. 377–380, and §10, pp. 386–387.
-/

public noncomputable section

namespace Module.End

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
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

private theorem inf_biSup_of_indep {α ι : Type*} [CompleteLattice α] [IsModularLattice α]
    [IsCompactlyGenerated α] {f : ι → α} (hf : iSupIndep f) (p q : ι → Prop) :
    (⨆ (r : ι) (_ : p r), f r) ⊓ (⨆ (r : ι) (_ : q r), f r) =
      ⨆ (r : ι) (_ : p r ∧ q r), f r := by
  let W (s : ι → Prop) := ⨆ (r : ι) (_ : s r), f r
  let a (r : ι) := p r ∧ q r
  let b (r : ι) := p r ∧ ¬q r
  have he : W p = W a ⊔ W b := by
    refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (sup_le ?_ ?_)
    · by_cases hq : q r
      · exact le_sup_of_le_left (le_iSup₂_of_le r (show a r from ⟨hr, hq⟩) le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le r (show b r from ⟨hr, hq⟩) le_rfl)
    · exact iSup₂_le fun r hr ↦ le_iSup₂_of_le r hr.1 le_rfl
    · exact iSup₂_le fun r hr ↦ le_iSup₂_of_le r hr.1 le_rfl
  have ha : W a ≤ W q := iSup₂_le fun r hr ↦ le_iSup₂_of_le r hr.2 le_rfl
  have hb : Disjoint {r | b r} {r | q r} := Set.disjoint_left.mpr fun _ h ↦ h.2
  have hd : Disjoint (W b) (W q) := hf.disjoint_biSup_biSup hb
  change W p ⊓ W q = W a
  rw [he, sup_inf_assoc_of_le _ ha, hd.eq_bot, sup_bot_eq]

/-- Selecting two parts in succession keeps the weights that pass both tests. -/
theorem eigenPart_eigenPart (F : End K V) (D : Submodule K V) (p q : K → Prop) :
    F.eigenPart (F.eigenPart D p) q = F.eigenPart D (fun r ↦ p r ∧ q r) := by
  rw [eigenPart_def, eigenPart_def, eigenPart_def, inf_assoc]
  exact congrArg (D ⊓ ·) (inf_biSup_of_indep F.eigenspaces_iSupIndep p q)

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
@[simp] theorem eigenPart_eq_inf_eigenspace (F : End K V) (D : Submodule K V) (r : K) :
    F.eigenPart D (· = r) = D ⊓ F.eigenspace r := by
  simp [eigenPart]

/-- The endomorphism acts by the scalar `r` on its part of weight `r`. -/
theorem apply_eq_smul_of_mem_eigenPart {r : K} {x : V} (hx : x ∈ F.eigenPart D (· = r)) :
    F x = r • x :=
  mem_eigenspace_iff.mp ((F.eigenPart_eq_inf_eigenspace D r).le hx).2

/-- The part of weight `r` is invariant even if `D` is not invariant. -/
theorem eigenPart_eq_mem_invtSubmodule (F : End K V) (D : Submodule K V) (r : K) :
    F.eigenPart D (· = r) ∈ F.invtSubmodule := by
  intro x hx
  change F x ∈ F.eigenPart D (· = r)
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

variable [FiniteDimensional K V] (h : (⨆ r : K, F.eigenspace r) = ⊤)

include h

/-- To prove inclusion of an invariant subspace, it suffices to test its eigenvectors. -/
theorem le_of_forall_mem_eigenspace (hd : ∀ x ∈ D, F x ∈ D) {U : Submodule K V}
    (he : ∀ r : K, ∀ x ∈ D, x ∈ F.eigenspace r → x ∈ U) : D ≤ U := by
  rw [Submodule.eq_iSup_inf_genEigenspace 1 hd h]
  exact iSup_le fun r x hx ↦ he r x hx.1 hx.2

/-- If the two predicates cover the field, their parts span the invariant subspace. -/
theorem eigenPart_sup_eigenPart_eq (hd : ∀ x ∈ D, F x ∈ D) {p q : K → Prop}
    (hc : ∀ r, p r ∨ q r) : F.eigenPart D p ⊔ F.eigenPart D q = D := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) (le_of_forall_mem_eigenspace h hd ?_)
  intro r x hx he
  rcases hc r with hr | hr
  · exact Submodule.mem_sup_left (mem_eigenPart_of_mem_eigenspace hx he hr)
  · exact Submodule.mem_sup_right (mem_eigenPart_of_mem_eigenspace hx he hr)

end Spanning

/-- A basis of eigenvectors with their eigenvalues. -/
structure Eigenbasis (F : End K V) (ι : Type*) where
  /-- The eigenvectors. -/
  b : Basis ι K V
  /-- The eigenvalue of each basis vector. -/
  eigenvalue : ι → K
  /-- Each basis vector is an eigenvector with the specified eigenvalue. -/
  apply_basis : ∀ i, F (b i) = eigenvalue i • b i

namespace Eigenbasis

variable (C : Eigenbasis F ι)

include C

/-- The eigenspaces of `F` span `V`. -/
theorem iSup_eigenspace_eq_top : (⨆ r : K, F.eigenspace r) = ⊤ :=
  (Submodule.eq_top_iff_forall_basis_mem C.b).mpr fun i ↦
    Submodule.mem_iSup_of_mem (C.eigenvalue i) (Module.End.mem_eigenspace_iff.mpr (C.apply_basis i))

/-- The eigenspaces span the space, so the endomorphism is semisimple. -/
theorem isSemisimple : F.IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top C.iSup_eigenspace_eq_top

/-- A vector lies in a part if it lies in `D` and its other coordinates vanish. -/
theorem mem_eigenPart_iff {p : K → Prop} {x : V} :
    x ∈ F.eigenPart D p ↔ x ∈ D ∧ ∀ i, ¬p (C.eigenvalue i) → C.b.repr x i = 0 := by
  have hu : (⋃ r : K, ⋃ _ : p r, {i | C.eigenvalue i = r}) = {i | p (C.eigenvalue i)} := by
    ext i
    simp
  rw [Module.End.mem_eigenPart_iff]
  simp_rw [C.b.eigenspace_eq_span_image C.apply_basis, ← Submodule.span_iUnion,
    ← Set.image_iUnion]
  rw [hu, C.b.mem_span_image]
  exact and_congr_right fun _ ↦ by simp [Set.subset_def, not_imp_comm]

/-- A vector belongs to a single eigenspace if all other coordinates vanish. -/
theorem mem_eigenspace_iff {r : K} {x : V} :
    x ∈ F.eigenspace r ↔ ∀ i, C.eigenvalue i ≠ r → C.b.repr x i = 0 := by
  simpa only [eigenPart_eq_inf_eigenspace, top_inf_eq, Submodule.mem_top, true_and] using
    C.mem_eigenPart_iff (D := ⊤) (p := (· = r)) (x := x)

/-- The coordinate test for containment of an invariant subspace. -/
theorem le_of_forall_repr_eq_zero [Finite ι] (hd : ∀ x ∈ D, F x ∈ D) {U : Submodule K V}
    (he : ∀ r : K, ∀ x ∈ D, (∀ i, C.eigenvalue i ≠ r → C.b.repr x i = 0) → x ∈ U) : D ≤ U := by
  have := Module.Finite.of_basis C.b
  exact le_of_forall_mem_eigenspace C.iSup_eigenspace_eq_top hd fun r x hx hy ↦
    he r x hx (C.mem_eigenspace_iff.mp hy)

end Eigenbasis

/-- An eigenbasis with positive eigenvalues. -/
structure PositiveEigenbasis [LinearOrder K] (F : End K V) (ι : Type*)
    extends Eigenbasis F ι where
  /-- Each basis vector has positive weight. -/
  eigenvalue_pos : ∀ i, 0 < eigenvalue i

namespace PositiveEigenbasis

variable [LinearOrder K] (C : PositiveEigenbasis F ι)

include C in
/-- A weight of a nonzero part is positive. -/
theorem pos_of_eigenPart_ne_bot {r : K} (hne : F.eigenPart D (· = r) ≠ ⊥) : 0 < r := by
  by_contra! h
  apply hne
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [Submodule.mem_bot]
  apply C.b.forall_coord_eq_zero_iff.mp
  intro i
  exact (C.mem_eigenPart_iff.mp hx).2 i (ne_of_gt (h.trans_lt (C.eigenvalue_pos i)))

end PositiveEigenbasis

end Module.End
