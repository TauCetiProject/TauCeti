/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Category.GradedModuleCat.Reduction
public import TauCeti.RingTheory.GradedAlgebra.PositivePart
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.CategoryTheory.EpiMono

/-!
# Minimal complexes of graded modules

Let `𝒜` be an integer-indexed family of submodules of a scalar algebra. Write `A₊` for the sum
of its positive-indexed pieces (`TauCeti.positivePart`). For a complex of any shape in
`GradedModuleCat 𝒜`, `HomologicalComplex.IsGradedMinimal` means that each differential has
image in `A₊` times its target. Equivalently, every differential reduces to zero modulo `A₊`.
No decomposition of the scalar algebra is required.

By `HomologicalComplex.IsGradedMinimal.sub_mem_of_homotopy`, homotopic maps between minimal
complexes agree modulo the positive-degree part. When every term of both complexes is bounded
below in internal degree, `HomologicalComplex.IsGradedMinimal.isIso_hom_of_homotopyEquiv`
shows that the forward map of any homotopy equivalence is an isomorphism. The bounds may vary
from term to term.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
The argument generalizes the homotopy lemmas of the Tau Ceti contributors in
`TauCeti.Algebra.Category.GradedModuleCat.MinimalResolution` and parallels the radical criterion
in `TauCeti.Algebra.Homology.ModuleCat.Minimal.Basic`. The transport argument adapts
`HomologicalComplex.IsMinimal.of_iso` from the latter module.
For uniqueness of the minimal free complex in the geometric technique over a field, see
J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
Proposition (5.2.5).
-/

public section

open CategoryTheory TauCeti TauCeti.GradedModuleCat

universe v uk uA

namespace HomologicalComplex

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (GradedModuleCat.{v} 𝒜) c}

/-- A complex of graded modules is minimal if every differential takes values in `A₊` times its
target. Gradings are by `ℤ`. -/
def IsGradedMinimal (K : HomologicalComplex (GradedModuleCat.{v} 𝒜) c) : Prop :=
  ∀ i j, ∀ x : K.X i, (K.d i j).hom x ∈ positivePart 𝒜 • (⊤ : Submodule k (K.X j))

/-- Minimality, unfolded: every differential takes values in `A₊` times its target. -/
theorem isGradedMinimal_iff : K.IsGradedMinimal ↔ ∀ i j, ∀ x : K.X i,
    (K.d i j).hom x ∈ positivePart 𝒜 • (⊤ : Submodule k (K.X j)) :=
  Iff.rfl

/-- A complex with zero differentials is minimal. -/
theorem isGradedMinimal_of_d_eq_zero (h : ∀ i j, K.d i j = 0) : K.IsGradedMinimal :=
  isGradedMinimal_iff.mpr fun i j _ ↦ by simp [h]

/-- Minimality can be checked on the differentials allowed by the complex shape. -/
theorem isGradedMinimal_iff_forall_rel : K.IsGradedMinimal ↔ ∀ i j, c.Rel i j → ∀ x : K.X i,
    (K.d i j).hom x ∈ positivePart 𝒜 • (⊤ : Submodule k (K.X j)) := by
  rw [isGradedMinimal_iff]
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  by_cases hij : c.Rel i j
  · exact h i j hij
  · simp [K.shape i j hij]

/-- A complex is minimal exactly when its differentials vanish modulo `A₊`. -/
theorem isGradedMinimal_iff_positiveReduction_d_eq_zero :
    K.IsGradedMinimal ↔ ∀ i j, positiveReduction (K.d i j) = 0 := by
  simp only [isGradedMinimal_iff, positiveReduction_eq_zero_iff, positivePart_eq_iSup]

namespace IsGradedMinimal

/-- The differentials of a minimal complex vanish modulo `A₊`. -/
@[simp]
theorem positiveReduction_d_eq_zero (hK : K.IsGradedMinimal) (i j : ι) :
    positiveReduction (K.d i j) = 0 :=
  isGradedMinimal_iff_positiveReduction_d_eq_zero.mp hK i j

/-- Minimality is preserved under isomorphisms of complexes of graded modules. -/
theorem of_iso (hK : K.IsGradedMinimal) (e : K ≅ L) : L.IsGradedMinimal := by
  refine isGradedMinimal_iff.mpr fun i j x ↦ ?_
  have he := e.inv.comm_assoc i j (e.hom.f j)
  simp only [← comp_f, e.inv_hom_id, id_f, Category.comp_id] at he
  rw [← he]
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply]
  exact Submodule.map_mem_smul_top _ (e.hom.f j).hom
    (isGradedMinimal_iff.mp hK i j ((e.inv.f i).hom x))

/-- Homotopic maps between minimal complexes agree modulo `A₊`. -/
theorem sub_mem_of_homotopy (hK : K.IsGradedMinimal) (hL : L.IsGradedMinimal) {f g : K ⟶ L}
    (h : Homotopy f g) (i : ι) (x : K.X i) :
    (f.f i).hom x - (g.f i).hom x ∈
      positivePart 𝒜 • (⊤ : Submodule k (L.X i)) := by
  rw [isGradedMinimal_iff] at hK hL
  rw [← LinearMap.sub_apply, ← GradedModuleCat.hom_sub, h.sub_f_eq]
  simp only [hom_add, GradedModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply]
  exact add_mem (Submodule.map_mem_smul_top _ (h.hom (c.next i) i).hom (hK i (c.next i) x))
    (hL (c.prev i) i ((h.hom i (c.prev i)).hom x))

/-- A self-map homotopic to the identity on a minimal complex is an isomorphism if each term
is bounded below in internal degree. -/
theorem isIso_of_homotopy_id (hK : K.IsGradedMinimal)
    (hb : ∀ i, ∃ b : ℤ, ∀ p < b, (K.X i).grading.piece p = ⊥) {f : K ⟶ K}
    (h : Homotopy f (𝟙 K)) : IsIso f := by
  -- As for `HomologicalComplex.IsMinimal`, apply Nakayama to each component, here in the
  -- graded form using the lower bound instead of the Jacobson radical.
  have (i : ι) : IsIso (f.f i) := by
    obtain ⟨b, hb⟩ := hb i
    exact isIso_of_sub_id_mem_positive_smul_top hb fun x ↦ by
      simpa only [positivePart_eq_iSup, id_f, GradedModuleCat.hom_id, LinearMap.id_apply] using
        hK.sub_mem_of_homotopy hK h i x
  exact Hom.isIso_of_components f

/-- **Uniqueness of minimal complexes.** A homotopy equivalence between minimal complexes of graded
modules whose terms are bounded below in internal degree is an isomorphism of complexes. -/
theorem isIso_hom_of_homotopyEquiv (hK : K.IsGradedMinimal) (hL : L.IsGradedMinimal)
    (hbK : ∀ i, ∃ b : ℤ, ∀ p < b, (K.X i).grading.piece p = ⊥)
    (hbL : ∀ i, ∃ b : ℤ, ∀ p < b, (L.X i).grading.piece p = ⊥)
    (e : HomotopyEquiv K L) : IsIso e.hom :=
  IsIso.of_isIso_comp_of_isIso_comp (hL.isIso_of_homotopy_id hbL e.homotopyInvHomId)
    (hK.isIso_of_homotopy_id hbK e.homotopyHomInvId)

end IsGradedMinimal

end HomologicalComplex
