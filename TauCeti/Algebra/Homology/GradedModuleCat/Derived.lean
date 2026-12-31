/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.GradedModuleCat.Minimal
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso.Split

/-!
# Minimal complexes in the derived category

For two minimal K-projective cochain complexes of graded modules whose terms are bounded
below in internal degree, every derived isomorphism lifts to an isomorphism of complexes
(`HomologicalComplex.IsGradedMinimal.exists_iso_Q_map_eq`). The lift need not be unique.

For a minimal K-projective cochain complex of graded modules, the differential out of
an internally bounded-below term vanishes if all homology projections in higher degrees
split (`HomologicalComplex.IsGradedMinimal.d_eq_zero_of_isSplitEpi_homologyπ_gt`).

We use the Tau Ceti contributors’ `CochainComplex.IsKProjective.Q_map_surjective` and Mathlib’s
`CochainComplex.IsKProjective.quasiIso_iff`.
Rigidity follows from
`HomologicalComplex.IsGradedMinimal.isIso_hom_of_homotopyEquiv` by the Tau Ceti contributors
and Richard Eager. For uniqueness up to isomorphism of the minimal free complex in the
geometric technique over a field, see J. Weyman, *Cohomology of Vector Bundles and Syzygies*,
Cambridge University Press, 2003, Proposition (5.2.5).
-/

public section

open CategoryTheory TauCeti

universe v uk uA w

namespace HomologicalComplex.IsGradedMinimal

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {K L : CochainComplex (GradedModuleCat.{v} 𝒜) ℤ}

/-- In a minimal K-projective cochain complex of graded modules, the differential out of
a term bounded below in internal degree vanishes if all higher homology projections split. -/
theorem d_eq_zero_of_isSplitEpi_homologyπ_gt [K.IsKProjective] (hK : K.IsGradedMinimal)
    {i b : ℤ} (hb : ∀ p < b, (K.X i).grading.piece p = ⊥)
    (h : ∀ n > i, IsSplitEpi (K.homologyπ n)) (j : ℤ) : K.d i j = 0 := by
  obtain ⟨M, q, hq, hd⟩ := K.exists_quasiIso_d_eq_zero_of_isSplitEpi_homologyπ_gt i h
  obtain ⟨s, ⟨hs⟩⟩ := CochainComplex.IsKProjective.exists_homotopy_comp (𝟙 K) q
  have := hK.isIso_f_of_homotopy_id hb hs
  apply Limits.zero_of_epi_comp ((s ≫ q).f i)
  rw [comp_f, Category.assoc, q.comm, hd i le_rfl j]
  simp

variable [HasDerivedCategory.{w} (GradedModuleCat.{v} 𝒜)]

/-- Let `K` and `L` be minimal K-projective cochain complexes of graded modules. Suppose each
term of each complex is bounded below in internal degree. Then every prescribed isomorphism
between their images in the derived category lifts to an isomorphism of complexes.
The lift need not be unique. -/
theorem exists_iso_Q_map_eq [K.IsKProjective] [L.IsKProjective] (hK : K.IsGradedMinimal)
    (hL : L.IsGradedMinimal) (hbK : ∀ i, ∃ b : ℤ, ∀ p < b, (K.X i).grading.piece p = ⊥)
    (hbL : ∀ i, ∃ b : ℤ, ∀ p < b, (L.X i).grading.piece p = ⊥)
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    ∃ f : K ≅ L, DerivedCategory.Q.map f.hom = e.hom := by
  obtain ⟨f, hf⟩ := CochainComplex.IsKProjective.Q_map_surjective K L e.hom
  have : IsIso (DerivedCategory.Q.map f) := hf ▸ inferInstance
  have : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).1 this
  obtain ⟨h, rfl⟩ := (CochainComplex.IsKProjective.quasiIso_iff f).1 this
  have := hK.isIso_hom_of_homotopyEquiv hL hbK hbL h
  exact ⟨asIso h.hom, by rw [asIso_hom, hf]⟩

end HomologicalComplex.IsGradedMinimal
