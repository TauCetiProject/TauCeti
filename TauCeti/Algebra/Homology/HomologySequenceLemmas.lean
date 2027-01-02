/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Lemmas on the homology sequence of a short exact sequence of complexes

Let `φ : S₁ ⟶ S₂` be a morphism between two short exact sequences of homological complexes in an
abelian category. Mathlib's `HomologicalComplex.HomologySequence.quasiIso_τ₃` shows that `φ.τ₃`
is a quasi-isomorphism when `φ.τ₁` and `φ.τ₂` are. This file proves the corresponding statement
for the middle map: `φ.τ₂` is a quasi-isomorphism when `φ.τ₁` and `φ.τ₃` are. This lets one
transfer a quasi-isomorphism to the middle terms of short exact sequences after comparing their
outer terms, as for the short exact sequences associated with maps of mapping cones. It also proves
the degreewise statements for the left map `φ.τ₁`, which are the dimension-shifting steps that
compare the homology of a kernel with that of a cokernel one degree lower. For a single short
exact sequence, it characterizes when either of its maps is a quasi-isomorphism by acyclicity of
the opposite outer term, and, when every degree has a successor and a predecessor, the acyclicity
of its middle term by the invertibility of its connecting maps.

Let `S : A ⟶ X ⟶ Q` be a short exact sequence of complexes and `b : X ⟶ Y` a quasi-isomorphism
such that the composite `A ⟶ X ⟶ Y` is an epimorphism, with kernel `K` presented by a second short
exact sequence `T : K ⟶ A ⟶ Y`. Then the connecting map `Hᵢ(Q) ⟶ Hⱼ(A)` of `S` lifts along
`K ⟶ A` to an isomorphism `Hᵢ(Q) ≅ Hⱼ(K)`: it is the connecting map of the short exact sequence
`K ⟶ ker b ⟶ Q` (`TauCeti.kernelCokernelCompSequence_shortExact_of_mono_of_epi`), whose middle
term is acyclic because `b` is an epimorphic quasi-isomorphism. This computes the relative homology
of a pair whose subspace maps surjectively on chains onto a space weakly equivalent to the ambient
space, for instance when the subspace is a covering space of it with nonempty fibres: the relative
homology is then the shifted homology of the kernel of that surjection.

It computes the connecting map of a short exact sequence of complexes on all cycles of the third
term at once: pulling back the degreewise epimorphism onto the third term along its cycles gives an
epimorphism onto the cycles together with the lifts that the definition of the connecting map
needs.

It also proves that the connecting maps of a `3 × 3` diagram of complexes with short exact rows
and short exact outer columns anticommute. The two composites from the homology of one corner to
that of the opposite corner differ by a sign. Both composites factor through the connecting maps of
two auxiliary short exact sequences, `ker (X₂₂ ⟶ X₃₃) ⟶ X₂₂ ⟶ X₃₃` and
`X₁₁ ⟶ X₁₂ ⊞ X₂₁ ⟶ ker (X₂₂ ⟶ X₃₃)`, and the sign is that of the first map `(f, -f)` of the
second one. This is the sign rule behind the compatibility of products with connecting maps in each
variable, such as for the cup product in Tate cohomology.

## Main results

* `HomologicalComplex.HomologySequence.mono_homologyMap_τ₂`,
  `HomologicalComplex.HomologySequence.epi_homologyMap_τ₂`,
  `HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂`: sufficient conditions for `φ.τ₂`
  to induce a mono, epi or iso in a given degree.
* `HomologicalComplex.HomologySequence.quasiIso_τ₂`: if `φ.τ₁` and `φ.τ₃` are
  quasi-isomorphisms, so is `φ.τ₂`.
* `HomologicalComplex.HomologySequence.mono_homologyMap_τ₁`,
  `HomologicalComplex.HomologySequence.epi_homologyMap_τ₁`,
  `HomologicalComplex.HomologySequence.isIso_homologyMap_τ₁`: sufficient conditions for `φ.τ₁`
  to induce a mono, epi or iso in a given degree.
* `HomologicalComplex.HomologySequence.quasiIso_τ₁`: if `φ.τ₂` and `φ.τ₃` are
  quasi-isomorphisms, so is `φ.τ₁`.
* `CategoryTheory.ShortComplex.ShortExact.quasiIso_f_iff`,
  `CategoryTheory.ShortComplex.ShortExact.quasiIso_g_iff`: in a short exact sequence of
  complexes, the first map is a quasi-isomorphism if and only if the third term is acyclic, and
  the second map is one if and only if the first term is acyclic.
* `CategoryTheory.ShortComplex.ShortExact.quasiIsoAt_g`: the degreewise form, read off from the
  long exact homology sequence: the second map is a quasi-isomorphism in degree `i` as soon as the
  first term is exact in degree `i` and in the degree following `i`.
* `CategoryTheory.ShortComplex.ShortExact.epi_homologyMap_g`: the second map is surjective on
  homology in degree `i` when the first term is exact in the degrees following `i`.
* `CategoryTheory.ShortComplex.ShortExact.exactAt_X₃_of_exactAt_X₂`: in a short exact sequence of
  chain complexes with isomorphic outer terms, exactness of the middle term below degree `n` passes
  to the outer terms.
* `CategoryTheory.ShortComplex.ShortExact.acyclic_X₂_iff_forall_isIso_δ`: when every degree has a
  successor and a predecessor, the middle term is acyclic if and only if every connecting map is
  an isomorphism.
* `CategoryTheory.ShortComplex.ShortExact.exists_cycles_lift_δ`: the connecting map of a short
  exact sequence of complexes, computed on all cycles at once through a pullback lift.
* `CategoryTheory.ShortComplex.ShortExact.homologyMap_comp_δ_of_defect`: for maps between two short
  exact sequences that commute with the differentials of the middle terms only up to a defect `h`,
  the connecting maps satisfy `H(e) ≫ δ = δ ≫ H(a) + H(h)`; the case `h = 0` is naturality.
* `CategoryTheory.ShortComplex.ShortExact.δ_eq_homologyMap_comp_shiftIso_hom_app`: the connecting
  map of a short exact sequence of cochain complexes is induced by a cochain map
  `ψ : S.X₃ ⟶ S.X₁⟦1⟧` once a section of `S.X₂ ⟶ S.X₃` in one degree has differential `σ' d + f ψ`.
* `CategoryTheory.ShortComplex.ShortExact.δ_map_shiftFunctor_comp_shiftIso_hom_app`: the connecting
  map of the shift by `n` of a short exact sequence of cochain complexes is `(-1)ⁿ` times the
  connecting map of the sequence.
* `CategoryTheory.ShortComplex.ShortExact.δ_comp_shiftMap_τ₁`: the maps of degree `n` induced on
  cohomology by a morphism into the shift by `n` of a short exact sequence commute with the
  connecting maps up to the sign `(-1)ⁿ`.
* `CategoryTheory.ShortComplex.ShortExact.liftδIso`,
  `CategoryTheory.ShortComplex.ShortExact.liftδIso_hom_comp_homologyMap`: the connecting map of a
  short exact sequence `A ⟶ X ⟶ Q` lifts to an isomorphism `Hᵢ(Q) ≅ Hⱼ(K)` along the kernel
  `K ⟶ A` of an epimorphism `A ⟶ Y` factoring through a quasi-isomorphism `X ⟶ Y`.
* `HomologicalComplex.HomologySequence.δ_comp_δ_eq_neg`: the connecting maps of a `3 × 3` diagram
  with short exact rows and short exact outer columns anticommute.
* `HomologicalComplex.HomologySequence.homologyMap_δ_add_homologyMap_δ_eq_zero`: the connecting
  maps of two sequences that receive a morphism from a common sequence `R` have sum zero, after maps
  out of the first terms whose sum extends to the middle term of `R`.
-/

public section

open CategoryTheory ComposableArrows Abelian

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

namespace HomologicalComplex

namespace HomologySequence

include hS₁ hS₂

/-- The map `φ.τ₂` is injective on homology in degree `j` if `φ.τ₁` and `φ.τ₃` are injective in
degree `j` and `φ.τ₃` is surjective in the degrees preceding `j`. -/
lemma mono_homologyMap_τ₂ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₂ : Mono (homologyMap φ.τ₁ j))
    (h₃ : Mono (homologyMap φ.τ₃ j)) :
    Mono (homologyMap φ.τ₂ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    -- The exact sequence `H_i(X₃) ⟶ H_j(X₁) ⟶ H_j(X₂) ⟶ H_j(X₃)`.
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ i j hij).δ₀.δ₀
    · exact h₁ i hij
    · exact h₂
    · exact h₃
  · have := hS₂.mono_f
    have := mono_homologyMap_of_mono_of_not_rel S₂.f j (by simpa using hj)
    exact mono_of_mono_of_mono_of_mono (mapComposableArrows₂ φ j)
      (composableArrows₂_exact hS₁ j) this h₂ h₃

/-- The map `φ.τ₂` is surjective on homology in degree `j` if `φ.τ₁` and `φ.τ₃` are surjective in
degree `j` and `φ.τ₁` is injective in the degrees following `j`. -/
lemma epi_homologyMap_τ₂ (j : ι)
    (h₁ : Epi (homologyMap φ.τ₁ j))
    (h₂ : Epi (homologyMap φ.τ₃ j))
    (h₃ : ∀ k, c.Rel j k → Mono (homologyMap φ.τ₁ k)) :
    Epi (homologyMap φ.τ₂ j) := by
  by_cases hj : ∃ k, c.Rel j k
  · obtain ⟨k, hjk⟩ := hj
    -- The exact sequence `H_j(X₁) ⟶ H_j(X₂) ⟶ H_j(X₃) ⟶ H_k(X₁)`.
    apply epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ j k hjk))
    · exact (composableArrows₅_exact hS₁ j k hjk).δlast.δlast
    · exact (composableArrows₅_exact hS₂ j k hjk).δlast.δlast
    · exact h₁
    · exact h₂
    · exact h₃ k hjk
  · have := hS₁.epi_g
    have := epi_homologyMap_of_epi_of_not_rel S₁.g j (by simpa using hj)
    exact epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ j)
      (composableArrows₂_exact hS₂ j) this h₁ h₂

/-- The map `φ.τ₂` is an isomorphism on homology in degree `j` if `φ.τ₁` and `φ.τ₃` are
isomorphisms in degree `j`, `φ.τ₃` is surjective in the degrees preceding `j`, and `φ.τ₁` is
injective in the degrees following `j`. -/
lemma isIso_homologyMap_τ₂ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₂ : IsIso (homologyMap φ.τ₁ j))
    (h₃ : IsIso (homologyMap φ.τ₃ j))
    (h₄ : ∀ k, c.Rel j k → Mono (homologyMap φ.τ₁ k)) :
    IsIso (homologyMap φ.τ₂ j) := by
  have := mono_homologyMap_τ₂ φ hS₁ hS₂ j h₁ inferInstance inferInstance
  have := epi_homologyMap_τ₂ φ hS₁ hS₂ j inferInstance inferInstance h₄
  exact isIso_of_mono_of_epi _

/-- **Two out of three for the middle map.** In a morphism of short exact sequences of complexes,
if the outer maps `φ.τ₁` and `φ.τ₃` are quasi-isomorphisms, so is the middle map `φ.τ₂`. -/
lemma quasiIso_τ₂ (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_τ₂ φ hS₁ hS₂
  all_goals infer_instance

/-- The map `φ.τ₁` is injective on homology in degree `j` if `φ.τ₂` is injective in degree `j`,
and in the degrees preceding `j` the map `φ.τ₂` is surjective and `φ.τ₃` is injective. -/
lemma mono_homologyMap_τ₁ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₂ : ∀ i, c.Rel i j → Mono (homologyMap φ.τ₃ i))
    (h₃ : Mono (homologyMap φ.τ₂ j)) :
    Mono (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    -- The exact sequence `H_i(X₂) ⟶ H_i(X₃) ⟶ H_j(X₁) ⟶ H_j(X₂)`.
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δ₀.δlast
    · exact (composableArrows₅_exact hS₂ i j hij).δ₀.δlast
    · exact h₁ i hij
    · exact h₂ i hij
    · exact h₃
  · -- With no preceding degree, `H_j(X₁) ⟶ H_j(X₂)` is injective.
    have := hS₁.mono_f
    have := mono_homologyMap_of_mono_of_not_rel S₁.f j (by simpa using hj)
    have h := (homologyFunctor C c j).congr_map φ.comm₁₂
    simp only [homologyFunctor_map, homologyMap_comp] at h
    exact mono_of_mono_fac h

/-- The map `φ.τ₁` is surjective on homology in degree `j` if `φ.τ₂` is surjective and `φ.τ₃` is
injective in degree `j`, and `φ.τ₃` is surjective in the degrees preceding `j`. -/
lemma epi_homologyMap_τ₁ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₂ : Epi (homologyMap φ.τ₂ j))
    (h₃ : Mono (homologyMap φ.τ₃ j)) :
    Epi (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    -- The exact sequence `H_i(X₃) ⟶ H_j(X₁) ⟶ H_j(X₂) ⟶ H_j(X₃)`.
    apply epi_of_epi_of_epi_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ i j hij).δ₀.δ₀
    · exact h₁ i hij
    · exact h₂
    · exact h₃
  · have := hS₂.mono_f
    have := mono_homologyMap_of_mono_of_not_rel S₂.f j (by simpa using hj)
    exact epi_of_mono_of_epi_of_mono (mapComposableArrows₂ φ j)
      (composableArrows₂_exact hS₁ j) (composableArrows₂_exact hS₂ j) this h₂ h₃

/-- The map `φ.τ₁` is an isomorphism on homology in degree `j` if `φ.τ₂` is an isomorphism and
`φ.τ₃` is injective in degree `j`, and in the degrees preceding `j` the map `φ.τ₂` is surjective
and `φ.τ₃` is an isomorphism. -/
lemma isIso_homologyMap_τ₁ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₂ : ∀ i, c.Rel i j → IsIso (homologyMap φ.τ₃ i))
    (h₃ : IsIso (homologyMap φ.τ₂ j))
    (h₄ : Mono (homologyMap φ.τ₃ j)) :
    IsIso (homologyMap φ.τ₁ j) := by
  have := mono_homologyMap_τ₁ φ hS₁ hS₂ j h₁ (fun i hij ↦ have := h₂ i hij; inferInstance)
    inferInstance
  have := epi_homologyMap_τ₁ φ hS₁ hS₂ j (fun i hij ↦ have := h₂ i hij; inferInstance)
    inferInstance h₄
  exact isIso_of_mono_of_epi _

/-- **Two out of three for the left map.** In a morphism of short exact sequences of complexes, if
`φ.τ₂` and `φ.τ₃` are quasi-isomorphisms, so is the left map `φ.τ₁`. -/
lemma quasiIso_τ₁ (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_τ₁ φ hS₁ hS₂
  all_goals infer_instance

end HomologySequence

end HomologicalComplex

/-! ### Short exact sequences with an acyclic outer term -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex

variable {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
include hS

/-- In a short exact sequence of complexes, the first map is a quasi-isomorphism if and only if
the third term is acyclic. -/
lemma quasiIso_f_iff : _root_.QuasiIso S.f ↔ S.X₃.Acyclic := by
  refine ⟨hS.acyclic_X₃, fun h ↦ (_root_.quasiIso_iff _).2 fun j ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (HomologicalComplex.homologyMap S.f j) :=
    (hS.homology_exact₂ j).epi_f ((h j).isZero_homology.eq_of_tgt _ _)
  have : Mono (HomologicalComplex.homologyMap S.f j) := by
    by_cases! hj : ∃ i, c.Rel i j
    · obtain ⟨i, hij⟩ := hj
      exact (hS.homology_exact₁ i j hij).mono_g ((h i).isZero_homology.eq_of_src _ _)
    · have := hS.mono_f
      exact mono_homologyMap_of_mono_of_not_rel S.f j hj
  exact isIso_of_mono_of_epi _

/-- In a short exact sequence of complexes, the second map is surjective on homology in degree `i`
as soon as the first term is exact in every degree following `i`. -/
lemma epi_homologyMap_g (i : ι) (h : ∀ j, c.Rel i j → S.X₁.ExactAt j) :
    Epi (HomologicalComplex.homologyMap S.g i) := by
  by_cases! hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    exact (hS.homology_exact₃ i j hij).epi_f ((h j hij).isZero_homology.eq_of_tgt _ _)
  · have := hS.epi_g
    exact epi_homologyMap_of_epi_of_not_rel S.g i hi

/-- In a short exact sequence of complexes, the second map is a quasi-isomorphism in degree `i` as
soon as the first term is exact in degree `i` and in the degree following `i`. -/
lemma quasiIsoAt_g (i : ι) (h₁ : S.X₁.ExactAt i) (h₂ : ∀ j, c.Rel i j → S.X₁.ExactAt j) :
    QuasiIsoAt S.g i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap S.g i) :=
    (hS.homology_exact₂ i).mono_g (h₁.isZero_homology.eq_of_src _ _)
  have := hS.epi_homologyMap_g i h₂
  exact isIso_of_mono_of_epi _

/-- In a short exact sequence of complexes, the second map is a quasi-isomorphism if and only if
the first term is acyclic. -/
lemma quasiIso_g_iff : _root_.QuasiIso S.g ↔ S.X₁.Acyclic :=
  ⟨hS.acyclic_X₁, fun h ↦ (_root_.quasiIso_iff _).2 fun i ↦ hS.quasiIsoAt_g i (h i) fun j _ ↦ h j⟩

end CategoryTheory.ShortComplex.ShortExact

/-! ### Short exact sequences of chain complexes with isomorphic outer terms -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex (ChainComplex C ℕ)}

/-- In a short exact sequence `0 ⟶ D ⟶ E ⟶ D ⟶ 0` of chain complexes, if `E` is exact in every
degree below `n`, then so is `D`. -/
lemma exactAt_X₃_of_exactAt_X₂ (hS : S.ShortExact) (e : S.X₁ ≅ S.X₃) {n : ℕ}
    (h : ∀ i < n, S.X₂.ExactAt i) {i : ℕ} (hi : i < n) : S.X₃.ExactAt i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    refine hS.exactAt_X₃ i ((h i hi).isZero_homology.epi _) fun j hj ↦ ?_
    have hj' : j + 1 = i := by simpa using hj
    exact ((ih j (by omega) (by omega)).isZero_homology.of_iso
      ((HomologicalComplex.homologyFunctor C _ j).mapIso e)).mono _

end CategoryTheory.ShortComplex.ShortExact

/-! ### Short exact sequences with an acyclic middle term -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

/-- In a short exact sequence of complexes in which every degree has a successor and a
predecessor, such as cochain complexes indexed by `ℤ`, the middle term is acyclic if and only if
every connecting map is an isomorphism. -/
lemma acyclic_X₂_iff_forall_isIso_δ (hsucc : ∀ i, ∃ j, c.Rel i j)
    (hpred : ∀ j, ∃ i, c.Rel i j) :
    S.X₂.Acyclic ↔ ∀ i j (hij : c.Rel i j), IsIso (hS.δ i j hij) := by
  refine ⟨fun h i j hij ↦ hS.isIso_δ i j hij (h i).isZero_homology (h j).isZero_homology,
    fun h i ↦ ?_⟩
  obtain ⟨k, hki⟩ := hpred i
  obtain ⟨j, hij⟩ := hsucc i
  have := h k i hki
  have := h i j hij
  -- The connecting map into degree `i` is onto, so `H(S.f)` vanishes in degree `i`; the one out
  -- of degree `i` is injective, so `H(S.g)` vanishes there; exactness at `H(S.X₂)` concludes.
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hS.homology_exact₂ i).isZero_X₂ ((hS.homology_exact₁ k i hki).epi_f_iff.1 inferInstance)
    ((hS.homology_exact₃ i j hij).mono_g_iff.1 inferInstance)

end CategoryTheory.ShortComplex.ShortExact

/-! ### The connecting map on all cycles at once -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex Limits

variable {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

/-- The data computing the connecting map of a short exact sequence `S` of complexes on all
cycles of `S.X₃` at once: the pullback of `S.X₂.X i ⟶ S.X₃.X i` along the cycles of `S.X₃` gives
an epimorphism `a₃` onto the cycles, a lift `a₂` of it to `S.X₂`, and a lift `a₁` of the
differential of `a₂` to `S.X₁`, whose class is the connecting map applied to `a₃`. -/
lemma exists_cycles_lift_δ {i j : ι} (hij : c.Rel i j) :
    ∃ (P : C) (a₃ : P ⟶ S.X₃.cycles i) (a₂ : P ⟶ S.X₂.X i) (a₁ : P ⟶ S.X₁.X j)
      (_ : a₂ ≫ S.g.f i = a₃ ≫ S.X₃.iCycles i) (_ : a₁ ≫ S.f.f j = a₂ ≫ S.X₂.d i j)
      (ha₁ : a₁ ≫ S.X₁.d j (c.next j) = 0), Epi a₃ ∧
        a₃ ≫ S.X₃.homologyπ i ≫ hS.δ i j hij =
          S.X₁.liftCycles a₁ (c.next j) rfl ha₁ ≫ S.X₁.homologyπ j := by
  have hi := (shortExact_iff_degreewise_shortExact S).1 hS i
  have hj := (shortExact_iff_degreewise_shortExact S).1 hS j
  have : Epi (S.g.f i) := hi.epi_g
  have := hj.mono_f
  have : Mono (S.f.f (c.next j)) := ((shortExact_iff_degreewise_shortExact S).1 hS _).mono_f
  let a₃ := pullback.snd (S.g.f i) (S.X₃.iCycles i)
  let a₂ := pullback.fst (S.g.f i) (S.X₃.iCycles i)
  have h₂ : a₂ ≫ S.g.f i = a₃ ≫ S.X₃.iCycles i := pullback.condition
  let a₁ := hj.exact.lift (a₂ ≫ S.X₂.d i j) (by
    simp only [Category.assoc]
    dsimp
    rw [← S.g.comm, reassoc_of% h₂, iCycles_d, comp_zero])
  have h₁ : a₁ ≫ S.f.f j = a₂ ≫ S.X₂.d i j := hj.exact.lift_f _ _
  have ha₁ : a₁ ≫ S.X₁.d j (c.next j) = 0 := by
    rw [← cancel_mono (S.f.f (c.next j)), Category.assoc, ← S.f.comm, reassoc_of% h₁]
    simp
  refine ⟨_, a₃, a₂, a₁, h₂, h₁, ha₁, inferInstance, ?_⟩
  -- `δ_eq` computes `δ` on the cycles lifting `a₃ ≫ iCycles`, which are `a₃` itself
  have e₃ : S.X₃.liftCycles (a₃ ≫ S.X₃.iCycles i) j (c.next_eq' hij) (by simp) = a₃ := by
    simp [← cancel_mono (S.X₃.iCycles i)]
  have := hS.δ_eq i j hij (a₃ ≫ S.X₃.iCycles i) (by simp) a₂ h₂ a₁ h₁ _ rfl
  rwa [e₃] at this

end CategoryTheory.ShortComplex.ShortExact

/-! ### Maps that commute with the differential up to a defect

Let `S` and `T` be short exact sequences of complexes, with morphisms of complexes
`a : S.X₁ ⟶ T.X₁` and `e : S.X₃ ⟶ T.X₃`, and let `b` be compatible maps between the terms of `S.X₂`
and `T.X₂` that commute with the differential only up to a map `h` from the quotient complex to the
subcomplex, `b ≫ d = d ≫ b + g ≫ h ≫ f`. Then `H(e) ≫ δ = δ ≫ H(a) + H(h)`.

For `X` over `T` over a base `k`, with `K` the Koszul filtration on the absolute forms
`Ω^•_{X/k}`, an example is the multiplication by a function `r` on `T` on the sequence
`K^1/K^2 ⟶ K^0/K^2 ⟶ K^0/K^1`: it commutes with the differentials of the outer terms, and its
defect on the middle term is the exterior product with `dr`. The formula is then the Leibniz rule
for `δ` (Katz–Oda, *On the differentiation of de Rham cohomology classes with respect to
parameters*, §2). -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex Limits

variable {S T : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (hT : T.ShortExact)
  {i j : ι} (hij : c.Rel i j) (a : S.X₁ ⟶ T.X₁) (e : S.X₃ ⟶ T.X₃)
  {bi : S.X₂.X i ⟶ T.X₂.X i} {bj : S.X₂.X j ⟶ T.X₂.X j} {h : S.X₃.X i ⟶ T.X₁.X j}

include hS hT in
/-- The defect sends cycles to cycles. -/
lemma iCycles_comp_defect_comp_d (hf : S.f.f j ≫ bj = a.f j ≫ T.f.f j)
    (hd : bi ≫ T.X₂.d i j = S.X₂.d i j ≫ bj + S.g.f i ≫ h ≫ T.f.f j) (k : ι) :
    (S.X₃.iCycles i ≫ h) ≫ T.X₁.d j k = 0 := by
  have := hT.mono_f
  by_cases hij : c.Rel i j; swap
  · -- both differentials in `hd` vanish, so the defect is zero
    have := hS.epi_g
    have h0 : h = 0 := by
      rw [← cancel_epi (S.g.f i), ← cancel_mono (T.f.f j)]
      simpa [S.X₂.shape i j hij, T.X₂.shape i j hij] using hd.symm
    simp [h0]
  obtain ⟨P, p, x₂, x₁, h₂, h₁, _, _, _⟩ := hS.exists_cycles_lift_δ hij
  have := hS.mono_f
  have hx₁ : x₁ ≫ S.X₁.d j k = 0 := by
    rw [← cancel_mono (S.f.f k), Category.assoc, ← S.f.comm, reassoc_of% h₁, d_comp_d, comp_zero,
      zero_comp]
  have key : x₂ ≫ S.g.f i ≫ h ≫ T.f.f j = x₂ ≫ bi ≫ T.X₂.d i j - x₁ ≫ a.f j ≫ T.f.f j := by
    rw [hd, ← hf, reassoc_of% h₁, Preadditive.comp_add, add_sub_cancel_left]
  rw [← cancel_epi p, ← cancel_mono (T.f.f k), comp_zero, zero_comp]
  calc _ = (x₂ ≫ S.g.f i ≫ h ≫ T.f.f j) ≫ T.X₂.d j k := by simp [reassoc_of% h₂]
    _ = 0 := by simp [key, reassoc_of% hx₁]

/-- The formula `H(e) ≫ δ = δ ≫ H(a) + H(h)` on cycles. -/
lemma homologyπ_homologyMap_comp_δ_of_defect (hf : S.f.f j ≫ bj = a.f j ≫ T.f.f j)
    (hg : bi ≫ T.g.f i = S.g.f i ≫ e.f i)
    (hd : bi ≫ T.X₂.d i j = S.X₂.d i j ≫ bj + S.g.f i ≫ h ≫ T.f.f j) (k : ι)
    (hk : c.next j = k) :
    S.X₃.homologyπ i ≫ HomologicalComplex.homologyMap e i ≫ hT.δ i j hij =
      S.X₃.homologyπ i ≫ hS.δ i j hij ≫ HomologicalComplex.homologyMap a j +
        T.X₁.liftCycles (S.X₃.iCycles i ≫ h) k hk
          (hS.iCycles_comp_defect_comp_d hT a hf hd k) ≫ T.X₁.homologyπ j := by
  subst hk
  obtain ⟨P, p, x₂, x₁, h₂, h₁, hx₁, _, hδ⟩ := hS.exists_cycles_lift_δ hij
  rw [← cancel_epi p]
  have hT' := hT.δ_eq i j hij (p ≫ S.X₃.iCycles i ≫ e.f i) (by simp) (x₂ ≫ bi)
    (by rw [Category.assoc, hg, reassoc_of% h₂]) (x₁ ≫ a.f j + p ≫ S.X₃.iCycles i ≫ h)
    (by simp [hd, ← hf, reassoc_of% h₁, reassoc_of% h₂]) _ rfl
  have e₂ : T.X₃.liftCycles (p ≫ S.X₃.iCycles i ≫ e.f i) j (c.next_eq' hij) (by simp) =
      p ≫ HomologicalComplex.cyclesMap e i := by simp [← cancel_mono (T.X₃.iCycles i)]
  rw [e₂] at hT'
  rw [HomologicalComplex.homologyπ_naturality_assoc, ← Category.assoc, hT']
  simp only [Preadditive.comp_add, reassoc_of% hδ, HomologicalComplex.homologyπ_naturality]
  simp only [← Category.assoc, ← Preadditive.add_comp]
  congr 1
  simp [← cancel_mono (T.X₁.iCycles j)]

/-- The formula `H(e) ≫ δ = δ ≫ H(a) + H(h)`, for a map `H` on homology induced by the defect. -/
theorem homologyMap_comp_δ_of_defect (hf : S.f.f j ≫ bj = a.f j ≫ T.f.f j)
    (hg : bi ≫ T.g.f i = S.g.f i ≫ e.f i)
    (hd : bi ≫ T.X₂.d i j = S.X₂.d i j ≫ bj + S.g.f i ≫ h ≫ T.f.f j) (k : ι)
    (hk : c.next j = k) (H : S.X₃.homology i ⟶ T.X₁.homology j)
    (hH : S.X₃.homologyπ i ≫ H = T.X₁.liftCycles (S.X₃.iCycles i ≫ h) k hk
      (hS.iCycles_comp_defect_comp_d hT a hf hd k) ≫ T.X₁.homologyπ j) :
    HomologicalComplex.homologyMap e i ≫ hT.δ i j hij =
      hS.δ i j hij ≫ HomologicalComplex.homologyMap a j + H := by
  rw [← cancel_epi (S.X₃.homologyπ i), Preadditive.comp_add, hH,
    hS.homologyπ_homologyMap_comp_δ_of_defect hT hij a e hf hg hd k hk]

end CategoryTheory.ShortComplex.ShortExact

/-! ### The connecting map from a section up to a cochain map -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)

/-- **The connecting map from a section up to a cochain map.** Let `S` be a short exact sequence
of cochain complexes and `ψ : S.X₃ ⟶ S.X₁⟦1⟧` a cochain map. If, in degree `n₀`, some section
`σ` of `S.X₂ ⟶ S.X₃` has differential `d σ = σ' d + f ψ` for a map `σ'` in degree `n₁ = n₀ + 1`,
then the connecting map `H^{n₀}(S.X₃) ⟶ H^{n₁}(S.X₁)` is the map induced by `ψ`, followed by the
identification `H^{n₀}(S.X₁⟦1⟧) ≅ H^{n₁}(S.X₁)`. Only a section in the degree `n₀` is needed:
`σ'` is any map. -/
lemma δ_eq_homologyMap_comp_shiftIso_hom_app (ψ : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁) (σ : S.X₃.X n₀ ⟶ S.X₂.X n₀) (σ' : S.X₃.X n₁ ⟶ S.X₂.X n₁)
    (hσ : σ ≫ S.g.f n₀ = 𝟙 _)
    (hψ : σ ≫ S.X₂.d n₀ n₁ = S.X₃.d n₀ n₁ ≫ σ' +
      ψ.f n₀ ≫ (S.X₁.shiftFunctorObjXIso 1 n₀ n₁ (by lia)).hom ≫ S.f.f n₁) :
    hS.δ n₀ n₁ (by simpa using h) = HomologicalComplex.homologyMap ψ n₀ ≫
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n₀ n₁
        (by lia)).hom.app S.X₁ := by
  rw [← cancel_epi (S.X₃.homologyπ n₀)]
  have key := hS.δ_eq n₀ n₁ (by simpa using h) (S.X₃.iCycles n₀) (by simp)
    (S.X₃.iCycles n₀ ≫ σ) (by simp [hσ])
    (S.X₃.iCycles n₀ ≫ ψ.f n₀ ≫ (S.X₁.shiftFunctorObjXIso 1 n₀ n₁ (by lia)).hom)
    (by simp [hψ]) (n₁ + 1) (by simp)
  have e : S.X₃.liftCycles (S.X₃.iCycles n₀) n₁ (by simp; lia) (by simp) = 𝟙 _ := by
    rw [← cancel_mono (S.X₃.iCycles n₀)]
    simp
  rw [e, Category.id_comp] at key
  rw [key, HomologicalComplex.homologyπ_naturality_assoc,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app]
  refine (congrArg (· ≫ S.X₁.homologyπ n₁) ?_).trans (Category.assoc _ _ _)
  rw [← cancel_mono (S.X₁.iCycles n₁)]
  simp

end CategoryTheory.ShortComplex.ShortExact

/-! ### The connecting map of a shifted short exact sequence -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)

/-- **The connecting map of a shifted short exact sequence.** Let `S` be a short exact sequence of
cochain complexes. Through the identifications `Hⁱ(K⟦n⟧) ≅ Hⁿ⁺ⁱ(K)`, the connecting map of the
shifted sequence `S⟦n⟧` is `(-1)ⁿ` times the connecting map of `S`: the differential of `K⟦n⟧` is
`(-1)ⁿ` times that of `K`. -/
@[reassoc]
lemma δ_map_shiftFunctor_comp_shiftIso_hom_app (n i j i' j' : ℤ) (hij : i + 1 = j)
    (hi : n + i = i') (hj : n + j = j') :
    (hS.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)).δ i j (by simpa using hij) ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n j j' hj).hom.app
          S.X₁ =
      n.negOnePow • (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n i i'
        hi).hom.app S.X₃ ≫ hS.δ i' j' (by simp; lia)) := by
  obtain rfl : i' = i + n := by lia
  obtain rfl : j' = j + n := by lia
  obtain ⟨P, a₃, a₂, a₁, h₂, h₁, ha₁, _, hδ⟩ :=
    hS.exists_cycles_lift_δ (i := i + n) (j := j + n) (by simp; lia)
  have e₃ : (S.X₃.shiftCyclesIso n i (i + n) hi).inv ≫ (S.X₃⟦n⟧).iCycles i =
      S.X₃.iCycles (i + n) := by
    rw [CochainComplex.shiftCyclesIso_inv_iCycles]
    -- `(K⟦n⟧).X i` is `K.X (i + n)` by definition, and `shiftFunctorObjXIso` is the identity.
    exact Category.comp_id _
  have key := (hS.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)).δ_eq i j
    (by simpa using hij) (a₃ ≫ S.X₃.iCycles (i + n))
    (by simp) a₂ h₂ (n.negOnePow • a₁)
    (by
      rw [Linear.units_smul_comp]
      exact (congrArg _ h₁).trans (Linear.comp_units_smul ..).symm) (j + 1) (by simp)
  have l₃ : (S.X₃⟦n⟧).liftCycles (a₃ ≫ S.X₃.iCycles (i + n)) j (by simpa using hij) (by simp) =
      a₃ ≫ (S.X₃.shiftCyclesIso n i (i + n) hi).inv := by
    rw [← cancel_mono ((S.X₃⟦n⟧).iCycles i), HomologicalComplex.liftCycles_i, Category.assoc, e₃]
  rw [← cancel_epi ((S.X₃⟦n⟧).homologyπ i), ← cancel_epi (S.X₃.shiftCyclesIso n i (i + n) hi).inv,
    ← cancel_epi a₃]
  have h₀ : a₁ ≫ S.X₁.d (j + n) (j + 1 + n) = 0 := by
    rwa [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel (j + n) (j + 1 + n) by
      simp; lia)] at ha₁
  have l₁ : (S.X₁⟦n⟧).liftCycles (n.negOnePow • a₁) (j + 1) (by simp)
      (by simp [CochainComplex.shiftFunctor_obj_d', h₀]) ≫
        (S.X₁.shiftCyclesIso n j (j + n) hj).hom =
      n.negOnePow • S.X₁.liftCycles a₁ _ rfl ha₁ := by
    rw [← cancel_mono (S.X₁.iCycles (j + n)), Category.assoc,
      CochainComplex.shiftCyclesIso_hom_iCycles, HomologicalComplex.liftCycles_i_assoc,
      Linear.units_smul_comp n.negOnePow (HomologicalComplex.liftCycles ..),
      HomologicalComplex.liftCycles_i]
    -- As above, `shiftFunctorObjXIso` is the identity.
    exact Category.comp_id _
  simp only [ShortComplex.map_X₁, ShortComplex.map_X₃] at key
  rw [l₃, Category.assoc] at key
  rw [reassoc_of% key, CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app, reassoc_of% l₁]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app_assoc, Iso.inv_hom_id_assoc, hδ]

/-- **Connecting maps commute with maps of degree `n` up to the sign `(-1)ⁿ`.** Let `S` and `T` be
short exact sequences of cochain complexes and `φ : T ⟶ S⟦n⟧` a morphism of short complexes. The
maps of degree `n` that `φ.τ₁` and `φ.τ₃` induce on cohomology commute with the connecting maps of
`T` and `S` up to the sign `(-1)ⁿ`. -/
@[reassoc]
lemma δ_comp_shiftMap_τ₁ {T : ShortComplex (CochainComplex C ℤ)} (hT : T.ShortExact) (n : ℤ)
    (φ : T ⟶ S.map (shiftFunctor (CochainComplex C ℤ) n)) (i j i' j' : ℤ) (hij : i + 1 = j)
    (hi : n + i = i') (hj : n + j = j') :
    hT.δ i j (by simpa using hij) ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap φ.τ₁ j j' hj =
      n.negOnePow • ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap φ.τ₃ i
        i' hi ≫ hS.δ i' j' (by simp; lia)) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality φ hT
    (hS.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)) i j (by simpa using hij)
  have h' := hS.δ_map_shiftFunctor_comp_shiftIso_hom_app n i j i' j' hij hi hj
  -- `(homologyFunctor C (up ℤ) 0).shift i` is `homologyFunctor C (up ℤ) i` by definition, so
  -- `shiftMap` is `homologyMap` followed by the identification `Hⁱ(K⟦n⟧) ≅ Hⁿ⁺ⁱ(K)`.
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans ?_)))
  exact (Linear.comp_units_smul ..).trans (congrArg _ (Category.assoc _ _ _).symm)

end CategoryTheory.ShortComplex.ShortExact

/-! ### Lifting a connecting map along a kernel -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex Limits

variable {S T : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (hT : T.ShortExact)
  (e : T.X₂ ≅ S.X₁) (b : S.X₂ ⟶ T.X₃) (hb : e.hom ≫ S.f ≫ b = T.g)

/-- The sequence `T.X₁ ⟶ kernel b ⟶ S.X₃`, through which the connecting map of `S` factors. -/
private noncomputable abbrev kernelShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (kernel.lift b (T.f ≫ e.hom ≫ S.f)
      (by rw [Category.assoc, Category.assoc, hb, T.zero])) (kernel.ι b ≫ S.g) (by simp)

include hS hT hb in
private lemma kernelShortComplex_shortExact : (kernelShortComplex e b hb).ShortExact := by
  have := hS.mono_f
  have : Epi (S.f ≫ b) := by
    have : Epi (e.hom ≫ S.f ≫ b) := hb ▸ hT.epi_g
    exact epi_of_epi e.hom _
  -- `T.X₁` is a kernel of `S.f ≫ b` and `S.X₃` a cokernel of `S.f`, so the sequence is the
  -- short exact sequence `kernel (S.f ≫ b) ⟶ kernel b ⟶ cokernel S.f`.
  have hT' : (ShortComplex.mk (T.f ≫ e.hom) (S.f ≫ b)
      (by rw [Category.assoc, hb, T.zero])).ShortExact :=
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := T) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp [hb])) hT
  let e₁ := (kernelIsKernel (S.f ≫ b)).conePointUniqueUpToIso hT'.fIsKernel
  let e₃ := (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel
  have h₁ : e₁.hom ≫ T.f ≫ e.hom = kernel.ι (S.f ≫ b) := by
    simpa using (kernelIsKernel (S.f ≫ b)).conePointUniqueUpToIso_hom_comp hT'.fIsKernel
      WalkingParallelPair.zero
  have h₃ : cokernel.π S.f ≫ e₃.hom = S.g := by
    simpa using (cokernelIsCokernel S.f).comp_coconePointUniqueUpToIso_hom hS.gIsCokernel
      WalkingParallelPair.one
  refine ShortComplex.shortExact_of_iso ?_
    (TauCeti.kernelCokernelCompSequence_shortExact_of_mono_of_epi S.f b)
  refine ShortComplex.isoMk e₁ (Iso.refl _) e₃ ?_ ?_
  · rw [← cancel_mono (kernel.ι b)]
    simp [reassoc_of% h₁]
  · simp [h₃]

variable (hq : _root_.QuasiIso b)

include hT hb hq in
private lemma acyclic_kernel : (kernel b).Acyclic := by
  have : Epi b := by
    have : Epi (e.hom ≫ S.f ≫ b) := hb ▸ hT.epi_g
    have : Epi (S.f ≫ b) := epi_of_epi e.hom _
    exact epi_of_epi S.f b
  exact (TauCeti.kernelSequence_shortExact b).acyclic_X₁ hq

/-- **The connecting map lifted along a kernel.** Let `S : A ⟶ X ⟶ Q` and `T : K ⟶ A' ⟶ Y` be
short exact sequences of complexes, with an isomorphism `e : A' ≅ A`, and let `b : X ⟶ Y` be a
quasi-isomorphism with `e ≫ S.f ≫ b = T.g`; so `K` is the kernel of the composite `A ⟶ X ⟶ Y`.
Then `Hᵢ(Q) ≅ Hⱼ(K)` whenever `c.Rel i j`. Composed with the map `Hⱼ(K) ⟶ Hⱼ(A)`, it is the
connecting map of `S` (`CategoryTheory.ShortComplex.ShortExact.liftδIso_hom_comp_homologyMap`).

For instance, if `S` is the short exact sequence of singular chains of a pair `(D, D₀)`, `b` is
induced by a weak homotopy equivalence `D ⟶ B`, and the chain map induced by `D₀ ⟶ B` is
surjective (for instance when `D₀ ⟶ B` is a surjective covering map), then the relative homology of
the pair is the shifted homology of the kernel of that chain map. -/
noncomputable def liftδIso (i j : ι) (hij : c.Rel i j) : S.X₃.homology i ≅ T.X₁.homology j :=
  (kernelShortComplex_shortExact hS hT e b hb).δIso i j hij
    ((acyclic_kernel hT e b hb hq i).isZero_homology)
    ((acyclic_kernel hT e b hb hq j).isZero_homology)

/-- The isomorphism `liftδIso`, followed by the map `Hⱼ(K) ⟶ Hⱼ(A)`, is the connecting map of
`S`. -/
@[reassoc]
lemma liftδIso_hom_comp_homologyMap (i j : ι) (hij : c.Rel i j) :
    (hS.liftδIso hT e b hb hq i j hij).hom ≫ HomologicalComplex.homologyMap (T.f ≫ e.hom) j =
      hS.δ i j hij := by
  have h := HomologySequence.δ_naturality
    (S₁ := kernelShortComplex e b hb) (S₂ := S)
    { τ₁ := T.f ≫ e.hom
      τ₂ := kernel.ι b
      τ₃ := 𝟙 _ } (kernelShortComplex_shortExact hS hT e b hb) hS i j hij
  dsimp only at h
  rwa [HomologicalComplex.homologyMap_id, Category.id_comp] at h

end CategoryTheory.ShortComplex.ShortExact


/-! ### Anticommutativity of the connecting maps of a `3 × 3` diagram -/

open Limits

namespace ThreeByThree

section

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasKernels A]
  (D : ShortComplex (ShortComplex A))

/-- The kernel of the diagonal `X₂₂ ⟶ X₃₃` of a `3 × 3` diagram. -/
private noncomputable abbrev K : A := kernel (D.X₂.g ≫ D.g.τ₃)

/-- The inclusion of the kernel of the diagonal. -/
private noncomputable abbrev incl : K D ⟶ D.X₂.X₂ := kernel.ι (D.X₂.g ≫ D.g.τ₃)

end

section

variable {A : Type*} [Category* A] [Preadditive A] [Balanced A] [HasKernels A]
  (D : ShortComplex (ShortComplex A))

/-- The map from the kernel of the diagonal to `X₃₁`. -/
private noncomputable def toX₃₁ (h₃ : D.X₃.ShortExact) : K D ⟶ D.X₃.X₁ :=
  have := h₃.mono_f
  h₃.exact.lift (incl D ≫ D.g.τ₂) (by rw [Category.assoc, D.g.comm₂₃, kernel.condition])

private lemma toX₃₁_f (h₃ : D.X₃.ShortExact) : toX₃₁ D h₃ ≫ D.X₃.f = incl D ≫ D.g.τ₂ :=
  have := h₃.mono_f
  h₃.exact.lift_f _ _

/-- The map from the kernel of the diagonal to `X₁₃`. -/
private noncomputable def toX₁₃ (h₃' : (D.map ShortComplex.π₃).ShortExact) : K D ⟶ D.X₁.X₃ :=
  have := h₃'.mono_f
  h₃'.exact.lift (incl D ≫ D.X₂.g)
    ((Category.assoc _ _ _).trans (kernel.condition (D.X₂.g ≫ D.g.τ₃)))

private lemma toX₁₃_f (h₃' : (D.map ShortComplex.π₃).ShortExact) :
    toX₁₃ D h₃' ≫ D.f.τ₃ = incl D ≫ D.X₂.g :=
  have := h₃'.mono_f
  h₃'.exact.lift_f _ _

end

variable {A : Type*} [Category* A] [Abelian A] (D : ShortComplex (ShortComplex A))

/-- The morphism from the kernel sequence of the diagonal to the third row. -/
private noncomputable def diagSequenceToRow₃ (h₃ : D.X₃.ShortExact) :
    ShortComplex.kernelSequence (D.X₂.g ≫ D.g.τ₃) ⟶ D.X₃ where
  τ₁ := toX₃₁ D h₃
  τ₂ := D.g.τ₂
  τ₃ := 𝟙 _
  comm₁₂ := toX₃₁_f D h₃
  comm₂₃ := D.g.comm₂₃.trans (Category.comp_id _).symm

/-- The morphism from the kernel sequence of the diagonal to the third column. -/
private noncomputable def diagSequenceToCol₃ (h₃' : (D.map ShortComplex.π₃).ShortExact) :
    ShortComplex.kernelSequence (D.X₂.g ≫ D.g.τ₃) ⟶ D.map ShortComplex.π₃ where
  τ₁ := toX₁₃ D h₃'
  τ₂ := D.X₂.g
  τ₃ := 𝟙 _
  comm₁₂ := toX₁₃_f D h₃'
  comm₂₃ := (Category.comp_id _).symm

section

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasBinaryBiproducts A] [HasKernels A]
  (D : ShortComplex (ShortComplex A))

/-- The map `X₁₂ ⊞ X₂₁ ⟶ ker (X₂₂ ⟶ X₃₃)` induced by the sum of the two maps to `X₂₂`. -/
private noncomputable def toK : D.X₁.X₂ ⊞ D.X₂.X₁ ⟶ K D :=
  kernel.lift _ (biprod.desc D.f.τ₂ D.X₂.f) (by
    ext
    · rw [biprod.inl_desc_assoc, ← Category.assoc, D.f.comm₂₃, Category.assoc,
        ← ShortComplex.comp_τ₃, D.zero, ShortComplex.zero_τ₃, comp_zero, comp_zero]
    · rw [biprod.inr_desc_assoc, ← Category.assoc, D.X₂.zero, zero_comp, comp_zero])

private lemma toK_incl : toK D ≫ incl D = biprod.desc D.f.τ₂ D.X₂.f := kernel.lift_ι _ _ _

end

/-- The short complex `X₁₁ ⟶ X₁₂ ⊞ X₂₁ ⟶ ker (X₂₂ ⟶ X₃₃)`, whose first map is `(f, -f)`. -/
private noncomputable abbrev crossSequence : ShortComplex A :=
  ShortComplex.mk (biprod.lift D.X₁.f (-D.f.τ₁)) (toK D) (by
    rw [← cancel_mono (incl D), Category.assoc, toK_incl, biprod.lift_desc, zero_comp,
      Preadditive.neg_comp, D.f.comm₁₂, add_neg_cancel])

variable {D}

private lemma crossSequence_shortExact (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.Exact)
    [Mono D.X₂.f] (h₃' : (D.map ShortComplex.π₃).Exact) [hm : Mono (D.map ShortComplex.π₃).f] :
    (crossSequence D).ShortExact := by
  have := h₁.mono_f
  have := h₁.epi_g
  have : Mono D.f.τ₃ := by simpa only [ShortComplex.map_f, ShortComplex.π₃_map] using hm
  have : Mono (crossSequence D).f := mono_of_mono_fac (biprod.lift_fst D.X₁.f (-D.f.τ₁))
  have : Epi (crossSequence D).g := by
    rw [epi_iff_surjective_up_to_refinements]
    intro B y
    -- Lift the image of y in X₂₃ first to X₁₃, then up to refinement to X₁₂.
    obtain ⟨a, ha⟩ := h₃'.lift' (y ≫ incl D ≫ D.X₂.g) (by simp)
    rw [ShortComplex.map_f, ShortComplex.π₃_map] at ha
    obtain ⟨B', π, _, b, hb⟩ := surjective_up_to_refinements_of_epi D.X₁.g a
    -- The remaining difference lifts along the middle row, so the middle column is not needed.
    have hc : (π ≫ y ≫ incl D - b ≫ D.f.τ₂) ≫ D.X₂.g = 0 := by
      simp [D.f.comm₂₃, ← reassoc_of% hb, ha]
    obtain ⟨c, hc'⟩ := h₂.lift' _ hc
    refine ⟨B', π, inferInstance, biprod.lift b c, ?_⟩
    rw [← cancel_mono (incl D)]
    simp [toK_incl, hc']
  refine { exact := ?_ }
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro B x hx
  have hx' : x ≫ biprod.fst ≫ D.f.τ₂ + x ≫ biprod.snd ≫ D.X₂.f = 0 := by
    simpa [toK_incl, biprod.desc_eq] using hx =≫ incl D
  -- The first component of `x` comes from `X₁₁`.
  have hb : (x ≫ biprod.fst) ≫ D.X₁.g = 0 := by
    rw [← cancel_mono D.f.τ₃]
    simpa [D.f.comm₂₃] using hx' =≫ D.X₂.g
  refine ⟨B, 𝟙 B, inferInstance, h₁.exact.lift _ hb, ?_⟩
  ext
  · simp
  · rw [← cancel_mono D.X₂.f]
    simpa [D.f.comm₁₂] using eq_neg_of_add_eq_zero_right hx'

/-- The morphism from the cross sequence to the first row: the identity on `X₁₁` and the first
projection on `X₁₂ ⊞ X₂₁`. -/
private noncomputable def crossSequenceToRow₁ (h₃' : (D.map ShortComplex.π₃).ShortExact) :
    crossSequence D ⟶ D.X₁ where
  τ₁ := 𝟙 _
  τ₂ := biprod.fst
  τ₃ := toX₁₃ D h₃'
  comm₁₂ := by rw [Category.id_comp]; exact (biprod.lift_fst D.X₁.f (-D.f.τ₁)).symm
  comm₂₃ := by
    have : Mono D.f.τ₃ := h₃'.mono_f
    rw [← cancel_mono D.f.τ₃]
    simp only [Category.assoc, toX₁₃_f]
    ext
    · simp [← D.f.comm₂₃, ← Category.assoc, toK_incl]
    · simp [← Category.assoc, toK_incl]

/-- The morphism from the cross sequence to the first column: minus the identity on `X₁₁` and the
second projection on `X₁₂ ⊞ X₂₁`. -/
private noncomputable def crossSequenceToCol₁ (h₃ : D.X₃.ShortExact) :
    crossSequence D ⟶ D.map ShortComplex.π₁ where
  τ₁ := -𝟙 _
  τ₂ := biprod.snd
  τ₃ := toX₃₁ D h₃
  comm₁₂ := by
    dsimp only [ShortComplex.map, ShortComplex.π₁]
    rw [Preadditive.neg_comp, Category.id_comp, biprod.lift_snd]
  comm₂₃ := by
    dsimp only [ShortComplex.map, ShortComplex.π₁]
    have := h₃.mono_f
    rw [← cancel_mono D.X₃.f]
    simp only [Category.assoc, toX₃₁_f]
    ext
    · simp [← Category.assoc, toK_incl, ← ShortComplex.comp_τ₂, D.zero]
    · simp [← Category.assoc, toK_incl, D.g.comm₁₂]

end ThreeByThree

namespace HomologicalComplex.HomologySequence

/-- **Comparison of two connecting maps through a common sequence.** Let `a : R ⟶ T₁` and
`b : R ⟶ T₂` be morphisms of short exact sequences of complexes, and let `u : T₁.X₁ ⟶ K` and
`v : T₂.X₁ ⟶ K` be morphisms. If `a.τ₁ ≫ u + b.τ₁ ≫ v` factors as `R.f ≫ w`, then the maps
`Hᵢ(R.X₃) ⟶ Hⱼ(K)` through the connecting maps of `T₁` and of `T₂` have sum zero. -/
lemma homologyMap_δ_add_homologyMap_δ_eq_zero {R T₁ T₂ : ShortComplex (HomologicalComplex C c)}
    (hR : R.ShortExact) (h₁ : T₁.ShortExact) (h₂ : T₂.ShortExact) (a : R ⟶ T₁) (b : R ⟶ T₂)
    {K : HomologicalComplex C c} (u : T₁.X₁ ⟶ K) (v : T₂.X₁ ⟶ K) (w : R.X₂ ⟶ K)
    (h : a.τ₁ ≫ u + b.τ₁ ≫ v = R.f ≫ w) (i j : ι) (hij : c.Rel i j) :
    homologyMap a.τ₃ i ≫ h₁.δ i j hij ≫ homologyMap u j +
      homologyMap b.τ₃ i ≫ h₂.δ i j hij ≫ homologyMap v j = 0 := by
  -- By naturality, both composites factor through the connecting map of `R`.
  rw [← δ_naturality_assoc a hR h₁ i j hij, ← δ_naturality_assoc b hR h₂ i j hij,
    ← Preadditive.comp_add, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, h,
    homologyMap_comp, hR.δ_comp_assoc i j hij, zero_comp]

open ThreeByThree in
/-- **The connecting maps of a `3 × 3` diagram anticommute.** Let `D` be a `3 × 3` diagram of
homological complexes in an abelian category, presented as a short complex `D.X₁ ⟶ D.X₂ ⟶ D.X₃`
of short complexes. Suppose the three rows and the two outer columns are short exact. Then the two
composites of connecting maps from the homology of the corner `X₃₃` to that of the corner `X₁₁`,
through the third row and the first column, and through the third column and the first row,
differ by a sign. -/
lemma δ_comp_δ_eq_neg (D : ShortComplex (ShortComplex (HomologicalComplex C c)))
    (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.ShortExact) (h₃ : D.X₃.ShortExact)
    (h₁' : (D.map ShortComplex.π₁).ShortExact)
    (h₃' : (D.map ShortComplex.π₃).ShortExact) (i j k : ι) (hij : c.Rel i j) (hjk : c.Rel j k) :
    h₃.δ i j hij ≫ h₁'.δ j k hjk = -(h₃'.δ i j hij ≫ h₁.δ j k hjk) := by
  have : Epi (D.X₂.g ≫ D.g.τ₃) := by
    have := h₂.epi_g
    have : Epi D.g.τ₃ := h₃'.epi_g
    exact epi_comp _ _
  have hE := TauCeti.kernelSequence_shortExact (D.X₂.g ≫ D.g.τ₃)
  have := h₂.mono_f
  have := h₃'.mono_f
  have hT := crossSequence_shortExact h₁ h₂.exact h₃'.exact
  -- Give the auxiliary and column connecting maps the diagram's objects as endpoints, so rewriting
  -- does not need to unfold the chosen kernels and the column projection functors.
  let δE : D.X₃.X₃.homology i ⟶ (K D).homology j := hE.δ i j hij
  let δT : (K D).homology j ⟶ D.X₁.X₁.homology k := hT.δ j k hjk
  let δC₁ : D.X₃.X₁.homology j ⟶ D.X₁.X₁.homology k := h₁'.δ j k hjk
  let δC₃ : D.X₃.X₃.homology i ⟶ D.X₁.X₃.homology j := h₃'.δ i j hij
  -- The connecting maps of the third row and column factor through the one of the kernel sequence
  -- of the diagonal `X₂₂ ⟶ X₃₃`, and the connecting maps of the first row and column factor,
  -- with opposite signs, through the one of the cross sequence `X₁₁ ⟶ X₁₂ ⊞ X₂₁ ⟶ ker`.
  have eR₃ : δE ≫ homologyMap (toX₃₁ D h₃) j = homologyMap (𝟙 _) i ≫ h₃.δ i j hij :=
    δ_naturality (diagSequenceToRow₃ D h₃) hE h₃ i j hij
  have eC₃ : δE ≫ homologyMap (toX₁₃ D h₃') j = homologyMap (𝟙 _) i ≫ δC₃ :=
    δ_naturality (diagSequenceToCol₃ D h₃') hE h₃' i j hij
  have eR₁ : δT ≫ homologyMap (𝟙 _) k = homologyMap (toX₁₃ D h₃') j ≫ h₁.δ j k hjk :=
    δ_naturality (crossSequenceToRow₁ h₃') hT h₁ j k hjk
  have eC₁ : δT ≫ homologyMap (-𝟙 _) k = homologyMap (toX₃₁ D h₃) j ≫ δC₁ :=
    δ_naturality (crossSequenceToCol₁ h₃) hT h₁' j k hjk
  rw [homologyMap_id, Category.id_comp] at eR₃ eC₃
  rw [homologyMap_id, Category.comp_id] at eR₁
  rw [homologyMap_neg, homologyMap_id, Preadditive.comp_neg, Category.comp_id] at eC₁
  suffices h₃.δ i j hij ≫ δC₁ = -(δC₃ ≫ h₁.δ j k hjk) from this
  rw [← eR₃, ← eC₃, Category.assoc, Category.assoc, ← eC₁, ← eR₁,
    Preadditive.comp_neg]

end HomologicalComplex.HomologySequence
