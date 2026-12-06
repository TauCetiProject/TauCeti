/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Transfer
public import TauCeti.LinearAlgebra.Graded.LinearMap
import Mathlib.Data.Finset.Grade

/-!
# Gradings of hypercubes of chain complexes and of their transfer

In the hypercubes of chain complexes of Manolescu and Ozsváth the vertex modules `C S` are graded
and the arrow `D_{S,T}` is homogeneous of degree `|T \ S| - 1`: the vertex differentials lower the
grading by one, the edge maps preserve it, the arrows along the diagonals of square faces, which
are null-homotopies, raise it by one, and so on. With the grading of the vertex `S` shifted by
`-|S|`, the total differential lowers the total grading by one.

This file records such gradings for an arbitrary additive group `Γ` of degrees and a step `e : Γ`.
A grading of the vertex modules is a family `Cg S : Γ → Submodule R (C S)`, and the hypercube is
graded when every arrow `D_{S,T}` has degree `(|T| - |S| - 1) • e` in the sense of
`LinearMap.IsHomogeneous` (`TauCeti.ChainHypercube.IsGraded`). The case `Γ = ℤ`, `e = 1` is the
homological grading of Manolescu and Ozsváth; a product `Γ = ℤ × A` with `e = (1, 0)` adds a
grading by `A` that every arrow preserves. As for `LinearMap.IsHomogeneous`, the grading is a
containment condition and no direct-sum decomposition of the vertex modules is assumed.

The **total grading** (`TauCeti.ChainHypercube.totalGrading`) has in degree `k` the families
`x : Π S, C S` with `x S` in degree `k + |S| • e`. A linear map between total modules assembled
from blocks `f_{S,T}` has degree `q` for the total gradings exactly when every block has degree
`q + (|T| - |S|) • e` (`TauCeti.ChainHypercube.isHomogeneous_ofBlocks_totalGrading_iff`). So a
hypercube is graded exactly when its total differential has degree `-e`, a map of hypercubes of
degree `(|T| - |S|) • e` in each component is a degree-zero map of total complexes, and a homotopy
of hypercube maps of degree `(|T| - |S| + 1) • e` in each component is a total homotopy of degree
`e`.

**Gradings and the transfer.** Let every vertex complex of a graded hypercube `H` be contracted
onto a complex `(N S, dN S)` by a special contraction whose inclusion and projection have degree
zero and whose homotopy has degree `e`, for gradings `Ng S` of the modules `N S`. Then every
component `X_{S,T}` of the perturbation operator has degree `(|T| - |S| - 1) • e`
(`TauCeti.ChainHypercube.IsGraded.isHomogeneous_transferSeries`), the transferred hypercube is
graded by `Ng` (`TauCeti.ChainHypercube.IsGraded.transfer`), and the inclusion, the projection and
the homotopy relating it to `H` are graded maps and a graded homotopy of hypercubes
(`TauCeti.ChainHypercube.IsGraded.transferIncl`, `TauCeti.ChainHypercube.IsGraded.transferProj`,
`TauCeti.ChainHypercube.IsGraded.transferHomotopy`). So the total complex of `H` contracts onto
that of the hypercube on the smaller vertex complexes through maps and a homotopy that respect the
total gradings, and not only through ungraded ones. The vertex differentials `dN S` need no
hypothesis: they have degree `-e` because `dN S = p_S D_{S,S} i_S`.

## Main definitions

* `TauCeti.ChainHypercube.totalGrading`: the total grading of `Π S, C S`.
* `TauCeti.ChainHypercube.IsGraded`: the arrows of a hypercube have degree `(|T| - |S| - 1) • e`.
* `TauCeti.ChainHypercube.Hom.IsGraded`: the components of a map of hypercubes have degree
  `(|T| - |S|) • e`.
* `TauCeti.ChainHypercube.Hom.Homotopy.IsGraded`: the components of a homotopy have degree
  `(|T| - |S| + 1) • e`.

## Main results

* `TauCeti.ChainHypercube.isHomogeneous_ofBlocks_totalGrading_iff`: the degree of a block map for
  the total gradings, read off its blocks.
* `TauCeti.ChainHypercube.isGraded_iff_isHomogeneous_total`,
  `TauCeti.ChainHypercube.Hom.isGraded_iff_isHomogeneous_total`,
  `TauCeti.ChainHypercube.Hom.Homotopy.isGraded_iff_isHomogeneous_total`: gradings of hypercubes,
  their maps and their homotopies are gradings of the total differential, maps and homotopies.
* `TauCeti.ChainHypercube.IsGraded.isHomogeneous_arrow_of_subset`: the degree of `D_{S,T}` is
  `(|T \ S| - 1) • e`, the form of Manolescu and Ozsváth.
* `TauCeti.ChainHypercube.IsGraded.transfer`: transferring a graded hypercube along graded
  contractions of its vertices gives a graded hypercube, and
  `TauCeti.ChainHypercube.IsGraded.transferIncl`, `TauCeti.ChainHypercube.IsGraded.transferProj`
  and `TauCeti.ChainHypercube.IsGraded.transferHomotopy` grade the maps and the homotopy relating
  the two.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317, Section 5 (hypercubes of chain complexes and the degrees of their arrows).
-/

public section

open Finset

namespace TauCeti.ChainHypercube

variable {R ι Γ : Type*} [Fintype ι] [AddCommGroup Γ]

section Semiring

variable [Semiring R] {C C' C'' : Finset ι → Type*}
  [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommMonoid (C' S)] [∀ S, Module R (C' S)]
  [∀ S, AddCommMonoid (C'' S)] [∀ S, Module R (C'' S)]
  {Cg : ∀ S, Γ → Submodule R (C S)} {Cg' : ∀ S, Γ → Submodule R (C' S)}
  {Cg'' : ∀ S, Γ → Submodule R (C'' S)} {e : Γ}

/-! ### The total grading -/

variable (Cg e) in
/-- The **total grading** of `Π S, C S` for gradings `Cg S` of the vertex modules and the step
`e`: its degree-`k` piece consists of the families `x` with `x S` of degree `k + |S| • e` for every
vertex `S`. For a graded hypercube the total differential lowers it by `e`
(`TauCeti.ChainHypercube.isGraded_iff_isHomogeneous_total`). -/
def totalGrading (k : Γ) : Submodule R ((S : Finset ι) → C S) :=
  Submodule.pi Set.univ fun S ↦ Cg S (k + (#S : ℤ) • e)

omit [Fintype ι] in
@[simp]
theorem mem_totalGrading {k : Γ} {x : (S : Finset ι) → C S} :
    x ∈ totalGrading Cg e k ↔ ∀ S, x S ∈ Cg S (k + (#S : ℤ) • e) := by
  simp [totalGrading, Submodule.mem_pi]

omit [Fintype ι] in
/-- An element of degree `p` at the vertex `S` has total degree `p - |S| • e`. -/
theorem single_mem_totalGrading [DecidableEq ι] {S : Finset ι} {p : Γ} {x : C S}
    (hx : x ∈ Cg S p) : Pi.single S x ∈ totalGrading Cg e (p - (#S : ℤ) • e) := by
  refine mem_totalGrading.2 fun T ↦ ?_
  by_cases h : T = S
  · subst h
    simpa using hx
  · simp [Pi.single_eq_of_ne h]

/-- **The degree of a block map for the total gradings.** The map `Π S, C S → Π T, C' T` assembled
from blocks `f_{S,T} : C S → C' T` has degree `q` for the total gradings exactly when every block
`f_{S,T}` has degree `q + (|T| - |S|) • e`. -/
theorem isHomogeneous_ofBlocks_totalGrading_iff {f : ∀ S T, C S →ₗ[R] C' T} {q : Γ} :
    (LinearMap.ofBlocks f).IsHomogeneous (totalGrading Cg e) (totalGrading Cg' e) q ↔
      ∀ S T, (f S T).IsHomogeneous (Cg S) (Cg' T) (q + ((#T : ℤ) - #S) • e) := by
  classical
  constructor
  · intro hf S T
    rw [LinearMap.isHomogeneous_def]
    intro p x hx
    -- Read off the block from `S` to `T` on the element `x` placed at the vertex `S`.
    have h := mem_totalGrading.1 (hf.map_mem (single_mem_totalGrading (e := e) hx)) T
    have hblock : LinearMap.ofBlocks f (Pi.single S x) T = f S T x :=
      LinearMap.congr_fun (LinearMap.proj_comp_ofBlocks_comp_single f S T) x
    rwa [hblock, show p - (#S : ℤ) • e + q + (#T : ℤ) • e = p + (q + ((#T : ℤ) - #S) • e) by
      module] at h
  · intro hf
    rw [LinearMap.isHomogeneous_def]
    intro k x hx
    refine mem_totalGrading.2 fun T ↦ ?_
    rw [LinearMap.ofBlocks_apply]
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    have h := (hf S T).map_mem (mem_totalGrading.1 hx S)
    rwa [show k + (#S : ℤ) • e + (q + ((#T : ℤ) - #S) • e) = k + q + (#T : ℤ) • e by module] at h

omit [Fintype ι] in
/-- **The degree of a map of total modules**, read off its blocks `proj T ∘ g ∘ single S`. -/
theorem isHomogeneous_totalGrading_iff [Finite ι] [DecidableEq ι]
    {g : ((S : Finset ι) → C S) →ₗ[R] ((T : Finset ι) → C' T)} {q : Γ} :
    g.IsHomogeneous (totalGrading Cg e) (totalGrading Cg' e) q ↔
      ∀ S T, (LinearMap.proj T ∘ₗ g ∘ₗ LinearMap.single R C S).IsHomogeneous (Cg S) (Cg' T)
        (q + ((#T : ℤ) - #S) • e) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← LinearMap.ofBlocks_proj_comp_comp_single g]
  exact isHomogeneous_ofBlocks_totalGrading_iff

omit [Fintype ι] in
/-- A coordinatewise map of degree `q` at every vertex has degree `q` for the total gradings. -/
theorem isHomogeneous_piMap_totalGrading {f : ∀ S, C S →ₗ[R] C' S} {q : Γ}
    (hf : ∀ S, (f S).IsHomogeneous (Cg S) (Cg' S) q) :
    (LinearMap.piMap f).IsHomogeneous (totalGrading Cg e) (totalGrading Cg' e) q := by
  rw [LinearMap.isHomogeneous_def]
  intro k x hx
  refine mem_totalGrading.2 fun S ↦ ?_
  have h := (hf S).map_mem (mem_totalGrading.1 hx S)
  rwa [LinearMap.coe_piMap, Pi.map_apply, show k + q + (#S : ℤ) • e = k + (#S : ℤ) • e + q by abel]

/-! ### Graded hypercubes -/

variable (Cg e) in
/-- A hypercube `H` is **graded** by the gradings `Cg S` of its vertex modules, with step `e`, when
every arrow `D_{S,T}` has degree `(|T| - |S| - 1) • e`. For `S ⊆ T` this is `(|T \ S| - 1) • e`
(`TauCeti.ChainHypercube.IsGraded.isHomogeneous_arrow_of_subset`); the arrows with `S ⊄ T` vanish
and have every degree. -/
def IsGraded (H : ChainHypercube R C) : Prop :=
  ∀ S T, (H.arrow S T).IsHomogeneous (Cg S) (Cg T) (((#T : ℤ) - #S - 1) • e)

theorem isGraded_iff {H : ChainHypercube R C} :
    H.IsGraded Cg e ↔
      ∀ S T, (H.arrow S T).IsHomogeneous (Cg S) (Cg T) (((#T : ℤ) - #S - 1) • e) :=
  Iff.rfl

/-- **A hypercube is graded exactly when its total differential has degree `-e`** for the total
grading. -/
theorem isGraded_iff_isHomogeneous_total {H : ChainHypercube R C} :
    H.IsGraded Cg e ↔ H.total.IsHomogeneous (totalGrading Cg e) (totalGrading Cg e) (-e) := by
  rw [total_def, isHomogeneous_ofBlocks_totalGrading_iff]
  have h (S T : Finset ι) : -e + ((#T : ℤ) - #S) • e = ((#T : ℤ) - #S - 1) • e := by module
  simp only [h, isGraded_iff]

namespace IsGraded

variable {H : ChainHypercube R C}

/-- The arrow `D_{S,T}` of a graded hypercube, for `S ⊆ T`, has degree `(|T \ S| - 1) • e`. -/
theorem isHomogeneous_arrow_of_subset [DecidableEq ι] (hH : H.IsGraded Cg e) {S T : Finset ι}
    (h : S ⊆ T) :
    (H.arrow S T).IsHomogeneous (Cg S) (Cg T) (((#(T \ S) : ℤ) - 1) • e) := by
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  exact isGraded_iff.1 hH S T

/-- The vertex differentials of a graded hypercube have degree `-e`. -/
theorem isHomogeneous_arrow_self (hH : H.IsGraded Cg e) (S : Finset ι) :
    (H.arrow S S).IsHomogeneous (Cg S) (Cg S) (-e) := by
  simpa using isGraded_iff.1 hH S S

/-- The edge maps of a graded hypercube preserve the grading. -/
theorem isHomogeneous_arrow_of_covBy (hH : H.IsGraded Cg e) {S T : Finset ι} (h : S ⋖ T) :
    (H.arrow S T).IsHomogeneous (Cg S) (Cg T) 0 := by
  classical
  simpa [(covBy_iff_card_sdiff_eq_one.1 h).2] using hH.isHomogeneous_arrow_of_subset h.le

/-- The direct sum of the vertex differentials of a graded hypercube has degree `-e` for the total
grading. -/
theorem isHomogeneous_vertexDifferential (hH : H.IsGraded Cg e) :
    H.vertexDifferential.IsHomogeneous (totalGrading Cg e) (totalGrading Cg e) (-e) := by
  rw [vertexDifferential_def]
  exact isHomogeneous_piMap_totalGrading hH.isHomogeneous_arrow_self

end IsGraded

/-! ### Graded maps of hypercubes -/

namespace Hom

variable {H : ChainHypercube R C} {H' : ChainHypercube R C'} {H'' : ChainHypercube R C''}

variable (Cg Cg' e) in
/-- A map `F` of hypercubes is **graded**, for gradings `Cg` and `Cg'` of the vertex modules of its
source and target and the step `e`, when every component `F_{S,T}` has degree `(|T| - |S|) • e`. -/
def IsGraded (F : Hom H H') : Prop :=
  ∀ S T, (F.arrow S T).IsHomogeneous (Cg S) (Cg' T) (((#T : ℤ) - #S) • e)

theorem isGraded_iff {F : Hom H H'} :
    F.IsGraded Cg Cg' e ↔ ∀ S T, (F.arrow S T).IsHomogeneous (Cg S) (Cg' T) (((#T : ℤ) - #S) • e) :=
  Iff.rfl

/-- **A map of hypercubes is graded exactly when its total map has degree zero** for the total
gradings. -/
theorem isGraded_iff_isHomogeneous_total {F : Hom H H'} :
    F.IsGraded Cg Cg' e ↔ F.total.IsHomogeneous (totalGrading Cg e) (totalGrading Cg' e) 0 := by
  rw [total_def, isHomogeneous_ofBlocks_totalGrading_iff]
  simp only [zero_add, isGraded_iff]

/-- The identity map of a hypercube is graded. -/
theorem isGraded_id [DecidableEq ι] : (id H).IsGraded Cg Cg e :=
  isGraded_iff_isHomogeneous_total.2 (by simp)

/-- The composite of graded maps of hypercubes is graded. -/
theorem IsGraded.comp [DecidableEq ι] {G : Hom H' H''} {F : Hom H H'}
    (hG : G.IsGraded Cg' Cg'' e) (hF : F.IsGraded Cg Cg' e) : (G.comp F).IsGraded Cg Cg'' e := by
  rw [isGraded_iff_isHomogeneous_total, total_comp]
  simpa using (isGraded_iff_isHomogeneous_total.1 hG).comp (isGraded_iff_isHomogeneous_total.1 hF)

end Hom

end Semiring

/-! ### Graded homotopies -/

section Homotopy

variable [Semiring R] {C C' : Finset ι → Type*}
  [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  {Cg : ∀ S, Γ → Submodule R (C S)} {Cg' : ∀ S, Γ → Submodule R (C' S)} {e : Γ}
  {H : ChainHypercube R C} {H' : ChainHypercube R C'} {F G : Hom H H'}

namespace Hom.Homotopy

variable (Cg Cg' e) in
/-- A homotopy `K` between maps of hypercubes is **graded**, for gradings `Cg` and `Cg'` of the
vertex modules and the step `e`, when every component `K_{S,T}` has degree `(|T| - |S| + 1) • e`. -/
def IsGraded (K : Homotopy F G) : Prop :=
  ∀ S T, (K.arrow S T).IsHomogeneous (Cg S) (Cg' T) (((#T : ℤ) - #S + 1) • e)

theorem isGraded_iff {K : Homotopy F G} :
    K.IsGraded Cg Cg' e ↔
      ∀ S T, (K.arrow S T).IsHomogeneous (Cg S) (Cg' T) (((#T : ℤ) - #S + 1) • e) :=
  Iff.rfl

/-- **A homotopy of hypercube maps is graded exactly when its total homotopy has degree `e`** for
the total gradings. -/
theorem isGraded_iff_isHomogeneous_total {K : Homotopy F G} :
    K.IsGraded Cg Cg' e ↔ K.total.IsHomogeneous (totalGrading Cg e) (totalGrading Cg' e) e := by
  rw [total_def, isHomogeneous_ofBlocks_totalGrading_iff]
  have h (S T : Finset ι) : e + ((#T : ℤ) - #S) • e = ((#T : ℤ) - #S + 1) • e := by module
  simp only [h, isGraded_iff]

end Hom.Homotopy

end Homotopy

/-! ### Gradings and the transfer along contractions of the vertices -/

section Transfer

variable [Ring R] [DecidableEq ι] {C N : Finset ι → Type*}
  [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (N S)] [∀ S, Module R (N S)]
  {Cg : ∀ S, Γ → Submodule R (C S)} {Ng : ∀ S, Γ → Submodule R (N S)} {e : Γ}
  {H : ChainHypercube R C} {dN : ∀ S, Module.End R (N S)}
  {c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S)}

namespace IsGraded

variable (hH : H.IsGraded Cg e) (hi : ∀ S, (c S).incl.IsHomogeneous (Ng S) (Cg S) 0)
  (hp : ∀ S, (c S).proj.IsHomogeneous (Cg S) (Ng S) 0)
  (hh : ∀ S, (c S).homotopy.IsHomogeneous (Cg S) (Cg S) e)

omit [DecidableEq ι] in
include hH hh in
/-- The perturbation operator `X = (1 + δ h)⁻¹ δ` of the arrows `δ` between distinct vertices of a
graded hypercube has degree `-e` for the total grading, when the homotopies of the vertex
contractions have degree `e`. -/
private theorem isHomogeneous_perturbationSeries :
    LinearMap.IsHomogeneous
      ((LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential))
      (totalGrading Cg e) (totalGrading Cg e) (-e) := by
  refine (LinearSpecialContraction.pi c).isHomogeneous_perturbationSeries
    ((isGraded_iff_isHomogeneous_total.1 hH).sub hH.isHomogeneous_vertexDifferential)
    (by
      rw [LinearSpecialContraction.pi_homotopy, neg_neg]
      exact isHomogeneous_piMap_totalGrading hh)
    fun z ↦ ⟨Fintype.card (Finset ι), ?_⟩
  classical
  -- `δ h` is strictly triangular for the coordinate idempotents, hence nilpotent.
  rw [(H.isStrictlyTriangular_total_sub_vertexDifferential.mul_of_forall_commute
    (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy c)).pow_card_eq_zero
    (LinearMap.completeOrthogonalIdempotents_single_comp_proj R C), LinearMap.zero_apply]

include hH hh in
/-- **The components of the perturbation operator are graded**: for a graded hypercube and vertex
contractions whose homotopies have degree `e`, the component `X_{S,T}` has degree
`(|T| - |S| - 1) • e`, that is `(|T \ S| - 1) • e` for `S ⊆ T`, the degree of the arrow
`D_{S,T}`. -/
theorem isHomogeneous_transferSeries (S T : Finset ι) :
    (H.transferSeries c S T).IsHomogeneous (Cg S) (Cg T) (((#T : ℤ) - #S - 1) • e) := by
  have h := isHomogeneous_totalGrading_iff.1 (isHomogeneous_perturbationSeries hH hh) S T
  rwa [← transferSeries_def,
    show -e + ((#T : ℤ) - #S) • e = ((#T : ℤ) - #S - 1) • e by module] at h

include hH hi hp hh in
/-- **The transfer of a graded hypercube is graded.** If the vertex contractions have inclusions
and projections of degree zero and homotopies of degree `e`, the hypercube transferred to the
contracted vertex complexes is graded by the gradings `Ng` of their modules. -/
theorem transfer : (H.transfer c).IsGraded Ng e := by
  rw [isGraded_iff_isHomogeneous_total, total_transfer]
  refine (LinearSpecialContraction.pi c).isHomogeneous_perturbedDifferential
    (hincl := by rw [LinearSpecialContraction.pi_incl]; exact isHomogeneous_piMap_totalGrading hi)
    (hproj := by rw [LinearSpecialContraction.pi_proj]; exact isHomogeneous_piMap_totalGrading hp)
    (hX := isHomogeneous_perturbationSeries hH hh) (isHomogeneous_piMap_totalGrading fun S ↦ ?_)
  exact (c S).isHomogeneous_dN (hH.isHomogeneous_arrow_self S) (hi S) (hp S)

include hH hi hh in
/-- The inclusion of the transferred hypercube of a graded hypercube is a graded map of
hypercubes. -/
theorem transferIncl : (H.transferIncl c).IsGraded Ng Cg e := by
  rw [Hom.isGraded_iff_isHomogeneous_total, total_transferIncl, transferContraction_incl]
  have hI := isHomogeneous_piMap_totalGrading (e := e) hi
  refine hI.sub ?_
  simpa using (isHomogeneous_piMap_totalGrading hh).comp
    ((isHomogeneous_perturbationSeries hH hh).comp hI)

include hH hp hh in
/-- The projection onto the transferred hypercube of a graded hypercube is a graded map of
hypercubes. -/
theorem transferProj : (H.transferProj c).IsGraded Cg Ng e := by
  rw [Hom.isGraded_iff_isHomogeneous_total, total_transferProj, transferContraction_proj]
  have hP := isHomogeneous_piMap_totalGrading (e := e) hp
  refine hP.sub ?_
  simpa using hP.comp ((isHomogeneous_perturbationSeries hH hh).comp
    (isHomogeneous_piMap_totalGrading hh))

include hH hh in
/-- The homotopy from the identity of a graded hypercube to the inclusion after the projection of
its transfer is a graded homotopy. -/
theorem transferHomotopy : (H.transferHomotopy c).IsGraded Cg Cg e := by
  rw [Hom.Homotopy.isGraded_iff_isHomogeneous_total, total_transferHomotopy,
    transferContraction_homotopy]
  have hK := isHomogeneous_piMap_totalGrading (e := e) hh
  refine hK.sub ?_
  simpa using hK.comp ((isHomogeneous_perturbationSeries hH hh).comp hK)

end IsGraded

end Transfer

end TauCeti.ChainHypercube
