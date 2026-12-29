/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, the Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Simple
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/- AI assistance: aided by Muse Spark and Codex. The source project also used Claude and Codex. -/

/-!
# Simple summands of weak and admissible vertex modules

Complements stable under the modes of a weak module yield an internal direct sum of
native simple weak modules. The admissible version uses complements that also respect
the fixed level projections. Its summands carry the level spaces cut out by the original
grading, with the same signed degree shifts under the restricted fields.

The argument by adjoining mode operators is adapted from Popov and Rastelli's Lean_VOA,
`VOA/Maintained/Modules/Modules/AdmissibleSemisimpleDecomp.lean` at
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1` (Apache 2.0).
The level convention and simplicity condition are Dong–Li–Mason,
*Twisted Representations of Vertex Operator Algebras*, Definition 3.3, specialized to
the untwisted case. This supplies the internal-decomposition input to the comparisons
in *Vertex Operator Algebras and Associative Algebras*, Theorems 4.10–4.11.
-/

public section

namespace TauCeti

open scoped VertexOperator

universe u

section InvariantSubspaces

variable {R : Type*} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

private def PreservedBy (S : Set (Module.End R M)) (P : Submodule R M) : Prop :=
  ∀ f ∈ S, ∀ x ∈ P, f x ∈ P

private theorem preservedBy_adjoin {S : Set (Module.End R M)} {P : Submodule R M}
    (hP : PreservedBy S P) {f : Module.End R M} (hf : f ∈ Algebra.adjoin R S) :
    ∀ x ∈ P, f x ∈ P := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact hP f hf
  | algebraMap c =>
    intro x hx
    simpa [Algebra.algebraMap_eq_smul_one] using P.smul_mem c hx
  | add _ _ _ _ hf hg =>
    intro x hx
    exact P.add_mem (hf x hx) (hg x hx)
  | mul _ _ _ _ hf hg =>
    intro x hx
    exact hf _ (hg x hx)

private def preservedSubmodule {S : Set (Module.End R M)} {P : Submodule R M}
    (hP : PreservedBy S P) : Submodule (Algebra.adjoin R S) M where
  carrier := P
  zero_mem' := P.zero_mem
  add_mem' := P.add_mem
  smul_mem' f _ hx := preservedBy_adjoin hP f.property _ hx

private theorem preservedBy_restrictScalars {S : Set (Module.End R M)}
    (P : Submodule (Algebra.adjoin R S) M) : PreservedBy S (P.restrictScalars R) :=
  fun f hf _ hx ↦ P.smul_mem (⟨f, Algebra.subset_adjoin hf⟩ : Algebra.adjoin R S) hx

private theorem complemented_of_preservedBy {S : Set (Module.End R M)}
    (h : ∀ P : Submodule R M, PreservedBy S P → ∃ Q, PreservedBy S Q ∧ IsCompl P Q) :
    ComplementedLattice (Submodule (Algebra.adjoin R S) M) := by
  refine ⟨fun P ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := h (P.restrictScalars R) (preservedBy_restrictScalars P)
  refine ⟨preservedSubmodule hQ, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxP hxQ
    exact Submodule.disjoint_def.mp hPQ.disjoint x hxP hxQ
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x ∈ P.restrictScalars R ⊔ Q := hPQ.codisjoint.eq_top ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem_sup hy hz

open scoped Classical in
private theorem exists_internal_preservedBy {S : Set (Module.End R M)}
    (h : ∀ P : Submodule R M, PreservedBy S P → ∃ Q, PreservedBy S Q ∧ IsCompl P Q) :
    ∃ (ι : Type u) (P : ι → Submodule R M), DirectSum.IsInternal P ∧
      ∀ i, PreservedBy S (P i) ∧ P i ≠ ⊥ ∧
        ∀ Q : Submodule R M, PreservedBy S Q → Q ≤ P i → Q = ⊥ ∨ Q = P i := by
  let T := Algebra.adjoin R S
  let : IsSemisimpleModule T M := { toComplementedLattice := complemented_of_preservedBy h }
  obtain ⟨s, hind, htop, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top T M
  let ρ := Submodule.restrictScalarsLatticeHom R T M
  have hiind : iSupIndep (Subtype.val : s → Submodule T M) := (sSupIndep_iff s).mp hind
  refine ⟨s, fun i ↦ ρ i.val, ?_, fun i ↦ ⟨preservedBy_restrictScalars i.val, ?_, ?_⟩⟩
  · have hInd : iSupIndep (fun i : s ↦ ρ i.val) := by
      intro i
      rw [Submodule.disjoint_def]
      intro x hx hx'
      have hcomp : ρ (⨆ (j : s) (_ : j ≠ i), j.val) =
          ⨆ (j : s) (_ : j ≠ i), ρ j.val := by simp only [map_iSup]
      rw [← hcomp] at hx'
      exact (Submodule.disjoint_def.mp (hiind i)) x hx hx'
    have hTop : (⨆ i : s, ρ i.val) = ⊤ := by
      rw [← map_iSup, ← sSup_eq_iSup', htop, map_top]
    let : DecidableEq s := Classical.decEq s
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd hTop
  · intro h0
    have hatom := isSimpleModule_iff_isAtom.mp (hsimple i i.property)
    apply hatom.1
    apply Submodule.restrictScalars_injective R T M
    exact h0
  · intro Q hQ hle
    have hatom := isSimpleModule_iff_isAtom.mp (hsimple i i.property)
    have hle' : preservedSubmodule hQ ≤ i.val := fun _ hx ↦ hle hx
    rcases hle'.lt_or_eq with hlt | he
    · exact Or.inl (congrArg ρ (hatom.2 _ hlt))
    · exact Or.inr (congrArg ρ he)

end InvariantSubspaces

namespace FormalVertexAxioms.WeakModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {M : Type u} [AddCommGroup M] [Module R M] {A : FormalVertexAxioms R V}
  (B : A.WeakModule M)

private def modes : Set (Module.End R M) := Set.range fun p : V × ℤ ↦ (B.field p.1)[[p.2]]

private theorem preservedBy_modes_iff (P : Submodule R M) :
    PreservedBy (modes B) P ↔ B.IsStable P := by
  rw [B.isStable_iff]
  refine ⟨fun h a n x hx ↦ h _ ⟨(a, n), rfl⟩ x hx, ?_⟩
  rintro h _ ⟨⟨a, n⟩, rfl⟩ x hx
  exact h a n x hx

open scoped Classical in
/-- Mode-stable complements give an internal direct sum of actual simple restricted weak
modules on the same carrier. The index type can be empty when the carrier is zero. -/
theorem exists_internal_isSimple_restrict
    (h : ∀ P : Submodule R M, B.IsStable P → ∃ Q, B.IsStable Q ∧ IsCompl P Q) :
    ∃ (ι : Type u) (P : ι → Submodule R M) (hP : ∀ i, B.IsStable (P i)),
      DirectSum.IsInternal P ∧ ∀ i, (B.restrict (P i) (hP i)).IsSimple := by
  have hc (P : Submodule R M) (hP : PreservedBy (modes B) P) :
      ∃ Q, PreservedBy (modes B) Q ∧ IsCompl P Q := by
    obtain ⟨Q, hQ, hc⟩ := h P ((preservedBy_modes_iff B P).1 hP)
    exact ⟨Q, (preservedBy_modes_iff B Q).2 hQ, hc⟩
  obtain ⟨ι, P, hInt, hMin⟩ := exists_internal_preservedBy hc
  let hP (i : ι) := (preservedBy_modes_iff B (P i)).1 (hMin i).1
  refine ⟨ι, P, hP, hInt, fun i ↦ ⟨Submodule.nontrivial_iff_ne_bot.2 (hMin i).2.1, ?_⟩⟩
  intro Q hQ
  have hImg := (B.isStable_restrict_iff (P i) (hP i) Q).1 hQ
  have hle : Q.map (P i).subtype ≤ P i := Submodule.map_subtype_le _ _
  rcases (hMin i).2.2 _ ((preservedBy_modes_iff B _).2 hImg) hle with h0 | htop
  · exact Or.inl (Submodule.map_injective_of_injective (P i).injective_subtype (by simpa using h0))
  · exact Or.inr (Submodule.map_injective_of_injective (P i).injective_subtype
      (by simpa using htop))

end FormalVertexAxioms.WeakModule

namespace FormalVertexAxioms.WeakModule

section Admissible

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {W : VertexOperatorAlgebraAxioms K V}
  {M : Type u} [AddCommGroup M] [Module K M]

/-- An admissible grading of a given weak module over a vertex operator algebra. The weak fields
are the supplied fields, and the level spaces are an internal direct sum on that same carrier. -/
structure AdmissibleGrading (B : W.toFormalVertexAxioms.WeakModule M) where
  /-- The level subspaces, indexed by integers to retain the signed shift. -/
  level : ℤ → Submodule K M
  /-- Every vector is a unique finite sum of its level components. -/
  isInternal : DirectSum.IsInternal level
  /-- Negative degrees have zero level subspace. -/
  level_eq_bot_of_neg (k : ℤ) : k < 0 → level k = ⊥
  /-- A field of a homogeneous state has the same mode degree shift on the weak module. -/
  hasWeight_field {d : ℤ} {a : V} : a ∈ W.grading d → VertexOperator.HasWeight level d (B.field a)

namespace AdmissibleGrading

variable {B : W.toFormalVertexAxioms.WeakModule M} (G : AdmissibleGrading B)

/-- The canonical ambient endomorphism projecting to one level of the supplied grading. -/
noncomputable def levelProjection (k : ℤ) : Module.End K M :=
  letI := G.isInternal.chooseDecomposition
  homogeneousComponent G.level k

/-- A subspace is projection-stable if it contains each level component of every element. -/
def IsProjectionStable (P : Submodule K M) : Prop :=
  ∀ k x, x ∈ P → G.levelProjection k x ∈ P

/-- Projection stability is exactly closure under each canonical level projection. -/
theorem isProjectionStable_iff (P : Submodule K M) :
    G.IsProjectionStable P ↔ ∀ k x, x ∈ P → G.levelProjection k x ∈ P :=
  Iff.rfl

private theorem internal_comap {P : Submodule K M} (hP : G.IsProjectionStable P) :
    DirectSum.IsInternal fun k ↦ (G.level k).comap P.subtype := by
  let := G.isInternal.chooseDecomposition
  have hspan := G.isInternal.iSup_inf_eq_of_component_mem P (fun x hx k ↦ by
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap G.level) G.isInternal
    have he : e.symm x = DirectSum.decompose G.level x := by
      apply e.symm_apply_eq.mpr
      change x = DirectSum.coeAddMonoidHom G.level (DirectSum.decompose G.level x)
      exact ((DirectSum.decompose G.level).left_inv x).symm
    rw [he]
    simpa only [levelProjection, homogeneousComponent_apply] using hP k x hx)
  have hind : iSupIndep (fun k ↦ P ⊓ G.level k) :=
    G.isInternal.submodule_iSupIndep.mono (fun _ ↦ inf_le_right)
  simpa only [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] using
    DirectSum.isInternal_submodule_comap_subtype hind hspan

/-- A mode- and projection-stable subspace inherits the grading by intersection, together
with the signed shifts of its actual restricted fields. -/
def restrict (P : Submodule K M) (hm : B.IsStable P) (hg : G.IsProjectionStable P) :
    AdmissibleGrading (B.restrict P hm) where
  level k := (G.level k).comap P.subtype
  isInternal := G.internal_comap hg
  level_eq_bot_of_neg k hk := by
    rw [G.level_eq_bot_of_neg k hk, Submodule.comap_bot,
      LinearMap.ker_eq_bot.2 P.injective_subtype]
  hasWeight_field ha := VertexOperator.hasWeight_def.2 fun k n x hx ↦ by
    change ((((B.restrict P hm).field _)[[n]]) x : M) ∈ G.level _
    rw [B.coe_ncoeff_restrict_apply]
    exact (G.hasWeight_field ha).map_mem n hx

/-- An inherited level is the intersection with the original level, viewed inside the
restricted carrier. -/
theorem restrict_level (P : Submodule K M) (hm : B.IsStable P)
    (hg : G.IsProjectionStable P) (k : ℤ) :
    (G.restrict P hm hg).level k = (G.level k).comap P.subtype := by
  rw [restrict]

/-- On a projection-stable subspace the canonical projection for the inherited grading
is the restriction of the ambient projection. -/
theorem coe_levelProjection_restrict (P : Submodule K M) (hm : B.IsStable P)
    (hg : G.IsProjectionStable P) (k : ℤ) (x : P) :
    ((G.restrict P hm hg).levelProjection k x : M) = G.levelProjection k x := by
  let H := G.restrict P hm hg
  let := H.isInternal.chooseDecomposition
  let := G.isInternal.chooseDecomposition
  have hmap := DirectSum.map_decompose_shift H.level G.level P.subtype.toAddMonoidHom id
    Function.injective_id (fun _ _ hx ↦ hx) k x
  simp only [levelProjection, homogeneousComponent_apply]
  exact hmap

/-- A subspace of the restricted grading is projection-stable exactly when its ambient image is
projection-stable under the original projections. -/
theorem isProjectionStable_restrict_iff (P : Submodule K M) (hm : B.IsStable P)
    (hg : G.IsProjectionStable P) (Q : Submodule K P) :
    (G.restrict P hm hg).IsProjectionStable Q ↔ G.IsProjectionStable (Q.map P.subtype) := by
  constructor
  · rintro h k _ ⟨x, hx, rfl⟩
    exact ⟨_, h k x hx, G.coe_levelProjection_restrict P hm hg k x⟩
  · intro h k x hx
    obtain ⟨y, hy, he⟩ := h k (x : M) ⟨x, hx, rfl⟩
    rwa [← Subtype.ext (he.trans (G.coe_levelProjection_restrict P hm hg k x).symm)]

/-- An admissibly simple module is nonzero and its mode- and projection-stable subspaces are
zero or the whole module. -/
structure IsSimple : Prop where
  /-- Its weak-module carrier is nonzero. -/
  nontrivial : Nontrivial M
  /-- Only the zero and whole subspaces respect both structures. -/
  eq_bot_or_eq_top (Q : Submodule K M) : B.IsStable Q → G.IsProjectionStable Q → Q = ⊥ ∨ Q = ⊤

private noncomputable def modesAndProjections : Set (Module.End K M) :=
  modes B ∪ Set.range G.levelProjection

private theorem preservedBy_modesAndProjections_iff (P : Submodule K M) :
    PreservedBy G.modesAndProjections P ↔ B.IsStable P ∧ G.IsProjectionStable P := by
  constructor
  · intro h
    exact ⟨(preservedBy_modes_iff B P).1 (fun f hf ↦ h f (Or.inl hf)),
      fun k x hx ↦ h _ (Or.inr ⟨k, rfl⟩) x hx⟩
  · rintro ⟨hm, hg⟩ f (hf | ⟨k, rfl⟩) x hx
    · exact (preservedBy_modes_iff B P).2 hm f hf x hx
    · exact hg k x hx

open scoped Classical in
/-- Actual mode- and projection-stable complements yield an internal direct sum of admissibly
simple restricted modules. The simplicity proof compares ambient images of all stable
subspaces of each summand. -/
theorem exists_internal_isSimple_restrict
    (h : ∀ P : Submodule K M, B.IsStable P → G.IsProjectionStable P →
      ∃ Q, B.IsStable Q ∧ G.IsProjectionStable Q ∧ IsCompl P Q) :
    ∃ (ι : Type u) (P : ι → Submodule K M) (hm : ∀ i, B.IsStable (P i))
      (hg : ∀ i, G.IsProjectionStable (P i)),
      DirectSum.IsInternal P ∧ ∀ i, (G.restrict (P i) (hm i) (hg i)).IsSimple := by
  have hc (P : Submodule K M) (hP : PreservedBy G.modesAndProjections P) :
      ∃ Q, PreservedBy G.modesAndProjections Q ∧ IsCompl P Q := by
    obtain ⟨hm, hg⟩ := (G.preservedBy_modesAndProjections_iff P).1 hP
    obtain ⟨Q, hQm, hQg, hPQ⟩ := h P hm hg
    exact ⟨Q, (G.preservedBy_modesAndProjections_iff Q).2 ⟨hQm, hQg⟩, hPQ⟩
  obtain ⟨ι, P, hInt, hMin⟩ := exists_internal_preservedBy hc
  let hm (i : ι) := ((G.preservedBy_modesAndProjections_iff (P i)).1 (hMin i).1).1
  let hg (i : ι) := ((G.preservedBy_modesAndProjections_iff (P i)).1 (hMin i).1).2
  refine ⟨ι, P, hm, hg, hInt, fun i ↦ ⟨Submodule.nontrivial_iff_ne_bot.2 (hMin i).2.1, ?_⟩⟩
  intro Q hQm hQg
  have hImage := (G.preservedBy_modesAndProjections_iff _).2
    ⟨(B.isStable_restrict_iff (P i) (hm i) Q).1 hQm,
      (G.isProjectionStable_restrict_iff (P i) (hm i) (hg i) Q).1 hQg⟩
  have hle : Q.map (P i).subtype ≤ P i := Submodule.map_subtype_le _ _
  rcases (hMin i).2.2 _ hImage hle with hbot | htop
  · exact Or.inl (Submodule.map_injective_of_injective (P i).injective_subtype
      (by simpa using hbot))
  · exact Or.inr (Submodule.map_injective_of_injective (P i).injective_subtype
      (by simpa using htop))

end AdmissibleGrading

end Admissible

end FormalVertexAxioms.WeakModule
end TauCeti
