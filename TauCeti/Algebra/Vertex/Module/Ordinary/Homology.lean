/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import TauCeti.Algebra.Vertex.Module.KernelImage

/-!
# Weight homology of composable ordinary-module morphisms

This ports the weight-homology and rank-nullity package from *Lean_VOA* by Leonardo
Rastelli and Fedor K. Popov. It is stated directly for a composable pair rather than
introducing a bespoke complex structure.
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N Q : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup Q] [Module K Q] {A : VertexOperatorAlgebraAxioms K V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule Q}

/-- Cycles of weight `α` for the outgoing morphism. -/
def weightCycles (g : Hom C D) (α : K) : Submodule K (C.weightSpace α) :=
  LinearMap.ker (g.weightSpaceMap α)

/-- Boundaries of weight `α` for the incoming morphism. -/
def weightBoundaries (f : Hom B C) (α : K) : Submodule K (C.weightSpace α) :=
  LinearMap.range (f.weightSpaceMap α)

/-- For a composable pair, every weight boundary is a weight cycle. -/
theorem weightBoundaries_le_weightCycles (f : Hom B C) (g : Hom C D)
    (hgf : ∀ x, g (f x) = 0) (α : K) :
    weightBoundaries f α ≤ weightCycles g α := by
  rintro _ ⟨x, rfl⟩
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  simpa using hgf x

/-- Weight boundaries regarded as a submodule of weight cycles. -/
def weightBoundariesInCycles (f : Hom B C) (g : Hom C D)
    (_hgf : ∀ x, g (f x) = 0) (α : K) : Submodule K (weightCycles g α) :=
  (weightBoundaries f α).comap (weightCycles g α).subtype

/-- Homology of the composable pair at weight `α`. -/
abbrev WeightHomology (f : Hom B C) (g : Hom C D)
    (hgf : ∀ x, g (f x) = 0) (α : K) :=
  weightCycles g α ⧸ weightBoundariesInCycles f g hgf α

/-- Weight homology is finite-dimensional when the middle module is ordinary. -/
theorem finiteDimensional_weightHomology (hC : C.IsOrdinary) (f : Hom B C) (g : Hom C D)
    (hgf : ∀ x, g (f x) = 0) (α : K) :
    FiniteDimensional K (WeightHomology f g hgf α) := by
  let _ := hC.finiteDimensional_weightSpace α
  infer_instance

/-- Boundaries and their copy inside cycles have the same dimension. -/
theorem finrank_weightBoundariesInCycles (hC : C.IsOrdinary) (f : Hom B C) (g : Hom C D)
    (hgf : ∀ x, g (f x) = 0) (α : K) :
    Module.finrank K (weightBoundariesInCycles f g hgf α) =
      Module.finrank K (weightBoundaries f α) := by
  let _ := hC.finiteDimensional_weightSpace α
  exact (Submodule.comapSubtypeEquivOfLe
    (weightBoundaries_le_weightCycles f g hgf α)).finrank_eq

/-- The middle weight dimension splits into boundaries, homology, and outgoing rank. -/
theorem finrank_weightSpace_eq_boundaries_add_homology_add_range
    (hC : C.IsOrdinary) (f : Hom B C) (g : Hom C D)
    (hgf : ∀ x, g (f x) = 0) (α : K) :
    Module.finrank K (C.weightSpace α) =
      Module.finrank K (weightBoundaries f α) +
        Module.finrank K (WeightHomology f g hgf α) +
          Module.finrank K (LinearMap.range (g.weightSpaceMap α)) := by
  let _ := hC.finiteDimensional_weightSpace α
  let _ := finiteDimensional_weightHomology hC f g hgf α
  have hquot := (weightBoundariesInCycles f g hgf α).finrank_quotient_add_finrank
  have hrank := LinearMap.finrank_range_add_finrank_ker (g.weightSpaceMap α)
  rw [finrank_weightBoundariesInCycles hC f g hgf α] at hquot
  change Module.finrank K (LinearMap.range (g.weightSpaceMap α)) +
      Module.finrank K (weightCycles g α) =
    Module.finrank K (C.weightSpace α) at hrank
  calc
    Module.finrank K (C.weightSpace α) =
        Module.finrank K (LinearMap.range (g.weightSpaceMap α)) +
          Module.finrank K (weightCycles g α) := hrank.symm
    _ = Module.finrank K (LinearMap.range (g.weightSpaceMap α)) +
        (Module.finrank K (WeightHomology f g hgf α) +
          Module.finrank K (weightBoundaries f α)) := by rw [hquot]
    _ = Module.finrank K (weightBoundaries f α) +
        Module.finrank K (WeightHomology f g hgf α) +
          Module.finrank K (LinearMap.range (g.weightSpaceMap α)) := by omega

/-- Weight cycles, embedded in the middle module, are the ambient kernel at that weight. -/
theorem map_subtype_weightCycles (g : Hom C D) (α : K) :
    (weightCycles g α).map (C.weightSpace α).subtype =
      LinearMap.ker g.toLinearMap ⊓ C.weightSpace α := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_, z.property⟩
    change g (z : N) = 0
    simpa using congrArg Subtype.val (LinearMap.mem_ker.mp hz)
  · rintro ⟨hy, hyα⟩
    refine ⟨⟨y, hyα⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    apply Subtype.ext
    simpa only [Hom.coe_weightSpaceMap_apply, Submodule.coe_zero, Hom.coe_toLinearMap] using
      LinearMap.mem_ker.mp hy

/-- For an ordinary source, weight boundaries embedded in the middle module are the ambient
range at that weight. -/
theorem IsOrdinary.map_subtype_weightBoundaries (hB : B.IsOrdinary) (f : Hom B C) (α : K) :
    (weightBoundaries f α).map (C.weightSpace α).subtype =
      LinearMap.range f.toLinearMap ⊓ C.weightSpace α := by
  rw [← hB.map_weightSpace f α]
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    exact ⟨x, x.property, by
      change f (x : M) = (z : N)
      simpa using congrArg Subtype.val hx⟩
  · rintro ⟨x, hxα, rfl⟩
    refine ⟨f.weightSpaceMap α ⟨x, hxα⟩, ⟨⟨x, hxα⟩, rfl⟩, ?_⟩
    exact Hom.coe_weightSpaceMap_apply f α ⟨x, hxα⟩

/-- Equality of weight boundaries and cycles is precisely exactness on that weight. -/
theorem weightBoundaries_eq_weightCycles_iff_exact (f : Hom B C) (g : Hom C D) (α : K) :
    weightBoundaries f α = weightCycles g α ↔
      Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α) := by
  constructor
  · intro h y
    change y ∈ weightCycles g α ↔ y ∈ weightBoundaries f α
    rw [h]
  · intro h
    exact h.linearMap_ker_eq.symm

/-- The copy of boundaries inside cycles is the whole cycle space exactly when boundaries equal
cycles. -/
theorem weightBoundariesInCycles_eq_top_iff (f : Hom B C) (g : Hom C D)
    (hgf : ∀ x, g (f x) = 0) (α : K) :
    weightBoundariesInCycles f g hgf α = ⊤ ↔
      weightBoundaries f α = weightCycles g α := by
  constructor
  · intro htop
    apply le_antisymm (weightBoundaries_le_weightCycles f g hgf α)
    exact Submodule.comap_subtype_eq_top.mp htop
  · intro heq
    rw [weightBoundariesInCycles, heq]
    exact Submodule.comap_subtype_self _

/-- At a weight of an ordinary middle module, homology has dimension zero exactly when the two
weight maps are exact. -/
theorem finrank_weightHomology_eq_zero_iff_exact (hC : C.IsOrdinary)
    (f : Hom B C) (g : Hom C D) (hgf : ∀ x, g (f x) = 0) (α : K) :
    Module.finrank K (WeightHomology f g hgf α) = 0 ↔
      Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α) := by
  let _ := hC.finiteDimensional_weightSpace α
  let _ := finiteDimensional_weightHomology hC f g hgf α
  change Module.finrank K
      ((weightCycles g α) ⧸ weightBoundariesInCycles f g hgf α) = 0 ↔ _
  rw [Module.finrank_zero_iff (R := K), Submodule.Quotient.subsingleton_iff,
    weightBoundariesInCycles_eq_top_iff,
    weightBoundaries_eq_weightCycles_iff_exact]

/-- Triviality and zero dimension are equivalent formulations of weightwise exactness. -/
theorem subsingleton_weightHomology_iff_exact (hC : C.IsOrdinary)
    (f : Hom B C) (g : Hom C D) (hgf : ∀ x, g (f x) = 0) (α : K) :
    Subsingleton (WeightHomology f g hgf α) ↔
      Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α) := by
  let _ := finiteDimensional_weightHomology hC f g hgf α
  rw [← Module.finrank_zero_iff (R := K)]
  exact finrank_weightHomology_eq_zero_iff_exact hC f g hgf α

/-- If the middle module is ordinary, exactness on every weight implies exactness of the
underlying maps. No ordinariness hypothesis on the source is needed. -/
theorem IsOrdinary.exact_of_forall_exact_weightSpaceMap (hC : C.IsOrdinary)
    (f : Hom B C) (g : Hom C D) (hgf : ∀ x, g (f x) = 0)
    (hexact : ∀ α, Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α)) :
    Function.Exact f g := by
  have hinter (α : K) :
      LinearMap.ker g.toLinearMap ⊓ C.weightSpace α =
        LinearMap.range f.toLinearMap ⊓ C.weightSpace α := by
    ext y
    constructor
    · rintro ⟨hyker, hyα⟩
      have hyzero : g.weightSpaceMap α ⟨y, hyα⟩ = 0 := by
        apply Subtype.ext
        simpa only [Hom.coe_weightSpaceMap_apply, Submodule.coe_zero, Hom.coe_toLinearMap] using
          LinearMap.mem_ker.mp hyker
      obtain ⟨x, hx⟩ := (hexact α ⟨y, hyα⟩).mp hyzero
      exact ⟨⟨x, by
        simpa only [Hom.coe_weightSpaceMap_apply, Hom.coe_toLinearMap] using
          congrArg Subtype.val hx⟩, hyα⟩
    · rintro ⟨⟨x, hx⟩, hyα⟩
      refine ⟨LinearMap.mem_ker.mpr ?_, hyα⟩
      rw [← hx]
      exact hgf x
  have hker :
      LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap := by
    calc
      LinearMap.ker g.toLinearMap =
          ⨆ α, LinearMap.ker g.toLinearMap ⊓ C.weightSpace α :=
        (hC.iSup_inf_weightSpace_eq g.isStable_ker).symm
      _ = ⨆ α, LinearMap.range f.toLinearMap ⊓ C.weightSpace α := by
        congr 1
        funext α
        exact hinter α
      _ = LinearMap.range f.toLinearMap :=
        hC.iSup_inf_weightSpace_eq f.isStable_range
  intro y
  change y ∈ LinearMap.ker g.toLinearMap ↔ y ∈ LinearMap.range f.toLinearMap
  rw [hker]

/-- For ordinary source and middle modules, global exactness is equivalent to vanishing of every
weight homology. -/
theorem exact_iff_forall_finrank_weightHomology_eq_zero (hB : B.IsOrdinary)
    (hC : C.IsOrdinary) (f : Hom B C) (g : Hom C D) (hgf : ∀ x, g (f x) = 0) :
    Function.Exact f g ↔
      ∀ α, Module.finrank K (WeightHomology f g hgf α) = 0 := by
  constructor
  · intro hexact α
    exact (finrank_weightHomology_eq_zero_iff_exact hC f g hgf α).mpr
      (hB.exact_weightSpaceMap hexact α)
  · intro hzero
    exact hC.exact_of_forall_exact_weightSpaceMap f g hgf fun α ↦
      (finrank_weightHomology_eq_zero_iff_exact hC f g hgf α).mp (hzero α)

/-- The homology rank identity recovers the usual weight-space rank formula for a short exact
sequence of ordinary modules. -/
theorem IsOrdinary.finrank_weightSpace_eq_add_of_weightHomology (hB : B.IsOrdinary)
    (hC : C.IsOrdinary) (f : Hom B C) (g : Hom C D)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (α : K) :
    Module.finrank K (C.weightSpace α) =
      Module.finrank K (B.weightSpace α) + Module.finrank K (D.weightSpace α) := by
  have hgf : ∀ x, g (f x) = 0 := fun x ↦ (hfg (f x)).mpr ⟨x, rfl⟩
  have hrank := finrank_weightSpace_eq_boundaries_add_homology_add_range
    hC f g hgf α
  rw [show weightBoundaries f α = LinearMap.range (f.weightSpaceMap α) from rfl,
    LinearMap.finrank_range_of_inj (Hom.injective_weightSpaceMap hf α),
    (finrank_weightHomology_eq_zero_iff_exact hC f g hgf α).mpr
      (hB.exact_weightSpaceMap hfg α),
    LinearMap.range_eq_top.mpr (hC.surjective_weightSpaceMap hg α), finrank_top] at hrank
  simpa using hrank

end TauCeti.FormalVertexAxioms.WeakModule
