/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey.Filtration
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Examples for the Mackey decomposition of compact induction

The Mackey subgroup, which is the stabilizer in `Q` of the coset `s H`, is trivial when `H` is
trivial (a free orbit) and is all of `Q` when `H` is the whole group (a one-point quotient). The
orbit representations of a trivial representation are trivial. In `GL₂`, the conjugation by the Weyl
element which defines the orbit representation exchanges the entries of a diagonal matrix. When `H`
and `Q` have a single double coset, every vector of the compact induction from `Q ∩ H` to `Q`
extends uniquely to one from `H` to `G`.

If a closed subgroup `B` has exactly two double cosets `B w B` and `B` in `G`, as a Borel subgroup
of `GL₂` has, then listing the big cell first gives open unions of orbits. If moreover `G` is
locally profinite, `B` is σ-compact and `σ` is smooth, the Mackey filtration of the restriction to
`B` of `c-Ind_B^G σ` has two graded pieces: the vectors supported in the big cell form the
subrepresentation `c-Ind_{B ∩ w B w⁻¹}^B (w · σ)`, and the quotient is `σ`.
-/

public section

open Function Representation Set
open scoped Matrix

namespace TauCeti

section Stabilizer

variable {G : Type*} [Group G] (Q : Subgroup G) (s : G)

/-- For trivial `H` the orbits of `Q` on `G ⧸ H` are free. -/
example : (mackeySubgroup s ⊥ Q).subgroupOf Q = ⊥ := by
  ext y
  simp

/-- For `H = G` the coset space is a point, stabilized by all of `Q`. -/
example : (mackeySubgroup s ⊤ Q).subgroupOf Q = ⊤ := by
  ext y
  simp

variable {A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V] {H : Subgroup G}

/-- The orbit representations of a trivial representation are trivial. -/
example (σ : Representation A H V) [σ.IsTrivial] : (σ.mackeyRep Q s).IsTrivial :=
  inferInstance

end Stabilizer

/-- For `H = Q = T` any subgroup of `GL₂` and `w` the Weyl element, the conjugation `y ↦ w⁻¹ y w`
sends `diag(a, b)` to `diag(b, a)`. -/
example {F : Type*} [Field F] (T : Subgroup (GL (Fin 2) F)) (w : GL (Fin 2) F)
    (hw : (w : Matrix (Fin 2) (Fin 2) F) = !![0, 1; 1, 0]) (a b : F)
    (y : (mackeySubgroup w T T).subgroupOf T)
    (hy : (((y : T) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![a, 0; 0, b]) :
    ((mackeyToH w T T y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![b, 0; 0, a] := by
  have hw' : w⁻¹ = w := inv_eq_of_mul_eq_one_left <| Units.ext <| by
    rw [Units.val_mul, hw, Units.val_one, Matrix.one_fin_two]
    simp
  rw [coe_mackeyToH_apply, hw', Units.val_mul, Units.val_mul, hw, hy]
  simp

section SingleCoset

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] {H Q : Subgroup G} (σ : Representation A H V)

/-- If every element of `G` lies in the double coset of `1`, that is `G = Q H`, every vector of the
compact induction from `Q ∩ H` to the open subgroup `Q` is the restriction to `Q` of a unique vector
of the compact induction from `H` to `G`. -/
example (hQ : IsOpen (Q : Set G)) [Subsingleton (DoubleCoset.Quotient (Q : Set G) (H : Set G))]
    (φ : (σ.mackeyRep Q 1).compactInduction.toSubmodule) :
    ∃! f : σ.compactInduction.toSubmodule, ∀ q : Q, f.val.val q = φ.val.val q := by
  have hr (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) : DoubleCoset.mk Q H (1 : G) = D :=
    Subsingleton.elim _ _
  let e := σ.compactInductionMackeyEquiv hQ (fun _ ↦ 1) hr
  refine ⟨σ.compactInductionMackeyExtend hQ 1 φ, fun q ↦ ?_, fun f hf ↦ e.injective <|
    DFinsupp.ext fun D ↦ Subtype.ext <| Subtype.ext <| funext fun q ↦ ?_⟩
  · simpa using coindMackeyExtend_apply_mul φ.val 1 q
  · have h : (σ.coindMackeyExtend Q 1 φ.val).val q = φ.val.val q := by
      simpa using coindMackeyExtend_apply_mul φ.val 1 q
    simpa [e] using (hf q).trans h.symm

end SingleCoset

section TwoDoubleCosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : Subgroup G}
  {w : G}

/-- If `B` is closed and `B w B` and `B` are the double cosets of `B` in `G`, the numbering which
lists the big cell first has open unions of orbits. -/
example (hB : IsClosed (B : Set G))
    (hw : Bijective fun i ↦ DoubleCoset.mk B B (![w, 1] i)) (n : ℕ) :
    IsOpen (mackeyOrbitUnion B B ![w, 1] n : Set (G ⧸ B)) := by
  match n with
  | 0 => simp
  | 1 =>
    -- The big cell is the complement of the base point.
    have h := range_mackeyCoset_eq_sdiff hw.injective 1
    have h₂ : mackeyOrbitUnion B B ![w, 1] (((1 : Fin 2) : ℕ) + 1) = ⊤ :=
      mackeyOrbitUnion_eq_top hw.surjective le_rfl
    have h₁ : range (mackeyCoset (![w, 1] 1) B B) = {((1 : G) : G ⧸ B)} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨((1 : B) : B ⧸ _), by
        rw [mackeyCoset_mk]
        simp⟩)
      rintro _ ⟨u, rfl⟩
      induction u using QuotientGroup.induction_on with | H u =>
      simp
    rw [h₂, h₁, SubMulAction.coe_top, ← compl_eq_univ_sdiff, Fin.val_one] at h
    -- `G ⧸ B` is Hausdorff because `B` is closed.
    have := hB
    rw [← isClosed_compl_iff, ← h]
    exact isClosed_singleton
  | n + 2 =>
    rw [mackeyOrbitUnion_eq_top hw.surjective (by lia)]
    simp

end TwoDoubleCosets

end TauCeti
