/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey

/-!
# Examples for the Mackey decomposition of compact induction

The Mackey subgroup, which is the stabilizer in `Q` of the coset `s H`, is trivial when `H` is
trivial (a free orbit) and is all of `Q` when `H` is the whole group (a one-point quotient). The
orbit representation of the zero representation is zero and that of a trivial representation is
trivial. For the diagonal torus of `GL₂` and the Weyl element, the conjugation defining the orbit
representation exchanges the two diagonal entries. When `H` and `Q` have a single double coset, the
Mackey decomposition has one summand.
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

/-- For `H = Q` the diagonal torus of `GL₂` and `s` the Weyl element, `y ↦ s⁻¹ y s` exchanges the
diagonal entries: the orbit representation of the character `(χ₁, χ₂)` is `(χ₂, χ₁)`. -/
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

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] {H Q : Subgroup G} (σ : Representation A H V)

/-- If every element of `G` lies in the double coset of `1`, that is `G = Q H`, restriction of
functions to the open subgroup `Q` embeds compact induction from `H` to `G` in compact induction
from `Q ∩ H` to `Q`. -/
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

end TauCeti
