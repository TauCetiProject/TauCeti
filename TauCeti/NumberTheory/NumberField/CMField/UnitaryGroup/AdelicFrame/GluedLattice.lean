/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame

/-!
# Hermitian spaces spanning a glued lattice

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E`, graded by `X ⊕ Unit`
(the block `X` and a last vector) and a string of length `m`. `V` *spans the glued lattice* for
`u`, `a`, `π` if, read in the grading, its finite frame is the glued basis
`TauCeti.gradedGluedBasis` times a matrix of `GL_n(Ô)`: the closure `x_f Ô^n` of the lattice of `V`
is then the `Ô`-span of the glued basis, and the lattice of `V` consists of the vectors whose
coordinates in the glued basis are integral.

## Main definitions

* `TauCeti.FramedHermitianSpace.SpansGluedLattice V Y u a π`: `V` spans the glued lattice for `u`,
  `a`, `π`.

## Main results

* `TauCeti.FramedHermitianSpace.SpansGluedLattice.mem_lattice_iff`: the lattice of `V` in the
  coordinates of the glued basis.

## References

The predicate is the counterpart of `New.Grading.SpansLattice` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace FramedHermitianSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {N c : E}
  (Y : V.gram.Grading (X ⊕ Unit) m N c)

/-- **`V` spans the glued lattice** for `u`, `a`, `π` (along the grading `Y`): read in the
grading, the finite frame of `V` is the glued basis `gradedGluedBasis X m u a π` times a matrix of
`GL_n(Ô)`. Equivalently, the closure `x_f Ô^n` of the lattice of `V` is the `Ô`-span of the glued
basis. -/
def SpansGluedLattice (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) : Prop :=
  ∃ k : GL ((X ⊕ Unit) ⊕ Fin m) (integralAdeles (𝓞 E) E),
    (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]).submatrix Y.indexEquiv.symm Y.indexEquiv.symm =
      gradedGluedBasis X m u a π * (integralGL E _ k : Matrix _ _ 𝔸ᶠ[E])

variable {V Y} {u : unitary 𝔸ᶠ[E]} {a π : 𝔸ᶠ[E]ˣ}

/-- The defining property of `SpansGluedLattice`, for use without unfolding the definition. -/
theorem spansGluedLattice_iff : V.SpansGluedLattice Y u a π ↔
    ∃ k : GL ((X ⊕ Unit) ⊕ Fin m) (integralAdeles (𝓞 E) E),
      (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]).submatrix Y.indexEquiv.symm Y.indexEquiv.symm =
        gradedGluedBasis X m u a π * (integralGL E _ k : Matrix _ _ 𝔸ᶠ[E]) :=
  Iff.rfl

/-- If `V` spans the glued lattice, its lattice consists of the vectors whose coordinates in the
glued basis, read in the grading, are integral finite adeles. -/
theorem SpansGluedLattice.mem_lattice_iff (hV : V.SpansGluedLattice Y u a π) {y : ι → E} :
    y ∈ V.lattice ↔ ∀ i, ((gradedGluedBasis X m u a π)⁻¹ *ᵥ
      (algebraMap E 𝔸ᶠ[E] ∘ y ∘ Y.indexEquiv.symm)) i ∈ integralAdeles (𝓞 E) E := by
  obtain ⟨k, hk⟩ := spansGluedLattice_iff.1 hV
  set e := Y.indexEquiv
  have hx : (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) = (gradedGluedBasis X m u a π).submatrix e e *
      (integralGL E ι (GeneralLinearGroup.reindex _ e.symm k) : Matrix ι ι 𝔸ᶠ[E]) := by
    have h := congrArg (·.submatrix e e) hk
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h
    rw [h, ← submatrix_mul_equiv _ _ _ e]
    simp [integralGL_def, GeneralLinearGroup.reindex_apply, submatrix_map]
  rw [V.mem_lattice_iff_of_frame_snd_eq_mul ⟨_, rfl⟩ hx, inv_submatrix_equiv,
    ← e.symm.forall_congr_right]
  simp [submatrix_mulVec_equiv, Function.comp_def]

end FramedHermitianSpace

end TauCeti
