/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Character.DiagonalRep
public import TauCeti.RepresentationTheory.Matrix.Lattice
-- Non-public: used only inside proofs.
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.RepresentationTheory.Semisimple.CharacterTwist
import TauCeti.RepresentationTheory.Semisimple.SemiprimeSpan
import TauCeti.RepresentationTheory.Semisimple.TraceForm

/-!
# Lift traces and block-diagonal lattices

Let `G` be a group, `K` a field, `χ, ψ : G →* K` characters, `R : G →* Matrix ι ι K` a matrix
representation and `t ∈ ℕ`. A representation `u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K` has
**lift trace** `(ψ, R, t)` (relative to `χ`) when it is isomorphic to the direct sum
`(R ⊗ ψ) ⊕ ⊕_{e < t} χ^e`: some `P ∈ GL_{ι ⊕ Fin t}(K)` has
`u(g) P = P · diag(ψ(g) R(g), χ(g)^0, …, χ(g)^(t-1))` for all `g`.

Over a field of characteristic zero, when `u` and `R` are semisimple, this holds exactly when
`tr u(g) = ψ(g) tr R(g) + ∑_{e < t} χ(g)^e` for all `g` (`MonoidHom.hasLiftTrace_iff_trace_eq`).
The span of the block representation `g ↦ diag(ψ(g) R(g), ⊕_e χ(g)^e)` is semiprime: the twist of
the semisimple `R` by `ψ` is semisimple, the span of a diagonal representation is semiprime, and a
direct sum of homomorphisms with semiprime span has semiprime span. A semisimple representation
with the traces of a representation with semiprime span is conjugate to it
(`MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`).

The integral form: let `f : O →+* K` be a ring homomorphism, `ψ, χ : G →* O` and
`R₀ : G →* Matrix ι ι O` with the matrices `ψ(g) R₀(g)` spanning `M_ι(O)`. A representation `R'`
over `K` whose trace pairing is nondegenerate on its span, with
`tr R'(g) = f(ψ(g) tr R₀(g) + ∑_{e < t} χ(g)^e)`, is conjugate to the image under `f` of the
block-diagonal representation `g ↦ diag(ψ(g) R₀(g), ⊕_e χ(g)^e)` over `O`
(`MonoidHom.exists_mul_eq_mul_map_fromBlocks_of_trace_eq`): it has a block-diagonal lattice.
When `K` is an `O`-algebra, the block-diagonal representation over `O` is then a lattice in `R'` in
the sense of `MonoidHom.IsLatticeIn` (`MonoidHom.exists_isLatticeIn_fromBlocks_of_trace_eq`); the
trace may instead be given as `ψ(g) tr R(g) + ∑_{e < t} χ(g)^e` for a representation `R` with
lattice `R₀` and models `ψ', χ'` over `O` of `ψ, χ`
(`MonoidHom.IsLatticeIn.exists_isLatticeIn_fromBlocks_of_trace_eq`).

## Main definitions

* `MonoidHom.HasLiftTrace`: `u` is isomorphic to `(R ⊗ ψ) ⊕ ⊕_{e < t} χ^e`.

## Main results

* `MonoidHom.HasLiftTrace.trace_eq`: a representation with lift trace `(ψ, R, t)` has the trace
  `ψ · tr R + ∑_{e < t} χ^e`.
* `MonoidHom.HasLiftTrace.of_trace_eq` and `MonoidHom.hasLiftTrace_iff_trace_eq`: **in
  characteristic zero, for semisimple `u` and `R`, having lift trace `(ψ, R, t)` is the trace
  identity.**
* `MonoidHom.exists_mul_eq_mul_map_fromBlocks_of_trace_eq`: in characteristic zero, a
  representation with nondegenerate trace pairing and the trace of a twisted spanning lattice plus
  `t` powers of `χ` has a block-diagonal lattice.
* `MonoidHom.exists_isLatticeIn_fromBlocks_of_trace_eq`,
  `MonoidHom.IsLatticeIn.exists_isLatticeIn_fromBlocks_of_trace_eq`: the block-diagonal lattice as a
  `MonoidHom.IsLatticeIn`, from the trace of a twisted spanning lattice or of a twisted
  representation with a lattice.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: `New.Selmer.HasLiftTrace`, the form on traces, and
  `New.Selmer.exists_blockDiagonal_lattice`.
-/

public section

open Matrix

namespace MonoidHom

variable {G K ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

section CommSemiring

variable [Monoid G] [CommSemiring K]

/-- A representation `u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K` has **lift trace** `(ψ, R, t)`
relative to the character `χ` when it is isomorphic to `(R ⊗ ψ) ⊕ ⊕_{e < t} χ^e`: some
`P ∈ GL_{ι ⊕ Fin t}(K)` has `u(g) P = P · diag(ψ(g) R(g), χ(g)^0, …, χ(g)^(t-1))` for every `g`,
the block-diagonal matrix being `Matrix.fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g)`. -/
def HasLiftTrace (u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K) (χ ψ : G →* K)
    (R : G →* Matrix ι ι K) : Prop :=
  ∃ P : GL (ι ⊕ Fin t) K, ∀ g, u g * P = P * fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g)

/-- Unfolding `MonoidHom.HasLiftTrace`: `u` has lift trace `(ψ, R, t)` exactly when some
`P ∈ GL_{ι ⊕ Fin t}(K)` has `u(g) P = P · diag(ψ(g) R(g), χ(g)^0, …, χ(g)^(t-1))` for every `g`. -/
theorem hasLiftTrace_iff {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K} :
    u.HasLiftTrace χ ψ R ↔
      ∃ P : GL (ι ⊕ Fin t) K, ∀ g, u g * P = P * fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) :=
  Iff.rfl

/-- **The trace of a representation with lift trace** `(ψ, R, t)` is
`tr u(g) = ψ(g) tr R(g) + ∑_{e < t} χ(g)^e`, the trace being invariant under conjugation. -/
theorem HasLiftTrace.trace_eq {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K} (h : u.HasLiftTrace χ ψ R) (g : G) :
    (u g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ) := by
  obtain ⟨P, hP⟩ := h
  have hconj : u g = P * fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) *
      ((P⁻¹ : GL (ι ⊕ Fin t) K) : Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K) := by
    rw [← hP g, mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, trace_units_conj]
  simp [trace_fromBlocks]

end CommSemiring

variable [Group G] [Field K] [CharZero K]

/-- **The trace criterion for lift traces.** Over a field of characteristic zero, let `u` and `R`
be semisimple matrix representations of a group with
`tr u(g) = ψ(g) tr R(g) + ∑_{e < t} χ(g)^e` for every `g`. Then `u` has lift trace `(ψ, R, t)`:
it is conjugate to `g ↦ diag(ψ(g) R(g), χ(g)^0, …, χ(g)^(t-1))`. -/
theorem HasLiftTrace.of_trace_eq {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K}
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι ⊕ Fin t)).toMonoidHom.comp u)]
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R)]
    (h : ∀ g, (u g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ)) :
    u.HasLiftTrace χ ψ R := by
  set e := toLinAlgEquiv' (R := K) (n := ι)
  -- the twist `g ↦ ψ(g) R(g)`, as operators on `ι → K`, is semisimple
  set σ := Representation.charTwist ψ.toHomUnits (e.toMonoidHom.comp R)
  set φ := ((e.symm : Module.End K (ι → K) →ₐ[K] Matrix ι ι K).comp
    (AlgHom.fst K _ (Matrix (Fin t) (Fin t) K))).fromBlocks (AlgHom.snd K _ _)
  set ρ := MonoidHom.prod σ (χ.diagonalRep t)
  have hφ (g : G) : φ (ρ g) = fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) := by
    simp [φ, ρ, σ, e]
  have : (Representation.ofGL u.toHomUnits).IsSemisimpleRepresentation :=
    (Representation.ofGL_toHomUnits u) ▸ ‹_›
  obtain ⟨P, hP⟩ :=
    exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero u.toHomUnits ρ
      (fun _ hx ↦ eq_zero_of_mem_span_prod_of_forall_mul_mul_eq_zero σ (χ.diagonalRep t)
        (fun _ hy ↦ σ.eq_zero_of_mem_span_of_forall_mul_mul_eq_zero hy)
        (fun _ hy ↦ χ.eq_zero_of_mem_span_diagonalRep_of_forall_mul_mul_eq_zero hy) hx)
      φ fun g ↦ by simp [hφ, h g, trace_fromBlocks]
  exact ⟨P, fun g ↦ by simpa [hφ] using hP g⟩

/-- **Lift traces are detected by traces.** Over a field of characteristic zero, for semisimple
matrix representations `u` and `R` of a group, `u` is isomorphic to `(R ⊗ ψ) ⊕ ⊕_{e < t} χ^e`
exactly when `tr u(g) = ψ(g) tr R(g) + ∑_{e < t} χ(g)^e` for every `g`. -/
theorem hasLiftTrace_iff_trace_eq {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K}
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι ⊕ Fin t)).toMonoidHom.comp u)]
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R)] :
    u.HasLiftTrace χ ψ R ↔ ∀ g, (u g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ) :=
  ⟨HasLiftTrace.trace_eq, HasLiftTrace.of_trace_eq⟩

/-- **Block-diagonal lattices.** Over a field `K` of characteristic zero, let `f : O →+* K` be a
ring homomorphism, `χ, ψ : G →* O` characters and `R₀ : G →* Matrix ι ι O` a representation such
that the matrices `ψ(g) R₀(g)` span `M_ι(O)`. Let `R'` be a matrix representation over `K` whose
trace pairing is nondegenerate on the span of its image, with
`tr R'(g) = f(ψ(g) tr R₀(g) + ∑_{e < t} χ(g)^e)` for every `g`. Then some `P ∈ GL_{ι ⊕ Fin t}(K)`
conjugates `R'` to the image under `f` of the block-diagonal representation
`g ↦ diag(ψ(g) R₀(g), χ(g)^0, …, χ(g)^(t-1))` over `O`. -/
theorem exists_mul_eq_mul_map_fromBlocks_of_trace_eq
    (R' : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K)
    (hR' : ∀ M ∈ Submodule.span K (Set.range R'), (∀ g, (M * R' g).trace = 0) → M = 0)
    {O : Type*} [CommSemiring O] (f : O →+* K) (χ ψ : G →* O) (R₀ : G →* Matrix ι ι O)
    (hspan : Submodule.span O (Set.range fun g ↦ ψ g • R₀ g) = ⊤)
    (htr : ∀ g, (R' g).trace = f (ψ g * (R₀ g).trace + ∑ e : Fin t, χ g ^ (e : ℕ))) :
    ∃ P : GL (ι ⊕ Fin t) K, ∀ g,
      R' g * P = P * (fromBlocks (ψ g • R₀ g) 0 0 (χ.diagonalRep t g)).map f := by
  set R : G →* Matrix ι ι K := f.mapMatrix.toMonoidHom.comp R₀
  -- `R` spans `M_ι(K)`, since the twisted matrices `f(ψ(g)) R(g)` already do
  have hR : Submodule.span K (Set.range R) = ⊤ := by
    refine eq_top_iff.mpr ((span_range_map_eq_top f hspan).ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨g, rfl⟩
    simpa [R, Matrix.map_smul'] using
      Submodule.smul_mem _ (f (ψ g)) (Submodule.subset_span (Set.mem_range_self (f := R) g))
  have := Matrix.isSemisimpleRepresentation_of_nondegenerate R' hR'
  have := Matrix.isSemisimpleRepresentation_of_span_range_eq_top R hR
  obtain ⟨P, hP⟩ := HasLiftTrace.of_trace_eq (u := R') (χ := (f : O →* K).comp χ)
    (ψ := (f : O →* K).comp ψ) (R := R) fun g ↦ by simp [htr g, R, AddMonoidHom.map_trace]
  refine ⟨P, fun g ↦ ?_⟩
  simpa [R, fromBlocks_map, Matrix.map_smul', diagonalRep_comp_ringHom] using hP g

/-- **Block-diagonal lattices, integral form.** Over a field `K` of characteristic zero and an
`O`-algebra structure on `K`, let `χ, ψ : G →* O` be characters and `R₀ : G →* Matrix ι ι O` a
representation such that the matrices `ψ(g) R₀(g)` span `M_ι(O)`. Let `R'` be a matrix
representation over `K` whose trace pairing is nondegenerate on the span of its image, with
`tr R'(g) = ψ(g) tr R₀(g) + ∑_{e < t} χ(g)^e` in `K`. Then the block-diagonal representation
`g ↦ diag(ψ(g) R₀(g), χ(g)^0, …, χ(g)^(t-1))` over `O` is a lattice in `R'`. -/
theorem exists_isLatticeIn_fromBlocks_of_trace_eq {O : Type*} [CommRing O] [Algebra O K]
    (R' : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K)
    (hR' : ∀ M ∈ Submodule.span K (Set.range R'), (∀ g, (M * R' g).trace = 0) → M = 0)
    (χ ψ : G →* O) (R₀ : G →* Matrix ι ι O)
    (hspan : Submodule.span O (Set.range fun g ↦ ψ g • R₀ g) = ⊤)
    (htr : ∀ g, (R' g).trace =
      algebraMap O K (ψ g * (R₀ g).trace + ∑ e : Fin t, χ g ^ (e : ℕ))) :
    ∃ u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) O, u.IsLatticeIn R' ∧
      ∀ g, u g = fromBlocks (ψ g • R₀ g) 0 0 (χ.diagonalRep t g) := by
  obtain ⟨P, hP⟩ :=
    exists_mul_eq_mul_map_fromBlocks_of_trace_eq R' hR' (algebraMap O K) χ ψ R₀ hspan htr
  let u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) O :=
    { toFun g := fromBlocks (ψ g • R₀ g) 0 0 (χ.diagonalRep t g)
      map_one' := by simp
      map_mul' g h := by simp [fromBlocks_multiply, mul_pow, mul_comm (ψ g), mul_smul] }
  refine ⟨u, isLatticeIn_iff.2 ⟨P, fun g ↦ ?_⟩, fun _ ↦ rfl⟩
  rw [mul_assoc, hP g, ← mul_assoc, Units.inv_mul, one_mul]
  rfl

/-- **Block-diagonal lattices.** Over a field `K` of characteristic zero, let `R₀` be a lattice
over `O` in a representation `R : G →* Matrix ι ι K`, and `χ', ψ' : G →* O` models of characters
`χ, ψ : G →* K` such that the matrices `ψ'(g) R₀(g)` span `M_ι(O)`. Let `R'` be a matrix
representation over `K` whose trace pairing is nondegenerate on the span of its image, with
`tr R'(g) = ψ(g) tr R(g) + ∑_{e < t} χ(g)^e`. Then `R'` has the lattice
`g ↦ diag(ψ'(g) R₀(g), χ'(g)^0, …, χ'(g)^(t-1))` over `O`, block diagonal with the summands
`ψ' R₀` and `χ'^e`, `e < t`. -/
theorem IsLatticeIn.exists_isLatticeIn_fromBlocks_of_trace_eq {O : Type*} [CommRing O]
    [Algebra O K] {R : G →* Matrix ι ι K} {R₀ : G →* Matrix ι ι O} (hR₀ : R₀.IsLatticeIn R)
    (R' : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K)
    (hR' : ∀ M ∈ Submodule.span K (Set.range R'), (∀ g, (M * R' g).trace = 0) → M = 0)
    {χ ψ : G →* K} {χ' ψ' : G →* O} (hχ : ∀ g, algebraMap O K (χ' g) = χ g)
    (hψ : ∀ g, algebraMap O K (ψ' g) = ψ g)
    (hspan : Submodule.span O (Set.range fun g ↦ ψ' g • R₀ g) = ⊤)
    (htr : ∀ g, (R' g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ)) :
    ∃ u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) O, u.IsLatticeIn R' ∧
      ∀ g, u g = fromBlocks (ψ' g • R₀ g) 0 0 (χ'.diagonalRep t g) := by
  obtain ⟨P, hP⟩ := isLatticeIn_iff.1 hR₀
  refine MonoidHom.exists_isLatticeIn_fromBlocks_of_trace_eq R' hR' χ' ψ' R₀ hspan fun g ↦ ?_
  have hR (g : G) : (R g).trace = algebraMap O K (R₀ g).trace := by
    rw [← trace_units_conj' P (R g), hP g, ← AddMonoidHom.map_trace]
  simp [htr, hR, hχ, hψ]

end MonoidHom
