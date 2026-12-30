/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.RepresentationTheory.Character.DiagonalRep
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Matrix.Lattice.Basic
public import TauCeti.RepresentationTheory.OfGL
-- Non-public: used only inside proofs.
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Pi.Sum
import TauCeti.RepresentationTheory.Intertwining.Cancellation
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
Over any monoid and commutative rings `O → K`, if `R'` has lift trace `(ψ, R, t)` and `R₀` is a
lattice over `O` in `R`, the block-diagonal representation `MonoidHom.liftBlockRep` of models
`χ', ψ'` over `O` is a lattice in `R'` in the sense of `MonoidHom.IsLatticeIn`
(`MonoidHom.HasLiftTrace.isLatticeIn_liftBlockRep`). With the conjugacy above this gives the
lattice from the traces (`MonoidHom.isLatticeIn_liftBlockRep_of_trace_eq`), also when the trace
is given as `ψ(g) tr R(g) + ∑_{e < t} χ(g)^e` for a representation `R` with lattice `R₀`
(`MonoidHom.IsLatticeIn.isLatticeIn_liftBlockRep_of_trace_eq`).

## Main definitions

* `MonoidHom.HasLiftTrace`: `u` is isomorphic to `(R ⊗ ψ) ⊕ ⊕_{e < t} χ^e`.
* `MonoidHom.liftBlockRep`: the block-diagonal representation `g ↦ diag(ψ(g) R(g), ⊕_e χ(g)^e)`.

## Main results

* `MonoidHom.HasLiftTrace.trace_eq`: a representation with lift trace `(ψ, R, t)` has the trace
  `ψ · tr R + ∑_{e < t} χ^e`.
* `MonoidHom.hasLiftTrace_iff_nonempty_equiv_charTwist_prod`: for a group over a commutative
  semiring, a lift trace is equivalent to a linear equivalence with the product of the twisted
  summand and the diagonal character string.
* `MonoidHom.HasLiftTrace.nonempty_equiv_summands`: for a group over a commutative ring, two
  matrix representations occurring in lift traces of the same representation with the same
  characters and a common diagonal string of finite module length are equivalent.
* `MonoidHom.HasLiftTrace.of_trace_eq` and `MonoidHom.hasLiftTrace_iff_trace_eq`: **in
  characteristic zero, for semisimple `u` and `R`, having lift trace `(ψ, R, t)` is the trace
  identity.**
* `MonoidHom.exists_mul_eq_mul_map_fromBlocks_of_trace_eq`: in characteristic zero, a
  representation with nondegenerate trace pairing and the trace of a twisted spanning lattice plus
  `t` powers of `χ` has a block-diagonal lattice.
* `MonoidHom.HasLiftTrace.isLatticeIn_liftBlockRep`: a lift trace and a lattice of `R` give the
  block-diagonal lattice, over any monoid and commutative rings.
* `MonoidHom.isLatticeIn_liftBlockRep_of_trace_eq`,
  `MonoidHom.IsLatticeIn.isLatticeIn_liftBlockRep_of_trace_eq`: the block-diagonal lattice from
  the trace of a twisted spanning lattice or of a twisted representation with a lattice.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: `New.Selmer.HasLiftTrace`, the form on traces, and
  `New.Selmer.exists_blockDiagonal_lattice`.
* The uniqueness of the summand uses Krull–Schmidt cancellation through
  `Representation.nonempty_prod_equiv_prod_iff`.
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

/-- The block-diagonal representation `g ↦ diag(ψ(g) R(g), χ(g)^0, …, χ(g)^(t-1))` of the twist
`R ⊗ ψ` and the first `t` powers of `χ`, over a commutative semiring `K`. -/
noncomputable def liftBlockRep (χ ψ : G →* K) (R : G →* Matrix ι ι K) (t : ℕ) :
    G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K :=
  (fromBlocksRingHom ι (Fin t) K).toMonoidHom.comp
    ((smulMonoidHom.comp (ψ.prod R)).prod (χ.diagonalRep t))

/-- Evaluation of `MonoidHom.liftBlockRep`. -/
@[simp]
theorem liftBlockRep_apply (χ ψ : G →* K) (R : G →* Matrix ι ι K) (g : G) :
    liftBlockRep χ ψ R t g = fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) := by
  simp [liftBlockRep]

end CommSemiring

section Cancellation

open Representation

variable [Group G]

/-- Over a commutative semiring, a matrix representation of a group has lift trace `(ψ, R, t)`
relative to `χ` exactly when its action on column vectors is equivalent to the product of
the twist of `R` by `ψ` and the diagonal action of the first `t` powers of `χ`. -/
theorem hasLiftTrace_iff_nonempty_equiv_charTwist_prod [CommSemiring K]
    {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K} :
    u.HasLiftTrace χ ψ R ↔ Nonempty ((ofGL u.toHomUnits).Equiv
      ((charTwist ψ.toHomUnits (ofGL R.toHomUnits)).prod (ofGL (χ.diagonalRep t).toHomUnits))) := by
  let separate : (ofGL (liftBlockRep χ ψ R t).toHomUnits).Equiv
      ((charTwist ψ.toHomUnits (ofGL R.toHomUnits)).prod (ofGL (χ.diagonalRep t).toHomUnits)) :=
    Representation.Equiv.mk (LinearEquiv.sumArrowLequivProdArrow ι (Fin t) K K) fun g ↦ by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Representation.prod_apply,
        LinearMap.prodMap_apply, charTwist_apply_apply, ofGL_apply, coe_toHomUnits,
        Matrix.toLin'_apply', Matrix.mulVecLin_apply, liftBlockRep_apply, fromBlocks_mulVec,
        zero_mulVec, add_zero, zero_add, smul_mulVec,
        LinearEquiv.sumArrowLequivProdArrow_apply_sumElim,
        LinearEquiv.sumArrowLequivProdArrow_apply v]
  rw [hasLiftTrace_iff]
  constructor
  · rintro ⟨P, hP⟩
    have hP' (g : G) : P * (liftBlockRep χ ψ R t).toHomUnits g = u.toHomUnits g * P := by
      apply Units.ext
      simpa only [Units.val_mul, coe_toHomUnits, liftBlockRep_apply] using (hP g).symm
    exact ⟨(P.ofGLIntertwiner hP').symm.trans separate⟩
  · rintro ⟨h⟩
    let e := separate.trans h.symm
    let P := TauCeti.matrixLinearEquiv.symm e.toLinearEquiv
    have hP : TauCeti.matrixLinearEquiv P = e.toLinearEquiv := by
      simp only [P, MulEquiv.apply_symm_apply]
    -- The abbreviated linear equivalence acts by multiplying column vectors by `P`.
    have hlin : e.toIntertwiningMap.toLinearMap = P.val.mulVecLin := by
      rw [← Representation.Equiv.toLinearEquiv_toLinearMap, ← hP]
      exact LinearMap.ext fun v ↦ TauCeti.matrixGeneralLinearEquiv_apply P v
    refine ⟨P, fun g ↦ ?_⟩
    have he := (e.toIntertwiningMap.isIntertwining' g).symm
    rw [hlin] at he
    simpa only [ofGL_apply, coe_toHomUnits, Matrix.toLin'_apply',
      Matrix.mulVecLin_comp_mulVecLin_eq_iff, liftBlockRep_apply] using he

/-- Over a commutative ring, let a group representation have lift traces `(ψ, R, t)` and
`(ψ, S, t)` relative to the same `χ`. If the common diagonal summand on `Kᵗ` has finite
module length, then `R` and `S` are equivalent on column vectors. -/
theorem HasLiftTrace.nonempty_equiv_summands [CommRing K]
    {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R S : G →* Matrix ι ι K} (hR : u.HasLiftTrace χ ψ R)
    (hS : u.HasLiftTrace χ ψ S) (hfin : IsFiniteLength K (Fin t → K)) :
    Nonempty ((ofGL R.toHomUnits).Equiv (ofGL S.toHomUnits)) := by
  obtain ⟨eR⟩ := hasLiftTrace_iff_nonempty_equiv_charTwist_prod.mp hR
  obtain ⟨eS⟩ := hasLiftTrace_iff_nonempty_equiv_charTwist_prod.mp hS
  obtain ⟨hnoeth, hart⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  let _ : IsNoetherian K (Fin t → K) := hnoeth
  let _ : IsArtinian K (Fin t → K) := hart
  have hprod := (Representation.Equiv.prodComm _ _).trans
    (eR.symm.trans (eS.trans (Representation.Equiv.prodComm _ _)))
  obtain ⟨e⟩ := (nonempty_prod_equiv_prod_iff (ofGL (χ.diagonalRep t).toHomUnits)).mp ⟨hprod⟩
  exact ⟨by simpa only [charTwist_inv_charTwist] using e.charTwist ψ.toHomUnits⁻¹⟩

end Cancellation

section Lattice

variable [Monoid G] {O : Type*} [CommRing O]

variable [CommRing K] [Algebra O K]

/-- **Block-diagonal lattices from lift traces.** Let `R'` have lift trace `(ψ, R, t)` relative to
`χ`, let `R₀` be a lattice over `O` in `R`, and `χ', ψ' : G →* O` models of `χ, ψ`. Then the
block-diagonal representation `g ↦ diag(ψ'(g) R₀(g), χ'(g)^0, …, χ'(g)^(t-1))` over `O` is a
lattice in `R'`. -/
theorem HasLiftTrace.isLatticeIn_liftBlockRep {R' : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K}
    {χ ψ : G →* K} {R : G →* Matrix ι ι K} (h : R'.HasLiftTrace χ ψ R)
    {R₀ : G →* Matrix ι ι O} (hR₀ : R₀.IsLatticeIn R) {χ' ψ' : G →* O}
    (hχ : ∀ g, algebraMap O K (χ' g) = χ g) (hψ : ∀ g, algebraMap O K (ψ' g) = ψ g) :
    (liftBlockRep χ' ψ' R₀ t).IsLatticeIn R' := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := isLatticeIn_iff.1 hR₀
  -- conjugate first by `P`, then by `diag(Q, 1)`
  let B : GL (ι ⊕ Fin t) K := TauCeti.fromBlocksGL (Q, 1)
  refine isLatticeIn_iff.2 ⟨P * B, fun g ↦ ?_⟩
  have hP' : (P⁻¹ : GL (ι ⊕ Fin t) K).val * R' g * P =
      fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) := by
    rw [mul_assoc, hP g, ← mul_assoc, Units.inv_mul, one_mul]
  have hB : (B⁻¹ : GL (ι ⊕ Fin t) K).val = fromBlocks (Q⁻¹ : GL ι K) 0 0 1 := by
    rw [← map_inv, TauCeti.coe_fromBlocksGL]
    simp
  calc ((P * B)⁻¹ : GL (ι ⊕ Fin t) K).val * R' g * (P * B).val
      = (B⁻¹ : GL (ι ⊕ Fin t) K).val * ((P⁻¹ : GL (ι ⊕ Fin t) K).val * R' g * P) * B := by
        rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
        simp only [mul_assoc]
    _ = _ := by
        rw [hP', hB, TauCeti.coe_fromBlocksGL, liftBlockRep_apply, fromBlocks_map,
          fromBlocks_multiply, fromBlocks_multiply]
        have hR : ψ g • ((Q : Matrix ι ι K)⁻¹ * R g * Q) = (ψ' g • R₀ g).map (algebraMap O K) := by
          rw [← coe_units_inv, hQ g]
          ext i j
          simp [← hψ]
        simp [hR, ← hχ]

end Lattice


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
theorem isLatticeIn_liftBlockRep_of_trace_eq {O : Type*} [CommRing O] [Algebra O K]
    (R' : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K)
    (hR' : ∀ M ∈ Submodule.span K (Set.range R'), (∀ g, (M * R' g).trace = 0) → M = 0)
    (χ ψ : G →* O) (R₀ : G →* Matrix ι ι O)
    (hspan : Submodule.span O (Set.range fun g ↦ ψ g • R₀ g) = ⊤)
    (htr : ∀ g, (R' g).trace =
      algebraMap O K (ψ g * (R₀ g).trace + ∑ e : Fin t, χ g ^ (e : ℕ))) :
    (liftBlockRep χ ψ R₀ t).IsLatticeIn R' := by
  obtain ⟨P, hP⟩ :=
    exists_mul_eq_mul_map_fromBlocks_of_trace_eq R' hR' (algebraMap O K) χ ψ R₀ hspan htr
  refine isLatticeIn_iff.2 ⟨P, fun g ↦ ?_⟩
  rw [mul_assoc, hP g, ← mul_assoc, Units.inv_mul, one_mul, liftBlockRep_apply]

/-- **Block-diagonal lattices.** Over a field `K` of characteristic zero, let `R₀` be a lattice
over `O` in a representation `R : G →* Matrix ι ι K`, and `χ', ψ' : G →* O` models of characters
`χ, ψ : G →* K` such that the matrices `ψ'(g) R₀(g)` span `M_ι(O)`. Let `R'` be a matrix
representation over `K` whose trace pairing is nondegenerate on the span of its image, with
`tr R'(g) = ψ(g) tr R(g) + ∑_{e < t} χ(g)^e`. Then the block-diagonal representation
`g ↦ diag(ψ'(g) R₀(g), χ'(g)^0, …, χ'(g)^(t-1))` over `O` is a lattice in `R'`. -/
theorem IsLatticeIn.isLatticeIn_liftBlockRep_of_trace_eq {O : Type*} [CommRing O]
    [Algebra O K] {R : G →* Matrix ι ι K} {R₀ : G →* Matrix ι ι O} (hR₀ : R₀.IsLatticeIn R)
    (R' : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K)
    (hR' : ∀ M ∈ Submodule.span K (Set.range R'), (∀ g, (M * R' g).trace = 0) → M = 0)
    {χ ψ : G →* K} {χ' ψ' : G →* O} (hχ : ∀ g, algebraMap O K (χ' g) = χ g)
    (hψ : ∀ g, algebraMap O K (ψ' g) = ψ g)
    (hspan : Submodule.span O (Set.range fun g ↦ ψ' g • R₀ g) = ⊤)
    (htr : ∀ g, (R' g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ)) :
    (liftBlockRep χ' ψ' R₀ t).IsLatticeIn R' :=
  MonoidHom.isLatticeIn_liftBlockRep_of_trace_eq R' hR' χ' ψ' R₀ hspan fun g ↦ by
    obtain ⟨P, hP⟩ := isLatticeIn_iff.1 hR₀
    have hR : (R g).trace = algebraMap O K (R₀ g).trace := by
      rw [← trace_units_conj' P (R g), hP g, ← AddMonoidHom.map_trace]
    simp [htr, hR, hχ, hψ]

end MonoidHom
