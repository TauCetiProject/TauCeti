/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The generators of a basis form a regular sequence of the symmetric algebra

Let `M` be a module over a commutative ring `R` with a basis `b` indexed by `Fin n`. The basis
identifies the symmetric algebra `Sym M` with a polynomial ring over `R` in `n` variables
(`SymmetricAlgebra.equivMvPolynomial`), carrying the generators `ι (b i)` to the variables. The
variables of a polynomial ring form a weakly regular sequence
(`MvPolynomial.isWeaklyRegular_map_X`), so the generators do too.

## Main results

* `Module.Basis.isWeaklyRegular_ofFn_symmetricAlgebra_ι`: the generators of a basis indexed by
  `Fin n` form a weakly regular sequence of the symmetric algebra.
-/

public section

namespace Module.Basis

open RingTheory.Sequence

/-- **The generators of a basis form a weakly regular sequence.** For a basis `b` of `M` indexed
by `Fin n`, the generators `ι (b i)` form a weakly regular sequence of `Sym M`: the basis
identifies `Sym M` with a polynomial ring in which they are the variables. -/
theorem isWeaklyRegular_ofFn_symmetricAlgebra_ι {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    IsWeaklyRegular (_root_.SymmetricAlgebra R M)
      (List.ofFn (_root_.SymmetricAlgebra.ι R M ∘ b)) := by
  let e := (_root_.SymmetricAlgebra.equivMvPolynomial b).symm
  have hcongr : IsWeaklyRegular (MvPolynomial (Fin n) R) ((List.finRange n).map MvPolynomial.X) ↔
      IsWeaklyRegular (_root_.SymmetricAlgebra R M)
        (((List.finRange n).map MvPolynomial.X).map e) :=
    e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
      List.forall₂_same.mpr fun _ _ _ ↦ map_mul e _ _
  simpa [e, List.ofFn_eq_map, List.map_map, Function.comp_def] using
    hcongr.mp (MvPolynomial.isWeaklyRegular_map_X _ (List.nodup_finRange n))

end Module.Basis
