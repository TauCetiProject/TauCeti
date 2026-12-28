/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The generators of a basis form a weakly regular sequence of the symmetric algebra

Let `M` be a module over a commutative ring `R` with a basis `b` indexed by any type `ι`. The basis
identifies the symmetric algebra `Sym M` with the polynomial ring over `R` in the variables `ι`
(`SymmetricAlgebra.equivMvPolynomial`), carrying the generators `ι (b i)` to the variables. Any
finite list of distinct variables of a polynomial ring is a weakly regular sequence
(`MvPolynomial.isWeaklyRegular_map_X`), so the same holds for the generators.

## Main results

* `Module.Basis.isWeaklyRegular_map_symmetricAlgebra_ι`: the generators of finitely many distinct
  basis vectors form a weakly regular sequence of the symmetric algebra.
* `Module.Basis.isWeaklyRegular_ofFn_symmetricAlgebra_ι`: the case of all the vectors of a basis
  indexed by `Fin n`.
-/

public section

namespace Module.Basis

open RingTheory.Sequence

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- **The generators of distinct basis vectors form a weakly regular sequence.** For a basis `b` of
`M` and a list `l` of distinct indices, the generators `ι (b i)` for `i` in `l` form a weakly
regular sequence of `Sym M`: the basis identifies `Sym M` with a polynomial ring in which they are
variables. -/
theorem isWeaklyRegular_map_symmetricAlgebra_ι {ι : Type*} (b : Module.Basis ι R M) (l : List ι)
    (hl : l.Nodup) :
    IsWeaklyRegular (_root_.SymmetricAlgebra R M) (l.map (_root_.SymmetricAlgebra.ι R M ∘ b)) := by
  let e := (_root_.SymmetricAlgebra.equivMvPolynomial b).symm
  have := RingHomInvPair.of_ringEquiv e.toRingEquiv
  have := RingHomInvPair.of_ringEquiv_symm e.toRingEquiv
  simpa [e, List.map_map, Function.comp_def] using
    (e.toRingEquiv.toSemilinearEquiv.isWeaklyRegular_congr' _).mp
      (MvPolynomial.isWeaklyRegular_map_X l hl)

/-- **The generators of a basis form a weakly regular sequence.** For a basis `b` of `M` indexed
by `Fin n`, the generators `ι (b i)` form a weakly regular sequence of `Sym M`: the basis
identifies `Sym M` with a polynomial ring in which they are the variables. -/
theorem isWeaklyRegular_ofFn_symmetricAlgebra_ι {n : ℕ} (b : Module.Basis (Fin n) R M) :
    IsWeaklyRegular (_root_.SymmetricAlgebra R M)
      (List.ofFn (_root_.SymmetricAlgebra.ι R M ∘ b)) := by
  rw [List.ofFn_eq_map]
  exact b.isWeaklyRegular_map_symmetricAlgebra_ι _ (List.nodup_finRange n)

end Module.Basis
