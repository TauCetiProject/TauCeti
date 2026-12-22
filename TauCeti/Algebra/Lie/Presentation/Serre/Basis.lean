/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basis.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.Presentation.Serre.Noetherian

/-!
# The Serre system carried by a Lie algebra basis

A `LieAlgebra.Basis ι H` carries four of the six families of Serre relations as fields: the `hᵢ`
commute, `⁅eᵢ, fᵢ⁆ = hᵢ`, `⁅eᵢ, fⱼ⁆ = 0` for `i ≠ j`, and the two eigenvector equations for
`ad hᵢ`. The remaining two, the higher relations

```text
(ad eᵢ) ^ (1 - Aⱼᵢ) eⱼ = 0    and    (ad fᵢ) ^ (1 - Aⱼᵢ) fⱼ = 0,
```

follow from them. So the generators of a basis form a `TauCeti.IsSerreSystem` and the Lie algebra is
a quotient of the Serre algebra of the transposed matrix of the basis.

The coefficient ring is a characteristic-zero integral domain, and the Lie algebra is torsion-free
and Noetherian as a module over it, which is what makes the `sl₂`-strings finite. In particular no
Killing form, splitting Cartan subalgebra or triangularizability is assumed, and the argument never
mentions a root system.

The higher relations are `TauCeti.IsSerreSystem.of_isNoetherian`, which is `sl₂` theory rather than
root strings. No sign condition on the off-diagonal entries of `LieAlgebra.Basis.A` is needed.

## Main results

* `TauCeti.isSerreSystem_lieBasis`: the generators of a Lie algebra basis form a Serre system for
  the transposed matrix of the basis.
* `TauCeti.serreLift_lieBasis_surjective`: the homomorphism induced by those generators is
  surjective.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §18.1

## Applications

`RootPairing.GeckConstruction.basis` produces a `LieAlgebra.Basis` for the explicit
matrix Lie algebra of a root system over any field of characteristic zero, whereas that algebra is
known to have a nondegenerate Killing form only over an algebraically closed one. So a form of
these relations that does not assume `LieAlgebra.IsKilling` is what a pinned construction over `ℚ`
can use, and `TauCeti/LinearAlgebra/RootSystem/SimplyConnectedRootDatum/SerrePresentation.lean` is
the consumer. `TauCeti/Algebra/Lie/Presentation/Serre/Killing.lean` keeps the root-string form of
the same relations, which applies to a split semisimple Lie algebra presented by a base rather
than by a basis.
-/

public section

namespace TauCeti

open LieAlgebra LieModule
open scoped Matrix

variable {ι K L : Type*} [Finite ι] [CommRing K] [IsDomain K] [CharZero K] [LieRing L]
  [LieAlgebra K L] [Module.IsTorsionFree K L] [IsNoetherian K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-- **The generators of a Lie algebra basis form a Serre system.** The relevant Cartan matrix is
the transpose of `LieAlgebra.Basis.A`, because `TauCeti.IsSerreSystem` follows Serre's convention
`⁅Hᵢ, Eⱼ⁆ = CMᵢⱼ Eⱼ` while `LieAlgebra.Basis.lie_h_e` reads `⁅hⱼ, eᵢ⁆ = Aᵢⱼ eᵢ`. -/
theorem isSerreSystem_lieBasis : IsSerreSystem K b.Aᵀ b.h b.e b.f :=
  have := Module.isTorsionFree_nat_iff_hasUniqueDiv.1
    (Module.IsTorsionFree.trans_faithfulSMul ℕ K L)
  .of_isNoetherian b.A_diag_eq_two b.lie_h_h (fun i => (b.sl2 i).lie_e_f) b.lie_e_f_ne
    (fun i j => by rw [Matrix.transpose_apply]; exact b.lie_h_e j i)
    (fun i j => by rw [Matrix.transpose_apply, ← neg_smul]; exact b.lie_h_f j i)

open scoped Classical in
/-- **The homomorphism induced by the generators of a Lie algebra basis is surjective.** -/
theorem serreLift_lieBasis_surjective :
    Function.Surjective (serreLift (isSerreSystem_lieBasis b)) :=
  serreLift_surjective _ b.span_ef

end TauCeti
