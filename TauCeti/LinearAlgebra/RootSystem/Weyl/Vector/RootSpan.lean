/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# The Weyl vector and the root span

The sum `2ρ` of the positive roots of a base lies in the span of the roots, and so does the Weyl
vector `ρ` if `2` is invertible in the coefficient ring. So both pair to zero with every coweight on
which all roots vanish.

## Main results

* `RootPairing.Base.twoWeylVector_mem_rootSpan` and `RootPairing.Base.weylVector_mem_rootSpan`:
  `2ρ` and `ρ` lie in the span of the roots.
* `RootPairing.Base.toLinearMap_twoWeylVector_eq_zero_of_mem_corootKer_flip` and
  `RootPairing.Base.toLinearMap_weylVector_eq_zero_of_mem_corootKer_flip`: if all roots vanish on a
  coweight `z`, then `⟨2ρ, z⟩ = 0` and `⟨ρ, z⟩ = 0`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] (b : P.Base)

/-- The sum `2ρ` of the positive roots lies in the span of the roots. -/
theorem twoWeylVector_mem_rootSpan : twoWeylVector P b ∈ P.rootSpan R := by
  rw [twoWeylVector_def]
  exact sum_mem fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩

/-- If all roots vanish on `z`, then `⟨2ρ, z⟩ = 0` for the sum `2ρ` of the positive roots. -/
theorem toLinearMap_twoWeylVector_eq_zero_of_mem_corootKer_flip {z : N}
    (hz : z ∈ P.flip.corootKer) : P.toLinearMap (twoWeylVector P b) z = 0 :=
  toLinearMap_apply_eq_zero_of_mem_rootSpan hz b.twoWeylVector_mem_rootSpan

variable [Invertible (2 : R)]

/-- The Weyl vector `ρ` lies in the span of the roots. -/
theorem weylVector_mem_rootSpan : weylVector P b ∈ P.rootSpan R := by
  rw [weylVector_def]
  exact Submodule.smul_mem _ _ b.twoWeylVector_mem_rootSpan

/-- If all roots vanish on `z`, then `⟨ρ, z⟩ = 0` for the Weyl vector `ρ`. -/
theorem toLinearMap_weylVector_eq_zero_of_mem_corootKer_flip {z : N}
    (hz : z ∈ P.flip.corootKer) : P.toLinearMap (weylVector P b) z = 0 :=
  toLinearMap_apply_eq_zero_of_mem_rootSpan hz b.weylVector_mem_rootSpan

end RootPairing.Base
