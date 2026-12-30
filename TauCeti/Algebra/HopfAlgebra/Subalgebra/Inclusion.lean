/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Subalgebra

/-!
# The inclusion of a Hopf subalgebra in a larger one

For Hopf subalgebras `A ≤ B` of a Hopf algebra `H` over `R`, with `H`, `A` and `B` flat over `R`,
the inclusion `A → B` is a homomorphism of bialgebras for the restricted structures
`Subalgebra.IsHopfSubalgebra.hopfAlgebra`.

## Main definitions

* `Subalgebra.IsHopfSubalgebra.inclusion`: the inclusion `A → B` as a homomorphism of bialgebras.
-/

public section

namespace Subalgebra.IsHopfSubalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] {A B : Subalgebra R H}
  [Module.Flat R H] [Module.Flat R A] [Module.Flat R B]
  (hA : A.IsHopfSubalgebra) (hB : B.IsHopfSubalgebra) (h : A ≤ B)

/-- The inclusion of a Hopf subalgebra `A` in a Hopf subalgebra `B` that contains it, as a
homomorphism of bialgebras. -/
noncomputable def inclusion :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    A →ₐc[R] B :=
  letI := hA.hopfAlgebra
  hB.codRestrict hA.valBialgHom fun x ↦ h (hA.valBialgHom_apply x ▸ x.property)

/-- The inclusion `A → B` does not change the element of `H`. -/
@[simp]
theorem coe_inclusion_apply (x : A) :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    (hA.inclusion hB h x : H) = x :=
  letI := hA.hopfAlgebra
  (hB.coe_codRestrict_apply hA.valBialgHom _ x).trans (hA.valBialgHom_apply x)

/-- The inclusion `A → B` is injective. -/
theorem inclusion_injective :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    Function.Injective (hA.inclusion hB h) := fun x y hxy ↦
  Subtype.ext <| by rw [← hA.coe_inclusion_apply hB h x, hxy, hA.coe_inclusion_apply hB h y]

end Subalgebra.IsHopfSubalgebra
