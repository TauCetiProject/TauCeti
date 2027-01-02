/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars

/-!
# Comodules over a scalar extension as relative Hopf modules

Let `H` be a bialgebra over `R` and let `A` be a commutative `R`-algebra. A comodule `M` over
`A ⊗[R] H` is a comodule over `H` by restriction of scalars
(`TauCeti.Comodule.restrictScalars`), and its coaction is `A`-linear. So `M` is a relative Hopf
module for the trivial coaction on `A`. Geometrically, a representation over `A` of the group
`G = Spec H` is a `G`-equivariant module on `Spec A`, on which `G` acts trivially.

The results on relative Hopf modules then apply to representations over `A`.

## Main results

* `TauCeti.Comodule.isRelativeHopfModule_restrictScalars_of_coact_eq`: a comodule over `A ⊗[R] H`
  is a relative Hopf module over `A` with the trivial coaction.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, for the change of base ring.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R A H M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] H) M]

/-- **Comodules over a scalar extension are relative Hopf modules.** If the coaction of `H` on `A`
is trivial, a comodule over `A ⊗[R] H` is a relative Hopf module over `A` for the coaction of `H`
which is obtained by restriction of scalars. -/
theorem isRelativeHopfModule_restrictScalars_of_coact_eq [ComoduleAlgebra R H A]
    (hA : ∀ a : A, coact (R := R) (C := H) a = a ⊗ₜ 1) :
    letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
    IsRelativeHopfModule R H A M := by
  let := restrictScalars (R := R) (A := A) (C := H) (M := M)
  refine ⟨fun a m ↦ ?_⟩
  rw [restrictScalars_coact, restrictScalarsCoact_smul,
    tensorCoact_tmul_of_coact_eq_tmul_one (hA a), restrictScalars_coact]
  induction restrictScalarsCoact (R := R) (A := A) (C := H) m with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v c => simp [TensorProduct.smul_tmul']

end TauCeti.Comodule
