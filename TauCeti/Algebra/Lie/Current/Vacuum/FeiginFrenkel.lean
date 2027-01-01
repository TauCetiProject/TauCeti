/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Symbol
public import TauCeti.Algebra.Lie.Killing.CurrentInvariants

/-!
# Free generation of the center of the affine vertex algebra from symbols

Let `L` be a split semisimple Lie algebra over a field `K` of characteristic zero, and let `𝔷` be
the center of the affine vertex algebra of an invariant symmetric form on `L`, at any central value
(`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`). It is a commutative algebra for the product
`u₍₋₁₎ v`, with the translation as a derivation.

Let `Pᵢ` be polynomial generators of the algebra `S(L)^L` of invariant functions on `L*`. If `𝔷`
contains states `zᵢ` whose symbols are the functions `Pᵢ(A(0))` on the arcs `A(u) ∈ L*⟦u⟧`, then
`𝔷` is the free commutative differential algebra on the `zᵢ`. The theorem of Feigin and Frenkel says
that at the critical level `𝔷` is free on as many generators as the rank of `L`. It is thus reduced
to the existence of these states, which is not proved here. For `sl n` see
`TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.FeiginFrenkel`.

## Main results

* `LieSubalgebra.lift_centerDerivation_bijective_of_bijective_aeval`: central states with the
  symbols `Pᵢ(A(0))` generate the center freely as a commutative differential algebra.

## References

* B. Feigin and E. Frenkel, *Affine Kac--Moody algebras at the critical level and Gelfand--Dikii
  algebras*, Infinite Analysis, Adv. Ser. Math. Phys. 16 (1992), 197--215.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.3 and
  §3.4.
-/

public section

noncomputable section

open LieAlgebra

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

include H in
/-- **Free generation of the center from symbols.** Let `L` be a split semisimple Lie algebra, and
let `Pᵢ` be polynomial generators of the algebra `S(L)^L` of invariant functions on `L*`. If `zᵢ`
are central states of the affine vertex algebra whose symbols are the functions `Pᵢ(A(0))` on the
arcs `A(u) ∈ L*⟦u⟧`, then the center is the free commutative differential algebra on the `zᵢ`, for
the derivation given by translation. -/
theorem _root_.LieSubalgebra.lift_centerDerivation_bijective_of_bijective_aeval {ι : Type*}
    {P : ι → SymmetricAlgebra.lieInvariants K L L}
    (hP : Function.Bijective (MvPolynomial.aeval (R := K) P)) {d : ι → ℕ}
    {z : ι → (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i)
      (jetCoord K ⊤ (P i : SymmetricAlgebra K L) 0)) :
    Function.Bijective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) :=
  ⟨lift_centerDerivation_injective_of_jetCoord hz (H.algebraicIndependent_jetCoord hP),
    lift_centerDerivation_surjective_of_jetCoord hz
      (H.currentInvariants_eq_adjoin hP.surjective).le⟩

end TauCeti.CurrentAlgebra
