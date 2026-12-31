/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.Current.JetSymbol.Basic
public import TauCeti.Algebra.Lie.Current.Vacuum.Mode.Symbol
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
import TauCeti.Algebra.Lie.Killing.CurrentInvariants

/-!
# The center of the completed enveloping algebra from central states

Let `L` be a Lie algebra over a field `K`, let `V` be the vacuum module and `Û = lim_N U / I_N` the
completed enveloping algebra, at a central value `a`, of the residue central extension of `L((t))`
attached to an invariant symmetric form. If `K` has characteristic zero, then a state `v` of `V` is
in the center of the affine vertex algebra exactly when all its modes are central in `Û`
(`TauCeti.CurrentAlgebra.mem_center_vacuumFormalVertexAxioms_iff_forall_vacuumMode_mem_center`).
This file gives a criterion, in terms of symbols, for the modes of central states to generate the
center of `Û` topologically. The passage from states to series with jet symbols holds over every
field; the statements on the center of the vertex algebra, and so the density theorems, are for
fields of characteristic zero.

**From states to series.** Let `vᵢ` be states with central modes, of conformal weight `dᵢ`, and
suppose that the symbol of `vᵢ` in degree `dᵢ` is the function `Pᵢ(A(0))` on the arcs
`A(u) ∈ L*⟦u⟧`, for an element `Pᵢ` of `S(L)`. Then the generating series
`∑ⱼ (vᵢ)₍₋ⱼ₋₁₎ tʲ` of their modes have the jet symbols `Pᵢ` in degrees `dᵢ`
(`TauCeti.CurrentAlgebra.hasJetSymbols_vacuumMode`). So the results of
`TauCeti.Algebra.Lie.Current.JetSymbol.Basic` apply to them. For example, if `L` is split semisimple
and the `Pᵢ` are finitely many polynomial generators of `S(L)^L`, then
`TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_bijective_of_lieInvariants` identifies the center of
`Û` with the completed polynomial algebra on the modes of the `vᵢ`.

The condition on the weight cannot be omitted there. Let `L` be abelian and the form zero, so that
`Û` is commutative, and let `x`, `y` and `z ≠ 0` be elements of `L`. The state `x₋₁y₋₁|0⟩ + z₋₃|0⟩`
has the symbol `x y` in degree two, like `x₋₁y₋₁|0⟩`. But its mode of index `2` is equal to `z₀` in
`U / I₁`, and does not vanish there, as it should for a state of weight two.

**Central modes generate the center.** Let `K` have characteristic zero. For states in the center of
the affine vertex algebra the condition on the weight is not a
restriction, because the component of `vᵢ` of weight `dᵢ` is central with the same symbol. Hence, if
the center of the vertex algebra contains states with the symbols `Pᵢ(A(0))`, and the jet
coordinates of the `Pᵢ` generate the invariants of the formal currents on arcs, then the modes of
central states generate a dense subalgebra of the center of `Û`
(`TauCeti.CurrentAlgebra.dense_adjoin_vacuumMode_mem_center`). If `L` is split semisimple, it is
enough that the `Pᵢ` generate `S(L)^L` (`LieSubalgebra.dense_adjoin_vacuumMode_mem_center`). For the
center of the vertex algebra itself see `TauCeti.Algebra.Lie.Current.Vacuum.FeiginFrenkel`. The
existence of such states, at the critical level, is not proved here; for `sl₂` one can take the
quadratic Segal--Sugawara vector, see `TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.FeiginFrenkel`,
and for `sl n` the higher Segal--Sugawara vectors, see
`TauCeti.Algebra.Lie.Current.Sugawara.SpecialLinear`.

## Main results

* `TauCeti.CurrentAlgebra.hasJetSymbols_vacuumMode`: the modes of states with central modes as
  series with jet symbols, over every field.
* `TauCeti.CurrentAlgebra.dense_adjoin_vacuumMode_mem_center`,
  `LieSubalgebra.dense_adjoin_vacuumMode_mem_center`: in characteristic zero, the modes of central
  states generate the center of `Û` topologically.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §4.3.2,
  Proposition 4.3.4 and Lemma 4.3.5, for the center of the completed enveloping algebra as the
  completion of the algebra of modes of central states.
-/

public section

open LieAlgebra

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

/-- **The modes of central states as series with jet symbols.** Let `vᵢ` be states of conformal
weight `dᵢ` whose modes are central in `Û` and whose symbols in degree `dᵢ` are the functions
`Pᵢ(A(0))` on the arcs `A(u) ∈ L*⟦u⟧`. Then the series `∑ⱼ (vᵢ)₍₋ⱼ₋₁₎ tʲ` of central elements have
the jet symbols `Pᵢ` in degrees `dᵢ`. -/
theorem hasJetSymbols_vacuumMode {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
    {ι : Type*} {P : ι → SymmetricAlgebra K L} {d : ι → ℕ} {v : ι → VacuumModule Φ hΦ hΦs a}
    (hv : ∀ i n, vacuumMode n (v i) ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a))
    (hd : ∀ i, v i ∈ vacuumDegreePiece Φ hΦ hΦs a (d i))
    (hP : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (v i) (jetCoord K ⊤ (P i) 0)) :
    HasJetSymbols P d fun i j ↦ (⟨vacuumMode (-j - 1) (v i), hv i _⟩ :
      Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) where
  mem_centerOrderIdeal i N j hj := mem_centerOrderIdeal_iff_coe_mem.2 <|
    vacuumMode_mem_completedOrderLeftIdeal (hd i) (by omega)
  exists_symbol i N k := by
    obtain ⟨w, hw, hs⟩ := (hP i).exists_symbol_vacuumMode_of_jetCoord (N := N)
      (m := -((k : ℤ) - (d i * N : ℕ)) - 1) (by push_cast; omega)
    refine ⟨w, hw, hs.trans (congrArg _ ?_)⟩
    push_cast
    omega

/-- **The modes of central states generate the center of the completed enveloping algebra.** Over a
field of characteristic zero, let `zᵢ` be states in the center of the affine vertex algebra whose
symbols are the functions `Pᵢ(A(0))` on the arcs `A(u) ∈ L*⟦u⟧`, for elements `Pᵢ` of `S(L)`. If the
jet coordinates of the `Pᵢ` generate the invariants of the formal currents on arcs, then the
polynomials in the modes of central states are dense in the center of `Û`. -/
theorem dense_adjoin_vacuumMode_mem_center {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
    {ι : Type*} {P : ι → SymmetricAlgebra K L} {d : ι → ℕ}
    {z : ι → (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (jetCoord K ⊤ (P i) 0))
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)) :
    Dense (Algebra.adjoin K {x : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) |
      ∃ v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center, ∃ n : ℤ, vacuumMode n v = x.val} :
        Set (Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a))) := by
  -- replace the states by their components of weight `d i`
  choose v hv hs using fun i ↦ (hz i).exists_mem_vacuumDegreePiece_of_jetCoord
    (fun _ ↦ vacuumDegreeOperator_apply_mem_center) (z i).property
  have h := hasJetSymbols_vacuumMode (fun i ↦
    mem_center_vacuumFormalVertexAxioms_iff_forall_vacuumMode_mem_center.1 (hv i).1)
    (fun i ↦ (hv i).2) hs
  refine (h.dense_adjoin_range_of_currentInvariants_le hL).mono (Algebra.adjoin_mono ?_)
  rintro _ ⟨p, rfl⟩
  exact ⟨v p.1, (hv p.1).1, _, rfl⟩

/-- **The modes of central states generate the center: the split semisimple case.** Let `L` be a
split semisimple Lie algebra over a field of characteristic zero, and let `Pᵢ` be generators of the
algebra `S(L)^L` of invariant functions on `L*`. If the center of the affine vertex algebra contains
states whose symbols are the functions `Pᵢ(A(0))` on the arcs `A(u) ∈ L*⟦u⟧`, then the polynomials
in the modes of central states are dense in the center of `Û`. -/
theorem _root_.LieSubalgebra.dense_adjoin_vacuumMode_mem_center {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H L] {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L}
    {hΦs : Φ.IsSymm} {a : K} {ι : Type*} {P : ι → SymmetricAlgebra.lieInvariants K L L}
    (hP : Function.Surjective (MvPolynomial.aeval (R := K) P)) {d : ι → ℕ}
    {z : ι → (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i)
      (jetCoord K ⊤ (P i : SymmetricAlgebra K L) 0)) :
    Dense (Algebra.adjoin K {x : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) |
      ∃ v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center, ∃ n : ℤ, vacuumMode n v = x.val} :
        Set (Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a))) :=
  CurrentAlgebra.dense_adjoin_vacuumMode_mem_center hz (H.currentInvariants_eq_adjoin hP).le

end TauCeti.CurrentAlgebra
