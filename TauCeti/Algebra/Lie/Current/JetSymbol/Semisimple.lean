/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.JetSymbol.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.GenericMatrix
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
import TauCeti.Algebra.Lie.Killing.CurrentInvariants
import TauCeti.Algebra.Lie.SpecialLinear.ArcInvariants

/-!
# Generators of the completed center of a split semisimple Lie algebra

Let `L` be a Lie algebra over a field `K` of characteristic zero and let `Û` be the completed
enveloping algebra, at a central value, of the residue central extension of `L((t))` attached to an
invariant symmetric form. Let `Sᵢ(t) = ∑ⱼ s i j tʲ` be finitely many series of elements of the
center `Z` of `Û` with jet symbols `Pᵢ` in degrees `d i`
(`TauCeti.CurrentAlgebra.HasJetSymbols`).

If `L` is split semisimple and the `Pᵢ` are polynomial generators of `S(L)^L`, then the jet
coordinates of the `Pᵢ` are algebraically independent and generate the invariants of the formal
currents on arcs. So the coefficients `s i j` generate `Z` topologically, without relations:

`lim_N K[q_(i,j) : j ≥ -N] ≃ Z`,  `q_(i,j) ↦ s i j`.

For `L = 𝔰𝔩_(m+1)` one can take for the `Pᵢ`, with `i < m`, the coefficients of the characteristic
polynomial of the generic trace-zero matrix.

The theorems have the existence of the series `Sᵢ` as a hypothesis. For the quadratic generator at
the critical level it is `TauCeti.CurrentAlgebra.hasJetSymbols_sugawaraMode`.

## Main results

* `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_bijective_of_lieInvariants`: the case of a split
  semisimple Lie algebra.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_bijective_sl`: the case of `𝔰𝔩_(m+1)`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.4
  for the invariants on jets, and §4.3.2, Proposition 4.3.4 and Lemma 4.3.5, for the center.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear

namespace TauCeti.CurrentAlgebra.HasJetSymbols

/-- **Topological generators of the center for a split semisimple Lie algebra.** If finitely many
series of elements of the center of `Û` have as jet symbols polynomial generators `Pᵢ` of the
invariants `S(L)^L`, then the homomorphism from the coordinate algebra of tuples of Laurent series
to the center is bijective. -/
theorem centerHom_bijective_of_lieInvariants {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H L] {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L}
    {hΦs : Φ.IsSymm} {a : K} {ι : Type*} [Finite ι] {P : ι → SymmetricAlgebra.lieInvariants K L L}
    (hP : Function.Bijective (MvPolynomial.aeval (R := K) P)) {d : ι → ℕ}
    {s : ι → ℤ → Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)}
    (h : HasJetSymbols (fun i ↦ (P i : SymmetricAlgebra K L)) d s) :
    Function.Bijective h.centerHom :=
  h.centerHom_bijective (H.algebraicIndependent_jetCoord hP)
    (H.currentInvariants_eq_adjoin hP.surjective).le

/-- **Topological generators of the center for `𝔰𝔩_(m+1)`.** If `m` series of elements of the center
of `Û` have as jet symbols the coefficients in degrees `i < m` of the characteristic polynomial of
the generic trace-zero matrix, then the homomorphism from the coordinate algebra of `m`-tuples of
Laurent series to the center is bijective. -/
theorem centerHom_bijective_sl {K : Type*} [Field K] [CharZero K] {m : ℕ}
    [Invertible (Fintype.card (Fin (m + 1)) : K)]
    {Φ : LinearMap.BilinForm K (sl (Fin (m + 1)) K)} {hΦ : Φ.lieInvariant (sl (Fin (m + 1)) K)}
    {hΦs : Φ.IsSymm} {a : K} {d : Fin m → ℕ}
    {s : Fin m → ℤ → Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)}
    (h : HasJetSymbols (fun i : Fin m ↦ (genericSlMatrix K (Fin (m + 1))).charpoly.coeff i) d s) :
    Function.Bijective h.centerHom :=
  h.centerHom_bijective (algebraicIndependent_jetCoord_charpoly_coeff K m)
    (currentInvariants_sl_eq_adjoin K m).le

end TauCeti.CurrentAlgebra.HasJetSymbols
