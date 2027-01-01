/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Lie.Current.JetSymbol.CentralMode

/-!
# Modules with a central character given by series with jet symbols

Let `Û` be the completed enveloping algebra of the residue central extension of `L((t))`, with
center `Z`, and let `∑ⱼ s i j tʲ`, for `i` in a finite type `ι`, be series of elements of `Z` with
jet symbols `P i` (`TauCeti.CurrentAlgebra.HasJetSymbols`). Suppose that the jet coordinates of the
symbols are algebraically independent and that the homomorphism from the functions on `ι`-tuples of
Laurent series to `Z` is surjective. An `ι`-tuple `q` of Laurent series then gives a character `χ_q`
of `Z` (`TauCeti.CurrentAlgebra.HasJetSymbols.centralCharacter`), and so a category of discrete
`Û`-modules on which `Z` acts through `χ_q`. This file describes it in terms of the series.

## Main results

* `TauCeti.CurrentAlgebra.HasJetSymbols.discreteCentralCharacterModules_centralCharacter_iff`: a
  discrete module is in this category exactly when every `s i j` acts by the coefficient of `q i`
  in degree `j`.
* `TauCeti.CurrentAlgebra.HasJetSymbols.vacuumMode_lift_smul_of_centralCharacter`: if the `s i j`
  are the modes of central states `zᵢ` of the affine vertex algebra, then the mode of index `n` of
  the central state `Q(z)`, for a differential polynomial `Q`, acts by the scalar `Res tⁿ Q(q) dt`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.3 for the center at the critical level, and §10.1 for the categories of modules with a fixed
  central character.
-/

public section

open scoped LaurentSeries

-- The coefficientwise algebra structure on Laurent series, as in
-- `TauCeti.CurrentAlgebra.HasJetSymbols.centralCharacter_mode_lift`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra.HasJetSymbols

open HasseSchmidtAlgebra

universe v

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  {ι : Type*} [Finite ι] {P : ι → SymmetricAlgebra K L} {d : ι → ℕ}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The fibre of a central character in terms of generators of the center.** A discrete module
lies in the fibre at `q` exactly when every `s i j` acts by the coefficient of `q i` in degree
`j`. -/
theorem discreteCentralCharacterModules_centralCharacter_iff
    {s : ι → ℤ → Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)} (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)
    (hs : Function.Surjective h.centerHom) {q : ι → K⸨X⸩} {M : ModuleCat.{v} Û}
    (hM : discreteModules Û M) :
    discreteCentralCharacterModules (h.centralCharacter hP hs q) M ↔ ∀ (i : ι) (j : ℤ) (x : M),
      (s i j : Û) • x = algebraMap K Û ((q i).coeff j) • x := by
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  rw [discreteCentralCharacterModules_iff, and_iff_right hM,
    centralCharacterModules_iff_of_dense_adjoin (h.continuous_centralCharacter hP hs q)
      (h.dense_adjoin_range hs.denseRange) hM, Set.forall_mem_range, Prod.forall]
  simp

/-- **The modes of central states on the fibre of a central character.** If the center acts on `M`
through the character of `q`, then the mode of index `n` of the central state `Q(z)`, for a
differential polynomial `Q`, acts by the scalar `Res tⁿ Q(q) dt`. -/
theorem vacuumMode_lift_smul_of_centralCharacter [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    {z : ι → (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (h : HasJetSymbols P d fun i j ↦ (centerModeFamily Φ hΦ hΦs a).mode (-j - 1) (z i))
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)
    (hs : Function.Surjective h.centerHom) {q : ι → K⸨X⸩} {M : ModuleCat.{v} Û}
    (hM : centralCharacterModules (h.centralCharacter hP hs q) M) (n : ℤ)
    (Q : DifferentialPolynomial K ι) (x : M) :
    vacuumMode n (DifferentialPolynomial.lift
        (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z Q : VacuumModule Φ hΦ hΦs a) • x =
      algebraMap K Û ((DifferentialPolynomial.lift (relativeLaurentSeriesDerivation K K) q Q).coeff
        (-1 - n)) • x := by
  rw [← h.centralCharacter_mode_lift hP hs, ← (centralCharacterModules_iff _ M).1 hM,
    coe_centerModeFamily_mode]

end TauCeti.CurrentAlgebra.HasJetSymbols
