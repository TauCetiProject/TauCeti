/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Functorial
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Localization.Integer

/-!
# The centralizer of a split maximal torus as the centralizer of a cocharacter

Let `T` be a split maximal torus of an affine group `G` of finite type over a field. The nontrivial
weights of `T` on the Lie algebra of `G` are finite in number, so some cocharacter of `T` pairs
nontrivially with all of them. The centralizer of `T` and the centralizer of such a cocharacter have
the same Lie algebra. If `G` is connected and the characteristic is zero, then the
centralizer of a cocharacter is connected, so the two centralizers are equal.

## Main results

* `TauCeti.SplitMaximalTorus.exists_cocharacter_forall_ne_one`: a cocharacter that pairs
  nontrivially with every nontrivial adjoint weight.
* `TauCeti.SplitMaximalTorus.exists_centralizerHopfIdeal_eq_leviDefiningHopfIdeal`: the centralizer
  of `T` is the centralizer of a cocharacter.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 21.
* T. A. Springer, *Linear Algebraic Groups* (second edition), Section 7.6.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}

/-- **A cocharacter that is trivial on no root.** A split maximal torus has a cocharacter, here a
homomorphism `ψ` from the characters to `ℤ`, that does not vanish on any nontrivial weight of the
adjoint representation. -/
theorem exists_cocharacter_forall_ne_one (T : SplitMaximalTorus k H.obj r) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      ∀ χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ψ χ ≠ 1 := by
  have hfin := Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom
  have : Finite (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) := hfin
  let m (χ : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) : ULift.{u} (Fin r) →₀ ℤ :=
    Multiplicative.toAdd (α := ULift.{u} (Fin r) →₀ ℤ) χ.val
  -- Choose rational coefficients that are nonzero on the weights, and clear denominators.
  let f (χ : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      Module.Dual ℚ (ULift.{u} (Fin r) → ℚ) := ∑ i, (m χ i : ℚ) • LinearMap.proj i
  have hf (χ x) : f χ x = ∑ i, (m χ i : ℚ) * x i := by simp [f]
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f fun χ ↦ by
    have hχ : m χ ≠ 0 := (Derivation.mem_nontrivialAdjointWeights.mp χ.property).1
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hχ
    refine ⟨Pi.single i 1, ?_⟩
    classical
    rw [hf]
    simpa [Pi.single_apply] using hi
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose c hc using hd
  refine ⟨SplitTorus.cocharEquiv.symm c, fun χ hχ h ↦ hx ⟨χ, hχ⟩ ?_⟩
  have hpair := SplitTorus.pairing_ofAdd_cocharEquiv_symm (m ⟨χ, hχ⟩) c
  rw [DiagonalizableGroup.pairing_def] at hpair
  have hzero : ∑ i, m ⟨χ, hχ⟩ i * c i = 0 := hpair.symm.trans (congrArg Multiplicative.toAdd h)
  have hd0 : ((d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero d)
  refine (mul_eq_zero.mp ?_).resolve_left hd0
  rw [hf, Finset.mul_sum, ← Int.cast_zero, ← hzero, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : (c i : ℚ) = (d : ℤ) * x i := by simpa [Submonoid.smul_def] using hc i
  rw [Int.cast_mul, hci]
  ring

/-- **The centralizer of a split maximal torus of a connected group is the centralizer of a
cocharacter** in characteristic zero. -/
theorem exists_centralizerHopfIdeal_eq_leviDefiningHopfIdeal [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (T : SplitMaximalTorus k H.obj r) :
    ∃ l : H →ₐc[k] LaurentPolynomial k,
      BialgHom.centralizerHopfIdeal T.coordinateMap.hom = Cocharacter.leviDefiningHopfIdeal l := by
  have : Algebra.Smooth k H :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k H.obj)
  obtain ⟨ψ, hψ⟩ := T.exists_cocharacter_forall_ne_one
  refine ⟨T.coordinateMap.hom.cocharacter ψ, le_antisymm ?_ ?_⟩
  · refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
      (BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _) ?_
    rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
      BialgHom.lieSubalgebra_leviDefiningHopfIdeal_toSubmodule,
      BialgHom.lieSubalgebra_centralizerHopfIdeal_toSubmodule,
      BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter,
      Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
    refine Submodule.map_mono (iSup₂_le fun χ hχ ↦ ?_)
    by_cases h1 : χ = 1
    · rw [h1]
    · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h1
        fun hmem ↦ hψ χ hmem hχ]
      exact bot_le
  · rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
      BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter]
    exact BialgHom.centralizerHopfIdeal_comp_le _ _

end TauCeti.SplitMaximalTorus
