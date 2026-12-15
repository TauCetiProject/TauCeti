/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder

/-!
# The index of a pair of pants with continuation necks

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). Far out on the ends the datum
with continuation necks from inner Hamiltonians `G` to outer Hamiltonians `H`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation`) is the pair-of-pants datum of `H`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_components_eq`), so the index formula for pairs
of pants
(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`, in the
namespace `TauCeti.SymplecticForm`) holds for it with the nondegenerate end orbits `y_q` of the end
Hamiltonians `H'_q` of `H`:

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`.

The index of a pair of pants with continuation necks depends neither on the inner Hamiltonians nor
on the neck positions: it is the expected dimension of its moduli spaces, constant as the necks move
along the families comparing continuation maps with pair-of-pants products.

## Main results

* `isFredholm_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_and_index_eq_sum`,
  in the namespace `TauCeti.SymplecticForm`: the index formula for a pair of pants with
  continuation necks.
-/

public section

noncomputable section

open Complex Real Function Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The index of a pair of pants with continuation necks.** Let `F` be a finite-dimensional
complex inner product space of complex dimension `n`, with the symplectic form `ω = Im ⟪·, ·⟫`.
Let `G_q` be period-one, jointly `C²` inner Hamiltonians and `H_q` period-one, jointly `C³` outer
Hamiltonians on the three ends `q` of `S = ℂ ∖ {0, 1}`, with continuation necks at the positions
`L_q` (`TauCeti.Floer.pairOfPantsContinuationPerturbation`), and suppose that the end
Hamiltonians `H'_q` of the outer Hamiltonians have globally Lipschitz vector fields and
nondegenerate one-periodic orbits `y_q`. Let `u`, `C¹` on `S`, have the ends `u ∘ φ'_q = y_q`
beyond the height `R` of every end, and let `J` be a `C¹` family `J_q(t)` of structures of the end
coordinate there, `ω`-tame everywhere, `C¹` along `u` and compatible with `ω` along `u`. Then the
realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator of the datum with
continuation necks is Fredholm, of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`.

The index depends only on the outer Hamiltonians and the end orbits: not on the inner Hamiltonians
`G`, on the neck positions `L`, on the structures on the ends or on the data over the core. -/
theorem
    isFredholm_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_and_index_eq_sum
    {G H : Puncture → ℝ → F → ℝ} (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q)))
    (L : Puncture → ℝ) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJr : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hur : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x I)
      u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  -- Beyond the height `max R (2 + ∑_q |L_q|)` of every end the datum with continuation necks is
  -- the pair-of-pants datum of `H`, the structures are those of the ends and the ends of `u` are
  -- the orbits.
  exact isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub hH
    hHs hX hy hyp hnd (R := max R (2 + ∑ r, |L r|)) hJ hJt hJe
    (fun q ζ hζ ↦ hJr q ζ ((le_max_left _ _).trans hζ)) hJc hu
    (fun q ζ hζ ↦ hur q ζ ((le_max_left _ _).trans hζ))
    (fun z hz ↦
      contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs₂ L hz (u z) 1)
    (fun z hz ↦
      contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs₂ L hz (u z) I)
    (fun q _ _ hz ↦ pairOfPantsContinuationPerturbation_components_eq (le_max_right _ _) q hz)

end TauCeti.SymplecticForm
