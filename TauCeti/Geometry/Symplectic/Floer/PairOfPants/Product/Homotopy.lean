/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Regularity

/-!
# The homotopy equation for pair-of-pants products, reduced to a parity of counts

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. Let `(K_s, J_s)` be a path of perturbations and compatible almost complex
structures on the pair of pants `S = ℂ ∖ {0, 1}`, for `s ∈ [0, 1]`, whose restrictions to the ends
do not depend on `s`. The data at `s = 0` and at `s = 1` define two mod-two pair-of-pants products
`m_0` and `m_1` (`TauCeti.SymplecticForm.pairOfPantsProduct`) on the Floer chains of the same end
data. This file reduces the independence of the product of the data on `S` to a statement about
counts. The candidate for the chain homotopy is the operation `h` of the path
(`TauCeti.SymplecticForm.pairOfPantsFamilyProduct`), which counts the pairs `(s, u)` of a parameter
`s ∈ [0, 1]` and a solution `u` for `(K_s, J_s)`, in the degrees in which these pairs are isolated.
At such a pair the linearized operator `D_{s,u}` has index `-1`.

* **Homotopy equation.** Let the path be regular, in the sense of
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Family`. The equation
  `m_1(a, b) = m_0(a, b) + ∂ h(a, b) + h(∂a, b) + h(a, ∂b)` holds for all chains exactly when, for
  all orbits with `deg x + deg y = deg z + n`, the sum of the number of solutions at `s = 0`, the
  number of solutions at `s = 1` and the number of once-broken solutions of the path is even
  (`TauCeti.SymplecticForm.forall_pairOfPantsProduct_eq_add_iff`).
* **Products of cycles.** In that case the products of two cycles for the two data differ by a
  boundary (`TauCeti.SymplecticForm.pairOfPantsProduct_eq_add_floerMatrix_mulVec`).

These three kinds of solutions are the expected ends of the one-dimensional space of pairs `(s, u)`
with ends `x`, `y` and `z`, if the data at `s = 0` and `s = 1` are regular as well. That their total
number is even is a statement about gluing and compactness, and is not proved here. It needs an a
priori bound: for an arbitrary compact set `B`, solutions of the path may leave `B`, and the number
may be odd.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on chain homotopies defined by homotopies of the data.
-/

public section

open Function Matrix Set TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped Kronecker NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℝ → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {O : Set ℝ}
  {L : Puncture → ℝ≥0} {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}
  [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)] [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

attribute [local instance] InnerProductSpace.complexToReal

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ s ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K s w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ s ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
    J s (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
  (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
  (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun s z x ↦ K s (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun s z x ↦ K s (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJc : ∀ s ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J s z x))
  (hIO : Icc 0 1 ⊆ O)
  (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K s) (J s) H B E b,
    Surjective (ω.floerPairOfPantsExtendedOperator K J s u))
  (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H r w.2) v))

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hIO hreg hregC

/-- **The homotopy equation reduces to a parity.** Let `O` be a set of real numbers which
contains `[0, 1]`. For `s ∈ O` let `K_s` be equal to `H_q(t) dt` beyond `T₀` on each end `q`, and
let the structures `J_s(z, x)` be `J_q(t, x)` there, read in the end chart `φ_q`, where `H_q` and
`J_q` do not depend on `s`. Suppose that `B` is compact, that the perturbation and `J_s(z, x)` are
smooth in `(s, z, x)` on `O × S × F`, that `J_s` is compatible with `ω`, that the suspended
Hamiltonian vector fields of the `H_q` are globally Lipschitz (`hL`), and that the one-periodic
orbits in `B` of the `H_q` are nondegenerate. Suppose that the path is regular: the extended
operator at every finite-energy Floer pair of pants in `B` for the data at every `s ∈ [0, 1]` is
surjective (`hreg`), and so is the linearized operator of every nonstationary connecting trajectory
in `B` for `(H_q, J_q)`, at every end `q` (`hregC`).

Let `m_s` be the pair-of-pants product of the data at `s`, and `h` the operation of the path over
`[0, 1]`. Then `m_1(a, b) = m_0(a, b) + ∂ h(a, b) + h(∂a, b) + h(a, ∂b)` for all chains `a` and `b`
exactly when, for all orbits with `deg x + deg y = deg z + dim_ℂ F`, the number of Floer pairs of
pants for the data at `0`, plus the number for the data at `1`, plus the number of once-broken pairs
of pants of the path, with inputs `x` and `y` and output `z`, is even.

If the data at `0` and `1` are not regular, or if solutions leave `B`, this sum need not be even. -/
theorem forall_pairOfPantsProduct_eq_add_iff :
    (∀ a b, ω.pairOfPantsProduct (K 1) (J 1) B hHs a b =
      ω.pairOfPantsProduct (K 0) (J 0) B hHs a b +
        (ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
            ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a b +
          (ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs
              (ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a) b +
            ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a
              (ω.floerMatrix (Je one) B (hHs one) *ᵥ b)))) ↔
      ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
        (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
          floerDegree (hHs inf) z + Module.finrank ℂ F →
          Even (ω.pairOfPantsCount (K 0) (J 0) x y z + ω.pairOfPantsCount (K 1) (J 1) x y z +
            brokenProductCount (ω.pairOfPantsFamilyCount K J (Icc 0 1)) Je x y z) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have h0 : (0 : ℝ) ∈ O := hIO (left_mem_Icc.2 zero_le_one)
  have hs : MapsTo (Prod.mk (0 : ℝ)) thricePuncturedSphereReal
      (O ×ˢ thricePuncturedSphereReal) := fun _ ↦ mk_mem_prod h0
  -- The end data are the same for all parameters, and as regular as the data at the parameter `0`.
  have hend := contDiff_and_periodic_and_compatible_endData (hKH 0 h0) hH (hJeq 0 h0)
    (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs)
    (hJ.comp_prodMap_prodMk_right hs) (hJc 0 h0)
  simp only [pairOfPantsProduct_def, pairOfPantsFamilyProduct_def]
  -- The equation says that the matrix of the differentials and `h` is that of the two products.
  rw [forall_mulVecLin₂_eq_add_iff_eq_add_mul_kronecker, ← sub_eq_iff_eq_add',
    ZModModule.sub_eq_add, eq_comm, add_comm (ω.pairOfPantsMatrix (K 1) (J 1) hHs)]
  simp only [pairOfPantsMatrix_eq_productCountMatrix, pairOfPantsFamilyMatrix_eq_productCountMatrix,
    ← productCountMatrix_add]
  refine floerMatrix_mul_productCountMatrix_add_eq_iff (by simp)
    (fun r _ _ hxy hne ↦
      have := (Nat.card_ne_zero.1 hne).1
      floerDegree_add_one_le hω (hH r) (hend r).2.2.1 hB (hend r).2.2.2 (hL r) (hnd r) (hregC r)
        ((hend r).1.of_le (hle (n := 3))) ((hend r).2.1.of_le (hle (n := 2))) hxy)
    fun x y z hne ↦ ?_
  have := floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero (hHs := hHs) hω hKH hH hB
    hJeq hL hnd hKs hKt hJ hJc hIO hreg hne
  omega

/-- **The products of cycles for the two ends of a path differ by a boundary.** Under the
assumptions of `TauCeti.SymplecticForm.forall_pairOfPantsProduct_eq_add_iff`, suppose that the
numbers in that theorem are even (`heven`). If `a` and `b` are cycles, then
`m_1(a, b) = m_0(a, b) + ∂ h(a, b)`. So if both products also satisfy the Leibniz rule, and hence
descend to homology, the induced products agree. -/
theorem pairOfPantsProduct_eq_add_floerMatrix_mulVec
    (heven : ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
      (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
        floerDegree (hHs inf) z + Module.finrank ℂ F →
        Even (ω.pairOfPantsCount (K 0) (J 0) x y z + ω.pairOfPantsCount (K 1) (J 1) x y z +
          brokenProductCount (ω.pairOfPantsFamilyCount K J (Icc 0 1)) Je x y z))
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    (ha : ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a = 0)
    (hb : ω.floerMatrix (Je one) B (hHs one) *ᵥ b = 0) :
    ω.pairOfPantsProduct (K 1) (J 1) B hHs a b = ω.pairOfPantsProduct (K 0) (J 0) B hHs a b +
      ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
        ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a b := by
  rw [(forall_pairOfPantsProduct_eq_add_iff hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hIO hreg
    hregC).2 heven a b, ha, hb, map_zero, LinearMap.zero_apply, map_zero, add_zero, add_zero]

end TauCeti.SymplecticForm
