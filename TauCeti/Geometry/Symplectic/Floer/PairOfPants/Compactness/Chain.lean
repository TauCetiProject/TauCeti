/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# Chains of Floer trajectories broken off pairs of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be a smooth
perturbation which is `H_r(t) dt` far out on the end `r`, and let `J(z, x)` be smooth almost complex
structures on a symplectic vector space `V`, which far out on the end `r` depend only on `t` and `x`
and are tamed by `ω` on a compact set `B`. Suppose that the one-periodic orbits in `B` of the end
Hamiltonian `TauCeti.Floer.positiveEndHamiltonian` are nondegenerate, and that its suspended
Hamiltonian vector field is globally Lipschitz, so that its evolution is defined.

A sequence of solutions of the Floer equation `(du - X_K)^{0,1} = 0` in `B`, of bounded energy and
with the same end `x` along `r`, may converge in `C¹`, locally uniformly on `S`, to a solution whose
end `y` along `r` is not `x`. This file proves that then `y` and `x` are joined by a finite chain of
connecting trajectories in `B` of the end data, along each of which the action increases strictly.
Read in the end chart, the solutions are Floer half-cylinders, so this is the statement for
half-cylinders of `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain`.

The existence of convergent subsequences is
`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants`.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_of_ne`: if the end `y` of a limit
  of pairs of pants differs from their common end, translates of the pairs of pants along the end
  converge in `C¹` to a connecting trajectory starting at `y`.
* `TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants`: the
  chain of connecting trajectories between the end of a limit of pairs of pants and their common
  end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at the
  ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Q : Type*} {K : Q → ℂ → V → ℂ →L[ℝ] ℝ}
  {H H₀ : Puncture → ℝ → V → ℝ} {T₀ : ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The first trajectory broken off an end of a pair of pants.** Let `(K_c, J_c)` be data indexed
by a set of `c`, with the same end `r`: every `K_c` is equal to `H_r(t) dt` beyond `T₀` on the end
`r`, for a `1`-periodic Hamiltonian `H_r`, and beyond `T₀` the structures `J_c(z, x)` read in the
positive end chart `φ'_r` are `J_r(t, x)`. Let every perturbation `K_c` and every `J_c` be smooth on
`S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that the `J_r(t, x)` are tamed by `ω` for `x` in the compact
set `B`, that the suspended Hamiltonian vector field of the end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit in `B` of `H'_r` is nondegenerate.

Let `u_n` be Floer pairs of pants in `B` for the data at `c_n`, of energy at most `E`, whose loops
along the end `r` converge uniformly to the same loop `x`. Suppose that they converge in `C¹`,
locally uniformly on `S`, to a Floer pair of pants `v` for one of the data `(K_c, J_c)`, whose loops
along the end `r` converge uniformly to a loop `y ≠ x`. At the other two ends the Hamiltonians
which enter the actions of the ends of `v` may be different from those for the `u_n`. Then there are
an orbit `y₁` of `H'_r` of larger action than `y`, a connecting trajectory `g` in `B` for
`(H'_r, J_r)` from `y` to `y₁`, and heights `σ_n → ∞` such that, along a subsequence, the maps
`u_n ∘ φ'_r` translated by `(σ_n, 0)` converge to `g` in `C¹`, locally uniformly on the plane. The
orbits `y₁` and `x` are joined by a finite, possibly empty, chain of connecting trajectories in `B`,
along each of which the action increases strictly. -/
theorem exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_of_ne {r : Puncture}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K c w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (positiveEndChart r ζ) = Je ζ.2) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) hL 0 1) (y 0))
    (hKs : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E E₀ : ℝ} {a b : Puncture → ℝ} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V}
    {c : ℕ → Q} (hu : ∀ n, u n ∈ ω.floerPairsOfPants (K (c n)) (J (c n)) H B E a) {c₀ : Q}
    (hH₀ : H₀ r = H r) (hv : v ∈ ω.floerPairsOfPants (K c₀) (J c₀) H₀ B E₀ b)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal)
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart r) (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y atTop)
    (hne : y ≠ x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      Tendsto σ atTop atTop ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y₁ t)) t) ∧
      ω.IsConnectingTrajectory (positiveEndHamiltonian H r) Je B y y₁ g ∧
      ω.hamiltonianAction (positiveEndHamiltonian H r) y <
        ω.hamiltonianAction (positiveEndHamiltonian H r) y₁ ∧
      TendstoLocallyUniformly
        (fun n z ↦ (u (φ n) ∘ positiveEndChart r) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly
        (fun n z ↦ fderiv ℝ (u (φ n) ∘ positiveEndChart r) (z + (σ n, 0))) (fderiv ℝ g) atTop ∧
      Relation.ReflTransGen
        (ω.IsActionIncreasingConnection (positiveEndHamiltonian H r) Je B) y₁ x := by
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH c₀) hH (hKs c₀) (hKt c₀)
  have hHe := contDiff_uncurry_positiveEndHamiltonian hHs
  have hJe := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ c₀) (hJeq c₀)
  have hJeper := periodic_of_forall_positiveEndChart_eq r (hJeq c₀)
  have hHper := periodic_positiveEndHamiltonian (q := r) hH
  -- Read in the end chart, a pair of pants is a Floer half-cylinder.
  have hvc := isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants
    (hH₀ ▸ hKH c₀) (hH₀ ▸ hH) (hJeq c₀) (hKs c₀) (hKt c₀) (hJ c₀) hv hvy
  rw [positiveEndHamiltonian_congr hH₀] at hvc
  have hlim {s : ℝ} (hs : max T₀ 0 < s) :=
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hHe.continuous
      isOpen_thricePuncturedSphereReal (contDiffOn_one_of_mem_floerPairsOfPants hv)
      (.of_forall fun n ↦ contDiffOn_one_of_mem_floerPairsOfPants (hu n)) huv hduv
      (O := Ioi (max T₀ 0) ×ˢ univ) (isOpen_Ioi.prod isOpen_univ)
      (contDiff_positiveEndChart r 1).contDiffOn
      (fun z hz ↦ positiveEndChart_mem_thricePuncturedSphereReal
        ((le_max_right _ _).trans_lt hz.1)) fun t _ ↦ ⟨hs, mem_univ t⟩
  exact exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne hHe hHper hJe hJeper hB
    hJet hL hnd
    (fun n ↦ isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants (hKH _) hH
      (hJeq _) (hKs _) (hKt _) (hJ _) (hu n) (hux n)) hvc.end_periodic
    (hvc.end_hasDerivAt (hHe.of_le (by simp)) hHper hJe.continuous hB hJet hJeper)
    (hvc.end_mem hB.isClosed)
    (fun s hs ↦ (hlim hs).1) (fun s hs ↦ (hlim hs).2) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction (hHe.of_le (by simp)) hHper hJe.continuous hB hJet hJeper) hne

/-- **Breaking at an end of a pair of pants.** Let the data `(K_c, J_c)` on `S = ℂ ∖ {0, 1}`,
the compact set `B` and the Floer pairs of pants `u_n` for the data at `c_n`, with loops along the
end `r` converging to the same loop `x`, be as in the theorem
`exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_of_ne` of this namespace. If the
`u_n` converge in `C¹`, locally uniformly on `S`, to a Floer pair of pants `v` for one of the data
`(K_c, J_c)`, whose loops along the end `r` converge uniformly to a loop `y`, then `y` and `x` are
joined by a finite, possibly empty, chain of connecting trajectories in `B` for `(H'_r, J_r)`, along
each of which the action increases strictly. Only the end `r` matters: at the other two ends the
Hamiltonians which enter the actions of the ends of `v` may be different from those for the `u_n`.

It is not assumed that `x` and `y` are `1`-periodic orbits of `H'_r`. This is not part of the
conclusion either: it is proved by `TauCeti.SymplecticForm.IsFloerHalfCylinder.end_periodic` and
`TauCeti.SymplecticForm.IsFloerHalfCylinder.end_hasDerivAt`, applied to the half-cylinders of
`isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants`. -/
theorem reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants {r : Puncture}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K c w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (positiveEndChart r ζ) = Je ζ.2) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) hL 0 1) (y 0))
    (hKs : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E E₀ : ℝ} {a b : Puncture → ℝ} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V}
    {c : ℕ → Q} (hu : ∀ n, u n ∈ ω.floerPairsOfPants (K (c n)) (J (c n)) H B E a) {c₀ : Q}
    (hH₀ : H₀ r = H r) (hv : v ∈ ω.floerPairsOfPants (K c₀) (J c₀) H₀ B E₀ b)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal)
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart r) (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y atTop) :
    Relation.ReflTransGen
      (ω.IsActionIncreasingConnection (positiveEndHamiltonian H r) Je B) y x := by
  obtain rfl | hne := eq_or_ne y x
  · exact .refl
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH c₀) hH (hKs c₀) (hKt c₀)
  have hvc := isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants
    (hH₀ ▸ hKH c₀) (hH₀ ▸ hH) (hJeq c₀) (hKs c₀) (hKt c₀) (hJ c₀) hv hvy
  rw [positiveEndHamiltonian_congr hH₀] at hvc
  obtain ⟨-, -, y₁, g, -, -, hy₁, hg, hyy₁, -, -, h⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_of_ne hKH hH hB hJet hJeq hL hnd
      hKs hKt hJ hu hH₀ hv huv hduv hux hvy hne
  exact .head (hg.isActionIncreasingConnection
    (hvc.end_hasDerivAt ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le (by simp))
      (periodic_positiveEndHamiltonian hH)
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ c₀) (hJeq c₀)).continuous hB
      hJet (periodic_of_forall_positiveEndChart_eq r (hJeq c₀))) hy₁ hyy₁) h

end TauCeti.SymplecticForm
