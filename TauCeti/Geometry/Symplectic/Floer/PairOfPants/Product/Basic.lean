/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.CountMatrix
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Index
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The mod-two pair-of-pants product in a symplectic vector space

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, fix a perturbation `K` which is `H_q(t) dt`
far out on every end `q`, for one-periodic Hamiltonians `H_0`, `H_1` and `H_∞`, compatible almost
complex structures `J(z, x)` which far out on every end depend only on `t` and `x`, and a compact
set `B` in which all one-periodic orbits of the `H_q` are nondegenerate. This file counts, modulo
two, the solutions `u` in `B` of the Floer equation `(du - X_K)^{0,1} = 0` on `S` which converge to
orbits `x` and `y` at the inputs `0` and `1` and to an orbit `z` at the output `∞`, organises the
counts into a bilinear product on chains, and proves what they give without a gluing theorem. The
data are called *regular* below if the linearized operators of all pairs of pants in `B`, and of all
nonstationary connecting trajectories in `B` at the three ends, are surjective. For regular ends,
regular data exist
(`exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants`, in the namespace
`TauCeti.SymplecticForm`).

**Standing assumptions.** The index, finiteness and Leibniz results below assume moreover that `K`
and `J` are smooth on `S × F`, and that the suspended Hamiltonian vector fields
`(t, x) ↦ (1, X_{H_q(t)}(x))` are globally Lipschitz, so that the evolutions of the `H_q` are
defined for all times. This excludes, for example, Hamiltonians of superquadratic growth.

**The role of `B`.** Only solutions with values in `B` are counted. As for the Floer differential
(`TauCeti.SymplecticForm.floerMatrix`), the counts are meant for data satisfying an a priori bound:
every finite-energy pair of pants, and every finite-energy Floer trajectory of the end data, whose
ends are orbits in `B`, has all its values in `B`. For an arbitrary compact set `B`, a
one-dimensional family of pairs of pants may leave `B`, so without the bound the numbers of
once-broken pairs of pants below need not be even, and the product need not satisfy the Leibniz
rule. No result of this file assumes the bound.

* **Ends.** Under the standing assumptions, every `C¹` finite-energy solution in `B` converges at
  its ends to one-periodic orbits in `B`, so it is a solution with prescribed ends
  (`TauCeti.SymplecticForm.exists_mem_floerPairsOfPantsWithEnds`); read in the positive end charts
  its loops converge to the corresponding orbits of the end Hamiltonians, with their actions
  (`tendstoUniformly_positiveEndOrbitEquiv_of_mem_floerPairsOfPantsWithEnds` and
  `tendsto_hamiltonianAction_positiveEndOrbitEquiv_of_mem_floerPairsOfPantsWithEnds`, in the
  namespace `TauCeti.SymplecticForm`).
* **Index.** The linearized operator of a solution with ends `x`, `y` and `z` has index
  `deg x + deg y - deg z - n`, for the degrees `TauCeti.SymplecticForm.floerDegree`
  (`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds`). If the index
  is zero and the operator is surjective, it is bijective
  (`bijective_floerConformalSobolevOperator_of_mem_floerPairsOfPantsWithEnds`, in the same
  namespace).
* **Finiteness.** The energy of a solution is the action of its inputs minus the action of its
  output, up to the integrated curvature of `K`, which is bounded over `B`. So the solutions with
  given ends have bounded energy, and for regular data there are finitely many of them if the index
  is zero (`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsWithEnds`).
* **Product.** The entry of `TauCeti.SymplecticForm.pairOfPantsMatrix` at `(z, (x, y))` is the
  number of these solutions modulo two if `deg x + deg y = deg z + n`, and zero otherwise. The
  solutions, their number, the matrix and the bilinear map on chains with this matrix
  (`TauCeti.SymplecticForm.pairOfPantsProduct`) are defined for any charts `φ_r` in which the ends
  are read. The pair-of-pants product is the one for the positive end charts
  (`TauCeti.Floer.positiveEndChart`), and the other results listed here are for these charts.
* **Action.** If the integrated curvature is at least `-C` along the solutions, the product of
  chains supported on orbits of action at most `α` and `β` is supported on orbits of action at most
  `α + β + C` (`TauCeti.SymplecticForm.pairOfPantsProduct_apply_eq_zero`).
* **Leibniz rule.** For regular data and `deg x + deg y = deg z + n + 1`, the coefficient at
  `(z, (x, y))` of `∂ m(a, b) + m(∂a, b) + m(a, ∂b)` is the number modulo two of once-broken pairs
  of pants: pairs of a rigid pair of pants and a rigid connecting trajectory at one of its ends
  (`TauCeti.SymplecticForm.floerMatrix_mul_pairOfPantsMatrix_add_apply`). So the Leibniz rule holds
  exactly when all these numbers are even
  (`TauCeti.SymplecticForm.forall_floerMatrix_mulVec_pairOfPantsProduct_eq_iff`). That they are
  even under an a priori bound is a statement about the ends of the one-dimensional moduli spaces,
  proved in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Leibniz`. The algebra, which
  applies to any matrix of counts of a given degree, is in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.CountMatrix`.

The two inputs of the pair of pants are ends with `s → +∞`, and the output is an end with
`s → -∞`. So the differential which is compatible with the product goes from the orbit at the
positive end of a trajectory to the orbit at its negative end: it is `∂a = M *ᵥ a`, for the matrix
`M` of `TauCeti.SymplecticForm.floerMatrix`. It lowers the degree by one and lowers the action.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and its compatibility with the differential.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the Floer complex.
* A. Abbondandolo and M. Schwarz, *Floer homology of cotangent bundles and the loop product*,
  Geom. Topol. 14 (2010), 1569–1722, on the pair-of-pants product at the chain level.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev TauCeti.Floer
open scoped Kronecker NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {φ : Puncture → ℝ × ℝ → ℝ × ℝ} {B : Set V}

variable (ω K J φ) in
/-- **Floer pairs of pants with prescribed ends.** For one-periodic orbits `x_r` in `B` of the end
Hamiltonians `H_r` and end charts `φ_r`, this is the set of finite-energy solutions `u` of class
`C¹` on `S = ℂ ∖ {0, 1}` of the Floer equation `(du - X_K)^{0,1} = 0`, with values in `B`, which
converge to `x_r` along every end `r`, uniformly and in action. The ends are read in the charts
`φ_r`, in which the loops converge to `t ↦ x_r(±t)`, with the sign of the end. The energy is not
bounded in advance. The pair-of-pants product reads the ends in the positive end charts `φ'_r`
(`TauCeti.Floer.positiveEndChart`), in which these are the solutions of
`TauCeti.SymplecticForm.floerPairsOfPants` that converge uniformly
(`TauCeti.SymplecticForm.mem_floerPairsOfPantsWithEnds_positiveEndChart`); other charts move the
ends, as for the input-exchange family. -/
def floerPairsOfPantsWithEnds (x : ∀ r, ω.periodicOrbitsIn (H r) B) : Set (ℝ × ℝ → V) :=
  {u | (∃ E, u ∈ ω.floerPairsOfPantsInCharts φ K J H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦ (x r).val (r.endSign * t)) ∧
    ∀ r, TendstoUniformly (fun s t ↦ (u ∘ φ r) (s, t)) (fun t ↦ (x r).val (r.endSign * t)) atTop}

/-- Membership in the set of Floer pairs of pants with prescribed ends. -/
theorem mem_floerPairsOfPantsWithEnds {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V} :
    u ∈ ω.floerPairsOfPantsWithEnds K J φ x ↔
      ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤ ∧
      ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
          (fun t ↦ (u ∘ φ r) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦
            (x r).val (r.endSign * t))) ∧
        TendstoUniformly (fun s t ↦ (u ∘ φ r) (s, t))
          (fun t ↦ (x r).val (r.endSign * t)) atTop := by
  constructor
  · rintro ⟨⟨E, hu⟩, huunif⟩
    obtain ⟨hu₁, huB, hueq, huE, huact⟩ := mem_floerPairsOfPantsInCharts.1 hu
    exact ⟨hu₁, huB, hueq, ne_top_of_le_ne_top ENNReal.ofReal_ne_top huE,
      fun r ↦ ⟨huact r, huunif r⟩⟩
  · -- A finite energy is bounded by its own value.
    rintro ⟨hu₁, huB, hueq, huE, huend⟩
    exact ⟨⟨_, mem_floerPairsOfPantsInCharts.2 ⟨hu₁, huB, hueq, (ENNReal.ofReal_toReal huE).ge,
      fun r ↦ (huend r).1⟩⟩, fun r ↦ (huend r).2⟩

/-- The solutions with prescribed ends only depend on the perturbation and the almost complex
structures on `S = ℂ ∖ {0, 1}`, not on their values at the two punctures, and on the almost complex
structures only at the points of the target set `B`. -/
theorem floerPairsOfPantsWithEnds_congr {K' : ℂ → V → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} (hK : ∀ w, w ≠ 0 → w ≠ 1 → K w = K' w)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' z) B)
    (x : ∀ r, ω.periodicOrbitsIn (H r) B) :
    ω.floerPairsOfPantsWithEnds K J φ x = ω.floerPairsOfPantsWithEnds K' J' φ x := by
  simp only [floerPairsOfPantsWithEnds, floerPairsOfPantsInCharts_congr hK hJ]

/-- **Floer pairs of pants in the positive end charts.** With the ends read in the positive end
charts `φ'_r`, the Floer pairs of pants with prescribed ends are the solutions of
`TauCeti.SymplecticForm.floerPairsOfPants`, for some bound on the energy and the actions of the
orbits, which converge uniformly to the orbits. -/
theorem mem_floerPairsOfPantsWithEnds_positiveEndChart {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {u : ℝ × ℝ → V} :
    u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x ↔
      (∃ E, u ∈ ω.floerPairsOfPants K J H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦ (x r).val (r.endSign * t)) ∧
      ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t))
        (fun t ↦ (x r).val (r.endSign * t)) atTop := by
  simp only [floerPairsOfPantsWithEnds, floerPairsOfPantsInCharts_positiveEndChart, mem_ofPred_eq]

/-- A pair of pants with prescribed ends converges to the orbits of the positive end Hamiltonians
which correspond to its ends under `TauCeti.SymplecticForm.positiveEndOrbitEquiv`. -/
theorem tendstoUniformly_positiveEndOrbitEquiv_of_mem_floerPairsOfPantsWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x) (r : Puncture) :
    TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t))
      (positiveEndOrbitEquiv r (x r)).val atTop := by
  rw [coe_positiveEndOrbitEquiv_apply]
  exact ((mem_floerPairsOfPantsWithEnds.1 hu).2.2.2.2 r).2

/-- The actions of a pair of pants with prescribed ends converge to the actions of the orbits of the
positive end Hamiltonians which correspond to its ends under
`TauCeti.SymplecticForm.positiveEndOrbitEquiv`. -/
theorem tendsto_hamiltonianAction_positiveEndOrbitEquiv_of_mem_floerPairsOfPantsWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x) (r : Puncture) :
    Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r)
        (positiveEndOrbitEquiv r (x r)).val)) := by
  rw [coe_positiveEndOrbitEquiv_apply]
  exact ((mem_floerPairsOfPantsWithEnds.1 hu).2.2.2.2 r).1

/-- Whether a map is a Floer pair of pants with prescribed ends, read in the positive end charts,
only depends on its values on `S = ℂ ∖ {0, 1}`. -/
theorem mem_floerPairsOfPantsWithEnds_congr {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {u v : ℝ × ℝ → V} (h : EqOn u v thricePuncturedSphereReal) :
    u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x ↔
      v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x := by
  simp only [mem_floerPairsOfPantsWithEnds_positiveEndChart, mem_floerPairsOfPants_congr h]
  refine and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  have hev : ∀ᶠ s in atTop, EqOn (fun t ↦ (u ∘ positiveEndChart r) (s, t))
      (fun t ↦ (v ∘ positiveEndChart r) (s, t)) univ := by
    filter_upwards [eventually_gt_atTop 0] with s hs t _
    exact h (positiveEndChart_mem_thricePuncturedSphereReal hs)
  simp only [← tendstoUniformlyOn_univ]
  exact ⟨fun hu ↦ hu.congr hev, fun hv ↦ hv.congr (hev.mono fun _ hs ↦ hs.symm)⟩

variable (ω K J φ) in
/-- **The number of Floer pairs of pants** in `B` with inputs `x` and `y` at the punctures `0` and
`1` and output `z` at `∞`, the ends being read in the charts `φ_r`. They are counted as maps on
`S = ℂ ∖ {0, 1}`, since their values at the two punctures are arbitrary. The number is `Set.ncard`,
which is zero for an infinite set; for smooth regular data and the positive end charts the set is
finite if the index of the solutions is zero, by
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsWithEnds`. -/
def pairOfPantsCount (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
    (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  (thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPantsWithEnds K J φ
    (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- The number of Floer pairs of pants with given ends, as the cardinality of the set of their
restrictions to `S`. -/
theorem pairOfPantsCount_def : ω.pairOfPantsCount K J φ x y z =
    (thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPantsWithEnds K J φ
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard :=
  (rfl)

/-- If the number of Floer pairs of pants with given ends is not zero, there is one. -/
theorem nonempty_floerPairsOfPantsWithEnds_of_pairOfPantsCount_ne_zero
    (h : ω.pairOfPantsCount K J φ x y z ≠ 0) : (ω.floerPairsOfPantsWithEnds K J φ
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).Nonempty :=
  image_nonempty.1 (nonempty_of_ncard_ne_zero h)

variable (ω K J φ) in
/-- **The matrix of the mod-two pair-of-pants product.** The entry at `(z, (x, y))` is the number
modulo two of Floer pairs of pants in `B` with inputs `x` and `y` and output `z`, the ends being
read in the charts `φ_r`, if `deg x + deg y = deg z + n`, for `2n` the dimension of `V`, and zero
otherwise. Solutions which leave `B` are not counted.

The product itself reads the ends in the positive end charts `φ'_r`
(`TauCeti.Floer.positiveEndChart`). For these charts, and `K` and `J` cylindrical on the ends as in
the module docstring, the condition on the degrees says that the solutions have index zero. If
moreover the data are regular, the matrix is meant as that of a chain map when `B` satisfies an a
priori bound: every finite-energy solution, and every finite-energy Floer trajectory of the end
data, whose ends are orbits in `B`, has all its values in `B`. For other charts neither is
claimed. -/
def pairOfPantsMatrix (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) :
    Matrix (ω.periodicOrbitsIn (H inf) B)
      (ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B) (ZMod 2) :=
  productCountMatrix hH (Module.finrank ℝ V / 2 : ℕ) (ω.pairOfPantsCount K J φ)

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

variable (ω K J B φ hH) in
/-- The matrix of the product is the matrix of the numbers of Floer pairs of pants. -/
theorem pairOfPantsMatrix_def : ω.pairOfPantsMatrix K J (B := B) φ hH =
    productCountMatrix hH (Module.finrank ℝ V / 2 : ℕ) (ω.pairOfPantsCount K J φ) :=
  (rfl)

/-- The entry of the product matrix at `(z, (x, y))`, for orbits of any degrees. -/
theorem pairOfPantsMatrix_apply {p : ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B} :
    ω.pairOfPantsMatrix K J φ hH z p =
      if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
        floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
      (ω.pairOfPantsCount K J φ p.1 p.2 z : ZMod 2) else 0 := by
  rw [pairOfPantsMatrix_def, productCountMatrix_apply]

/-- If the degrees satisfy `deg x + deg y = deg z + n`, the entry of the product matrix is the
number of Floer pairs of pants modulo two. -/
theorem pairOfPantsMatrix_apply_of_floerDegree_eq
    (h : floerDegree (hH zero) x + floerDegree (hH one) y =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ)) :
    ω.pairOfPantsMatrix K J φ hH z (x, y) = (ω.pairOfPantsCount K J φ x y z : ZMod 2) := by
  rw [pairOfPantsMatrix_apply, ite_eq_left h]

/-- The entry of the product matrix vanishes unless `deg x + deg y = deg z + n`. -/
theorem pairOfPantsMatrix_apply_of_floerDegree_ne
    (h : floerDegree (hH zero) x + floerDegree (hH one) y ≠
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ)) :
    ω.pairOfPantsMatrix K J φ hH z (x, y) = 0 := by
  rw [pairOfPantsMatrix_apply, ite_eq_right h]

/-- **The product has degree `-n`**: if the entry of the product matrix at `(z, (x, y))` is nonzero,
then `deg x + deg y = deg z + n`. -/
theorem floerDegree_add_floerDegree_eq_of_pairOfPantsMatrix_ne_zero
    (h : ω.pairOfPantsMatrix K J φ hH z (x, y) ≠ 0) :
    floerDegree (hH zero) x + floerDegree (hH one) y =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) :=
  not_imp_comm.1 pairOfPantsMatrix_apply_of_floerDegree_ne h

/-- A nonzero entry of the product matrix at `(z, (x, y))` gives a Floer pair of pants with inputs
`x` and `y` and output `z`. -/
theorem nonempty_floerPairsOfPantsWithEnds_of_pairOfPantsMatrix_ne_zero
    (h : ω.pairOfPantsMatrix K J φ hH z (x, y) ≠ 0) : (ω.floerPairsOfPantsWithEnds K J φ
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).Nonempty := by
  rw [pairOfPantsMatrix_apply_of_floerDegree_eq
    (floerDegree_add_floerDegree_eq_of_pairOfPantsMatrix_ne_zero h)] at h
  exact nonempty_floerPairsOfPantsWithEnds_of_pairOfPantsCount_ne_zero fun h0 ↦
    h (by rw [h0, Nat.cast_zero])

/-! ### The product on chains -/

section Product

variable [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]

variable (ω K J φ B hH) in
/-- **The mod-two pair-of-pants product**, the bilinear map which takes chains `a` and `b` on the
one-periodic orbits in `B` of the input Hamiltonians `H_0` and `H_1` to a chain on those of the
output Hamiltonian `H_∞`. Its coefficients are the entries of
`TauCeti.SymplecticForm.pairOfPantsMatrix`, the ends being read in the charts `φ_r`. The
pair-of-pants product itself is the case of the positive end charts
(`TauCeti.Floer.positiveEndChart`); along the input-exchange family the output end is recentred at
`c`, by the charts `TauCeti.Floer.recenteredEndChart c`. -/
def pairOfPantsProduct : (ω.periodicOrbitsIn (H zero) B → ZMod 2) →ₗ[ZMod 2]
    (ω.periodicOrbitsIn (H one) B → ZMod 2) →ₗ[ZMod 2] ω.periodicOrbitsIn (H inf) B → ZMod 2 :=
  (ω.pairOfPantsMatrix K J φ hH).mulVecLin₂

variable {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}

variable (ω K J φ B hH) in
/-- The product is the bilinear map with the product matrix. -/
theorem pairOfPantsProduct_def : ω.pairOfPantsProduct K J φ B hH =
    (ω.pairOfPantsMatrix K J φ hH).mulVecLin₂ :=
  (rfl)

/-- The product of two chains is the product matrix applied to their tensor product. -/
theorem pairOfPantsProduct_apply : ω.pairOfPantsProduct K J φ B hH a b =
    ω.pairOfPantsMatrix K J φ hH *ᵥ fun p ↦ a p.1 * b p.2 := by
  rw [pairOfPantsProduct_def, mulVecLin₂_apply]

/-- The coefficient of `z` in the product of the orbits `x` and `y`. -/
@[simp]
theorem pairOfPantsProduct_single_single [DecidableEq (ω.periodicOrbitsIn (H zero) B)]
    [DecidableEq (ω.periodicOrbitsIn (H one) B)] :
    ω.pairOfPantsProduct K J φ B hH (Pi.single x 1) (Pi.single y 1) z =
      ω.pairOfPantsMatrix K J φ hH z (x, y) := by
  rw [pairOfPantsProduct_def, mulVecLin₂_single_one_single_one]

end Product

end Defs

section Ends

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **Finite-energy pairs of pants have periodic orbits as ends.** Let `(K, J)` be smooth Floer data
on `S = ℂ ∖ {0, 1}` which beyond the height `T₀` of each end `r` are `(H_r(t) dt, J_r)`, for a
one-periodic `H_r`, with `J` tamed by `ω` on the compact set `B`. Let the suspended vector fields of
the positive end Hamiltonians `H'_r` be globally Lipschitz, and let their one-periodic orbits in `B`
be nondegenerate. Then a `C¹` finite-energy solution in `B` is a Floer pair of pants with
prescribed ends, for some one-periodic orbits of the `H_r` in `B`. -/
theorem exists_mem_floerPairsOfPantsWithEnds
    (hKH : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w) (hH : ∀ r, Periodic (H r) 1)
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ)) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huB : MapsTo u thricePuncturedSphereReal B)
    (huF : ∀ z ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (huE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ x : ∀ r, ω.periodicOrbitsIn (H r) B,
      u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x := by
  -- By elliptic regularity the solution is as smooth as the data.
  have hu' : ContDiffOn ℝ (⊤ : ℕ∞) u thricePuncturedSphereReal :=
    ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv isOpen_thricePuncturedSphereReal
      (isOpen_thricePuncturedSphereReal.prod isOpen_univ) hJ hKs hKt
      (fun _ hz ↦ ⟨hz, mem_univ _⟩) hu huF
  -- Read in the positive end chart, each end converges to an orbit of the end Hamiltonian.
  have h (r : Puncture) : ∃ y : ω.periodicOrbitsIn (positiveEndHamiltonian H r) B,
      TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) y.val atTop ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) y.val)) := by
    obtain ⟨⟨y, hyp, hy, hyB, huy, hAuy⟩, -⟩ :=
      exists_tendstoUniformly_comp_positiveEndChart_and_norm_fderiv_le (W := univ) (hKH r) (hH r)
        ((contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt).of_le (by simp))
        isOpen_univ ((contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ
          (hJe r)).of_le (by simp)).contDiffOn hB (subset_univ _)
        (forall_apply_of_forall_positiveEndChart_eq _ hJt (hJe r)) (hJe r) (hL r) (hnd r)
        (hu'.of_le (by simp)) huB huF huE
    exact ⟨⟨y, mem_periodicOrbitsIn.2 ⟨hyp, hy, hyB⟩⟩, huy, hAuy⟩
  choose y huy hAuy using h
  refine ⟨fun r ↦ (positiveEndOrbitEquiv r).symm (y r), mem_floerPairsOfPantsWithEnds.2
    ⟨hu, huB, huF, huE, fun r ↦ ⟨?_, ?_⟩⟩⟩
  · simpa only [coe_positiveEndOrbitEquiv_symm_apply, endSign_mul_endSign_mul] using hAuy r
  · simpa only [coe_positiveEndOrbitEquiv_symm_apply, endSign_mul_endSign_mul] using huy r

end Ends

section Action

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
  (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))

include hKH hH hJt hKs hKt hJ

/-- **The energy identity.** The energy of a Floer pair of pants `u` with ends `x_r` is
`A_{H_0}(x_0) + A_{H_1}(x_1) - A_{H_∞}(x_∞) - ∫ R_K(u)`: the action of the inputs minus the action
of the output, minus the integrated curvature. In particular it is finite. -/
theorem integrableOn_and_setIntegral_floerEnergyDensity_eq_of_mem_floerPairsOfPantsWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal ∧
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ω.hamiltonianAction (H zero) (x zero) + ω.hamiltonianAction (H one) (x one) -
        ω.hamiltonianAction (H inf) (x inf) - ∫ z in thricePuncturedSphereReal,
          ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).1
  have h := integrableOn_and_setIntegral_floerEnergyDensity_eq_of_mem_floerPairsOfPants
    hKH hH hJt hKs hKt hJ hE
  have hA (r : Puncture) : ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (x r).val (r.endSign * t)) = r.endSign * ω.hamiltonianAction (H r) (x r) := by
    rw [hamiltonianAction_positiveEndHamiltonian (hH r)
      (periodic_comp_endSign_mul (periodicOrbitsIn.periodic (x r)))]
    simp only [endSign_mul_endSign_mul]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Puncture.sum_univ, hA, hA, hA, endSign_zero, endSign_one, endSign_inf]
  ring

/-- **The action of the output.** If the integrated curvature along a Floer pair of pants `u` is at
least `-C`, then the action of the output of `u` is at most the sum of the actions of its inputs
plus `C`, since the energy of `u` is nonnegative. -/
theorem hamiltonianAction_le_of_mem_floerPairsOfPantsWithEnds {C : ℝ}
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x)
    (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ω.hamiltonianAction (H inf) (x inf) ≤
      ω.hamiltonianAction (H zero) (x zero) + ω.hamiltonianAction (H one) (x one) + C := by
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).1
  have hen := (integrableOn_and_setIntegral_floerEnergyDensity_eq_of_mem_floerPairsOfPantsWithEnds
    hKH hH hJt hKs hKt hJ hu).2
  have hnn := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun w hw ↦ ω.floerEnergyDensity_nonneg (hJt w hw _ (mapsTo_of_mem_floerPairsOfPants hE hw))
      (isComplexLinearMap_of_mem_floerPairsOfPants hE hw)
  rw [hen] at hnn
  linarith

/-- **The energy of a pair of pants with given ends is bounded.** If the integrated curvature along
a Floer pair of pants `u` with ends `x_r` is at least `-C`, then the energy of `u` is at most
`A_{H_0}(x_0) + A_{H_1}(x_1) - A_{H_∞}(x_∞) + C`. -/
theorem mem_floerPairsOfPants_of_mem_floerPairsOfPantsWithEnds {C : ℝ}
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x)
    (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    u ∈ ω.floerPairsOfPants K J H B (ω.hamiltonianAction (H zero) (x zero) +
        ω.hamiltonianAction (H one) (x one) - ω.hamiltonianAction (H inf) (x inf) + C)
      fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦
        (x r).val (r.endSign * t) := by
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).1
  have huB := mapsTo_of_mem_floerPairsOfPants hE
  obtain ⟨hint, hen⟩ :=
    integrableOn_and_setIntegral_floerEnergyDensity_eq_of_mem_floerPairsOfPantsWithEnds hKH hH hJt
      hKs hKt hJ hu
  refine mem_floerPairsOfPants.2 ⟨contDiffOn_one_of_mem_floerPairsOfPants hE, huB,
    fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hE, ?_,
    tendsto_hamiltonianAction_of_mem_floerPairsOfPants hE⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem
    isOpen_thricePuncturedSphereReal.measurableSet fun w hw ↦ ω.floerEnergyDensity_nonneg
      (hJt w hw _ (huB hw)) (isComplexLinearMap_of_mem_floerPairsOfPants hE hw)), hen]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The product respects the action filtrations up to the curvature.** Suppose that the integrated
curvature of `K` is at least `-C` along every Floer pair of pants in `B`. If the chains `a` and `b`
are supported on orbits of action at most `α` and `β`, then their product is supported on orbits of
action at most `α + β + C`. For compact `B` there is a constant that works for all maps into `B`, by
`TauCeti.SymplecticForm.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm`,
and `C = 0` is allowed if the curvature is nonnegative. -/
theorem pairOfPantsProduct_apply_eq_zero {C : ℝ}
    (hC : ∀ x : ∀ r, ω.periodicOrbitsIn (H r) B,
      ∀ u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x,
      -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {hHs : ∀ r, ContDiff ℝ 2 (uncurry (H r))}
    [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    {α β : ℝ} (ha : ∀ x : ω.periodicOrbitsIn (H zero) B, α < ω.hamiltonianAction (H zero) x →
      a x = 0)
    (hb : ∀ y : ω.periodicOrbitsIn (H one) B, β < ω.hamiltonianAction (H one) y → b y = 0)
    {z : ω.periodicOrbitsIn (H inf) B} (hz : α + β + C < ω.hamiltonianAction (H inf) z) :
    ω.pairOfPantsProduct K J positiveEndChart B hHs a b z = 0 := by
  rw [pairOfPantsProduct_def, pairOfPantsMatrix_def]
  refine mulVecLin₂_productCountMatrix_apply_eq_zero (fun x y z h ↦ ?_) ha hb hz
  obtain ⟨u, hu⟩ := nonempty_floerPairsOfPantsWithEnds_of_pairOfPantsCount_ne_zero h
  exact hamiltonianAction_le_of_mem_floerPairsOfPantsWithEnds hKH hH hJt hKs hKt hJ hu (hC _ u hu)

end Action

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : Puncture → ℝ≥0}

variable (ω K J B) in
/-- In a complex vector space, the matrix of the product is the matrix of the numbers of Floer pairs
of pants in the degrees `deg x + deg y = deg z + dim_ℂ F`. -/
theorem pairOfPantsMatrix_eq_productCountMatrix (φ : Puncture → ℝ × ℝ → ℝ × ℝ)
    (hH : ∀ q, ContDiff ℝ 2 (uncurry (H q))) :
    ω.pairOfPantsMatrix K J (B := B) φ hH =
      productCountMatrix hH (Module.finrank ℂ F) (ω.pairOfPantsCount K J φ) := by
  rw [pairOfPantsMatrix_def, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

/-- The sum of the Conley–Zehnder indices of the ends of a pair of pants, read in positive end
charts, is the sum of the degrees of the inputs minus the degree of the output. -/
theorem sum_orbitConleyZehnderIndex_eq (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    (hH : ∀ q, Periodic (H q) 1)
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    (x : ∀ r, ω.periodicOrbitsIn (H r) B)
    (hx : ∀ r, Continuous fun t ↦ (x r).val (r.endSign * t)) :
    ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r)) (hx r) =
      floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) -
        floerDegree (hHs inf) (x inf) := by
  have h (r : Puncture) :
      ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r)) (hx r) =
        r.endSign * floerDegree (hHs r) (x r) := by
    rw [orbitConleyZehnderIndex_positiveEndHamiltonian (hHs r) (hH r) (hx r)
        (periodic_comp_endSign_mul (periodicOrbitsIn.periodic (x r))),
      intCast_floerDegree (hHs r) (hL r) (x r) (hnd r _ (periodicOrbitsIn.periodic (x r))
        (periodicOrbitsIn.hasDerivAt (x r)) (periodicOrbitsIn.apply_mem (x r))),
      ω.orbitConleyZehnderIndex_congr _ _ (hHs r) (periodicOrbitsIn.continuous (x r))
        (fun _ ↦ rfl)
        (funext fun t ↦ by simp only [Function.comp_apply, endSign_mul_endSign_mul])]
  simp only [Puncture.sum_univ, h, endSign_zero, endSign_one, endSign_inf]
  ring

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
  (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
  (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
  {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc

/-- **The index of a pair of pants is given by the degrees of its ends.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, and let the structures `J(z, x)` be `J_q(t, x)` there, read
in the end chart `φ_q`. Suppose that `B` is compact, that the perturbation and `J` are smooth, that
`J` is compatible with `ω`, that the suspended Hamiltonian vector fields of the `H_q` are globally
Lipschitz (`hL`), and that the one-periodic orbits in `B` of the `H_q` are nondegenerate. Then the
linearized operator on `W^{1,2}` of a Floer pair of pants with inputs `x_0` and `x_1` and output
`x_∞` is Fredholm of index `deg x_0 + deg x_1 - deg x_∞ - dim_ℂ F`. -/
theorem isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index =
      floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) -
        floerDegree (hHs inf) (x inf) - Module.finrank ℂ F := by
  obtain ⟨⟨E, hE⟩, hux⟩ := mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu
  obtain ⟨hf, hi⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω hKH hH hHs
      hB (Je := fun r t ↦ Je r (r.endSign * t)) hJeq
      (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
      (fun r _ ↦
        isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
          (hHs r) (hH r) (hL r) _ (hnd r)) hKs hKt hJ hJc hE
      (fun r ↦ hasDerivAt_comp_endSign_mul_positiveEndHamiltonian
        (periodicOrbitsIn.hasDerivAt (x r))) hux
  refine ⟨hf, ?_⟩
  rw [sum_orbitConleyZehnderIndex_eq hHs hH hL hnd] at hi
  exact_mod_cast hi

/-- **The degrees of the ends of a regular pair of pants.** Under the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds`, if the
linearized operator of a Floer pair of pants with inputs `x_0` and `x_1` and output `x_∞` is
surjective, then its index is nonnegative: `deg x_∞ + dim_ℂ F ≤ deg x_0 + deg x_1`. -/
theorem floerDegree_add_finrank_le_of_mem_floerPairsOfPantsWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x)
    (hsurj : Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    floerDegree (hHs inf) (x inf) + Module.finrank ℂ F ≤
      floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) := by
  have h := (isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds (hHs := hHs) hω hKH hH hB
    hJeq hL hnd hKs hKt hJ hJc hu).2
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at h
  omega

/-- **The linearized operator of a regular pair of pants of index zero is bijective.** Under the
assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds`, if the
linearized operator of a Floer pair of pants with inputs `x_0` and `x_1` and output `x_∞` is
surjective and `deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F`, then it is bijective. -/
theorem bijective_floerConformalSobolevOperator_of_mem_floerPairsOfPantsWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x)
    (hsurj : Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hdeg : floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) =
      floerDegree (hHs inf) (x inf) + Module.finrank ℂ F) :
    Bijective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  obtain ⟨hf, hi⟩ := isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds (hHs := hHs) hω hKH hH
    hB hJeq hL hnd hKs hKt hJ hJc hu
  exact ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hf.finite_ker hsurj
    (by rw [hi, hdeg, add_sub_cancel_left, sub_self])

variable (hreg : ∀ E b, ∀ u ∈ ω.floerPairsOfPants K J H B E b, Surjective
  (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))

variable (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H r w.2) v))

omit hB in
include hregC in
/-- **The degree increases along the connecting trajectories at each end.** Under the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds`, except that `B`
need not be compact, suppose that the linearized operator of every nonstationary connecting
trajectory in `B` for `(H_q, J_q)` is surjective, at every end `q` (`hregC`). If the number of
connecting trajectories modulo translation between different orbits `x` and `y` of `H_q` is not
zero, then `deg x + 1 ≤ deg y`. This is `TauCeti.SymplecticForm.floerDegree_add_one_le` for the end
data, whose regularity is derived from that of the data on the pair of pants by
`TauCeti.SymplecticForm.contDiff_and_periodic_and_compatible_endData`. -/
theorem floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero {q : Puncture}
    {x y : ω.periodicOrbitsIn (H q) B} (hxy : x ≠ y)
    (h : Nat.card (ω.ConnectingModuliSpace (H q) (Je q) B x y) ≠ 0) :
    floerDegree (hHs q) x + 1 ≤ floerDegree (hHs q) y := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hend := contDiff_and_periodic_and_compatible_endData hKH hH hJeq hKs hKt hJ hJc q
  have := (Nat.card_ne_zero.1 h).1
  exact floerDegree_add_one_le hω (hH q) hend.2.2.1 hend.2.2.2 (hL q) (hnd q) (hregC q)
    (hend.1.of_le (hle (n := 3))) (hend.2.1.of_le (hle (n := 2))) hxy

include hreg

include hregC in
/-- **Rigid pairs of pants are finite in number**, without a bound on the energy. In addition to
the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds`, suppose
that the data are regular: the linearized operator of every finite-energy Floer pair of pants in
`B` is surjective (`hreg`), and so is that of every nonstationary connecting trajectory in `B` for
`(H_q, J_q)`, at every end `q` (`hregC`). If `deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F`, there
are only finitely many Floer pairs of pants in `B` with inputs `x_0` and `x_1` and output `x_∞`. So
the entries of `TauCeti.SymplecticForm.pairOfPantsMatrix` are true counts for regular data. -/
theorem finite_image_domRestrict_floerPairsOfPantsWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    (hdeg : floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) =
      floerDegree (hHs inf) (x inf) + Module.finrank ℂ F) :
    (thricePuncturedSphereReal.domRestrict ''
      ω.floerPairsOfPantsWithEnds K J positiveEndChart x).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJt (z) (hz : z ∈ thricePuncturedSphereReal) (x) (_ : x ∈ B) := (hJc z hz x).tames
  -- The integrated curvature is bounded over `B`, and so is the energy.
  obtain ⟨C, -, hC⟩ := ω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
    (contDiffAt_uncurry_perturbation (hKs.of_le (hle (n := 1))) (hKt.of_le (hle (n := 1)))) hKH hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB
  have hx (r : Puncture) := hasDerivAt_comp_endSign_mul_positiveEndHamiltonian (H := H)
    (periodicOrbitsIn.hasDerivAt (x r))
  refine (finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq hω hKH hH
    hHs hB (Je := fun r t ↦ Je r (r.endSign * t)) hJeq
    (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
    (fun r _ ↦
      isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
        (hHs r) (hH r) (hL r) _ (hnd r)) hKs hKt hJ hJc
    (E := ω.hamiltonianAction (H zero) (x zero) + ω.hamiltonianAction (H one) (x one) -
      ω.hamiltonianAction (H inf) (x inf) + C) (hreg _)
    (fun r _ _ _ hv hns ↦ hv.surjective_floerSobolevOperator_of_positiveEndHamiltonian hns (hH r)
      (periodic_of_forall_positiveEndChart_eq_endSign_mul r (hJeq r)) (hregC r)) hx ?_).subset
        (image_mono fun u hu ↦ ⟨?_, (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).2⟩)
  · rw [sum_orbitConleyZehnderIndex_eq hHs hH hL hnd, sub_eq_iff_eq_add']
    exact_mod_cast hdeg
  · obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).1
    exact mem_floerPairsOfPants_of_mem_floerPairsOfPantsWithEnds hKH hH hJt
      (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2))) hu
      (neg_le_of_abs_le (hC u (mapsTo_of_mem_floerPairsOfPants hE)))

/-- The degrees of the ends of a pair of pants. -/
private theorem floerDegree_add_finrank_le_of_pairOfPantsCount_ne_zero
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B} (h : ω.pairOfPantsCount K J positiveEndChart x y z ≠ 0) :
    floerDegree (hHs inf) z + Module.finrank ℂ F ≤
      floerDegree (hHs zero) x + floerDegree (hHs one) y := by
  obtain ⟨u, hu⟩ := nonempty_floerPairsOfPantsWithEnds_of_pairOfPantsCount_ne_zero h
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).1
  exact floerDegree_add_finrank_le_of_mem_floerPairsOfPantsWithEnds hω hKH hH hB hJeq hL hnd hKs
    hKt hJ hJc hu (hreg E _ u hE)

variable [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)]
  [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

include hregC

/-- **The failure of the Leibniz rule counts once-broken pairs of pants.** In addition to the
assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds`, suppose
that the data are regular: the linearized operator of every finite-energy Floer pair of pants in
`B` is surjective (`hreg`), and so is that of every nonstationary connecting trajectory in `B` for
`(H_q, J_q)`, at every end `q` (`hregC`). Let `M_q` be the matrix of the Floer differential of
`(H_q, J_q)` and `N` that of the pair-of-pants product. If `deg x + deg y = deg z + dim_ℂ F + 1`,
the entry at `(z, (x, y))` of `M_∞ N + N (M_0 ⊗ 1 + 1 ⊗ M_1)` is the number modulo two of
once-broken pairs of pants in `B` with inputs `x` and `y` and output `z`
(`TauCeti.SymplecticForm.onceBrokenCount`). -/
theorem floerMatrix_mul_pairOfPantsMatrix_add_apply
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B}
    (h : floerDegree (hHs zero) x + floerDegree (hHs one) y =
      floerDegree (hHs inf) z + Module.finrank ℂ F + 1) :
    (ω.floerMatrix (Je inf) B (hHs inf) * ω.pairOfPantsMatrix K J positiveEndChart hHs +
      ω.pairOfPantsMatrix K J positiveEndChart hHs *
        (ω.floerMatrix (Je zero) B (hHs zero) ⊗ₖ 1 + 1 ⊗ₖ ω.floerMatrix (Je one) B (hHs one)) :
      Matrix _ _ (ZMod 2)) z (x, y) =
      (ω.onceBrokenCount Je (ω.pairOfPantsCount K J positiveEndChart) x y z : ZMod 2) := by
  rw [pairOfPantsMatrix_eq_productCountMatrix]
  exact floerMatrix_mul_productCountMatrix_add_apply
    (fun _ _ _ ↦ floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero hω hKH hH hJeq hL hnd
      hKs hKt hJ hJc hregC)
    (fun _ _ _ ↦ floerDegree_add_finrank_le_of_pairOfPantsCount_ne_zero hω hKH hH hB hJeq hL hnd
      hKs hKt hJ hJc hreg) h

/-- **The Leibniz rule reduces to a parity of once-broken pairs of pants.** For regular data
satisfying the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds`, the
Leibniz rule `∂ m(a, b) = m(∂a, b) + m(a, ∂b)` holds for all chains `a` and `b` on the orbits in `B`
exactly when, for all orbits with `deg x + deg y = deg z + dim_ℂ F + 1`, the number of once-broken
pairs of pants in `B` with inputs `x` and `y` and output `z` is even. For an arbitrary compact set
`B` these numbers need not be even, since solutions may leave `B`; see
`TauCeti.SymplecticForm.pairOfPantsMatrix`. -/
theorem forall_floerMatrix_mulVec_pairOfPantsProduct_eq_iff :
    (∀ a b, ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
        ω.pairOfPantsProduct K J positiveEndChart B hHs a b =
      ω.pairOfPantsProduct K J positiveEndChart B hHs
          (ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a) b +
        ω.pairOfPantsProduct K J positiveEndChart B hHs a
          (ω.floerMatrix (Je one) B (hHs one) *ᵥ b)) ↔
      ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
        (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
          floerDegree (hHs inf) z + Module.finrank ℂ F + 1 →
          Even (ω.onceBrokenCount Je (ω.pairOfPantsCount K J positiveEndChart) x y z) := by
  simp only [pairOfPantsProduct_def]
  rw [forall_mulVec_mulVecLin₂_eq_iff_mul_eq_mul_kronecker, ← sub_eq_zero, ZModModule.sub_eq_add,
    pairOfPantsMatrix_eq_productCountMatrix]
  exact floerMatrix_mul_productCountMatrix_add_eq_zero_iff
    (fun _ _ _ ↦ floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero hω hKH hH hJeq hL hnd
      hKs hKt hJ hJc hregC)
    (fun _ _ _ ↦ floerDegree_add_finrank_le_of_pairOfPantsCount_ne_zero hω hKH hH hB hJeq hL hnd
      hKs hKt hJ hJc hreg)

end Regular

end TauCeti.SymplecticForm
