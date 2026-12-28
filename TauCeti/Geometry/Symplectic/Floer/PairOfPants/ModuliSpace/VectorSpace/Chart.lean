/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Puncture
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Topology.OpenPartialHomeomorph.Embedding

/-!
# Regular moduli spaces of Floer pairs of pants are manifolds

Let `(V, ω)` be a symplectic vector space, `B ⊆ V` a compact set and `y_0`, `y_1`, `y_∞` periodic
orbits in `B`, and consider the moduli space `TauCeti.SymplecticForm.floerPairOfPantsSpace` of the
finite-energy Floer pairs of pants in `B` with these ends, with the topology of locally uniform
convergence on `S = ℂ ∖ {0, 1}`. Suppose that the `1`-periodic orbits in `B` of the Hamiltonians at
the ends are nondegenerate, that `J`, its derivative `J'` in the target point and the derivative
`G'` of the zeroth-order term are bounded on `S × V`, with `J'` and `G'` uniformly equicontinuous
in the target point, that no pair of pants in the moduli space comes close to the frontier of `B`,
and that the moduli space is *regular*: for some `2 < p < ∞` the linearized operator
`D_w : W^{1,p}_0(S, V) → Lᵖ(S, V)` at each of its elements is Fredholm and onto. The remaining
conditions on the data are listed in the theorems. This file proves that the moduli space is then
a topological manifold, of dimension the index `d` of these operators:

* `TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPairOfPantsSpace` gives a chart with
  values in `ℝ^d` at a regular element;
* `TauCeti.SymplecticForm.nonempty_chartedSpace_floerPairOfPantsSpace` gives an atlas. The space is
  Hausdorff, as a subspace of `C(S, V)`, and second countable
  (`TauCeti.SymplecticForm.secondCountableTopology_floerPairOfPantsSpace`).

The pair-of-pants product counts the elements of the moduli spaces of dimension zero, and its
compatibility with the Floer differentials is read off from those of dimension one. The
corresponding statement for the moduli spaces of connecting trajectories is
`TauCeti.SymplecticForm.nonempty_chartedSpace_connectingModuliSpace`. There the translations act on
the solutions, and the charts are those of a slice. Here there is no such action, and the moduli
space is itself the space of solutions.

Near a regular element `w`, the weak solutions `w + ξ` of the Floer equation with small
`ξ ∈ W^{1,p}_0(S, V)` are parametrized by the kernel of `D_w`, by the implicit function theorem
(`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floerConformal_of_finite_compl`). As
`w` stays away from the frontier of `B`, those with `ξ` small take values in `B`, and so form a
neighbourhood of `w` in the moduli space
(`TauCeti.SymplecticForm.exists_isEmbedding_floerPairOfPantsSpace`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix A.3, on moduli spaces near regular
  solutions as zero sets of Fredholm sections.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Near a regular Floer pair of pants the weak solutions are parametrized by `ℝⁿ`.** For data as
in `TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPairOfPantsSpace`, let `w` be a Floer
pair of pants in `B` whose linearized operator is Fredholm and onto, of index `n`. Then a
neighbourhood of `0` in the set of the `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(S, V)` for which `w + ξ`
solves the Floer equation in the orthonormal frame almost everywhere is homeomorphic to an open
subset of `ℝⁿ`. -/
private theorem exists_openPartialHomeomorph_setOf_ae_floerConformal_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG : ℝ≥0}
    (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
    (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
    (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
    (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
    {E : ℝ} {a : Puncture → ℝ} {w : ℝ × ℝ → V} (hw : w ∈ ω.floerPairsOfPants K J H B E a)
    (hFred : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm)
    (hsurj : Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w))
    {n : ℕ} (hn : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).index = n) :
    ∃ Z : Set (W1p V thricePuncturedSphereReal cylindricalWeight p),
      (∀ x, x ∈ Z ↔ ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p
            (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
          (J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p
              (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z
          (w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) = 0) ∧
      ∃ φ : OpenPartialHomeomorph Z (Fin n → ℝ), ∃ h0, ⟨0, h0⟩ ∈ φ.source := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hS := isOpen_thricePuncturedSphereReal
  -- The derivative of `w` is bounded in the cylindrical metric.
  obtain ⟨C, hC⟩ :=
    (exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants hKH hH hB
      (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)) hJeq hL hnd hKs hKt
      hJ hw (l := (⊥ : Filter ℕ)) (fun _ ↦ hw)
      (fun _ _ _ _ ↦ ⟨_, self_mem_nhdsWithin, eventually_bot⟩)
      (fun _ _ _ _ ↦ ⟨_, self_mem_nhdsWithin, eventually_bot⟩) p hpt).1
  -- The zeroth-order term and the derivatives `J'` and `G'` are continuous on `S × V`.
  obtain ⟨hGc, hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hS
    isWeight_cylindricalWeight.continuousOn isWeight_cylindricalWeight.pos
    (hJ.of_le (hle (n := 1))) (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
    hJ' hG'
  exact ⟨_, fun _ ↦ .rfl, exists_openPartialHomeomorph_setOf_ae_floerConformal_of_finite_compl
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt
    hJ.continuousOn hGc hJ'c hG'c hJC hJ' hJ'K hJ'u hG' hG'K hG'u
    (ω.differentiableAt_hamiltonianVectorField_of_contDiffOn_uncurry (hKs.of_le (hle (n := 2))))
    (ω.differentiableAt_hamiltonianVectorField_of_contDiffOn_uncurry (hKt.of_le (hle (n := 2))))
    (contDiffOn_one_of_mem_floerPairsOfPants hw).continuousOn
    (B := C * ‖((0, 1) : ℝ × ℝ)‖) (fun z hz ↦
      ((((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z).le_opNorm (0, 1)).trans
        (by gcongr; exact hC z hz)))
    (fun z hz ↦ (ω.floerOperator_eq_zero_iff J _ _ w z).2
      (isComplexLinearMap_of_mem_floerPairsOfPants hw hz)) hFred hsurj hn⟩

/-- **The moduli space of Floer pairs of pants is locally Euclidean at a regular element.** Let `K`
be equal to `H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let
the perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` tamed by
`ω` for `x` in the compact set `B`. Suppose that beyond `T₀` the structures `J(z, x)` read in the
positive end chart `φ'_r` of every end are `J_r(t, x)`, that the suspended Hamiltonian vector field
of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so
that its evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is
nondegenerate. Suppose moreover that `J` is bounded on all of `S × V`, and that its derivative `J'`
in the target point and the derivative `G'` of the zeroth-order term in the orthonormal frame are
bounded on `S × V` and uniformly equicontinuous in the target point, uniformly over `S`.

Let `w` be a finite-energy Floer pair of pants in `B` whose loops converge uniformly to `y_r` along
every end `r`, and suppose that the closure of its image lies in the interior of `B`, and that, for
some `2 < p < ∞`, its linearized operator `D_w : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` is Fredholm and
onto, of index `n`. Then a neighbourhood of `w` in the moduli space
`TauCeti.SymplecticForm.floerPairOfPantsSpace` is homeomorphic to an open subset of `ℝⁿ`. -/
theorem exists_openPartialHomeomorph_floerPairOfPantsSpace
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG : ℝ≥0}
    (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
    (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
    (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
    (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
    {y : Puncture → ℝ → V} (f : ω.floerPairOfPantsSpace K J H B y)
    (hf : closure (range f.val) ⊆ interior B) {w : ℝ × ℝ → V} (hfw : ∀ z, f.val z = w z)
    (hFred : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm)
    (hsurj : Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w))
    {n : ℕ} (hn : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).index = n) :
    ∃ φ : OpenPartialHomeomorph (ω.floerPairOfPantsSpace K J H B y) (EuclideanSpace ℝ (Fin n)),
      f ∈ φ.source := by
  have hρ := hasBoundedGeometry_cylindricalWeight
  obtain ⟨⟨E, hw⟩, hwy⟩ := (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hfw).1 f.property
  obtain ⟨Ψ, hΨ, hev, hrange⟩ := exists_isEmbedding_floerPairOfPantsSpace hKH hH hB hJt hJeq hL hnd
    hKs hKt hJ hp hpt ⟨E, hw⟩ hwy
  obtain ⟨Z, hZ, φ, h0, hφ⟩ :=
    exists_openPartialHomeomorph_setOf_ae_floerConformal_of_mem_floerPairsOfPants hKH hH hB hJt hJeq
      hL hnd hKs hKt hJ hp hpt hJC hJ' hJ'K hJ'u hG' hG'K hG'u hw hFred hsurj hn
  rw [Set.ext_iff] at hrange
  -- `w` itself is the zero solution.
  have hf0 : Ψ f = 0 := by
    obtain ⟨g, hg⟩ := (hrange 0).2 ⟨fun z hz ↦ by
      simpa [hfw ⟨z, hz⟩] using apply_mem_of_mem_floerPairOfPantsSpace f.property ⟨z, hz⟩,
        (hZ 0).1 h0⟩
    rw [← hg, show f = g from Subtype.ext (ContinuousMap.ext fun z ↦ ?_)]
    have h := hev g z
    rw [hg, map_zero, FunLike.coe_zero, Pi.zero_apply, eq_comm, sub_eq_zero] at h
    rw [h, hfw]
  -- The solutions `w + ξ` with `ξ` uniformly small take values in `B`.
  obtain ⟨δ, hδ, hδB⟩ := (hB.of_isClosed_subset isClosed_closure
    (hf.trans interior_subset)).exists_thickening_subset_open isOpen_interior hf
  have hB' (x : W1p V thricePuncturedSphereReal cylindricalWeight p)
      (hx : ‖continuousValue p hρ x‖ < δ) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      w z + continuousValue p hρ x z ∈ B := by
    refine interior_subset (hδB (Metric.mem_thickening_iff.2 ⟨w z, subset_closure
      ⟨⟨z, hz⟩, hfw ⟨z, hz⟩⟩, ?_⟩))
    simpa using ((continuousValue p hρ x).norm_coe_le_norm z).trans_lt hx
  -- So `u ↦ u - w` is an embedding into the set of weak solutions, onto a neighbourhood of zero.
  have hΨZ (g) : Ψ g ∈ Z := (hZ _).2 ((hrange _).1 (mem_range_self g)).2
  have hnhds : range (codRestrict Ψ Z hΨZ) ∈ 𝓝 (codRestrict Ψ Z hΨZ f) := by
    have hc : Continuous fun x : Z ↦ ‖continuousValue p hρ x.val‖ :=
      ((continuousValue p hρ).continuous.comp continuous_subtypeVal).norm
    filter_upwards [hc.continuousAt.eventually_lt_const (u := δ) (by simpa [hf0] using hδ)]
      with x hx
    obtain ⟨g, hg⟩ := (hrange x.val).2 ⟨hB' _ hx, (hZ _).1 x.property⟩
    exact ⟨g, Subtype.ext hg⟩
  have hfφ : codRestrict Ψ Z hΨZ f ∈ φ.source := by
    rwa [show codRestrict Ψ Z hΨZ f = ⟨0, h0⟩ from Subtype.ext hf0]
  obtain ⟨ψ, hψ, -⟩ :=
    (hΨ.codRestrict Z hΨZ).exists_openPartialHomeomorph_of_range_mem_nhds hnhds φ hfφ
  exact ⟨ψ.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph, hψ⟩

/-- **A regular moduli space of Floer pairs of pants is a manifold.** For data as in
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPairOfPantsSpace`, suppose that the image
of every element of the moduli space `TauCeti.SymplecticForm.floerPairOfPantsSpace` of pairs of
pants in `B` with ends `y_r` has its closure in the interior of `B`, and that, for some `2 < p < ∞`
and `d`, the linearized operators `D_w : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` at all of them are Fredholm
and onto, of index `d`. Then the moduli space, which is Hausdorff and second countable
(`TauCeti.SymplecticForm.secondCountableTopology_floerPairOfPantsSpace`), is a topological manifold
modelled on `ℝ^d`. -/
theorem nonempty_chartedSpace_floerPairOfPantsSpace
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG : ℝ≥0}
    (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
    (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
    (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
    (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
    {y : Puncture → ℝ → V}
    (hconf : ∀ f ∈ ω.floerPairOfPantsSpace K J H B y, closure (range f) ⊆ interior B) {d : ℕ}
    (hreg : ∀ w : ℝ × ℝ → V, (∃ E, w ∈ ω.floerPairsOfPants K J H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) →
      (∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm ∧
      Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w) ∧
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).index = d) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (ω.floerPairOfPantsSpace K J H B y)) := by
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun f ↦ ?_
  obtain ⟨w, hfw, hw, hwy⟩ := mem_floerPairOfPantsSpace.1 f.property
  obtain ⟨hFred, hsurj, hd⟩ := hreg w hw hwy
  exact exists_openPartialHomeomorph_floerPairOfPantsSpace hKH hH hB hJt hJeq hL hnd hKs hKt hJ hp
    hpt hJC hJ' hJ'K hJ'u hG' hG'K hG'u f (hconf _ f.property) hfw hFred hsurj hd

end TauCeti.SymplecticForm
