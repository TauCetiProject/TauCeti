/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Index
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Catenation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.DecayingPerturbation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Family.EndStructure
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path

/-!
# The index of a pair of pants in terms of the Conley–Zehnder indices of its ends

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). Put period-one Hamiltonians
`H_q` on the three ends `q` of the pair of pants `S = ℂ ∖ {0, 1}`, and let `y_q` be nondegenerate
one-periodic orbits of the end Hamiltonians `H'_q` read in the positive end charts `φ'_q`
(`TauCeti.Floer.positiveEndHamiltonian`). This file proves that the realization
`D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator along a pair of pants `u` whose
data are, far out on the ends, a `C¹` family `J_q(t)` of structures of the end coordinate and the
pair-of-pants perturbation of `H`, and whose ends are the orbits `y_q`, is Fredholm of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`

(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`, in the
namespace `TauCeti.SymplecticForm`), for the Conley–Zehnder indices
`TauCeti.SymplecticForm.orbitConleyZehnderIndex` of the end orbits. On the output end the end
Hamiltonian `H'_∞(t, y) = -H_∞(-t, y)` is reversed, and
`TauCeti.SymplecticForm.orbitConleyZehnderIndex_positiveEndHamiltonian` reads the index of its
orbit as minus that of the orbit `t ↦ y_∞(-t)` of `H_∞`. The quadratic model ends are treated in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Index`.

**Changing one end.** The core step changes the Hamiltonian at one end `q` from `G_q` to `H_q`
(`TauCeti.SymplecticForm.exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq`).
Let `u` be a pair of pants whose ends are the orbits `x_p` of the end Hamiltonians of `G`, and `y`
an orbit of `H'_q`. The interpolating cylinder `v(s, t) = x_q(t) + β(s) (y(t) - x_q(t))`
(`TauCeti.loopInterpolation`) from `x_q` to `y` need not solve any equation: the linearized
operator `D_v` of the continuation datum from `G'_q` to `H'_q` along it is Fredholm, of index
`CZ(H'_q, y) - CZ(G'_q, x_q)`
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical`,
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`), and its
coefficients are bounded (`TauCeti.SymplecticForm.`
`exists_forall_norm_floerJetCoeff_continuationHomotopy_loopInterpolation_le`). Gluing `v` into
the end `q` of `u` along a long neck adds the indices
(`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`), and far
out on the ends the datum with a continuation neck is the pair-of-pants datum of `H`, so the index
along the glued map `w` is that of the pair-of-pants operator of `H`
(`index_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_eq_of_pairOfPants_data`).
The ends of `w` are again orbits: `y` on the end `q` and `x_p` on the others.

**The formula.** The formula is first proved for the complex structure `i` on the ends. Starting
from the quadratic model with the slopes `c_q = -π`, along the constant map `0`, whose operator is
bijective
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`) and
whose end orbits have Conley–Zehnder indices `n`, `n` and `-n`, the Hamiltonians are changed end
by end. This gives a map `w` with the ends `y_q` along which the index is the formula.

**Asymptotic ends.** A Floer pair of pants converges to its orbits only asymptotically. Let `u` be
`C¹` on `S`, solve the Floer equation far out on the ends, and have loops `u ∘ φ'_q` converging
uniformly to the orbits `y_q`, with slice defects tending uniformly to zero. Then `D_u` is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_pairOfPants`) with the same index
(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto`,
in the namespace `TauCeti.SymplecticForm`). After changing the data over the core to the
pair-of-pants datum of `H` with the structure `i`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`), compare `u`
with the map `w` of the formula, whose ends are exactly the orbits beyond a height. Far out on each
end the coefficient fields of both operators are close to the end model at `y_q`
(`eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt`, in the namespace
`TauCeti.SymplecticForm`), so they come together off compact subsets of `S`, and `D_u - D_w` is a
compact operator
(`TauCeti.SymplecticForm.isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero`).
Hence `D_u` has the index of `D_w`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_tendsto_zero`). A map whose
ends are exactly the orbits beyond a height is a special case. So are Floer pairs of pants, which at
nondegenerate ends converge in `C¹` at an exponential rate (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical` and
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp`).

**Other structures on the ends.** On the ends the structures may be any `C¹` family `J_q(t)`,
provided that the structures `J` tame `ω` and are compatible with `ω` along `u`. They are joined
to `i` by the path of structures whose Cayley coordinates run along a segment
(`TauCeti.Floer.pathAlmostComplex`), which stays compatible with `ω` along `u`, and along such a
path of end structures the Fredholm property and the index are constant
(`isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family`, in the namespace
`TauCeti.SymplecticForm`).

For ends converging to the orbits only asymptotically, the structures on the ends are `i` here.
For ends converging exponentially and compatible structures on the ends, the index is computed in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.EndStructure`.

## Main results

* `TauCeti.SymplecticForm.exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq`:
  changing the Hamiltonian at one end changes the index by a difference of Conley–Zehnder indices.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`, in the
  namespace `TauCeti.SymplecticForm`: the index formula.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto`
  (in the namespace `TauCeti.SymplecticForm`): the index formula for pairs of pants whose ends
  converge to the orbits.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp`,
  in the namespace `TauCeti.SymplecticForm`: the index formula for ends converging exponentially
  to the orbits.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator and the gluing of cylinders into its
  ends.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology Manifold NNReal ENNReal

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

/-! ### Changing the Hamiltonian at one end -/

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

/-- **The ends of a map whose ends are orbits.** Let `(K_s, K_t)` be the pair-of-pants
perturbation of `H` beyond the height `T ≥ 2` of every end, and let `u` be `C¹` on `S` with
`u ∘ φ'_q` a one-periodic orbit `x_q` of the end Hamiltonian `H'_q` beyond `T`. Then, with the
complex structure `i` on the ends, `u` solves the Floer equation beyond `T + 1`, and its loops
converge to the orbits with slice defects tending to zero: the end hypotheses of the Fredholm
theory of the pair-of-pants operator. -/
private theorem pairOfPants_end_of_comp_positiveEndChart_eq {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {Ks Kt : ℝ × ℝ → F → ℝ} {T : ℝ} (hT : 2 ≤ T)
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hux : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2) :
    (∀ q, ∀ z ∈ thricePuncturedSphereReal, T + 1 ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) :=
  isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq hH hHs hx
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) hT (fun _ _ _ ↦ rfl) hK
    (fun z hz ↦ (hu.differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hux

/-- **The pair-of-pants operator along a map converging to orbits.** For period-one, jointly `C³`
Hamiltonians `H` whose end Hamiltonians have globally Lipschitz vector fields, and a map `u`, `C¹`
on `S`, that solves the Floer equation of the pair-of-pants datum of `H` with the structure `i`
beyond a height `T` of every end and converges there to nondegenerate one-periodic orbits `x_q` of
`H'_q`, with slice defects tending to zero, the realization of the linearized Floer operator of
this datum along `u` is Fredholm, and its coefficients are essentially bounded. -/
private theorem isFredholm_and_memLp_of_pairOfPants_end {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (x q 0))
    {u : ℝ × ℝ → F} (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z) {T : ℝ}
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u z :
            ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).IsFredholm ∧
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u) ∞
      (volume.restrict thricePuncturedSphereReal) := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  exact ⟨isFredholm_floerConformalSobolevOperator_pairOfPants _ imInnerSymplecticForm_apply hH
    hHs hX hx hxp hnd (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := T)
    (fun _ ↦ contDiff_const) (fun _ _ ↦ hi) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) I) hu
    (fun _ _ ↦ hi) hF hux hδ,
    memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn _ hH hHs₂
    (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := T)
    (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) I) hu hF hux hδ⟩

/-- **The pair-of-pants operator along a map whose ends are orbits.** For period-one, jointly `C³`
Hamiltonians `H` whose end Hamiltonians have globally Lipschitz vector fields, and a map `u`, `C¹`
on `S`, with `u ∘ φ'_q` a nondegenerate one-periodic orbit `x_q` of `H'_q` beyond a height `T ≥ 2`
of every end, the realization of the linearized Floer operator of the pair-of-pants datum of `H`
with the structure `i` along `u` is Fredholm, and its coefficients are essentially bounded. -/
private theorem isFredholm_and_memLp_of_comp_positiveEndChart_eq {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (x q 0))
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) {T : ℝ} (hT : 2 ≤ T)
    (hux : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).IsFredholm ∧
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u) ∞
      (volume.restrict thricePuncturedSphereReal) := by
  obtain ⟨hF, hux', hδ⟩ := pairOfPants_end_of_comp_positiveEndChart_eq hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hx hT (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hu hux
  exact isFredholm_and_memLp_of_pairOfPants_end hH hHs hX hx hxp hnd
    (fun z hz ↦ hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hF hux' hδ

/-- **The end data after changing one end.** If `G` and `H` agree off the end `q`, the orbits
`x_p` of the end Hamiltonians `G'_p`, with `x_q` replaced by an orbit `y` of `H'_q`, are orbits of
the end Hamiltonians `H'_p`, nondegenerate when the `x_p` and `y` are. -/
private theorem update_endData {G H : Puncture → ℝ → F → ℝ} {q : Puncture}
    (hGH : ∀ p ≠ q, G p = H p) {ΛG ΛH : Puncture → ℝ≥0}
    (hXG : ∀ p, LipschitzWith (ΛG p) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian G p)))
    (hXH : ∀ p, LipschitzWith (ΛH p) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H p)))
    {x : Puncture → ℝ → F}
    (hx : ∀ p t, HasDerivAt (x p)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian G p t) (x p t)) t)
    (hxp : ∀ p, Periodic (x p) 1)
    (hndx : ∀ p, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian G p) (hXG p)
        0 1) (x p 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hyp : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hXH q)
        0 1) (y 0)) :
    (∀ p t, HasDerivAt (update x q y p)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H p t)
        (update x q y p t)) t) ∧
    (∀ p, Periodic (update x q y p) 1) ∧
    ∀ p, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hXH p)
        0 1) (update x q y p 0) := by
  refine ⟨fun p t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩ <;> rcases eq_or_ne p q with rfl | hpq
  · simpa using hy t
  · simpa [update_of_ne hpq, ← positiveEndHamiltonian_congr (hGH p hpq)] using hx p t
  · simpa using hyp
  · simpa [update_of_ne hpq] using hxp p
  · simpa using hndy
  · rw [update_of_ne hpq, timeDependentHamiltonianFlow_congr _
      (positiveEndHamiltonian_congr (hGH p hpq)).symm (hXH p) (hXG p)]
    exact hndx p

/-- **Continuation necks far out.** Along a map `w`, `C¹` on `S`, whose ends are nondegenerate
orbits `x_q` of the end Hamiltonians `H'_q` beyond a height `T ≥ 2`, the realization of the
linearized Floer operator of the pair-of-pants datum with continuation necks
(`TauCeti.Floer.pairOfPantsContinuationPerturbation`) from `G` to `H` with the structure `i` has
the index of the operator of the pair-of-pants datum of `H`: far out on the ends the two data
agree. -/
private theorem index_pairOfPantsContinuationPerturbation_eq_of_comp_positiveEndChart_eq
    {G H : Puncture → ℝ → F → ℝ} (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q)))
    (L : Puncture → ℝ) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (x q 0))
    {w : ℝ × ℝ → F} (hw : ContDiffOn ℝ 1 w thricePuncturedSphereReal) {T : ℝ} (hT : 2 ≤ T)
    (hwx : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → w (positiveEndChart q ζ) = x q ζ.2) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x I)
      w).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) w).index := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hT' : 2 ≤ max T (2 + ∑ r, |L r|) := hT.trans (le_max_left _ _)
  -- Beyond the height `2 + ∑_q |L_q|` the datum with continuation necks is that of `H`.
  obtain ⟨hF, hwx', hδ⟩ := pairOfPants_end_of_comp_positiveEndChart_eq hH hHs₂ hx hT'
    (fun q _ _ hz ↦ pairOfPantsContinuationPerturbation_components_eq (le_max_right _ _) q hz) hw
    (fun q ζ hζ ↦ hwx q ζ ((le_max_left _ _).trans hζ))
  exact
    index_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_eq_of_pairOfPants_data _
    imInnerSymplecticForm_apply hG hH hGs hHs L hX hx hxp hnd
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (J' := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (R₁ := max T (2 + ∑ r, |L r|) + 1) (R₁' := 0) (fun _ ↦ contDiff_const) (fun _ _ ↦ hi)
    (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz _ I)
    (fun _ _ ↦ hi.tames) (fun _ _ ↦ hi.tames)
    (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) (fun _ _ ↦ hi)
    (fun _ _ ↦ hi) hF hwx' hδ

omit [FiniteDimensional ℂ F] in
/-- **The ends of a pair of pants glued to an interpolating cylinder.** Let `u ∘ φ'_p` be the loop
`x_p` beyond the height `T > 0` of every end `p`, and glue into the end `q` of `u`, along the neck
`R ≥ T + 1`, the interpolating cylinder from `x_q` to a loop `y` of period one. Beyond the height
`2R + 1` of every end, the glued map is `y` on the end `q` and `x_p` on the other ends. -/
private theorem preglueEnd_loopInterpolation_positiveEndChart {x : Puncture → ℝ → F} {y : ℝ → F}
    {q : Puncture} (hxq : Periodic (x q) 1) (hyp : Periodic y 1) {u : ℝ × ℝ → F} {T R : ℝ}
    (hT : 0 < T) (hux : ∀ p (ζ : ℝ × ℝ), T ≤ ζ.1 → u (positiveEndChart p ζ) = x p ζ.2)
    (hR : T + 1 ≤ R) (p : Puncture) (ζ : ℝ × ℝ) (hζ : 2 * R + 1 ≤ ζ.1) :
    preglueEnd q (x q) u (loopInterpolation (x q) y) R (positiveEndChart p ζ) =
      update x q y p ζ.2 := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [preglueEnd_positiveEndChart_of_le (periodic_loopInterpolation hxq hyp) hT (hux p)
      (fun ⟨_, t⟩ hs ↦ loopInterpolation_of_nonpos _ _ hs t) hR (by linarith),
      loopInterpolation_of_one_le _ _ (by linarith), update_self]
  · rw [(preglueEnd_eventuallyEq_of_ne hpq (positiveEndChart_mem_thricePuncturedSphereReal
        (by linarith)) (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
        (by linarith)).eq_of_nhds, hux p ζ (by linarith), update_of_ne hpq]

/-- **Changing the Hamiltonian at one end of a pair of pants.** Let `F` be a finite-dimensional
complex inner product space with `ω = Im ⟪·, ·⟫`, and let `G` and `H` be period-one, jointly `C³`
Hamiltonians on the three ends of `S = ℂ ∖ {0, 1}`, with globally Lipschitz end vector fields,
which agree on every end other than `q`. Let `x_p` be nondegenerate one-periodic orbits of the end
Hamiltonians `G'_p` and `y` a nondegenerate one-periodic orbit of `H'_q`. Let `u` be `C³` on
`S` with `u ∘ φ'_p = x_p` beyond a height `T ≥ 2` of every end `p`. Then there is a map `w`, `C³`
on `S`, whose ends are the orbits `x_p` on the ends `p ≠ q` and `y` on the end `q`, along
which the realization of the linearized Floer operator of the pair-of-pants datum of `H` with the
structure `i` is Fredholm, of index

`ind D_w(H) = ind D_u(G) + CZ(H'_q, y) - CZ(G'_q, x_q)`.

The map `w` glues the interpolating cylinder from `x_q` to `y` into the end `q` of `u`, along a
long neck. -/
theorem exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq
    {G H : Puncture → ℝ → F → ℝ} {q : Puncture} (hGH : ∀ p ≠ q, G p = H p)
    (hG : ∀ p, Periodic (G p) 1) (hH : ∀ p, Periodic (H p) 1)
    (hGs : ∀ p, ContDiff ℝ 3 (uncurry (G p))) (hHs : ∀ p, ContDiff ℝ 3 (uncurry (H p)))
    {ΛG ΛH : Puncture → ℝ≥0}
    (hXG : ∀ p, LipschitzWith (ΛG p) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian G p)))
    (hXH : ∀ p, LipschitzWith (ΛH p) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H p)))
    {x : Puncture → ℝ → F}
    (hx : ∀ p t, HasDerivAt (x p)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian G p t) (x p t)) t)
    (hxp : ∀ p, Periodic (x p) 1)
    (hndx : ∀ p, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian G p) (hXG p)
        0 1) (x p 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hyp : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hXH q)
        0 1) (y 0))
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal) {T : ℝ} (hT : 2 ≤ T)
    (hux : ∀ p (ζ : ℝ × ℝ), T ≤ ζ.1 → u (positiveEndChart p ζ) = x p ζ.2) :
    ∃ w : ℝ × ℝ → F, ContDiffOn ℝ 3 w thricePuncturedSphereReal ∧ ∃ T' ≥ T,
      (∀ p (ζ : ℝ × ℝ), T' ≤ ζ.1 → w (positiveEndChart p ζ) = update x q y p ζ.2) ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) w).IsFredholm ∧
      (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) w).index : ℝ) =
        ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight
          (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x I) u).index +
        ((imInnerSymplecticForm F).orbitConleyZehnderIndex
            (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
            (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) -
          (imInnerSymplecticForm F).orbitConleyZehnderIndex
            (contDiff_uncurry_positiveEndHamiltonian ((hGs q).of_le (by norm_num)))
            (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt)) := by
  have hGs₂ (p : Puncture) : ContDiff ℝ 2 (uncurry (G p)) := (hGs p).of_le (by norm_num)
  have hHs₂ (p : Puncture) : ContDiff ℝ 2 (uncurry (H p)) := (hHs p).of_le (by norm_num)
  have hG' := contDiff_uncurry_positiveEndHamiltonian (hGs q)
  have hH' := contDiff_uncurry_positiveEndHamiltonian (hHs q)
  have hG'₂ := contDiff_uncurry_positiveEndHamiltonian (hGs₂ q)
  have hH'₂ := contDiff_uncurry_positiveEndHamiltonian (hHs₂ q)
  have hGq := periodic_positiveEndHamiltonian (hG q)
  have hHq := periodic_positiveEndHamiltonian (hH q)
  -- Along the interpolating cylinder `v`, `D_v` is Fredholm of index `CZ(y) - CZ(x_q)`.
  have hxq : ContDiff ℝ 3 (x q) :=
    contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) hG' (hx q)
  have hyc : ContDiff ℝ 3 y := contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) hH' hy
  have hv : ContDiff ℝ 3 (loopInterpolation (x q) y) := contDiff_loopInterpolation hxq hyc
  have hvp := periodic_loopInterpolation (hxp q) hyp
  have hcylv := isCylindricalNearEnds_continuationHomotopy_ofComplexModule hG'₂ hH'₂
    (loopInterpolation (x q) y)
  obtain ⟨⟨hvxm, hδm⟩, ⟨hvxp, hδp⟩⟩ := tendstoUniformlyOn_loopInterpolation (hx q) hy
  have hDv := (imInnerSymplecticForm F).isFredholm_floerSobolevOperator_of_cylindrical
    imInnerSymplecticForm_apply hcylv hv.continuous (hXG q) hG' hGq (hx q) (hxp q) (hndx q) hvxm
    (hXH q) hH' hHq hy hyp hndy hvxp le_rfl ENNReal.ofNat_ne_top
  have hindv := index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub _
    imInnerSymplecticForm_apply hcylv contDiff_const contDiff_const
    (contDiff_uncurry_continuationHomotopy hG'₂ hH'₂) (fun _ _ ↦ imInnerSymplecticForm_compatible)
    (hv.of_le (by norm_num)) (hXG q) hG' hGq (hx q) (hxp q) (hndx q) hvxm hδm (hXH q) hH' hHq hy
    hyp hndy hvxp hδp
  obtain ⟨Bv, hvB⟩ := exists_forall_norm_floerJetCoeff_continuationHomotopy_loopInterpolation_le
    _ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap hGq hHq hG'₂
    hH'₂ (hxq.of_le (by norm_num)) (hyc.of_le (by norm_num)) (hxp q) hyp
  -- Glue `v` into the end `q` of `u` along a long neck, which adds the indices.
  obtain ⟨hDu, hM⟩ := isFredholm_and_memLp_of_comp_positiveEndChart_eq hG hGs hXG hx hxp hndx
    (hu.of_le (by norm_num)) hT hux
  obtain ⟨R, ⟨-, hindw⟩, hR⟩ :=
    ((eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation _
      (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (Jq := fun _ ↦ AlmostComplexStructure.ofComplexModule F) hG hH hGs₂ hHs₂ hGH
      (fun _ _ _ ↦ contDiffAt_const) contDiff_const hT (fun _ _ ↦ rfl) (hu.of_le (by norm_num))
      (hux q) (hv.of_le (by norm_num)) hvp (fun ⟨_, t⟩ hs ↦ loopInterpolation_of_nonpos _ _ hs t)
      hvB hM hDu hDv).and
      (eventually_ge_atTop (T + 1))).exists
  -- The glued map `w` is `x_p` on the ends `p ≠ q` and `y` on the end `q` beyond `2R + 1`.
  have hwx := preglueEnd_loopInterpolation_positiveEndChart (hxp q) hyp (by linarith) hux hR
  have hw : ContDiffOn ℝ 3 (preglueEnd q (x q) u (loopInterpolation (x q) y) R)
      thricePuncturedSphereReal := contDiffOn_preglueEnd hxq (hxp q) hu hv hvp (by linarith)
  -- Far out on the ends of `w` the datum with continuation necks is the pair-of-pants datum of
  -- `H`, along the orbits of its end Hamiltonians.
  obtain ⟨hx', hxp', hnd'⟩ := update_endData hGH hXG hXH hx hxp hndx hy hyp hndy
  refine ⟨_, hw, 2 * R + 1, by linarith, hwx, (isFredholm_and_memLp_of_comp_positiveEndChart_eq hH
    hHs hXH hx' hxp' hnd' (hw.of_le (by norm_num)) (by linarith) hwx).1, ?_⟩
  rw [← index_pairOfPantsContinuationPerturbation_eq_of_comp_positiveEndChart_eq hG hH hGs₂ hHs
    _ hXH hx' hxp' hnd' (hw.of_le (by norm_num)) (by linarith) hwx, hindw, Int.cast_add, hindv]

/-! ### The index formula -/

/-- **The end data of Hamiltonians chosen end by end.** Let `H` be end data with nondegenerate
orbits `y_q`, and take on the ends in `s` the Hamiltonians `H_q` with the orbits `y_q`, and on the
other ends the quadratic Hamiltonians `(c_q / 2) ‖y‖²`, `c_q ∉ 2πℤ`, with the constant orbits `0`.
These are again end data with nondegenerate orbits. -/
private theorem piecewise_endData {c : Puncture → ℝ} (hc' : ∀ q (k : ℤ), c q ≠ 2 * π * k)
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    (s : Finset Puncture) :
    (∀ p, Periodic (s.piecewise H (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) p) 1) ∧
    (∀ p, ContDiff ℝ 3 (uncurry (s.piecewise H (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) p))) ∧
    ∃ hXs : ∀ p, LipschitzWith (s.piecewise Λ (fun q ↦ 2 * ‖q.endSign * c q / 2‖₊) p)
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
        (positiveEndHamiltonian (s.piecewise H (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)) p)),
    (∀ p t, HasDerivAt (s.piecewise y (fun _ _ ↦ 0) p)
      ((imInnerSymplecticForm F).hamiltonianVectorField
        (positiveEndHamiltonian (s.piecewise H (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)) p t)
        (s.piecewise y (fun _ _ ↦ 0) p t)) t) ∧
    (∀ p, Periodic (s.piecewise y (fun _ _ ↦ 0) p) 1) ∧
    ∀ p, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow
        (positiveEndHamiltonian (s.piecewise H (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)) p) (hXs p) 0 1)
      (s.piecewise y (fun _ _ ↦ 0) p 0) := by
  have hXs (p : Puncture) : LipschitzWith (s.piecewise Λ (fun q ↦ 2 * ‖q.endSign * c q / 2‖₊) p)
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
        (positiveEndHamiltonian (s.piecewise H (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)) p)) := by
    rw [positiveEndHamiltonian_piecewise]
    by_cases hp : p ∈ s
    · simpa only [Finset.piecewise_eq_of_mem _ _ _ hp] using hX p
    · simpa only [Finset.piecewise_eq_of_notMem _ _ _ hp] using
        lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian_div_two_mul_norm_sq
          c p
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, hXs, fun p t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩ <;>
    by_cases hp : p ∈ s
  · simpa only [Finset.piecewise_eq_of_mem _ _ _ hp] using hH p
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hp]
    exact fun _ ↦ rfl
  · simpa only [Finset.piecewise_eq_of_mem _ _ _ hp] using hHs p
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hp]
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  · simpa only [positiveEndHamiltonian_piecewise, Finset.piecewise_eq_of_mem _ _ _ hp] using
      hy p t
  · simpa only [positiveEndHamiltonian_piecewise, Finset.piecewise_eq_of_notMem _ _ _ hp] using
      hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq c p t
  · simpa only [Finset.piecewise_eq_of_mem _ _ _ hp] using hyp p
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hp]
    exact fun _ ↦ rfl
  · rw [timeDependentHamiltonianFlow_congr _
      ((positiveEndHamiltonian_piecewise _ _ _ _).trans (Finset.piecewise_eq_of_mem _ _ _ hp))
      (hXs p) (hX p), Finset.piecewise_eq_of_mem _ _ _ hp]
    exact hnd p
  · rw [timeDependentHamiltonianFlow_congr _
      ((positiveEndHamiltonian_piecewise _ _ _ _).trans (Finset.piecewise_eq_of_notMem _ _ _ hp))
      (hXs p)
      (lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian_div_two_mul_norm_sq
        c p), Finset.piecewise_eq_of_notMem _ _ _ hp]
    exact isNondegenerateFixedPt_zero_positiveEndHamiltonian_div_two_mul_norm_sq hc' p

/-- **Changing the Hamiltonians end by end.** Starting from the quadratic model, with slopes
`c_q ∈ (-2π, 0)`, along the constant map `0`, change the Hamiltonians on the ends in `s` to `H_q`.
There is a map `w`, `C³` on `S`, whose ends are the orbits `y_q` on the ends in `s` and `0` on the
other ends, along which the realization of the linearized Floer operator of the new
Hamiltonians with the structure `i` is Fredholm, of index `∑_{q ∈ s} (CZ(H'_q, y_q) - ±n)`, where
`±n` is the Conley–Zehnder index of the model orbit at `q`. -/
private theorem exists_isFredholm_and_index_piecewise {c : Puncture → ℝ}
    (hc₀ : ∀ q, -(2 * π) < c q) (hc : ∀ q, c q < 0) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    (s : Finset Puncture) :
    ∃ w : ℝ × ℝ → F, ContDiffOn ℝ 3 w thricePuncturedSphereReal ∧ ∃ T ≥ 2,
      (∀ p (ζ : ℝ × ℝ), T ≤ ζ.1 →
        w (positiveEndChart p ζ) = s.piecewise y (fun _ _ ↦ 0) p ζ.2) ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation (s.piecewise H fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (s.piecewise H fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x I) w).IsFredholm ∧
      (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation (s.piecewise H fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (s.piecewise H fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x I) w).index : ℝ) =
        ∑ q ∈ s, ((imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
          q.endSign * Module.finrank ℂ F) := by
  have hc' (q : Puncture) (k : ℤ) : c q ≠ 2 * π * k :=
    ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1) ⟨by simpa using hc₀ q, by simpa using hc q⟩ k
  induction s using Finset.induction_on with
  | empty =>
    -- The quadratic model along the constant map `0`.
    refine ⟨fun _ ↦ 0, contDiffOn_const, 2, le_rfl, fun p ζ _ ↦ by simp, ?_, ?_⟩
    · simpa using isFredholm_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
        (F := F) hc'
    · simpa using index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
        (F := F) hc₀ hc
  | insert q s hq ih =>
    obtain ⟨u, hu, T, hT, hux, -, hind⟩ := ih
    obtain ⟨hGp, hGs, hXG, hxG, hxGp, hndG⟩ := piecewise_endData hc' hH hHs hX hy hyp hnd s
    obtain ⟨hHp, hHs', hXH, -, -, -⟩ := piecewise_endData hc' hH hHs hX hy hyp hnd (insert q s)
    have hGH (p : Puncture) (hpq : p ≠ q) :
        s.piecewise H (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) p =
          (insert q s).piecewise H (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) p :=
      by simp [hpq]
    have hHq : positiveEndHamiltonian
        ((insert q s).piecewise H fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q =
        positiveEndHamiltonian H q :=
      (positiveEndHamiltonian_piecewise _ _ _ _).trans
        (Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self q s))
    have hGq : positiveEndHamiltonian (s.piecewise H fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q =
        positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q :=
      (positiveEndHamiltonian_piecewise _ _ _ _).trans (Finset.piecewise_eq_of_notMem _ _ _ hq)
    obtain ⟨w, hw, T', hT', hwx, hFw, hindw⟩ :=
      exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq hGH hGp hHp hGs hHs' hXG
        hXH hxG hxGp hndG (y := y q) (by rw [hHq]; exact hy q) (hyp q)
        (by rw [timeDependentHamiltonianFlow_congr _ hHq (hXH q) (hX q)]; exact hnd q) hu hT hux
    refine ⟨w, hw, T', hT.trans hT', fun p ζ hζ ↦ by rw [Finset.piecewise_insert]; exact hwx p ζ hζ,
      hFw, ?_⟩
    rw [hindw, hind, Finset.sum_insert hq,
      orbitConleyZehnderIndex_congr _ _ _
        (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
        (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) hHq rfl,
      orbitConleyZehnderIndex_congr _ _ _
        (contDiff_uncurry_positiveEndHamiltonian (H := fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2)
          (q := q) (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)))
        continuous_const hGq
        (Finset.piecewise_eq_of_notMem _ _ _ hq),
      orbitConleyZehnderIndex_zero_positiveEndHamiltonian_div_two_mul_norm_sq_of_mem_Ioo
        ⟨hc₀ q, hc q⟩]
    ring

/-- **Changing the data far from the ends.** Let `u` be `C¹` on `S`, solve the Floer equation of
the pair-of-pants datum of `H` with the structure `i` beyond a height `T` of every end, and converge
there to nondegenerate orbits `y_q` with slice defects tending to zero, and let the operator of
this datum along `u` be Fredholm. Let `(J, K_s, K_t)` be data agreeing with the structure `i` and
the pair-of-pants perturbation of `H` beyond the height `R` of every end, `ω`-tame, `C¹` along `u`
and compatible with `ω` along `u` over the core, with `(K_s, K_t)` `C²` along `u`. Then the
realization of the linearized Floer operator of `(J, K_s, K_t)` along `u` is Fredholm, with the
index of the operator of the pair-of-pants datum of `H` with the structure `i`. -/
private theorem isFredholm_and_index_eq_of_pairOfPants_end {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    {T : ℝ}
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u z :
            ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (y q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1))
    (hDi : ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).IsFredholm) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).index := by
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  -- The structure `J` is `i` on the ends, so it is compatible with `ω` along `u` on all of `S`.
  have hJc' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      (imInnerSymplecticForm F).Compatible (J z (u z)) := by
    by_cases h : ∀ q, (positiveEndCoord q z).1 < R
    · exact hJc z hz h
    · obtain ⟨q, hq⟩ := not_forall.1 h
      rw [hJr q z hz (not_lt.1 hq)]
      exact hi
  have hJeq (q : Puncture) (ζ : ℝ × ℝ) (hζ : max R 1 ≤ ζ.1) :
      J (positiveEndChart q ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F :=
    hJr q _ (positiveEndChart_mem_thricePuncturedSphereReal
      (zero_lt_one.trans_le ((le_max_right R 1).trans hζ)))
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact (le_max_left R 1).trans hζ)
  have hKH (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz (u z) v
  have hK' (q : Puncture) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : max R 1 ≤ (positiveEndCoord q z).1) := hK q z hz ((le_max_left R 1).trans hzR)
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data _ hH hHs hX hy hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J)
    (R₁ := T) (R₁' := max R 1) (fun _ _ _ ↦ rfl) hJeq (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hK'
    (fun _ _ ↦ contDiffAt_const) hJ (hKH 1) (hKH I) hKs hKt (fun _ _ ↦ hi.tames) hJt
    (fun _ _ ↦ hi) hJc' hu hF hux hδ).1 hDi,
    index_floerConformalSobolevOperator_eq_of_pairOfPants_data _ hH hHs hX hy hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J)
    (R₁ := T) (R₁' := max R 1) (fun _ _ _ ↦ rfl) hJeq (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hK'
    (fun _ _ ↦ contDiffAt_const) hJ (hKH 1) (hKH I) hKs hKt (fun _ _ ↦ hi.tames) hJt
    (fun _ _ ↦ hi) hJc' hu hF hux hδ hDi⟩

/-! ### Pairs of pants whose ends converge to the orbits -/

/-- **Along a map with asymptotic ends the coefficients approach the end models.** Let `v` be `C¹`
on `S`, solve the Floer equation of the pair-of-pants datum of `H` with the structure `i` beyond the
height `R` of every end, and have loops converging uniformly to continuous loops `y_q`, with slice
defects tending uniformly to zero. Then far out, uniformly over the three ends and the angles
`t ∈ [0, 1]`, the coefficient field of the linearized operator of this datum along `v`, read
through the jet coefficient of the transfer, is within `ε` of the end model at `y_q`. -/
private theorem eventually_forall_puncture_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {y : Puncture → ℝ → F}
    (hyc : ∀ q, Continuous (y q)) {v : ℝ × ℝ → F} {R : ℝ}
    (hv : ContDiffOn ℝ 1 v thricePuncturedSphereReal)
    (hFv : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) v z :
            ℝ × ℝ →ₗ[ℝ] F))
    (hvx : ∀ q, TendstoUniformlyOn (fun s t ↦ v (positiveEndChart q (s, t))) (y q) atTop
      (Icc 0 1))
    (hδv : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (v ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
          (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) v
          (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t ↦ fderiv ℝ ((imInnerSymplecticForm F).hamiltonianVectorField
            (positiveEndHamiltonian H q t)) (y q t)) (s, t)‖ < ε := by
  -- Beyond the height `max R 1`, the points of the end chart lie in `S` beyond the height `R`.
  have hmem (q : Puncture) (ζ : ℝ × ℝ) (hζ : max R 1 ≤ ζ.1) :
      positiveEndChart q ζ ∈ thricePuncturedSphereReal ∧
        R ≤ (positiveEndCoord q (positiveEndChart q ζ)).1 :=
    ⟨positiveEndChart_mem_thricePuncturedSphereReal
      (zero_lt_one.trans_le ((le_max_right R 1).trans hζ)),
      by rw [fst_positiveEndCoord_positiveEndChart]; exact (le_max_left R 1).trans hζ⟩
  refine eventually_all.2 fun q ↦
    eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt
    (imInnerSymplecticForm F) hH (hHs q)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (T := max R 1)
    (fun _ _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun ζ hζ ↦ (hv.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (hmem q ζ hζ).1)).differentiableAt one_ne_zero)
    (fun ζ hζ ↦ hFv q _ (hmem q ζ hζ).1 (hmem q ζ hζ).2) (β := fun _ ↦ 1)
    (fun _ _ ↦ ⟨rfl, fderiv_const_apply _⟩) (hyc q) (hvx q) (hδv q) hε

/-- **Two maps with the same asymptotic ends have close coefficients far out.** Let `u` and `w` be
`C¹` on `S`, solve the Floer equation of the pair-of-pants datum of `H` with the structure `i`
beyond the height `R` of every end, and have loops converging uniformly to the same continuous
loops `y_q`, with slice defects tending uniformly to zero. Then for every `ε > 0` the coefficient
fields of the linearized operators of this datum along `u` and along `w` are within `ε` of each
other off a compact subset of `S`: far out on each end both are close to the end model at `y_q`
(`eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt`, in the namespace
`TauCeti.SymplecticForm`), read through the jet coefficient of the transfer, which loses at most a
factor `2` (`TauCeti.ConformalBandChart.norm_le_two_mul_norm_comp_transferCoeff_one`). -/
private theorem exists_isCompact_forall_norm_floerConformalJetCoeff_sub_le
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {y : Puncture → ℝ → F}
    (hyc : ∀ q, Continuous (y q)) {u w : ℝ × ℝ → F} {R : ℝ}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ContDiffOn ℝ 1 w thricePuncturedSphereReal)
    (hFu : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u z :
            ℝ × ℝ →ₗ[ℝ] F))
    (hFw : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) w z :
            ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (y q) atTop
      (Icc 0 1))
    (hwx : ∀ q, TendstoUniformlyOn (fun s t ↦ w (positiveEndChart q (s, t))) (y q) atTop
      (Icc 0 1))
    (hδu : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1))
    (hδw : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (w ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ K ⊆ thricePuncturedSphereReal ∧ ∀ z ∈ thricePuncturedSphereReal, z ∉ K →
      ‖(imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
          (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u z -
        (imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
          (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) w z‖ ≤ ε := by
  -- Far out on every end both coefficient fields, read through the transfer, are within `ε / 4`
  -- of the end model at the orbit.
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    ((eventually_forall_puncture_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hyc
      hu hFu hux hδu (div_pos hε four_pos)).and
    (eventually_forall_puncture_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hyc
      hw hFw hwx hδw (div_pos hε four_pos)))
  -- The compact set is the truncation at the height `max S₀ 1`.
  refine ⟨Complex.equivRealProdCLM.symm ⁻¹' truncation (max S₀ 1),
    isCompact_preimage_truncation _, preimage_truncation_subset_thricePuncturedSphereReal _,
    fun z hz hzK ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzK
  -- The point `z` is `φ'_q(ζ)` for its band coordinates `ζ = (s, t)`, with `t ∈ [0, 1)`.
  have hζ₁ : (endBandCoord q z).1 = (positiveEndCoord q z).1 := by rw [endBandCoord_apply]
  set ζ := endBandCoord q z
  have hz' : positiveEndChart q ζ = z := by
    rw [← apply_positiveEndCoord_eq_apply_endBandCoord (positiveEndChart_add_one q)]
    exact positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
      (zero_lt_one.trans_le ((le_max_right S₀ 1).trans hq.le))
  have ht : ζ.2 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (endBandCoord_mem q z).2
  obtain ⟨hu', hw'⟩ := hS₀ ζ.1 (hζ₁ ▸ (le_max_left S₀ 1).trans hq.le)
  have h₁ := hu' q ζ.2 ht
  have h₂ := hw' q ζ.2 ht
  rw [Prod.mk.eta, hz'] at h₁ h₂
  -- The transfer loses at most a factor `2`, since `r √ρ ≥ 1` on the end.
  refine ((positiveEndBandChart q).norm_le_two_mul_norm_comp_transferCoeff_one
    (one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) _).trans ?_
  rw [ContinuousLinearMap.sub_comp]
  -- The triangle inequality through the end model.
  have htri (A B E : F × F × F →L[ℝ] F) (hA : ‖A - E‖ < ε / 4) (hB : ‖B - E‖ < ε / 4) :
      2 * ‖A - B‖ ≤ ε := by
    linarith [norm_sub_le_norm_sub_add_norm_sub A E B, norm_sub_rev E B]
  exact htri _ _ _ h₁ h₂

/-- **The index along a map with asymptotic ends, for the pair-of-pants datum.** Let `u` be `C¹`
on `S`, solve the Floer equation of the pair-of-pants datum of `H` with the structure `i` beyond the
height `R` of every end, and have loops converging uniformly to the nondegenerate orbits `y_q`, with
slice defects tending uniformly to zero. Then the realization of the linearized operator of this
datum along `u` is Fredholm, of index `∑ CZ(H'_q, y_q) - n`: it differs by a compact operator from
the operator along a map of the formula whose ends are exactly the orbits beyond a height. -/
private theorem isFredholm_and_index_pairOfPants_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {R : ℝ} {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hFi : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u z :
            ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (y q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hyc (q : Puncture) : Continuous (y q) :=
    continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1 u z :=
    hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  have hKH (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) v
  have hMu := memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn _ hH hHs₂
    (fun q ↦ (hyc q).continuousOn) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := R)
    (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ contDiffAt_const) (hKH 1) (hKH I) hu₁ hFi hux hδ
  -- A map `w` whose ends are the orbits beyond a height, built from the quadratic model with the
  -- slopes `-π` by changing the Hamiltonians on all three ends to `H`.
  obtain ⟨w, hw, T, hT, hwy, hFw, hindw⟩ := exists_isFredholm_and_index_piecewise
    (c := fun _ ↦ -π) (fun _ ↦ by linarith [pi_pos]) (fun _ ↦ by linarith [pi_pos]) hH hHs hX hy
    hyp hnd Finset.univ
  simp only [Finset.piecewise_univ] at hwy hFw hindw
  obtain ⟨hFw', hwy', hδw⟩ := pairOfPants_end_of_comp_positiveEndChart_eq hH hHs₂ hy hT
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (hw.of_le (by norm_num)) hwy
  have hMw := (isFredholm_and_memLp_of_comp_positiveEndChart_eq hH hHs hX hy hyp hnd
    (hw.of_le (by norm_num)) hT hwy).2
  refine ⟨isFredholm_floerConformalSobolevOperator_pairOfPants _ imInnerSymplecticForm_apply
    hH hHs hX hy hyp hnd (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := R)
    (fun _ ↦ contDiff_const) (fun _ _ ↦ hi) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ contDiffAt_const) (hKH 1) (hKH I) hu₁
    (fun _ _ ↦ hi) hFi hux hδ, ?_⟩
  -- The operators along `u` and `w` differ by a zeroth-order operator whose coefficients tend to
  -- zero along the ends, so they have the same index.
  rw [index_floerConformalSobolevOperator_eq_of_tendsto_zero _ isWeight_cylindricalWeight hMu hMw
    (fun _ _ ↦ rfl) (fun ε hε ↦
      exists_isCompact_forall_norm_floerConformalJetCoeff_sub_le hH hHs₂ hyc
        (R := max R (T + 1)) hu (hw.of_le (by norm_num))
        (fun q z hz hzR ↦ hFi q z hz ((le_max_left _ _).trans hzR))
        (fun q z hz hzR ↦ hFw' q z hz ((le_max_right _ _).trans hzR)) hux hwy' hδ hδw hε) hFw,
    hindw, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [Puncture.sum_univ]

/-- **The index of a pair of pants whose ends converge to the orbits.** Let `F` be a
finite-dimensional complex inner product space of complex dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `H_q` be period-one, jointly `C³` Hamiltonians on the three ends `q` of
the pair of pants `S = ℂ ∖ {0, 1}`, whose end Hamiltonians `H'_q`, read in the positive end charts,
have globally Lipschitz vector fields and nondegenerate one-periodic orbits `y_q`. Let
`(J, K_s, K_t)` be data on `S` that agree beyond the height `R` of every end with the
pair-of-pants data of `H`: there `J` is the complex structure `i` and `(K_s, K_t)` is the
pair-of-pants perturbation of `H`. Let `J` tame `ω`, be `C¹` along `u` and compatible with `ω`
along `u` over the core, let `u` be `C¹` on `S` and `(K_s, K_t)` be `C²` along `u`. Suppose that
`u` solves the Floer equation beyond the height `R` of every end, and that its loops `u ∘ φ'_q`
converge uniformly to `y_q`, with slice defects `∂t (u ∘ φ'_q) - X_{H'_q}(u ∘ φ'_q)` tending
uniformly to zero: `u` is a Floer pair of pants far out on the ends, asymptotic to the orbits
`y_q`. Then the realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator of
`(J, K_s, K_t)` along `u` is Fredholm, of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`.

This extends the case of the structure `i` on the ends of
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`, in the
namespace `TauCeti.SymplecticForm`, from maps whose ends are exactly the orbits beyond a height to
maps whose ends only converge to them. -/
theorem
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (y q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  -- Far out on the ends, `u` solves the Floer equation of the pair-of-pants datum of `H` with
  -- the structure `i`.
  have hFi (q : Puncture) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R ≤ (positiveEndCoord q z).1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule F)
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u z :
            ℝ × ℝ →ₗ[ℝ] F) := by
    have h := hF q z hz hzR
    rwa [hJr q z hz hzR, perturbedFDeriv_congr _ u
      (Ks' := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
      (hK q z hz hzR).1 (hK q z hz hzR).2] at h
  obtain ⟨hFred, hind⟩ :=
    isFredholm_and_index_pairOfPants_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto hH hHs hX hy
      hyp hnd hu hFi hux hδ
  -- Changing the data over the core keeps the Fredholm property and the index.
  obtain ⟨hFJ, hindJ⟩ := isFredholm_and_index_eq_of_pairOfPants_end hH hHs₂ hX hy hnd hJ hJt hJr
    hJc (fun z hz ↦ hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hKs hKt hK hFi
    hux hδ hFred
  exact ⟨hFJ, by rw [hindJ]; exact hind⟩

/-- **Exponential convergence on an end gives the end hypotheses.** If the loops of `u ∘ φ'_q`
converge to an orbit `y` of the end Hamiltonian `H'_q`, and the derivatives of `u ∘ φ'_q` to that
of the stationary cylinder over `y`, at an exponential rate on `t ∈ [0, 1]`, then the loops
converge uniformly and the slice defects of `u ∘ φ'_q` tend uniformly to zero. -/
theorem tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le_exp {H : Puncture → ℝ → F → ℝ}
    {q : Puncture} (hHs : ContDiff ℝ 2 (uncurry (H q))) {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    {u : ℝ × ℝ → F} {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - y t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y t))‖ ≤
          C * Real.exp (-(κ * s))) :
    TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) y atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1) := by
  have hc := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hU : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) y atTop (Icc 0 1) :=
    tendstoUniformlyOn_of_dist_le hc (hux.mono fun s hs t ht ↦ by
      rw [dist_eq_norm]
      exact hs t ht)
  refine ⟨hU, tendstoUniformlyOn_sliceDefect_of_fderiv
    ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
      (contDiff_uncurry_positiveEndHamiltonian hHs)).continuous hy hU
    ((tendstoUniformlyOn_of_dist_le hc (hdux.mono fun s hs t ht ↦ by
      rw [dist_eq_norm]
      exact hs t ht)).congr_right fun t _ ↦ ContinuousLinearMap.ext fun p ↦ ?_)⟩
  simp [(hy t).hasFDerivAt.fderiv]

/-- **The index of a pair of pants converging to its orbits.** Let `F` be a finite-dimensional
complex inner product space of complex dimension `n`, with the symplectic form `ω = Im ⟪·, ·⟫`,
and let `H_q` be period-one, jointly `C³` Hamiltonians on the three ends `q` of the pair of pants
`S = ℂ ∖ {0, 1}`, whose end Hamiltonians `H'_q`, read in the positive end charts, have globally
Lipschitz vector fields and nondegenerate one-periodic orbits `y_q`. Let `(J, K_s, K_t)` be data
on `S` that agree beyond the height `R` of every end with the structure `i` and the pair-of-pants
perturbation of `H`, with `J` tame, `C¹` along `u` and compatible with `ω` along `u` over the core,
and `(K_s, K_t)` `C²` along `u`. Let `u` be `C¹` on `S` and solve the Floer equation beyond the
height `R` of every end, where `u ∘ φ'_q` converges to `y_q` in `C¹` at an exponential rate:
`‖u(φ'_q(s, t)) - y_q(t)‖` and the distance from `d(u ∘ φ'_q)(s, t)` to the derivative
`(σ, τ) ↦ τ X_{H'_q(t)}(y_q(t))` of the stationary cylinder are at most `C_q e^{-κ_q s}` on
`t ∈ [0, 1]` for all large `s`. Then the realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the
linearized Floer operator of `(J, K_s, K_t)` along `u` is Fredholm, of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`.

Floer pairs of pants converge to nondegenerate orbits in this way (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical`). This is a
special case of
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto`,
in the same namespace: exponential convergence makes the loops converge uniformly, with slice
defects tending uniformly to zero. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    {C κ : Puncture → ℝ} (hκ : ∀ q, 0 < κ q)
    (hux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - y q t‖ ≤ C q * Real.exp (-(κ q * s)))
    (hdux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t)
          (y q t))‖ ≤ C q * Real.exp (-(κ q * s))) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hend (q : Puncture) :=
    tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le_exp ((hHs q).of_le (by norm_num)) (hy q)
      (hκ q) (hux q) (hdux q)
  exact
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto
        hH hHs hX hy hyp hnd hJ hJt hJr hJc hu hKs hKt hK hF (fun q ↦ (hend q).1)
      (fun q ↦ (hend q).2)

/-! ### Pairs of pants whose ends are the orbits -/

/-- **The index formula with the structure `i` on the ends.** The case of the index formula
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub` below in
which the structures on the ends are the complex structure `i`, where `J` need only be compatible
with `ω` along `u` over the core. It is a special case of the formula for ends converging to the
orbits: far out on the ends such a map solves the Floer equation, and its loops converge to the
orbits with slice defects tending to zero. -/
private theorem isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_ofComplexModule
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hur : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  -- Beyond the height `max R 2 + 1`, `u` solves the Floer equation of the pair-of-pants datum of
  -- `H` with the structure `i`, and its ends converge to the orbits.
  obtain ⟨hFi, hux, hδ⟩ := pairOfPants_end_of_comp_positiveEndChart_eq hH hHs₂ hy
    (le_max_right R 2) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hu
    (fun q ζ hζ ↦ hur q ζ ((le_max_left R 2).trans hζ))
  obtain ⟨hFred, hind⟩ :=
    isFredholm_and_index_pairOfPants_eq_sum_orbitConleyZehnderIndex_sub_of_tendsto hH hHs hX hy
      hyp hnd hu hFi hux hδ
  -- Changing the data over the core keeps the Fredholm property and the index.
  obtain ⟨hFJ, hindJ⟩ := isFredholm_and_index_eq_of_pairOfPants_end hH hHs₂ hX hy hnd hJ hJt hJr
    hJc (fun z hz ↦ hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hKs hKt hK hFi
    hux hδ hFred
  exact ⟨hFJ, by rw [hindJ]; exact hind⟩

/-- **The index of a pair of pants is given by the Conley–Zehnder indices of its ends.** Let `F`
be a finite-dimensional complex inner product space of complex dimension `n`, with the symplectic
form `ω = Im ⟪·, ·⟫`, and let `H_q` be period-one, jointly `C³` Hamiltonians on the three ends `q`
of the pair of pants `S = ℂ ∖ {0, 1}`, whose end Hamiltonians `H'_q`, read in the positive end
charts, have globally Lipschitz vector fields and nondegenerate one-periodic orbits `y_q`. Let
`(J, K_s, K_t, u)` be data on `S` that agree beyond the height `R` of every end `q` with the
pair-of-pants data of `H` along the orbits: there `J` is a `C¹` family `J_q(t)` of structures of
the end coordinate, `(K_s, K_t)` is the pair-of-pants perturbation of `H`, and `u ∘ φ'_q = y_q`.
Let `J` tame `ω`, be `C¹` along `u` and compatible with `ω` along `u`, let `u` be `C¹` on `S` and
`(K_s, K_t)` be `C²` along `u`. Then the realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the
linearized Floer operator of `(J, K_s, K_t)` along `u` is Fredholm, of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`.

The structures on the ends need not be the complex structure `i`: only their values along the
orbits enter the operator there, and the index does not depend on them. On the output end `∞` the
end Hamiltonian `H'_∞(t, x) = -H_∞(-t, x)` is reversed, and the Conley–Zehnder index of its orbit
is minus that of the orbit `y_∞(-t)` of `H_∞`
(`TauCeti.SymplecticForm.orbitConleyZehnderIndex_positiveEndHamiltonian`). Read in the own time
of each end, the index is thus `CZ(H_0, y_0) + CZ(H_1, y_1) - CZ(H_∞, t ↦ y_∞(-t)) - n`. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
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
    {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJr : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hur : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  set i := AlmostComplexStructure.ofComplexModule F
  have hi : (imInnerSymplecticForm F).Compatible i := imInnerSymplecticForm_compatible
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1 u z :=
    hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  -- The end structures are values of `J`, so they tame `ω`.
  have hJet (q : Puncture) (t : ℝ) (x : F) : (imInnerSymplecticForm F).Tames (Je q t x) := by
    rw [← hJr q (R, t) le_rfl]
    exact hJt _ x
  -- The path of structures from `i` to `J`, which along the ends runs from `i` to `J_q(t)`.
  set Jp : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F :=
    Floer.pathAlmostComplex hi (J := fun _ _ ↦ i) (J' := J) (fun _ _ ↦ hi.tames) hJt with hJp
  set Jep : ℝ → Puncture → ℝ → F → AlmostComplexStructure F := fun μ q t ↦
    Floer.pathAlmostComplex hi (J := fun (_ : ℝ) _ ↦ i) (J' := Je q) (fun _ _ ↦ hi.tames)
      (hJet q) (μ, t)
  have hJeq (μ : ℝ) (q : Puncture) (ζ : ℝ × ℝ) (hζ : R ≤ ζ.1) :
      Jp (μ, positiveEndChart q ζ) = Jep μ q ζ.2 := by
    funext x
    exact hi.eq_of_cayley_eq (Floer.tames_pathAlmostComplex hi _ x)
      (Floer.tames_pathAlmostComplex hi _ x)
      (by rw [Floer.cayley_pathAlmostComplex, Floer.cayley_pathAlmostComplex, hJr q ζ hζ])
  have hJep (q : Puncture) := Floer.contDiff_pathAlmostComplex (n := 1) hi
    (J := fun (_ : ℝ) _ ↦ i) (J' := Je q) (fun _ _ ↦ hi.tames) (hJet q) contDiff_const (hJe q)
  -- At `μ = 0` the structures are `i`, at `μ = 1` they are `J`.
  have h0 : (fun z x ↦ (Jp (0, z) x).toLinearMap.toContinuousLinearMap) =
      fun _ _ ↦ i.toLinearMap.toContinuousLinearMap := by
    funext z x
    rw [hJp, Floer.pathAlmostComplex_zero]
  have h1 : (fun z x ↦ (Jp (1, z) x).toLinearMap.toContinuousLinearMap) =
      fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap := by
    funext z x
    rw [hJp, Floer.pathAlmostComplex_one]
  obtain ⟨hFi, hindi⟩ := isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_ofComplexModule
    hH hHs hX hy hyp hnd (J := fun _ _ ↦ i) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hi.tames)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ hi) hu hur hKs hKt hK
  -- Along the path the Fredholm property and the index do not change.
  obtain ⟨hF, hind⟩ := isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family
    (imInnerSymplecticForm F) isPreconnected_univ (mem_univ 0) (mem_univ 1) hH hHs₂ hX hy hnd
    (Je := Jep) (fun μ _ q ↦ (hJep q).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
    (fun q ↦ ((hJep q).continuous.comp ((continuous_fst.prodMk continuous_snd).prodMk
      ((continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt).comp
        continuous_snd))).continuousOn)
    (J := Jp)
    (fun μ _ ↦ hJeq μ) hK
    (fun μ _ z hz ↦ Floer.contDiffAt_pathAlmostComplex hi (fun _ _ ↦ hi.tames) hJt
      (p := (μ, z)) contDiffAt_const (hJ z hz))
    hKs hKt hu₁ (fun _ _ z hz ↦ Floer.compatible_pathAlmostComplex hi hi (hJc z hz)) hur
    (by rw [h0]; exact hFi)
  rw [h1] at hF hind
  rw [h0] at hind
  exact ⟨hF, by rw [hind, hindi]⟩

end Index

end TauCeti.SymplecticForm
