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
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit

/-!
# The index of a pair of pants in terms of the Conley–Zehnder indices of its ends

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and the complex structure `i`.
Put period-one Hamiltonians `H_q` on the three ends `q` of the pair of pants `S = ℂ ∖ {0, 1}`, and
let `y_q` be nondegenerate one-periodic orbits of the end Hamiltonians `H'_q` read in the positive
end charts `φ'_q` (`TauCeti.Floer.positiveEndHamiltonian`). This file proves that the realization
`D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator along a pair of pants `u` whose
data are, far out on the ends, the complex structure `i` and the pair-of-pants perturbation of `H`,
and whose ends are the orbits `y_q`, is Fredholm of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`

(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`, in the
namespace `TauCeti.SymplecticForm`), for the Conley–Zehnder indices
`TauCeti.SymplecticForm.orbitConleyZehnderIndex` of the end orbits. On the output end the end
Hamiltonian `H'_∞(t, y) = -H_∞(-t, y)` is reversed, and
`TauCeti.SymplecticForm.orbitConleyZehnderIndex_positiveEndHamiltonian` reads the index of its
orbit as minus that of the orbit `t ↦ y_∞(-t)` of `H_∞`. Before this file the index was known only
for the quadratic model ends (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Index`).

**Changing one end.** The core step changes the Hamiltonian at one end `q` from `G_q` to `H_q`
(`TauCeti.SymplecticForm.exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq`).
Let `u` be a pair of pants whose ends are the orbits `x_p` of the end Hamiltonians of `G`, and `y`
an orbit of `H'_q`. The interpolating cylinder `v(s, t) = x_q(t) + β(s) (y(t) - x_q(t))`
(`TauCeti.loopInterpolation`) from `x_q` to `y` need not solve any equation: the linearized
operator `D_v` of the continuation datum from `G'_q` to `H'_q` along it is Fredholm, of index
`CZ(H'_q, y) - CZ(G'_q, x_q)` (`TauCeti.SymplecticForm.`
`isFredholm_and_index_floerSobolevOperator_continuationHomotopy_loopInterpolation`, from
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`), and its
coefficients are bounded (`TauCeti.SymplecticForm.`
`exists_forall_norm_floerJetCoeff_continuationHomotopy_loopInterpolation_le`). Gluing `v` into
the end `q` of `u` along a long neck adds the indices
(`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`), and far
out on the ends the datum with a continuation neck is the pair-of-pants datum of `H`, so the index
along the glued map `w` is that of the pair-of-pants operator of `H`
(`index_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_eq_of_pairOfPants_data`).
The ends of `w` are again orbits: `y` on the end `q` and `x_p` on the others.

**The formula.** Starting from the quadratic model with the slopes `c_q = -π`, along the constant
map `0`, whose operator is bijective
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`) and
whose end orbits have Conley–Zehnder indices `n`, `n` and `-n`, the Hamiltonians are changed end
by end. This gives a map `w` with the ends `y_q` along which the index is the formula. The index
along any other pair of pants with the same end data is the same, by the invariance of the index
under changes of the map
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_map`) and of the
data (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`) over a
compact core.

The ends of the pairs of pants here are exactly the orbits beyond a height, and the structures on
the ends are `i`. Floer pairs of pants converge to their orbits only asymptotically, and the
index for them, and for other compatible structures on the ends, is not treated here.

## Main results

* `TauCeti.SymplecticForm.exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq`:
  changing the Hamiltonian at one end changes the index by a difference of Conley–Zehnder indices.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`, in the
  namespace `TauCeti.SymplecticForm`: the index formula.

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

/-! ### Maps whose ends are orbits -/

section Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A one-periodic orbit is a Floer cylinder.** For a loop `x` with `x'(t) = X_{H_t}(x(t))`, the
stationary map `(s, t) ↦ x(t)` solves the Floer equation `∂s v + J (∂t v - X_{H_t}(v)) = 0` of the
cylindrical datum `H_t dt`, for every family of endomorphisms `J`. -/
theorem floerOperator_comp_snd_eq_zero (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    {H : ℝ → V → ℝ} {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (z : ℝ × ℝ) :
    ω.floerOperator J (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun ζ ↦ x ζ.2) z = 0 := by
  have hd : HasFDerivAt (fun ζ : ℝ × ℝ ↦ x ζ.2) _ z :=
    (hx z.2).hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
  simp [floerOperator_def, hd.fderiv, stdComplexLineReal, stdComplexLineImag,
    hamiltonianVectorField_const]

/-- **A pair of pants whose end is an orbit solves the Floer equation there.** Let `(J, K_s, K_t)`
be Floer data on `S = ℂ ∖ {0, 1}` which beyond the height `T ≥ 2` of the end `q` are the structures
`J_q(t)`, read in the positive end chart `φ'_q`, and the pair-of-pants perturbation of period-one
Hamiltonians `H`. If `u ∘ φ'_q` is a one-periodic orbit `x` of the end Hamiltonian `H'_q` beyond
the height `T`, then `u` solves the Floer equation at every point of `S` beyond that height where it
is differentiable. -/
theorem isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, Differentiable ℝ (H q t)) {q : Puncture}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T : ℝ}
    (hT : 2 ≤ T) (hJeq : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    {u : ℝ × ℝ → V} (hux : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (hzT : T < (positiveEndCoord q z).1)
    (hu : DifferentiableAt ℝ u z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V) := by
  set ζ := positiveEndCoord q z
  have hz' : positiveEndChart q ζ = z :=
    positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (by linarith)
  -- Near `ζ`, the end of `u` read in the end chart is the stationary cylinder over `x`.
  have heq : u ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun y ↦ (fun w : ℝ × ℝ ↦ x w.2) (y - (0, 0)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hzT] with y hy
    simp [hux y hy.le]
  have hcyl := ω.isComplexLinearMap_perturbedFDeriv_of_eventuallyEq_comp_sub Je
    (positiveEndHamiltonian H q)
    (floerOperator_comp_snd_eq_zero ω (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) hx _)
    heq
  -- The half-cylinder equation of the end is the Floer equation of the pair of pants.
  have hpants := (isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff (ω := ω)
    (K := pairOfPantsPerturbation H) (T₀ := 2)
    (fun _ _ y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw y) hH hHd
    (by linarith) (by rwa [hz'])).1 hcyl
  obtain ⟨hKs, hKt⟩ := hK z hz hzT.le
  rw [comp_apply, hz', ← hJeq ζ hzT.le, hz'] at hpants
  rwa [ω.perturbedFDeriv_congr (Ks' := fun z x ↦
    pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) (Kt' := fun z x ↦
    pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) _ hKs hKt]

/-- The smooth transition takes the same value at `s` and at the clamp of `s` to `[0, 1]`. -/
private theorem smoothTransition_max_min (s : ℝ) :
    smoothTransition (max 0 (min s 1)) = smoothTransition s := by
  rcases le_total s 0 with h | h
  · rw [smoothTransition.zero_of_nonpos h, smoothTransition.zero_of_nonpos
      (max_le le_rfl ((min_le_left _ _).trans h))]
  rcases le_total 1 s with h' | h'
  · rw [smoothTransition.one_of_one_le h', min_eq_right h', max_eq_right zero_le_one,
      smoothTransition.one_of_one_le le_rfl]
  · rw [min_eq_left h', max_eq_right h]

/-- **The continuation cylinder between two loops has bounded coefficients.** For a constant
structure `J₀`, period-one jointly `C²` Hamiltonians `H₀`, `H₁` and `C¹` loops `x₀`, `x₁` of
period one, the coefficient field on jets of the linearized Floer operator of the continuation
datum `H_{(s, t)} dt` from `H₀` to `H₁` along the interpolating cylinder from `x₀` to `x₁` is
bounded on the whole cylinder: it is continuous, of period one in `t`, and constant in `s` off
`[0, 1]`. -/
theorem exists_forall_norm_floerJetCoeff_continuationHomotopy_loopInterpolation_le
    (ω : SymplecticForm V) (J₀ : V →L[ℝ] V) {H₀ H₁ : ℝ → V → ℝ} (hH₀ : Periodic H₀ 1)
    (hH₁ : Periodic H₁ 1) (hH₀s : ContDiff ℝ 2 (uncurry H₀)) (hH₁s : ContDiff ℝ 2 (uncurry H₁))
    {x₀ x₁ : ℝ → V} (hx₀ : ContDiff ℝ 1 x₀) (hx₁ : ContDiff ℝ 1 x₁) (hx₀p : Periodic x₀ 1)
    (hx₁p : Periodic x₁ 1) :
    ∃ B, ∀ ζ, ‖ω.floerJetCoeff (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁)
      (loopInterpolation x₀ x₁) ζ‖ ≤ B := by
  have hc : Continuous (ω.floerJetCoeff (fun _ _ ↦ J₀) (fun _ _ ↦ 0)
      (continuationHomotopy H₀ H₁) (loopInterpolation x₀ x₁)) :=
    ω.continuous_floerJetCoeff (fun _ ↦ contDiffAt_const) (fun _ ↦ contDiffAt_const)
      (fun _ ↦ (contDiff_uncurry_continuationHomotopy hH₀s hH₁s).contDiffAt)
      (contDiff_loopInterpolation hx₀ hx₁)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, fun ⟨s, t⟩ ↦ ?_⟩
  -- The coefficient at `(s, t)` is the one at the clamp of `s` and the fractional part of `t`.
  have hper {f : ℝ → V → ℝ} (hf : Periodic f 1) : f (Int.fract t) = f t := by
    have h := hf.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one, Int.self_sub_floor] at h
  have hperx {x : ℝ → V} (hx : Periodic x 1) : x (Int.fract t) = x t := by
    have h := hx.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one, Int.self_sub_floor] at h
  have heq := ω.floerJetCoeff_const_congr J₀ (z := (s, t)) (z' := (max 0 (min s 1), Int.fract t))
    (Ks := fun _ _ ↦ 0) (Ks' := fun _ _ ↦ 0) (Kt := continuationHomotopy H₀ H₁)
    (Kt' := continuationHomotopy H₀ H₁) (u := loopInterpolation x₀ x₁)
    (u' := loopInterpolation x₀ x₁) rfl
    (funext fun y ↦ by
      simp only [continuationHomotopy_def, smoothTransition_max_min, hper hH₀, hper hH₁])
    (by simp only [loopInterpolation_apply, smoothSegmentPath_def, smoothTransition_max_min,
      hperx hx₀p, hperx hx₁p])
  rw [heq]
  exact hB _ ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩

omit [FiniteDimensional ℝ V] in
/-- A map of `ℝ × ℝ` which beyond the height `T` is the stationary cylinder over a solution `x`
of `x' = X(t, x)` has loops converging uniformly to `x`, with slice defects tending uniformly to
zero, as `s → ∞`. -/
private theorem tendstoUniformlyOn_and_sliceDefect_of_forall_le_eq {X : ℝ → V → V} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t (x t)) t) {u : ℝ × ℝ → V} {T : ℝ}
    (hu : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → u ζ = x ζ.2) :
    TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 atTop (Icc 0 1) := by
  have h := tendstoUniformly_and_sliceDefect_of_eventuallyEq (u := u) hx
    ((eventually_gt_atTop T).mono fun s hs t ↦ by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show T < (s, t).1 from hs)] with w hw
      exact hu w hw.le)
  exact ⟨h.1.tendstoUniformlyOn, h.2.tendstoUniformlyOn⟩

/-- The time-dependent Hamiltonian flow only depends on the Hamiltonian, not on the Lipschitz bound
used to construct it. -/
private theorem timeDependentHamiltonianFlow_eq_of_eq (ω : SymplecticForm V) {A B : ℝ → V → ℝ}
    (e : A = B) {K K' : ℝ≥0} (hA : LipschitzWith K (ω.timeDependentHamiltonianSuspension A))
    (hB : LipschitzWith K' (ω.timeDependentHamiltonianSuspension B)) :
    ω.timeDependentHamiltonianFlow A hA = ω.timeDependentHamiltonianFlow B hB := by
  subst e
  exact ω.timeDependentHamiltonianFlow_congr A hA hB

end Orbit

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
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) := by
  have hHd : ∀ q t, Differentiable ℝ (H q t) := fun q t ↦
    ((hHs q).differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  refine ⟨fun q z hz hzT ↦ ?_, fun q ↦ (tendstoUniformlyOn_and_sliceDefect_of_forall_le_eq
    (hx q) (u := u ∘ positiveEndChart q) (hux q)).1, fun q ↦
    (tendstoUniformlyOn_and_sliceDefect_of_forall_le_eq (hx q) (hux q)).2⟩
  exact (imInnerSymplecticForm F).isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) hH hHd hT (fun _ _ ↦ rfl)
    (hK q) (hx q) (hux q) hz (by linarith)
    ((hu.differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz))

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
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  obtain ⟨hF, hux', hδ⟩ := pairOfPants_end_of_comp_positiveEndChart_eq hH hHs₂ hx hT
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hu hux
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1 u z :=
    hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  exact ⟨isFredholm_floerConformalSobolevOperator_pairOfPants _ imInnerSymplecticForm_apply hH
    hHs hX hx hxp hnd (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := T + 1)
    (fun _ ↦ contDiff_const) (fun _ _ ↦ hi) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) I) hu₁
    (fun _ _ ↦ hi) hF hux' hδ,
    memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn _ hH hHs₂
    (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := T + 1)
    (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) I) hu₁ hF hux' hδ⟩

/-- **The continuation operator along the interpolating cylinder.** Let `F` be a
finite-dimensional complex inner product space with `ω = Im ⟪·, ·⟫`, let `H₋`, `H₊` be period-one,
jointly `C³` Hamiltonians with globally Lipschitz vector fields, and `x₋`, `x₊` nondegenerate
one-periodic orbits of them. The realization `W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the
linearized Floer operator of the continuation datum `H_{(s, t)} dt` from `H₋` to `H₊`, with the
structure `i`, along the interpolating cylinder `x₋(t) + β(s) (x₊(t) - x₋(t))` is Fredholm, of
index `CZ(H₊, x₊) - CZ(H₋, x₋)`. The cylinder need not solve the Floer equation. -/
theorem isFredholm_and_index_floerSobolevOperator_continuationHomotopy_loopInterpolation
    {Hm Hp : ℝ → F → ℝ} {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm ((imInnerSymplecticForm F).hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hXp : LipschitzWith Kp ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp ((imInnerSymplecticForm F).hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0)) :
    ((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) (loopInterpolation xm xp)).IsFredholm ∧
    (((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) (loopInterpolation xm xp)).index : ℝ) =
      (imInnerSymplecticForm F).orbitConleyZehnderIndex (hHp.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (hHm.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) := by
  have hHm₂ : ContDiff ℝ 2 (uncurry Hm) := hHm.of_le (by norm_num)
  have hHp₂ : ContDiff ℝ 2 (uncurry Hp) := hHp.of_le (by norm_num)
  have hcyl := isCylindricalNearEnds_continuationHomotopy_ofComplexModule hHm₂ hHp₂
    (loopInterpolation xm xp)
  have hv := contDiff_loopInterpolation
    (contDiff_one_of_hasDerivAt_hamiltonianVectorField _ (hHm₂.of_le one_le_two) hxm)
    (contDiff_one_of_hasDerivAt_hamiltonianVectorField _ (hHp₂.of_le one_le_two) hxp)
  obtain ⟨⟨hvxm, hδm⟩, ⟨hvxp, hδp⟩⟩ := tendstoUniformlyOn_loopInterpolation hxm hxp
  exact ⟨isFredholm_floerSobolevOperator_of_cylindrical _ imInnerSymplecticForm_apply hcyl
    hv.continuous hXm hHm hHmper hxm hxmper hndm hvxm hXp hHp hHpper hxp hxpper hndp hvxp
    (p := 2) le_rfl ENNReal.ofNat_ne_top,
    index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub _ imInnerSymplecticForm_apply hcyl
    contDiff_const contDiff_const (contDiff_uncurry_continuationHomotopy hHm₂ hHp₂)
    (fun _ _ ↦ imInnerSymplecticForm_compatible) hv hXm hHm hHmper hxm hxmper hndm hvxm hδm hXp
    hHp hHpper hxp hxpper hndp hvxp hδp⟩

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
  have hGH' (p : Puncture) (hpq : p ≠ q) :
      positiveEndHamiltonian G p = positiveEndHamiltonian H p :=
    funext₂ fun t z ↦ by rw [positiveEndHamiltonian_apply, positiveEndHamiltonian_apply, hGH p hpq]
  refine ⟨fun p t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩ <;> rcases eq_or_ne p q with rfl | hpq
  · simpa using hy t
  · simpa [update_of_ne hpq, ← hGH' p hpq] using hx p t
  · simpa using hyp
  · simpa [update_of_ne hpq] using hxp p
  · simpa using hndy
  · rw [update_of_ne hpq, timeDependentHamiltonianFlow_eq_of_eq _ (hGH' p hpq).symm (hXH p)
      (hXG p)]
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
  -- The interpolating cylinder `v` from `x_q` to `y`, along which the continuation operator `D_v`
  -- is Fredholm, of index `CZ(y) - CZ(x_q)`, with bounded coefficients.
  have hxq : ContDiff ℝ 3 (x q) :=
    contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) hG' (hx q)
  have hyc : ContDiff ℝ 3 y := contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) hH' hy
  have hv : ContDiff ℝ 3 (loopInterpolation (x q) y) := contDiff_loopInterpolation hxq hyc
  have hvp := periodic_loopInterpolation (hxp q) hyp
  have hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → loopInterpolation (x q) y ζ = x q ζ.2 :=
    fun ⟨_, t⟩ hs ↦ loopInterpolation_of_nonpos _ _ hs t
  obtain ⟨hDv, hindv⟩ :=
    isFredholm_and_index_floerSobolevOperator_continuationHomotopy_loopInterpolation (hXG q) hG'
      (periodic_positiveEndHamiltonian (hG q)) (hx q) (hxp q) (hndx q) (hXH q) hH'
      (periodic_positiveEndHamiltonian (hH q)) hy hyp hndy
  obtain ⟨Bv, hvB⟩ := exists_forall_norm_floerJetCoeff_continuationHomotopy_loopInterpolation_le
    _ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
    (periodic_positiveEndHamiltonian (hG q)) (periodic_positiveEndHamiltonian (hH q))
    (contDiff_uncurry_positiveEndHamiltonian (hGs₂ q))
    (contDiff_uncurry_positiveEndHamiltonian (hHs₂ q)) (hxq.of_le (by norm_num))
    (hyc.of_le (by norm_num)) (hxp q) hyp
  -- Glue `v` into the end `q` of `u` along a long neck, which adds the indices.
  obtain ⟨hDu, hM⟩ := isFredholm_and_memLp_of_comp_positiveEndChart_eq hG hGs hXG hx hxp hndx
    (hu.of_le (by norm_num)) hT hux
  obtain ⟨R, ⟨-, hindw⟩, hR⟩ :=
    ((eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation _
      (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (Jq := fun _ ↦ AlmostComplexStructure.ofComplexModule F) hG hH hGs₂ hHs₂ hGH
      (fun _ _ _ ↦ contDiffAt_const) contDiff_const hT (fun _ _ ↦ rfl) (hu.of_le (by norm_num))
      (hux q) (hv.of_le (by norm_num)) hvp hvx hvB hM hDu hDv).and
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

/-- The end Hamiltonian of Hamiltonians chosen end by end from `H` on `s` and from `G` elsewhere is
chosen in the same way. -/
private theorem positiveEndHamiltonian_piecewise {X : Type*} (s : Finset Puncture)
    (H G : Puncture → ℝ → X → ℝ) (p : Puncture) :
    positiveEndHamiltonian (s.piecewise H G) p =
      s.piecewise (positiveEndHamiltonian H) (positiveEndHamiltonian G) p := by
  funext t x
  by_cases hp : p ∈ s
  · simp only [positiveEndHamiltonian_apply, Finset.piecewise_eq_of_mem _ _ _ hp]
  · simp only [positiveEndHamiltonian_apply, Finset.piecewise_eq_of_notMem _ _ _ hp]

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
  · rw [timeDependentHamiltonianFlow_eq_of_eq _
      ((positiveEndHamiltonian_piecewise _ _ _ _).trans (Finset.piecewise_eq_of_mem _ _ _ hp))
      (hXs p) (hX p), Finset.piecewise_eq_of_mem _ _ _ hp]
    exact hnd p
  · rw [timeDependentHamiltonianFlow_eq_of_eq _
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
        (by rw [timeDependentHamiltonianFlow_eq_of_eq _ hHq (hXH q) (hX q)]; exact hnd q) hu hT hux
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

/-- **Changing the map far from the ends.** For two maps `u` and `w`, `C³` on `S`, whose ends are
the same nondegenerate orbits `y_q` beyond the heights `R` and `T`, the realizations of the
linearized Floer operator of the pair-of-pants datum of `H` with the structure `i` along `u` and
along `w` have the same index, if the second is Fredholm. -/
private theorem index_eq_of_comp_positiveEndChart_eq {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {u w : ℝ × ℝ → F} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hw : ContDiffOn ℝ 3 w thricePuncturedSphereReal) {R T : ℝ} (hT : 2 ≤ T)
    (huy : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hwy : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → w (positiveEndChart q ζ) = y q ζ.2)
    (hFw : ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) w).IsFredholm) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) w).index := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  obtain ⟨hFw', hwy', hδw⟩ := pairOfPants_end_of_comp_positiveEndChart_eq hH hHs₂ hy hT
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (hw.of_le (by norm_num)) hwy
  -- Beyond the height `max R T + 1` of every end the maps `u` and `w` agree.
  have huw (q : Puncture) (z : ℝ × ℝ) (_ : z ∈ thricePuncturedSphereReal)
      (hzR : max R T + 1 ≤ (positiveEndCoord q z).1) : u z = w z := by
    have hpos : 0 < (positiveEndCoord q z).1 := by linarith [le_max_right R T]
    rw [← positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord hpos,
      huy q _ (by linarith [le_max_left R T]), hwy q _ (by linarith [le_max_right R T])]
  have hKH (v : ℂ) (f : ℝ × ℝ → F) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (f z) v
  exact index_floerConformalSobolevOperator_eq_of_pairOfPants_map _ hH hHs₂ hX hy hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := T + 1)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (u := w) (u' := u) huw
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const) (hKH 1 w) (hKH I w) (hKH 1 u)
    (hKH I u) (fun _ _ ↦ hi.tames) (fun _ _ ↦ hi) (fun _ _ ↦ hi)
    (fun z hz ↦ (hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).of_le
      (by norm_num))
    (fun z hz ↦ (hu.sub hw).contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hFw' hwy'
    hδw hFw

/-- **Changing the data far from the ends.** Let `u` be `C³` on `S` with ends the nondegenerate
orbits `y_q` beyond the height `R`, and let `(J, K_s, K_t)` be data agreeing with the structure `i`
and the pair-of-pants perturbation of `H` beyond the height `R` of every end, `ω`-tame, `C¹` along
`u` and compatible with `ω` along `u` over the core, with `(K_s, K_t)` `C²` along `u`. Then the
realization of the linearized Floer operator of `(J, K_s, K_t)` along `u` is Fredholm, with the
index of the operator of the pair-of-pants datum of `H` with the structure `i`. -/
private theorem isFredholm_and_index_eq_of_comp_positiveEndChart_eq {H : Puncture → ℝ → F → ℝ}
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
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hur : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u).index := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hT : 2 ≤ max R 2 := le_max_right _ _
  have hur' (q : Puncture) (ζ : ℝ × ℝ) (hζ : max R 2 ≤ ζ.1) := hur q ζ ((le_max_left _ _).trans hζ)
  obtain ⟨hFu, huy, hδu⟩ := pairOfPants_end_of_comp_positiveEndChart_eq hH hHs₂ hy hT
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (hu.of_le (by norm_num)) hur'
  have hFi := (isFredholm_and_memLp_of_comp_positiveEndChart_eq hH hHs hX hy hyp hnd
    (hu.of_le (by norm_num)) hT hur').1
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
    contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u z) v
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1 u z :=
    (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).of_le (by norm_num)
  have hK' (q : Puncture) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : max R 1 ≤ (positiveEndCoord q z).1) := hK q z hz ((le_max_left R 1).trans hzR)
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data _ hH hHs₂ hX hy hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J)
    (R₁ := max R 2 + 1) (R₁' := max R 1) (fun _ _ _ ↦ rfl) hJeq (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hK'
    (fun _ _ ↦ contDiffAt_const) hJ (hKH 1) (hKH I) hKs hKt (fun _ _ ↦ hi.tames) hJt
    (fun _ _ ↦ hi) hJc' hu₁ hFu huy hδu).1 hFi,
    index_floerConformalSobolevOperator_eq_of_pairOfPants_data _ hH hHs₂ hX hy hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J)
    (R₁ := max R 2 + 1) (R₁' := max R 1) (fun _ _ _ ↦ rfl) hJeq (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hK'
    (fun _ _ ↦ contDiffAt_const) hJ (hKH 1) (hKH I) hKs hKt (fun _ _ ↦ hi.tames) hJt
    (fun _ _ ↦ hi) hJc' hu₁ hFu huy hδu hFi⟩

/-- **The index of a pair of pants is given by the Conley–Zehnder indices of its ends.** Let `F`
be a finite-dimensional complex inner product space of complex dimension `n`, with the symplectic
form `ω = Im ⟪·, ·⟫`, and let `H_q` be period-one, jointly `C³` Hamiltonians on the three ends `q`
of the pair of pants `S = ℂ ∖ {0, 1}`, whose end Hamiltonians `H'_q`, read in the positive end
charts, have globally Lipschitz vector fields and nondegenerate one-periodic orbits `y_q`. Let
`(J, K_s, K_t, u)` be data on `S` that agree beyond the height `R` of every end `q` with the
pair-of-pants data of `H` along the orbits: there `J` is the complex structure `i`, `(K_s, K_t)` is
the pair-of-pants perturbation of `H`, and `u ∘ φ'_q = y_q`. Let `J` tame `ω`, be `C¹` along `u`
and compatible with `ω` along `u` over the core, let `u` be `C³` on `S` and `(K_s, K_t)` be `C²`
along `u`. Then the realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer
operator of `(J, K_s, K_t)` along `u` is Fredholm, of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`.

On the output end `∞` the end Hamiltonian `H'_∞(t, x) = -H_∞(-t, x)` is reversed, and the
Conley–Zehnder index of its orbit is minus that of the orbit `y_∞(-t)` of `H_∞`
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
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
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
  -- From the quadratic model with slopes `-π`, change the Hamiltonians on all three ends to `H`.
  obtain ⟨w, hw, T, hT, hwy, hFw, hindw⟩ := exists_isFredholm_and_index_piecewise
    (c := fun _ ↦ -π) (fun _ ↦ by linarith [pi_pos]) (fun _ ↦ by linarith [pi_pos]) hH hHs hX hy
    hyp hnd Finset.univ
  simp only [Finset.piecewise_univ] at hwy hFw hindw
  -- Then move the data and the map far from the ends.
  obtain ⟨hF, hdata⟩ := isFredholm_and_index_eq_of_comp_positiveEndChart_eq hH
    hHs hX hy hyp hnd hJ hJt hJr hJc hu hur hKs hKt hK
  refine ⟨hF, ?_⟩
  rw [hdata, index_eq_of_comp_positiveEndChart_eq hH hHs hX hy hnd hu hw hT hur hwy hFw, hindw,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [Puncture.sum_univ]

end Index

end TauCeti.SymplecticForm
