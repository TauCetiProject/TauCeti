/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Asymptotic orbits at the ends of a finite-energy Floer pair of pants

Let `K` be a Hamiltonian perturbation on the pair of pants `S = ℂ ∖ {0, 1}` with values in a
symplectic vector space `(V, ω)`, equal to `H_q(t) dt` beyond some height `T₀` on each end `q`,
for period-one Hamiltonians `H_q`, and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on
`S` for uniformly tame almost complex structures `J(z)`. Suppose that `u` has image in a compact
set and finite energy. This file shows that `u` breaks off a one-periodic orbit of `H_q` at each
end `q`, and that the energy identity of the pair of pants holds with the actions of these orbits.

**Positive end charts.** On the input ends `0` and `1` of `S` the end coordinate `s` of the end
chart `φ_q` (`TauCeti.Floer.endChart`) tends to `+∞`, on the output end `∞` to `-∞`. The positive
end chart `φ'_q(s, t) = φ_q(±s, ±t)` (`TauCeti.Floer.positiveEndChart`), with the sign of the end,
is again holomorphic, and in it the perturbation `K` becomes `H'_q(t) dt` far out, for the
Hamiltonian `H'_q(t, x) = ±H_q(±t, x)` (`TauCeti.Floer.positiveEndHamiltonian`): `H'_q = H_q` on
the inputs and `H'_∞(t, x) = -H_∞(-t, x)` on the output. Since holomorphic changes of coordinates
preserve the Floer equation and the energy, `u ∘ φ'_q` solves the Floer equation of a half-cylinder
for `H'_q` beyond `T₀`, and conversely
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff`; for a
structure `J_q(t)` there, its Floer operator vanishes:
`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero`; when `u ∘ φ'_q` is an orbit
of `H'_q` beyond a height, `u` solves the Floer equation of the pair-of-pants perturbation there:
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq`, and its
loops converge to the orbits with slice defects tending to zero:
`isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq`, in the
same namespace), and its energy over a half-cylinder `(a, ∞) × [0, 1]` with `a ≥ max T₀ 0` is at
most the energy of `u` over `S`
(`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le`).
Its energy over any measurable part `s` of a band `(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width
one is the energy of `u` over `φ'_q(s)`
(`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset`),
so it is at most the energy of `u` over `S`
(`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset`).
The same holds for the translated ends `z ↦ u(φ'_q(z + (R, 0)))` at every height `R`: they solve
the Floer equation of the half-cylinder where `z.1 + R > max T₀ 0`
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_add`), and
their energy over a set `s` whose translate lies in such a band is the energy of `u` over the
image of `s` under `z ↦ φ'_q(z + (R, 0))`
(`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq`), so it is
at most the energy of `u` over `S`
(`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le`).
For a solution `u` on `S` with values in `B`, these facts together say that `u ∘ φ'_q` is, beyond
the height `max T₀ 0`, a Floer half-cylinder with periodic loops in `B` and at most the energy of
`u` (`TauCeti.SymplecticForm.floer_comp_positiveEndChart`).
If structures `J(z, x)` read in `φ'_q` beyond `T₀` are `J_e(t, x)`, then the Floer equation is the
one for `J_e(t, u ∘ φ'_q)`
(`TauCeti.SymplecticForm.floer_comp_positiveEndChart_of_forall_positiveEndChart_eq`).
If the almost complex structure is cylindrical on the end, `J(φ_q(±s, t)) = J_q(t, u(φ_q(±s, t)))`,
then in the positive end chart it is `J'_q(t, x) = J_q(±t, x)`
(`TauCeti.Floer.eq_comp_positiveEndChart`,
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_cylindrical`),
and `u ∘ φ'_q` is a finite-energy Floer half-cylinder for `H'_q` and `J'_q`
(`TauCeti.SymplecticForm.floer_comp_positiveEndChart_of_cylindrical`). So the results of
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic` about finite-energy Floer half-cylinders
apply at each end of the pair of pants.

**Orbits at the ends.** Reversing the time of an orbit of `H'_∞` gives an orbit of `H_∞`, so that
the one-periodic orbits of `H_q` and of `H'_q` in a set `B` correspond bijectively
(`TauCeti.SymplecticForm.positiveEndOrbitEquiv`), and reversing the time of a loop negates its
action for the reversed Hamiltonian
(`TauCeti.SymplecticForm.hamiltonianAction_comp_neg`). The gradings change sign in the same way:
the Conley–Zehnder index of a loop for `H'_q` is `±` the index, for `H_q`, of the loop read with
the time `±t` (`TauCeti.SymplecticForm.orbitConleyZehnderIndex_positiveEndHamiltonian`), by the
reflection identity `TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_neg` on the output end.
An orbit of `H'_q` is nondegenerate when the corresponding orbit of `H_q` is
(`isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian`, in the same
namespace), so all orbits of `H'_q` in a set `B` are nondegenerate when those of `H_q` are
(`isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem`).
Read back in the end chart `φ_q`, this gives, for each end `q`:

* a one-periodic orbit `y_q` of `X_{H_q}` and `s_n → ∞` such that the loops
  `t ↦ u(φ_q(±s_n, t))` converge uniformly to `y_q`
  (`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_endChart_of_floer`);
* if `u` is `C²`, such an orbit for which, moreover, the actions `A_{H_q}(u(φ_q(±s, ·)))` tend to
  `A_{H_q}(y_q)` as `s → ∞`
  (`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendsto_hamiltonianAction_endChart_of_floer`).

**The energy identity.** Consequently, the energy of such a solution is

`E(u) = A_{H_0}(y_0) + A_{H_1}(y_1) - A_{H_∞}(y_∞) - ∫_S R_K(u)`

for one-periodic orbits `y_q` of the end Hamiltonians
(`TauCeti.SymplecticForm.exists_lintegral_floerEnergyDensity_eq_sum_hamiltonianAction`, and
`TauCeti.SymplecticForm.exists_lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq` for the
pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation`). The identities
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm` and
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq` assume that the
actions of the end loops converge; here this convergence follows from finite energy and
compactness.

Without nondegeneracy the orbit `y_q` is obtained along a sequence `s_n`, while the convergence of
the actions holds along the whole end. Convergence of the whole end to a single orbit, which needs
nondegenerate orbits and a bound on the derivative, is proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Convergence`. The orbits at the ends of a
pair of pants with values in a manifold are obtained in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold`. The statements about positive end
charts here are the case of a constant form of those in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the asymptotics and the energy of the pair-of-pants product.
-/

public section

open Set Filter Topology MeasureTheory Function TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SymplecticForm V}
  {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}

variable [FiniteDimensional ℝ V]

/-! ### Orbits and actions in positive end charts -/

/-- At the time `±t` of the end, the Hamiltonian vector field of the positive end Hamiltonian
`H'_q` is `±` that of `H_q` at the time `t`: `X_{H'_q(±t)} = ±X_{H_q(t)}`. -/
theorem hamiltonianVectorField_positiveEndHamiltonian_endSign_mul (q : Puncture) (t : ℝ) :
    ω.hamiltonianVectorField (positiveEndHamiltonian H q (q.endSign * t)) =
      q.endSign • ω.hamiltonianVectorField (H q t) := by
  -- This is the manifold statement for the constant form.
  funext y
  have h := SmoothTwoForm.hamiltonianVectorField_positiveEndHamiltonian_endSign_mul
    (ω := ω.constSmooth) (H := H) q t y
  rw [hamiltonianVectorField_constSmooth, hamiltonianVectorField_constSmooth] at h
  exact h

/-- Reading an orbit of the positive end Hamiltonian `H'_q` with the time `±t` of the end gives
an orbit of `H_q`. -/
theorem hasDerivAt_comp_endSign_mul {q : Puncture} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (t : ℝ) :
    HasDerivAt (fun t ↦ x (q.endSign * t))
      (ω.hamiltonianVectorField (H q t) (x (q.endSign * t))) t := by
  have h := (hx (q.endSign * t)).scomp t ((hasDerivAt_id' t).const_mul q.endSign)
  rw [hamiltonianVectorField_positiveEndHamiltonian_endSign_mul, mul_one, Pi.smul_apply,
    smul_smul, endSign_mul_self, one_smul] at h
  exact h

/-- Reading an orbit of `H_q` with the time `±t` of the end gives an orbit of the positive end
Hamiltonian `H'_q`. This is the converse of `hasDerivAt_comp_endSign_mul`. -/
theorem hasDerivAt_comp_endSign_mul_positiveEndHamiltonian {q : Puncture} {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) (t : ℝ) :
    HasDerivAt (fun t ↦ y (q.endSign * t))
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y (q.endSign * t))) t :=
  hasDerivAt_comp_endSign_mul (H := positiveEndHamiltonian H)
    (by simpa only [positiveEndHamiltonian_positiveEndHamiltonian] using hy) t

/-- Reading orbits with the time `±t` of the end `q` is a bijection from the one-periodic orbits in
`B` of `H_q` to those of the end Hamiltonian `H'_q`. -/
noncomputable def positiveEndOrbitEquiv {B : Set V} (q : Puncture) :
    ω.periodicOrbitsIn (H q) B ≃ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B where
  toFun x := ⟨fun t ↦ x.val (q.endSign * t), mem_periodicOrbitsIn.2
    ⟨periodic_comp_endSign_mul (periodicOrbitsIn.periodic x),
      hasDerivAt_comp_endSign_mul_positiveEndHamiltonian (periodicOrbitsIn.hasDerivAt x),
      fun _ ↦ periodicOrbitsIn.apply_mem x _⟩⟩
  invFun y := ⟨fun t ↦ y.val (q.endSign * t), mem_periodicOrbitsIn.2
    ⟨periodic_comp_endSign_mul (periodicOrbitsIn.periodic y),
      hasDerivAt_comp_endSign_mul (periodicOrbitsIn.hasDerivAt y),
      fun _ ↦ periodicOrbitsIn.apply_mem y _⟩⟩
  left_inv x := Subtype.ext (funext fun t ↦ by simp only [endSign_mul_endSign_mul])
  right_inv y := Subtype.ext (funext fun t ↦ by simp only [endSign_mul_endSign_mul])

/-- The orbit of `H'_q` corresponding to an orbit `x` of `H_q` is `t ↦ x (±t)`. -/
@[simp]
theorem coe_positiveEndOrbitEquiv_apply {B : Set V} (q : Puncture)
    (x : ω.periodicOrbitsIn (H q) B) :
    (positiveEndOrbitEquiv q x).val = fun t ↦ x.val (q.endSign * t) :=
  (rfl)

/-- The orbit of `H_q` corresponding to an orbit `y` of `H'_q` is `t ↦ y (±t)`. -/
@[simp]
theorem coe_positiveEndOrbitEquiv_symm_apply {B : Set V} (q : Puncture)
    (y : ω.periodicOrbitsIn (positiveEndHamiltonian H q) B) :
    ((positiveEndOrbitEquiv q).symm y).val = fun t ↦ y.val (q.endSign * t) :=
  (rfl)

/-- Replacing the orbit at one end before or after reading the orbits in the positive end charts
gives the same loops. -/
theorem update_comp_endSign_mul {B : Set V} (X : ∀ r, ω.periodicOrbitsIn (H r) B) (q : Puncture)
    (w : ω.periodicOrbitsIn (H q) B) :
    update (fun r t ↦ (X r).val (r.endSign * t)) q (fun t ↦ w.val (q.endSign * t)) =
      fun r t ↦ (update X q w r).val (r.endSign * t) := by
  funext r
  obtain rfl | hr := eq_or_ne r q
  · simp only [update_self]
  · simp only [update_of_ne hr]

omit [FiniteDimensional ℝ V] in
/-- The action of a loop for the positive end Hamiltonian `H'_q` is `±` the action, for `H_q`,
of the loop read with the time `±t` of the end. -/
theorem hamiltonianAction_positiveEndHamiltonian {q : Puncture} (hH : Periodic (H q) 1)
    {x : ℝ → V} (hx : Periodic x 1) :
    ω.hamiltonianAction (positiveEndHamiltonian H q) x =
      q.endSign * ω.hamiltonianAction (H q) (fun t ↦ x (q.endSign * t)) := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · simp [positiveEndHamiltonian_of_endSign_eq_one H h, h]
  · have hx' : Periodic (fun t ↦ x (-t)) 1 := by
      simpa only [h, neg_one_mul] using periodic_comp_endSign_mul (q := q) hx
    have h' := ω.hamiltonianAction_comp_neg hH hx'
    simp only [neg_neg] at h'
    rw [positiveEndHamiltonian_of_endSign_eq_neg_one H h, h]
    simpa using h'

omit [FiniteDimensional ℝ V] in
/-- The action, for `H_q`, of the loop `t ↦ u(φ_q(±s, t))` of a map `u` at the height `s` of the end
`q` is `±` the action, for the positive end Hamiltonian `H'_q`, of its loop in the positive end
chart. -/
theorem hamiltonianAction_comp_endChart {q : Puncture} (hH : Periodic (H q) 1) (u : ℝ × ℝ → V)
    (s : ℝ) :
    ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (q.endSign * s, t))) =
      q.endSign * ω.hamiltonianAction (positiveEndHamiltonian H q)
        (fun t ↦ (u ∘ positiveEndChart q) (s, t)) := by
  have hper : Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1 := fun t ↦ by
    simp only [comp_apply, positiveEndChart_add_one]
  rw [hamiltonianAction_positiveEndHamiltonian hH hper, ← mul_assoc, endSign_mul_self, one_mul,
    comp_endChart_eq_comp_positiveEndChart u q s]
  rfl

/-- **The Conley–Zehnder index in the positive end chart.** The Conley–Zehnder index of a loop for
the positive end Hamiltonian `H'_q` is `±` the index, for `H_q`, of the loop read with the time
`±t` of the end. On an input end the two agree; on the output end `H'_∞(t, y) = -H_∞(-t, y)`, and
the index of an orbit of `H_∞` changes sign
(`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_neg`). -/
theorem orbitConleyZehnderIndex_positiveEndHamiltonian {q : Puncture}
    (hHs : ContDiff ℝ 2 (uncurry (H q))) (hH : Periodic (H q) 1) {x : ℝ → V} (hx : Continuous x)
    (hxp : Periodic x 1) :
    ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian hHs) hx =
      q.endSign * ω.orbitConleyZehnderIndex hHs (hx.comp (continuous_const_mul q.endSign)) := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rw [ω.orbitConleyZehnderIndex_congr _ _ hHs (hx.comp (continuous_const_mul q.endSign))
      (fun t ↦ congrArg (fun G ↦ hamiltonianVectorField _ (G t))
        (positiveEndHamiltonian_of_endSign_eq_one H h))
      (funext fun t ↦ by simp [h])]
    simp only [h, one_mul]
  · -- On the output end, `x` is the reflection of the loop `y(t) = x(-t)` read at the time `-t`.
    have hy : Periodic (fun t ↦ x (q.endSign * t)) 1 := periodic_comp_endSign_mul hxp
    rw [ω.orbitConleyZehnderIndex_congr _ _ hHs.uncurry_neg_comp_neg
      ((hx.comp (continuous_const_mul q.endSign)).comp continuous_neg)
      (fun t ↦ congrArg (fun G ↦ hamiltonianVectorField _ (G t))
        (positiveEndHamiltonian_of_endSign_eq_neg_one H h))
      (funext fun t ↦ by simp [h]),
      ω.orbitConleyZehnderIndex_comp_neg hHs hH (hx.comp (continuous_const_mul q.endSign)) hy]
    simp only [h, neg_one_mul]

/-- If the suspended Hamiltonian vector field of `H_q` is globally Lipschitz, so is that of the
positive end Hamiltonian `H'_q`, with the same constant. -/
theorem lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian {q : Puncture}
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (H q))) :
    LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)) := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rwa [positiveEndHamiltonian_of_endSign_eq_one H h]
  · rw [positiveEndHamiltonian_of_endSign_eq_neg_one H h]
    exact ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL

/-- **Nondegeneracy in the positive end chart.** Let `y` be a one-periodic orbit of the positive end
Hamiltonian `H'_q`, so that `t ↦ y(±t)` is an orbit of the one-periodic Hamiltonian `H_q` with the
same initial point. If `y 0` is a nondegenerate fixed point of the time-one map of `H_q`, it is one
of the time-one map of `H'_q`. The time-one maps may be formed with any Lipschitz bounds for the two
suspended vector fields; one for `H'_q` is
`TauCeti.SymplecticForm.lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian`. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian {q : Puncture}
    (hHs : ContDiff ℝ 2 (uncurry (H q))) (hH : Periodic (H q) 1) {L L' : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (H q)))
    (hL' : LipschitzWith L' (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {y : ℝ → V} (hyp : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H q) hL 0 1) (y 0)) :
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q)
      hL' 0 1) (y 0) := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rwa [ω.timeDependentHamiltonianFlow_congr (positiveEndHamiltonian_of_endSign_eq_one H h) hL' hL]
  · revert hL' hy
    rw [positiveEndHamiltonian_of_endSign_eq_neg_one H h]
    exact fun hL' hy ↦
      ω.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH hyp hy hnd

/-- **Nondegeneracy of the orbits in a set, in the positive end chart.** If the one-periodic orbits
in `B` of the one-periodic Hamiltonian `H_q` are nondegenerate, so are those of the positive end
Hamiltonian `H'_q`. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
    {q : Puncture} {B : Set V} (hHs : ContDiff ℝ 2 (uncurry (H q))) (hH : Periodic (H q) 1)
    {L L' : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (H q)))
    (hL' : LipschitzWith L' (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H q) hL 0 1) (y 0))
    {y : ℝ → V} (hyp : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hyB : ∀ t, y t ∈ B) :
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q)
      hL' 0 1) (y 0) :=
  isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian hHs hH hL hL' hyp
    hy <| by
      simpa using hnd _ (periodic_comp_endSign_mul (q := q) hyp) (hasDerivAt_comp_endSign_mul hy)
        fun t ↦ hyB _

/-! ### The ends of a Floer pair of pants as Floer half-cylinders -/

/-- **The ends of a Floer pair of pants are exactly Floer half-cylinders.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q`, and let `u` be differentiable at the image `φ'_q(ζ)` of a
point `ζ` with `s ≥ T₀` of the positive end chart. Then the map `u ∘ φ'_q` solves the Floer
equation `∂_s v + J (∂_t v - X_{H'_q}(v)) = 0` of a half-cylinder at `ζ`, for the end Hamiltonian
`H'_q` of the positive end, exactly when `u` solves the Floer equation `(du - X_K)^{0,1} = 0` for
the almost complex structure `J` at `φ'_q(ζ)`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    {J : AlmostComplexStructure V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) ζ : ℝ × ℝ →ₗ[ℝ] V) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) :
            ℝ × ℝ →ₗ[ℝ] V) := by
  -- This is the manifold statement for the constant form.
  rw [← toLinearMap_perturbedMFDeriv_constSmooth, ← toLinearMap_perturbedMFDeriv_constSmooth]
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff
    (ω := ω.constSmooth) hKH hH (fun t ↦ (hHd t).mdifferentiable) hζ
    hu.mdifferentiableAt

/-- **The ends of a Floer pair of pants solve the Floer equation of a half-cylinder.** Let `K` be
equal to `H_q(t) dt` beyond `T₀` on the end `q`, and let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` for the almost complex structure `J` at the image `φ'_q(ζ)` of a point `ζ`
with `s ≥ T₀` of the positive end chart. Then the map `u ∘ φ'_q` solves the Floer equation
`∂_s v + J (∂_t v - X_{H'_q}(v)) = 0` of a half-cylinder at `ζ`, for the end Hamiltonian `H'_q` of
the positive end. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    {J : AlmostComplexStructure V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) :
          ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ : ℝ × ℝ →ₗ[ℝ] V) :=
  (isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff hKH hH hHd hζ hu).2 hfloer

/-- **A pair of pants whose end is an orbit solves the Floer equation there.** Let `(J, K_s, K_t)`
be Floer data on `S = ℂ ∖ {0, 1}` which beyond the height `T ≥ 2` of the end `q` are the structures
`J_q(t)`, read in the positive end chart `φ'_q`, and the pair-of-pants perturbation of Hamiltonians
`H`, with `H_q` of period one. If `u ∘ φ'_q` is a one-periodic orbit `x` of the end Hamiltonian
`H'_q` beyond the height `T`, then `u` solves the Floer equation at every point of `S` beyond that
height where it is differentiable. -/
theorem isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq
    {q : Puncture} (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T : ℝ}
    (hT : 2 ≤ T) (hJeq : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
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
    ((ω.floerOperator_eq_zero_iff (fun p y ↦ Je p.2 y) _ _ _ _).2
      ((ω.isComplexLinearMap_perturbedFDeriv_comp_snd_iff (hx _).differentiableAt).2 (hx _).deriv))
    heq
  -- The half-cylinder equation of the end is the Floer equation of the pair of pants.
  have hpants := (isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff (ω := ω)
    (K := pairOfPantsPerturbation H) (T₀ := 2)
    (fun _ y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw y) hH hHd
    (by linarith) (by rwa [hz'])).1 hcyl
  obtain ⟨hKs, hKt⟩ := hK z hz hzT.le
  rw [comp_apply, hz', ← hJeq ζ hzT.le, hz'] at hpants
  rwa [ω.perturbedFDeriv_congr (Ks' := fun z x ↦
    pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) (Kt' := fun z x ↦
    pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) _ hKs hKt]

/-- **The ends of a map whose ends are orbits.** Let `(J, K_s, K_t)` be Floer data on `S` which
beyond the height `T ≥ 2` of every end `q` are structures `J_q(t)` of the end coordinate and the
pair-of-pants perturbation of period-one `C²` Hamiltonians `H`, and let `u` be differentiable on
`S` with `u ∘ φ'_q` a one-periodic orbit `x_q` of the end Hamiltonian `H'_q` beyond `T`. Then `u`
solves the Floer equation beyond `T + 1`, and its loops converge to the orbits with slice defects
tending to zero: the end hypotheses of the Fredholm theory of the pair-of-pants operator. -/
theorem isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    {T : ℝ} (hT : 2 ≤ T) (hJeq : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hux : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2) :
    (∀ q, ∀ z ∈ thricePuncturedSphereReal, T + 1 ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) := by
  have hHd : ∀ q t, Differentiable ℝ (H q t) := fun q t ↦
    ((hHs q).differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  refine ⟨fun q z hz hzT ↦ ?_, fun q ↦ (tendstoUniformly_and_sliceDefect_of_forall_le_eq
    (hx q) (u := u ∘ positiveEndChart q) (hux q)).1.tendstoUniformlyOn, fun q ↦
    (tendstoUniformly_and_sliceDefect_of_forall_le_eq (hx q) (hux q)).2.tendstoUniformlyOn⟩
  exact isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq (hH q) (hHd q) hT
    (hJeq q) (hK q) (hx q) (hux q) hz (by linarith) (hu z hz)

/-- **The end of a Floer pair of pants in the positive end chart.** Let `K` be equal to `H_q(t) dt`
beyond `T₀` on the end `q`, and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` at the
image `φ'_q(ζ)` of a point `ζ` with `s ≥ T₀`, for an almost complex structure `J` equal to `J_q(t)`
there. Then `u ∘ φ'_q` solves the Floer equation of the end data `(J_q(t), 0, H'_q(t))` at `ζ`. -/
theorem floerOperator_comp_positiveEndChart_eq_zero
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hJq : J (positiveEndChart q ζ) = Jq ζ.2)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) :
          ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) ζ = 0 := by
  have h := isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart hKH hH hHd hζ hu hfloer
  rw [hJq] at h
  exact (ω.floerOperator_eq_zero_iff (fun p y ↦ Jq p.2 y) _ _ _ ζ).2 h

/-- **A cylindrical end of a Floer pair of pants is a Floer half-cylinder.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q`, and let `u` be differentiable on `S` and solve the Floer
equation `(du - X_K)^{0,1} = 0` there. Suppose that on the end `q` beyond `T₀` the almost complex
structure is cylindrical, `J(φ_q(±s, t)) = J_q(t, u(φ_q(±s, t)))`. Then at every point `ζ` of the
positive end chart `φ'_q` with `s > max T₀ 0`, the map `u ∘ φ'_q` solves the Floer equation
`∂_s v + J'_q(t, v) (∂_t v - X_{H'_q(t)}(v)) = 0` of a half-cylinder, for the end Hamiltonian
`H'_q` and the structure `J'_q(t, x) = J_q(±t, x)` of the positive end. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_cylindrical
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ s t, T₀ ≤ s →
      J (endChart q (q.endSign * s, t)) = Jq t (u (endChart q (q.endSign * s, t))))
    {ζ : ℝ × ℝ} (hζ : max T₀ 0 < ζ.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq (q.endSign * ζ.2) ((u ∘ positiveEndChart q) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have hmem : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ)
  rw [← eq_comp_positiveEndChart hJ ((le_max_left _ _).trans hζ.le)]
  exact isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart hKH hH hHd
    ((le_max_left _ _).trans hζ.le)
    ((hu _ hmem).differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hmem))
    (hfloer _ hmem)

/-- **The energy of a part of an end of a Floer pair of pants is the energy of its image.** Under
the hypotheses of
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart`, the energy of
`u ∘ φ'_q` for the end Hamiltonian `H'_q` over a measurable subset `s` of a band
`(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one is the energy of `u` over `φ'_q(s)`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) =
      ∫⁻ z in positiveEndChart q '' s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- This is the manifold statement for the constant form.
  simpa only [floerEnergyDensity_constSmooth] using
    SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset
      (ω := ω.constSmooth) q hKH hH (fun t ↦ (hHd t).mdifferentiable)
      hu.mdifferentiableOn hs hst

/-- **The energy of a part of an end of a Floer pair of pants.** Under the hypotheses of
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart`, the energy of
`u ∘ φ'_q` for the end Hamiltonian `H'_q` over a measurable subset `s` of a band
`(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one is at most the energy of `u` over `S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- This is the manifold statement for the constant form.
  simpa only [floerEnergyDensity_constSmooth] using
    SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset
      (ω := ω.constSmooth) q hKH hH (fun t ↦ (hHd t).mdifferentiable)
      hu.mdifferentiableOn hs hst

/-- **The translated ends of a Floer pair of pants solve one cylindrical Floer equation.** Let
`K` be equal to `H_q(t) dt` beyond `T₀` on the end `q`, and let `u` be differentiable on `S` and
solve the Floer equation `(du - X_K)^{0,1} = 0` there, for a structure `J` which on this end
beyond `T₀` is `J(φ_q(±s, t)) = J_q(t, u(φ_q(±s, t)))`. Then for every height `R`, the translated
end `v(z) = u(φ'_q(z + (R, 0)))` solves `∂_s v + J'_q(t, v) (∂_t v - X_{H'_q(t)}(v)) = 0` at every
point `z` with `max T₀ 0 < z.1 + R`, for the datum `H'_q` and the structure
`J'_q(t, x) = J_q(±t, x)` of the positive end, which do not depend on `R`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_add
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ s t, T₀ ≤ s →
      J (endChart q (q.endSign * s, t)) = Jq t (u (endChart q (q.endSign * s, t))))
    (R : ℝ) {z : ℝ × ℝ} (hz : max T₀ 0 < z.1 + R) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq (q.endSign * z.2) (u (positiveEndChart q (z + (R, 0)))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z : ℝ × ℝ →ₗ[ℝ] V) := by
  -- This is the manifold statement for the constant form.
  have hz' : max T₀ 0 < (z + (R, 0)).1 := by simpa using hz
  have hmem : positiveEndChart q (z + (R, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hz')
  have hJz := eq_comp_positiveEndChart hJ ((le_max_left _ _).trans hz'.le)
  simp only [Prod.snd_add, add_zero, comp_apply] at hJz
  rw [← hJz, ← toLinearMap_perturbedMFDeriv_constSmooth]
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (ω := ω.constSmooth) hKH hH (fun t ↦ (hHd t).mdifferentiable) R
    ((le_max_left _ _).trans hz'.le)
    ((hu _ hmem).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hmem)).mdifferentiableAt
    (by rw [toLinearMap_perturbedMFDeriv_constSmooth]; exact hfloer _ hmem)

/-- **The energy of a translated end of a Floer pair of pants is the energy of its image.** Under
the hypotheses of
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart`, let `R` be a
height and `s` a measurable set whose translate `s + (R, 0)` lies in a band
`(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one. Then the energy of the translated end
`z ↦ u(φ'_q(z + (R, 0)))` for the end Hamiltonian `H'_q` over `s` is the energy of `u` over the
image of `s` under `z ↦ φ'_q(z + (R, 0))`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) (R : ℝ)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) =
      ∫⁻ z in (fun z ↦ positiveEndChart q (z + (R, 0))) '' s, ENNReal.ofReal
        (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- This is the manifold statement for the constant form.
  simpa only [floerEnergyDensity_constSmooth] using
    SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq
      (ω := ω.constSmooth) q hKH hH (fun t ↦ (hHd t).mdifferentiable)
      hu.mdifferentiableOn R hs hst

/-- **The energy of a translated end of a Floer pair of pants.** Under the hypotheses of
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart`, let `R` be a
height and `s` a measurable set whose translate `s + (R, 0)` lies in a band
`(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one. Then the energy of the translated end
`z ↦ u(φ'_q(z + (R, 0)))` for the end Hamiltonian `H'_q` over `s` is at most the energy of `u`
over `S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) (R : ℝ)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- This is the manifold statement for the constant form.
  simpa only [floerEnergyDensity_constSmooth] using
    SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le
      (ω := ω.constSmooth) q hKH hH (fun t ↦ (hHd t).mdifferentiable)
      hu.mdifferentiableOn R hs hst

/-- **The energy of an end of a Floer pair of pants.** Under the hypotheses of
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart`, the energy of
`u ∘ φ'_q` for the end Hamiltonian `H'_q` over the half-cylinder `(a, ∞) × [0, 1]`, for
`a ≥ max T₀ 0`, is at most the energy of `u` over `S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {a : ℝ} (ha₀ : 0 ≤ a)
    (haT : T₀ ≤ a) :
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- This is the manifold statement for the constant form.
  simpa only [floerEnergyDensity_constSmooth] using
    SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le (ω := ω.constSmooth)
      q hKH hH (fun t ↦ (hHd t).mdifferentiable) hu.mdifferentiableOn ha₀ haT

/-- **An end of a Floer pair of pants, read in the positive end chart.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q`, and let `u` be `Cⁿ` on `S` for some `n ≠ 0`, with image in
`B`, solving the Floer equation `(du - X_K)^{0,1} = 0` for the almost complex structures `J(z)` on
`S`. Then on the half-cylinder `s > max T₀ 0` of the positive end chart `φ'_q`, `u ∘ φ'_q` is `Cⁿ`,
has `1`-periodic loops with image in `B`, solves the Floer equation for the end Hamiltonian `H'_q`
and the structures `J ∘ φ'_q`, and its energy is at most that of `u` over `S`. -/
theorem floer_comp_positiveEndChart
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    {n : WithTop ℕ∞} (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (hn : n ≠ 0) {B : Set V}
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ContDiffOn ℝ n (u ∘ positiveEndChart q) (Ioi (max T₀ 0) ×ˢ univ) ∧
      (∀ s, max T₀ 0 < s → Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      (∀ s, max T₀ 0 < s → ∀ t, (u ∘ positiveEndChart q) (s, t) ∈ B) ∧
      (∀ z ∈ Ioi (max T₀ 0) ×ˢ Icc 0 1,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) ((J ∘ positiveEndChart q) z)
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
            (u ∘ positiveEndChart q) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in Ioi (max T₀ 0) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
        ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  have hmem (z : ℝ × ℝ) (hz : max T₀ 0 < z.1) : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hz)
  have hud := hu.differentiableOn hn
  refine ⟨hu.comp (contDiff_positiveEndChart q n).contDiffOn fun z hz ↦ hmem z hz.1,
    fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one],
    fun s hs t ↦ huB _ (hmem (s, t) hs), fun z hz ↦ ?_,
    setLIntegral_floerEnergyDensity_comp_positiveEndChart_le hKH hH hHd hud (le_max_right _ _)
      (le_max_left _ _)⟩
  exact isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart hKH hH hHd
    ((le_max_left _ _).trans hz.1.le)
    ((hud _ (hmem z hz.1)).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hmem z hz.1)))
    (hfloer _ (hmem z hz.1))

/-- **An end of a Floer pair of pants for end structures, read in the positive end chart.** In the
setting of `TauCeti.SymplecticForm.floer_comp_positiveEndChart`, let the almost complex structures
`J(z, x)` depend on the target point, and suppose that beyond `T₀` their readings in the positive
end chart `φ'_q` are `J_e(t, x)`. Then on the half-cylinder `s > max T₀ 0`, `u ∘ φ'_q` is `Cⁿ`, has
`1`-periodic loops with image in `B`, solves the Floer equation for the end Hamiltonian `H'_q` and
the structures `J_e(t, u ∘ φ'_q)`, and its energy is at most that of `u` over `S`. -/
theorem floer_comp_positiveEndChart_of_forall_positiveEndChart_eq
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    {n : WithTop ℕ∞} (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (hn : n ≠ 0) {B : Set V}
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) :
    ContDiffOn ℝ n (u ∘ positiveEndChart q) (Ioi (max T₀ 0) ×ˢ univ) ∧
      (∀ s, max T₀ 0 < s → Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      (∀ s, max T₀ 0 < s → ∀ t, (u ∘ positiveEndChart q) (s, t) ∈ B) ∧
      (∀ z ∈ Ioi (max T₀ 0) ×ˢ Icc 0 1,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Je z.2 ((u ∘ positiveEndChart q) z))
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
            (u ∘ positiveEndChart q) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in Ioi (max T₀ 0) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
        ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  obtain ⟨hv, hvper, hvB, hvfl, hvE⟩ :=
    floer_comp_positiveEndChart (J := fun z ↦ J z (u z)) hKH hH hHd hu hn huB hfloer
  refine ⟨hv, hvper, hvB, fun z hz ↦ ?_, hvE⟩
  rw [← hJeq z ((le_max_left _ _).trans hz.1.le)]
  exact hvfl z hz

/-- **A cylindrical end of a finite-energy Floer pair of pants is a finite-energy Floer
half-cylinder.** Let `K` be equal to `H_q(t) dt` beyond `T₀` on the end `q`, and let `u` be `Cⁿ`
on `S` for some `n ≠ 0`, with image in `B`, solving the Floer equation `(du - X_K)^{0,1} = 0` on
`S` with finite energy. Suppose that on the end `q` beyond `T₀` the almost complex structure is
cylindrical, `J(φ_q(±s, t)) = J_q(t, u(φ_q(±s, t)))`, for a `1`-periodic family `J_q(t, x)` which
is `Cᵐ` on an open set `W ⊇ ℝ × B` and tamed by `ω` on `ℝ × B`. Then:

* the structure `J'_q(t, x) = J_q(±t, x)` of the positive end is `Cᵐ` on the open set
  `{(t, x) | (±t, x) ∈ W} ⊇ ℝ × B`, `1`-periodic and tamed by `ω` on `ℝ × B`;
* on the half-cylinder `s > max T₀ 0` of the positive end chart, `u ∘ φ'_q` is `Cⁿ`, has
  `1`-periodic loops with image in `B`, solves the Floer equation for the end Hamiltonian `H'_q`
  and `J'_q`, and has finite energy.

These are the hypotheses on `J'_q` and `u ∘ φ'_q` of the results about finite-energy Floer
half-cylinders, such as `TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_floer`. -/
theorem floer_comp_positiveEndChart_of_cylindrical
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t)) {u : ℝ × ℝ → V}
    {n : WithTop ℕ∞} (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (hn : n ≠ 0) {B : Set V}
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {W : Set (ℝ × V)} (hW : IsOpen W) {Jq : ℝ → V → AlmostComplexStructure V}
    {m : WithTop ℕ∞}
    (hJq : ContDiffOn ℝ m (fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJqper : Periodic Jq 1) (hBW : univ ×ˢ B ⊆ W) (hJqt : ∀ t, ∀ x ∈ B, ω.Tames (Jq t x))
    (hJ : ∀ s t, T₀ ≤ s →
      J (endChart q (q.endSign * s, t)) = Jq t (u (endChart q (q.endSign * s, t)))) :
    IsOpen ((fun p : ℝ × V ↦ (q.endSign * p.1, p.2)) ⁻¹' W) ∧
      ContDiffOn ℝ m
        (fun p : ℝ × V ↦ (Jq (q.endSign * p.1) p.2).toLinearMap.toContinuousLinearMap)
        ((fun p : ℝ × V ↦ (q.endSign * p.1, p.2)) ⁻¹' W) ∧
      Periodic (fun t ↦ Jq (q.endSign * t)) 1 ∧
      univ ×ˢ B ⊆ (fun p : ℝ × V ↦ (q.endSign * p.1, p.2)) ⁻¹' W ∧
      (∀ t, ∀ x ∈ B, ω.Tames (Jq (q.endSign * t) x)) ∧
      ContDiffOn ℝ n (u ∘ positiveEndChart q) (Ioi (max T₀ 0) ×ˢ univ) ∧
      (∀ s, max T₀ 0 < s → Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      (∀ s, max T₀ 0 < s → ∀ t, (u ∘ positiveEndChart q) (s, t) ∈ B) ∧
      (∀ z ∈ Ioi (max T₀ 0) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) ((u ∘ positiveEndChart q) z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in Ioi (max T₀ 0) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≠ ⊤ := by
  obtain ⟨hv, hvper, hvB, -, hvE⟩ :=
    floer_comp_positiveEndChart hKH hH hHd hu hn huB hfloer
  -- In the positive end chart the structure is `J'(t, x) = J_q(±t, x)`.
  set g : ℝ × V → ℝ × V := fun p ↦ (q.endSign * p.1, p.2)
  have hg : ContDiff ℝ m g := (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  exact ⟨hW.preimage hg.continuous, hJq.comp hg.contDiffOn (mapsTo_preimage g W),
    periodic_comp_endSign_mul hJqper, fun p hp ↦ hBW ⟨mem_univ _, hp.2⟩, fun t ↦ hJqt _, hv,
    hvper, hvB,
    fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_cylindrical hKH hH hHd
      (hu.differentiableOn hn) hfloer hJ hz.1,
    ne_top_of_le_ne_top hE hvE⟩

/-! ### Asymptotic orbits at the ends -/

variable {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V} {B : Set V} {c M : ℝ}

/-- The positive end chart maps the half-cylinder `(max T₀ 0, ∞) × ℝ` into `S`. -/
private theorem mapsTo_positiveEndChart (q : Puncture) :
    MapsTo (positiveEndChart q) (Ioi (max T₀ 0) ×ˢ univ) thricePuncturedSphereReal :=
  fun _ hz ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hz.1)

/-- **A finite-energy Floer pair of pants breaks off an orbit at each end.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q`, for a `1`-periodic `C¹` Hamiltonian `H_q`, and let `u` be
`C¹` on `S`, with image in a compact set, solving the Floer equation `(du - X_K)^{0,1} = 0` on `S`
for uniformly tame almost complex structures, `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖`. If the
energy of `u` over `S` is finite, then at the end `q` there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_q` and `s_n → ∞` such that the loops `t ↦ u(φ_q(±s_n, t))`, with the
sign of the end, converge uniformly to `y`. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_endChart_of_floer
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 1 (uncurry (H q)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hB : IsCompact B)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B) (hc : 0 < c)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ thricePuncturedSphereReal, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y : ℝ → V, Periodic y 1 ∧ (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) ∧
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ u (endChart q (q.endSign * σ n, t))) y atTop := by
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  obtain ⟨hv, hvper, hvB, hfloer', hE'⟩ :=
    floer_comp_positiveEndChart hKH hH hHd hu one_ne_zero huB hfloer
  have hmem (z : ℝ × ℝ) (hz : z ∈ Ioi (max T₀ 0) ×ˢ Icc 0 1) :=
    mapsTo_positiveEndChart q ⟨hz.1, mem_univ _⟩
  -- In the positive end chart, the end is a finite-energy Floer half-cylinder.
  obtain ⟨x, hxper, hx, φ, -, hφ, hux⟩ := exists_periodic_hasDerivAt_tendstoUniformly_of_floer
    (contDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hv
    hvper hB hvB hc (fun z hz v ↦ hJc _ (hmem z hz) v) (fun z hz v ↦ hJM _ (hmem z hz) v) hfloer'
    (ne_top_of_le_ne_top hE hE')
  refine ⟨fun t ↦ x (q.endSign * t), periodic_comp_endSign_mul hxper,
    hasDerivAt_comp_endSign_mul hx, φ, hφ, ?_⟩
  rw [funext fun n ↦ comp_endChart_eq_comp_positiveEndChart u q (φ n)]
  exact hux.comp _

/-- **The actions at the ends of a finite-energy Floer pair of pants.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_endChart_of_floer`, suppose
moreover that `u` is `C²` on `S`. Then at the end `q` there is a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_q` such that the loops `t ↦ u(φ_q(±s_n, t))` converge uniformly to
`y` along some `s_n → ∞`, and the actions `A_{H_q}(u(φ_q(±s, ·)))` of the end loops tend to the
action `A_{H_q}(y)` as `s → ∞`. -/
theorem exists_periodic_hasDerivAt_tendsto_hamiltonianAction_endChart_of_floer
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 1 (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) (hB : IsCompact B)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B) (hc : 0 < c)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ thricePuncturedSphereReal, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y : ℝ → V, Periodic y 1 ∧ (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) ∧
      (∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ u (endChart q (q.endSign * σ n, t))) y atTop) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (q.endSign * s, t))))
        atTop (𝓝 (ω.hamiltonianAction (H q) y)) := by
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  obtain ⟨hv, -, hvB, hfloer', hE'⟩ :=
    floer_comp_positiveEndChart hKH hH hHd hu two_ne_zero huB hfloer
  have hmem (z : ℝ × ℝ) (hz : z ∈ Ioi (max T₀ 0) ×ˢ Icc 0 1) :=
    mapsTo_positiveEndChart q ⟨hz.1, mem_univ _⟩
  have hper (s : ℝ) : Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1 := fun t ↦ by
    simp only [comp_apply, positiveEndChart_add_one]
  -- In the positive end chart, the end is a finite-energy Floer half-cylinder.
  obtain ⟨x, hxper, hx, ⟨φ, -, hφ, hux⟩, hA⟩ :=
    exists_periodic_hasDerivAt_tendsto_hamiltonianAction_of_floer
      (contDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH)
      hv (fun s _ ↦ hper s) hB hvB hc (fun z hz v ↦ hJc _ (hmem z hz) v)
      (fun z hz v ↦ hJM _ (hmem z hz) v) hfloer' (ne_top_of_le_ne_top hE hE')
  refine ⟨fun t ↦ x (q.endSign * t), periodic_comp_endSign_mul hxper,
    hasDerivAt_comp_endSign_mul hx, ⟨φ, hφ, ?_⟩, ?_⟩
  · rw [funext fun n ↦ comp_endChart_eq_comp_positiveEndChart u q (φ n)]
    exact hux.comp _
  -- Reading the loops with the time `±t` of the end multiplies their actions by `±1`.
  have hAq (y : ℝ → V) (hy : Periodic y 1) :
      ω.hamiltonianAction (H q) (fun t ↦ y (q.endSign * t)) =
        q.endSign * ω.hamiltonianAction (positiveEndHamiltonian H q) y := by
    rw [hamiltonianAction_positiveEndHamiltonian hH hy, ← mul_assoc, endSign_mul_self,
      one_mul]
  have hAs : (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (q.endSign * s, t)))) =
      fun s ↦ q.endSign * ω.hamiltonianAction (positiveEndHamiltonian H q)
        (fun t ↦ (u ∘ positiveEndChart q) (s, t)) :=
    funext (hamiltonianAction_comp_endChart hH u)
  rw [hAs, hAq _ hxper]
  exact hA.const_mul _

/-- **The energy identity with asymptotic orbits.** Let `K` be `C¹` on `S` and equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic `C¹` Hamiltonians `H_q`, and let `u` be
`C²` on `S`, with image in a compact set, solving the Floer equation `(du - X_K)^{0,1} = 0` on `S`
for uniformly tame almost complex structures, with integrable curvature term `R_K(u)` and finite
energy over `S`. Then there are `1`-periodic orbits `y_q` of the Hamiltonian vector fields of the
`H_q` such that

`E(u) = A_{H_0}(y_0) + A_{H_1}(y_1) - A_{H_∞}(y_∞) - ∫ R_K(u)`.

The orbits are asymptotic orbits of `u` at the ends, as in
`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendsto_hamiltonianAction_endChart_of_floer`:
the loops `t ↦ u(φ_q(±s_n, t))` converge uniformly to `y_q` along some `s_n → ∞`, and the actions
`A_{H_q}(u(φ_q(±s, ·)))` tend to `A_{H_q}(y_q)` as `s → ∞`. -/
theorem exists_lintegral_floerEnergyDensity_eq_sum_hamiltonianAction
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) (hB : IsCompact B)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B) (hc : 0 < c)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ thricePuncturedSphereReal, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y : Puncture → ℝ → V, (∀ q, Periodic (y q) 1 ∧
        (∀ t, HasDerivAt (y q) (ω.hamiltonianVectorField (H q t) (y q t)) t) ∧
        (∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
          TendstoUniformly (fun n t ↦ u (endChart q (q.endSign * σ n, t))) (y q) atTop) ∧
        Tendsto (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (q.endSign * s, t))))
          atTop (𝓝 (ω.hamiltonianAction (H q) (y q)))) ∧
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) =
        ENNReal.ofReal (∑ q, q.endSign * ω.hamiltonianAction (H q) (y q) -
          ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) := by
  choose y hy using fun q ↦
    exists_periodic_hasDerivAt_tendsto_hamiltonianAction_endChart_of_floer (hKH q) (hH q) (hHs q) hu
      hB huB hc hJc hJM hfloer hE
  refine ⟨y, hy, ?_⟩
  exact ω.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm hK hKH hH
    (fun q ↦ (hHs q).continuous) hu
    (fun z hz ↦ ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc z hz))
      (hfloer z hz)) hR fun q ↦ (hy q).2.2.2

/-- **The energy identity of the pair-of-pants perturbation with asymptotic orbits.** Let `K` be
the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` of `1`-periodic `C¹`
Hamiltonians `H_q`, and let `u` be `C²` on `S`, with image in a compact set, solving the Floer
equation `(du - X_K)^{0,1} = 0` on `S` for uniformly tame almost complex structures, with finite
energy. Then there are `1`-periodic orbits `y_q` of the Hamiltonian vector fields of the `H_q`
such that

`E(u) = A_{H_0}(y_0) + A_{H_1}(y_1) - A_{H_∞}(y_∞) - ∫_S R_K(u)`.

The orbits are asymptotic orbits of `u` at the ends: the loops `t ↦ u(φ_q(±s_n, t))` converge
uniformly to `y_q` along some `s_n → ∞`, and the actions `A_{H_q}(u(φ_q(±s, ·)))` tend to
`A_{H_q}(y_q)` as `s → ∞`. -/
theorem exists_lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) (hB : IsCompact B)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B) (hc : 0 < c)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ thricePuncturedSphereReal, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z) ≠ ⊤) :
    ∃ y : Puncture → ℝ → V, (∀ q, Periodic (y q) 1 ∧
        (∀ t, HasDerivAt (y q) (ω.hamiltonianVectorField (H q t) (y q t)) t) ∧
        (∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
          TendstoUniformly (fun n t ↦ u (endChart q (q.endSign * σ n, t))) (y q) atTop) ∧
        Tendsto (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (q.endSign * s, t))))
          atTop (𝓝 (ω.hamiltonianAction (H q) (y q)))) ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) =
        ENNReal.ofReal (∑ q, q.endSign * ω.hamiltonianAction (H q) (y q) -
          ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z)) := by
  choose y hy using fun q ↦
    exists_periodic_hasDerivAt_tendsto_hamiltonianAction_endChart_of_floer
      (K := pairOfPantsPerturbation H) (T₀ := 2) (q := q)
      (fun _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q) (hHs q) hu hB huB
      hc hJc hJM hfloer hE
  refine ⟨y, hy, ?_⟩
  exact lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq ω hH hHs hu
    (fun z hz ↦ tames_of_mul_norm_sq_le hc (hJc z hz)) hfloer
    (by simpa only [endChart_mk] using fun q ↦ (hy q).2.2.2)

end SymplecticForm

end TauCeti
