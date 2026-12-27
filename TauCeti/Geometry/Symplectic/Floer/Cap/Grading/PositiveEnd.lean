/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# The grading of capped orbits at the ends of a pair of pants

Let `(M, σ)` be a closed symplectic manifold, `c` the first Chern number on its spherical classes,
and let `x` be a contractible one-periodic orbit of a Hamiltonian `G`. Changing the cap class of `x`
by a class `B` changes its grading `μ_G(x, κ)` by `2 c(B)`.

A pair of pants has the Hamiltonians `H_q` at its three ends, and in the positive end charts, in
which all ends are half-cylinders `s → ∞`, the Hamiltonians `H'_q`
(`TauCeti.Floer.positiveEndHamiltonian`): `H'_q = H_q` at the two inputs, while `H'_∞` is `H_∞` with
time reversed. An orbit `x` of `H_q` reads there as the orbit `t ↦ x(±t)` of `H'_q`. For
nondegenerate `x` we compare the gradings of the two readings.

## Main definitions

* `TauCeti.SmoothTwoForm.IsSymplectic.orbitGrading`: the grading of the capped contractible
  one-periodic orbits of a Hamiltonian on a closed symplectic manifold.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsSymplectic`:

* `orbitGrading_sub_orbitGrading`: the recapping law.
* `exists_orbitGrading_positiveEndHamiltonian_eq`: in the positive end chart the grading is
  unchanged at the inputs and changes sign at the output, for suitable cap classes.

## References

* H. Hofer and D. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progress in Mathematics 133, Birkhäuser, 1995, on capped orbits and their grading.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 12, on Floer
  homology and capped orbits.
-/

public section

noncomputable section

open Function Set AlgebraicTopology HomotopyGroup
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.SmoothTwoForm.IsSymplectic

open Floer TauCeti.ThricePuncturedSphere

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {G : ℝ → M → ℝ}
  (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry G))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- The grading `TauCeti.Floer.CappedOrbit.grading` of the capped contractible one-periodic orbits
of a smooth Hamiltonian `G` on a closed symplectic manifold `(M, σ)`, where `c` is the first Chern
number of `σ` on spherical classes. -/
abbrev orbitGrading (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (G t)) : ℤ :=
  CappedOrbit.grading (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hG) hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ (hG.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)) hc p

/-- **The recapping law of the grading.** The gradings of a contractible orbit for two cap classes
differ by twice the first Chern number of the class by which the cap classes differ. -/
theorem orbitGrading_sub_orbitGrading
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (G t)) 1}
    (κ' κ : OrbitCapClass ω c x) :
    hσ.orbitGrading hG hc ⟨x, κ'⟩ - hσ.orbitGrading hG hc ⟨x, κ⟩ =
      2 * PeriodGroup.chern _ _ (κ' -ᵥ κ) :=
  (CappedOrbit.grading_sub_grading
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hG) hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ (hG.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)) hc x κ'
    κ).trans (PeriodGroup.degree_apply _ _ _)

/-- The grading only depends on the Hamiltonian and on the orbit as a curve. -/
private theorem exists_orbitGrading_eq_of_eq {G' : ℝ → M → ℝ} (h : G' = G)
    (hG' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry G'))
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (G t)) 1}
    {x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (G' t)) 1}
    (hx : x'.val = x.val) (κ : OrbitCapClass ω c x) : ∃ κ' : OrbitCapClass ω c x',
      hσ.orbitGrading hG' hc ⟨x', κ'⟩ = hσ.orbitGrading hG hc ⟨x, κ⟩ := by
  subst h
  obtain rfl := Subtype.ext hx
  exact ⟨κ, rfl⟩

section PositiveEnd

variable {H : Puncture → ℝ → M → ℝ} {q : Puncture} (hH : Periodic (H q) 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {x' : contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1}
  (hx : ∀ t, x'.val t = x.val (q.endSign * t))
  (hnd : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (x.val 0))

include hH hx hnd in
/-- **The grading at the ends of a pair of pants.** Let `H'_q` be the Hamiltonian of the end `q` in
its positive end chart (`TauCeti.Floer.positiveEndHamiltonian`), and let `x'` be the orbit
`t ↦ x(±t)` of `H'_q` belonging to a nondegenerate orbit `x` of `H_q`. For a suitable cap class of
`x'` the grading of `x'` is that of `x` on the two input ends, and its negative on the output
end. -/
theorem exists_orbitGrading_positiveEndHamiltonian_eq (κ : OrbitCapClass ω c x) :
    ∃ κ' : OrbitCapClass ω c x',
      (hσ.orbitGrading (contMDiff_uncurry_positiveEndHamiltonian hHs) hc ⟨x', κ'⟩ : ℝ) =
        q.endSign * hσ.orbitGrading hHs hc ⟨x, κ⟩ := by
  rcases q.endSign_eq_one_or_eq_neg_one with hq | hq
  · obtain ⟨κ', hm⟩ := hσ.exists_orbitGrading_eq_of_eq hHs hc
      (positiveEndHamiltonian_of_endSign_eq_one H hq) (contMDiff_uncurry_positiveEndHamiltonian hHs)
      (x' := x') (funext fun t ↦ by rw [hx, hq, one_mul]) κ
    exact ⟨κ', by rw [hm, hq, one_mul]⟩
  have hper (t : ℝ) : H q (1 - t) = H q (-t) := by rw [sub_eq_neg_add, hH]
  have hX (t : ℝ) (y : M) : σ.hamiltonianVectorField (positiveEndHamiltonian H q t) y =
      -σ.hamiltonianVectorField (H q (1 - t)) y := by
    have h := σ.hamiltonianVectorField_positiveEndHamiltonian_endSign_mul (H := H) q (-t) y
    rwa [hq, neg_one_mul, neg_neg, neg_one_smul, ← hper] at h
  have hx' : x' = (CappedOrbit.reflect hX ⟨x, κ⟩).1 := Subtype.ext <| funext fun t ↦ by
    rw [CappedOrbit.reflect_fst, reflectOrbit_apply, hx, hq, neg_one_mul, sub_eq_neg_add,
      periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property)]
  subst hx'
  have hGs := contMDiff_uncurry_positiveEndHamiltonian hHs
  have hX₀ := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs
  have hX₁ := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hGs
  have hm : hσ.orbitGrading hGs hc (CappedOrbit.reflect hX ⟨x, κ⟩) =
      -hσ.orbitGrading hHs hc ⟨x, κ⟩ := CappedOrbit.grading_reflect hX hX₀ hX₁ hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ (hHs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ (hGs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)) hc
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hX₀.of_le (by simp)))
    ⟨x, κ⟩ hnd
  exact ⟨(CappedOrbit.reflect hX ⟨x, κ⟩).2, by rw [hq, neg_one_mul]; exact_mod_cast hm⟩

end PositiveEnd

end TauCeti.SmoothTwoForm.IsSymplectic
