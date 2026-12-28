/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit

/-!
# The augmented action of an orbit in a spherically monotone manifold

Let `(M, σ)` be a closed symplectic manifold and `H` a smooth time-dependent Hamiltonian. The action
and the grading of a contractible one-periodic orbit of `H` depend on a cap: gluing in a sphere of
class `B` changes them by `σ(B)` and `2 c₁(B)`. If `M` is spherically monotone, `σ = τ c₁` on
spherical classes, these changes are proportional, and

`Â_H(x) = A_H(x, κ) - (τ / 2) μ(x, κ)`

does not depend on the cap `κ`. This is the **augmented action** of the orbit
(`TauCeti.Floer.augmentedAction`), with the Conley–Zehnder grading in the role of the mean index of
V. L. Ginzburg and B. Z. Gürel. It turns the energy identities of Floer theory, whose right-hand
sides are capped actions and areas, into relations between the energy of a solution, its index and
quantities which depend only on the asymptotic orbits.

## Main definitions

* `TauCeti.Floer.CappedOrbit.hamiltonianAction`, `TauCeti.Floer.CappedOrbit.hamiltonianGrading`: the
  action and the grading of the capped orbits of a smooth Hamiltonian.
* `TauCeti.Floer.augmentedAction`: the augmented action of an orbit.

## Main results

* `TauCeti.Floer.augmentedAction_eq`: in a spherically monotone manifold the augmented action is
  `A_H(x, κ) - (τ / 2) μ(x, κ)` for every cap class `κ`.
* `TauCeti.Floer.even_hamiltonianGrading_sub`: the parity of the grading does not depend on the cap.

## References

* V. L. Ginzburg and B. Z. Gürel, *Action and index spectra and periodic orbits in Hamiltonian
  dynamics*, Geom. Topol. 13 (2009), 2745–2805, on the augmented action in monotone manifolds.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 12.1.
-/

public section

noncomputable section

open Function Set AlgebraicTopology HomotopyGroup
open scoped Manifold Topology

namespace TauCeti.Floer

open SmoothTwoForm

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {τ : ℝ}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
include hH in
/-- A smooth time-dependent Hamiltonian is `C²` at every time. -/
theorem contMDiff_two_apply_of_uncurry (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H t) :=
  (hH.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)

/-- Every contractible orbit has a cap class, since its loop is null-homotopic. -/
instance {X : ℝ → (x : M) → TangentSpace I x} (x : contractiblePeriodicSolutions X 1) :
    Nonempty (OrbitCapClass a c x) :=
  ⟨OrbitCapClass.toSphericalCapClass.symm
    (SphericalCapClass.mk a c (Classical.arbitrary (RawCap (orbitLoop x))))⟩

/-- The capped action (`TauCeti.Floer.CappedOrbit.action`) of the capped contractible one-periodic
orbits of a smooth Hamiltonian `H`, for the symplectic form `σ` and a homomorphism `a` on
`H₂(M; ℤ)` which is the integral of `σ` on spherical classes. -/
abbrev CappedOrbit.hamiltonianAction
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) : ℝ :=
  action (X := fun t ↦ σ.hamiltonianVectorField (H t))
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH) hσ₁ hdσ ha H
    p

/-- The grading (`TauCeti.Floer.CappedOrbit.grading`) of the capped contractible one-periodic orbits
of a smooth Hamiltonian `H`, for the symplectic form `σ` and a homomorphism `c` on `H₂(M; ℤ)` which
is the first Chern number of `σ` on spherical classes. -/
abbrev CappedOrbit.hamiltonianGrading
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) : ℤ :=
  grading (X := fun t ↦ σ.hamiltonianVectorField (H t))
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH) hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (contMDiff_two_apply_of_uncurry hH) hc p

variable (τ) in
/-- The **augmented action** `A_H(x, κ) - (τ / 2) μ(x, κ)` of a contractible one-periodic orbit `x`
of a smooth Hamiltonian `H`, read at some cap class `κ`. In a spherically monotone manifold with
constant `τ` every cap class gives the same value (`TauCeti.Floer.augmentedAction_eq`). -/
def augmentedAction
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) : ℝ :=
  let κ : OrbitCapClass a c x := Classical.arbitrary _
  CappedOrbit.hamiltonianAction hσ ha hH ⟨x, κ⟩ -
    τ / 2 * CappedOrbit.hamiltonianGrading hσ hc hH ⟨x, κ⟩

/-- **The augmented action does not depend on the cap.** If the area of every spherical class is `τ`
times its first Chern number, then `Â_H(x) = A_H(x, κ) - (τ / 2) μ(x, κ)` for every cap class `κ` of
the orbit `x`. -/
theorem augmentedAction_eq (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    augmentedAction τ hσ ha hc hH p.1 = CappedOrbit.hamiltonianAction hσ ha hH p -
      τ / 2 * CappedOrbit.hamiltonianGrading hσ hc hH p := by
  obtain ⟨x, κ⟩ := p
  set κ' : OrbitCapClass a c x := Classical.arbitrary _ with hκ'
  have hA := CappedOrbit.action_sub_action
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH) hσ₁ hdσ ha H x κ κ'
  have hμ := congrArg (Int.cast (R := ℝ)) (CappedOrbit.grading_sub_grading
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH) hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (contMDiff_two_apply_of_uncurry hH) hc x κ κ')
  rw [PeriodGroup.area_eq_mul_chern (ω := a.comp (sphericalClasses M 1).subtype)
    (c := c.comp (sphericalClasses M 1).subtype) fun s ↦ hmon _ s.property] at hA
  rw [PeriodGroup.degree_apply] at hμ
  push_cast at hμ
  rw [augmentedAction, ← hκ']
  linear_combination τ / 2 * hμ - hA

/-- **The parity of the grading does not depend on the cap**: two cap classes of an orbit differ by
a spherical class, whose degree is twice its first Chern number. -/
theorem even_hamiltonianGrading_sub
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    (κ κ' : OrbitCapClass a c x) :
    Even (CappedOrbit.hamiltonianGrading hσ hc hH ⟨x, κ⟩ -
      CappedOrbit.hamiltonianGrading hσ hc hH ⟨x, κ'⟩) := by
  rw [CappedOrbit.hamiltonianGrading, CappedOrbit.hamiltonianGrading,
    CappedOrbit.grading_sub_grading]
  exact PeriodGroup.even_degree _ _ _

end TauCeti.Floer
