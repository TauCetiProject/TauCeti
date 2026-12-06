/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Monodromy

/-!
# Duistermaat's criterion with the monodromy and the Lagrangian class

Let `σ` be a closed symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ ⊆ T*B`, and let `p > 0` be the period of the angles. Duistermaat identified
the obstructions to action–angle coordinates on `M`: the **linear monodromy**
`π₁(B, x) → GL(Λ_x)` of the period lattice (`TauCeti.latticeMonodromyHom`), the **exactness of
the period forms**, and the **Lagrangian class** of `π` in `H¹(B; Z¹/Λ)`
(`IsLagrangianTorusFibration.lagrangianClass`). This file states his criterion in these terms.
All declarations are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

* There are action–angle coordinates on `B × Tⁿ` whose actions `a : B → ℝⁿ` form a local
  diffeomorphism exactly when the linear monodromy is trivial at every point, the period lattice
  is spanned at every point by the exact one-forms `p • da_j` for some local diffeomorphism `a`,
  and the Lagrangian class vanishes
  (`exists_actionAngle_iff_monodromy_eq_one_and_exactPeriods_and_lagrangianClass_eq_zero`).
* Over a base of dimension `n`, there are global action–angle coordinates, an injective
  symplectic local diffeomorphism `M → T*Tⁿ` with actions pulled back from `B`, exactly when the
  linear monodromy is trivial at every point, the period lattice is spanned by the exact one-forms
  `p • da_j` for some smooth injective `a : B → ℝⁿ`, and the Lagrangian class vanishes; see
  `exists_injective_actionAngle_iff_monodromy_eq_one_and_exactPeriods_and_lagrangianClass_eq_zero`.

In the names, `exactPeriods` stands for the existence of such an `a` with exact period forms.

Over a connected base, trivial monodromy is equivalent to a global frame `α_1, …, α_n` of closed
one-forms spanning the period lattice
(`latticeMonodromyHom_eq_one_iff_exists_periodLattice_eq_closure`); the second condition asks that
such a frame can be chosen exact, `α_j = p • da_j`, which by itself forces trivial monodromy
(`latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_mvfderiv`). The proofs combine the forms
of the criterion with a fixed developing map, `exists_actionAngle_iff` and
`exists_injective_actionAngle_iff`, in which the last condition is the existence of a smooth
Lagrangian section, with the vanishing of the Lagrangian class exactly when such a section exists
(`exists_lagrangian_section_iff_lagrangianClass_eq_zero`).

Period exactness cannot be dropped: trivial monodromy and a vanishing Lagrangian class do not give
exact period forms on the standard symplectic torus
(`TauCeti.not_exists_actionAngle_torusSymplecticForm`). For global action–angle coordinates,
injectivity of `a` cannot be dropped either: exact period forms over a contractible base do not
give an injective developing map on the polar rectangle
(`TauCeti.not_exists_injective_actionAngle_polarRectangle`).

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

* `exists_actionAngle_iff_monodromy_eq_one_and_exactPeriods_and_lagrangianClass_eq_zero`:
  Duistermaat's criterion for action–angle coordinates on `B × Tⁿ`.
* `exists_injective_actionAngle_iff_monodromy_eq_one_and_exactPeriods_and_lagrangianClass_eq_zero`:
  Duistermaat's criterion for global action–angle coordinates.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Sections 1–2.
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc.
  (N.S.) 42 (2011), 783–803, arXiv:1110.5627, pp. 6–10 (the criterion with the Lagrangian class,
  and trivial affine monodromy as trivial linear monodromy with exact period forms).
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B] [BoundarylessManifold J B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)]

omit [DecidableEq ι] [Fact (0 < p)] in
include h in
/-- Exact period forms `p • da_j` spanning the period lattice force trivial linear monodromy. -/
private theorem latticeMonodromyHom_eq_one_of_periodLattice_eq {a : B → ι → ℝ}
    (ha : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ a)
    (hΛ : ∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
      p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
        (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) (x : B) :
    latticeMonodromyHom (h.isCoveringMap_latticeProj_periodLattice hσc) x = 1 :=
  h.latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_mvfderiv hσc _
    (g := fun j ↦ p • fun b ↦ a b j)
    (fun j ↦ ((contMDiff_pi_module_iff.1 ha j).const_smul p).of_le (by simp))
    (fun b ↦ (hΛ b).trans (by
      congr 2
      funext j
      ext v
      -- Both covectors take the value `p * (da_b v)_j`.
      have hj := (congrFun (mvfderiv_apply_eq_mfderiv_apply a b v) j).symm.trans
        (mvfderiv_apply_apply ((ha b).mdifferentiableAt (by simp)) v j)
      rw [mvfderiv_const_smul_field]
      exact congrArg (p • ·) hj)) x

include h in
/-- **Duistermaat's criterion for action–angle coordinates on `B × Tⁿ`.** Let `σ` be closed.
There are a local diffeomorphism `a : B → ℝ^ι` and a symplectic local diffeomorphism
`Φ : M → T*Tⁿ` with actions `a ∘ π` which is injective on every fibre of `π` (action–angle
coordinates on `B × Tⁿ`, which give a diffeomorphism `M ≃ B × Tⁿ` over `B` by
`exists_diffeomorph_prod_of_actionAngle`) exactly when

* the linear monodromy of the period lattice is trivial at every point,
* the period forms can be chosen exact: the period lattice is spanned at every point by the
  one-forms `p • da_j` of a local diffeomorphism `a`, and
* the Lagrangian class of `π` in `H¹(B; Z¹/Λ)` vanishes. -/
theorem exists_actionAngle_iff_monodromy_eq_one_and_exactPeriods_and_lagrangianClass_eq_zero :
    (∃ (a : B → ι → ℝ) (_ : IsLocalDiffeomorph J 𝓘(ℝ, ι → ℝ) ∞ a)
      (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b, InjOn Φ (π ⁻¹' {b})) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) = σ ∧
        ∀ y, torusActions p (Φ y) = a (π y)) ↔
      (∀ x, latticeMonodromyHom (h.isCoveringMap_latticeProj_periodLattice hσc) x = 1) ∧
      (∃ a : B → ι → ℝ, IsLocalDiffeomorph J 𝓘(ℝ, ι → ℝ) ∞ a ∧
        ∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
          p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
            (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) ∧
      h.lagrangianClass hσc = 0 := by
  rw [← h.exists_lagrangian_section_iff_lagrangianClass_eq_zero hσc]
  constructor
  · rintro ⟨a, ha, hAA⟩
    obtain ⟨hΛ, hs⟩ := (h.exists_actionAngle_iff p hσc ha).1 hAA
    exact ⟨h.latticeMonodromyHom_eq_one_of_periodLattice_eq hσc p
      ha.contMDiff hΛ, ⟨a, ha, hΛ⟩, hs⟩
  · rintro ⟨-, ⟨a, ha, hΛ⟩, hs⟩
    exact ⟨a, ha, (h.exists_actionAngle_iff p hσc ha).2 ⟨hΛ, hs⟩⟩

include h in
/-- **Duistermaat's criterion for global action–angle coordinates.** Let `σ` be closed and let the
base have dimension `|ι|`. There are a map `a : B → ℝ^ι` and an injective symplectic local
diffeomorphism `Φ : M → T*Tⁿ` with actions `a ∘ π` (global action–angle coordinates) exactly when

* the linear monodromy of the period lattice is trivial at every point,
* the period forms can be chosen exact with an injective global action map: the period lattice is
  spanned at every point by the one-forms `p • da_j` of a smooth injective map `a`, and
* the Lagrangian class of `π` in `H¹(B; Z¹/Λ)` vanishes. -/
theorem
    exists_injective_actionAngle_iff_monodromy_eq_one_and_exactPeriods_and_lagrangianClass_eq_zero
    (hι : Fintype.card ι = Module.finrank ℝ F) :
    (∃ (a : B → ι → ℝ)
      (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) = σ ∧
        ∀ y, torusActions p (Φ y) = a (π y)) ↔
      (∀ x, latticeMonodromyHom (h.isCoveringMap_latticeProj_periodLattice hσc) x = 1) ∧
      (∃ a : B → ι → ℝ, ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ a ∧ Injective a ∧
        ∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
          p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
            (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) ∧
      h.lagrangianClass hσc = 0 := by
  rw [← h.exists_lagrangian_section_iff_lagrangianClass_eq_zero hσc]
  constructor
  · rintro ⟨a, hAA⟩
    obtain ⟨ha, hinj, hΛ, hs⟩ := (h.exists_injective_actionAngle_iff p hσc hι).1 hAA
    exact ⟨h.latticeMonodromyHom_eq_one_of_periodLattice_eq hσc p ha hΛ,
      ⟨a, ha, hinj, hΛ⟩, hs⟩
  · rintro ⟨-, ⟨a, ha, hinj, hΛ⟩, hs⟩
    exact ⟨a, (h.exists_injective_actionAngle_iff p hσc hι).2 ⟨ha, hinj, hΛ, hs⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
