/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.WindingNumber
import Mathlib.Algebra.Group.Subgroup.Finsupp
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# The spherical pendulum has no global action–angle coordinates around its focus–focus value

Let `F = (H, J)` be the energy–momentum map of the spherical pendulum, let `B` be the open set of
its regular values (`TauCeti.sphericalPendulumRegularValues`), and let `U ⊆ B` be open, so that over
`U` the map `F` is a regular Lagrangian torus fibration
(`TauCeti.isLagrangianTorusFibration_sphericalPendulumEnergyMomentumVec`). Suppose that `U` contains
a loop `ℓ` of regular values winding a nonzero number of times around the focus–focus value
`(1, 0)`, that is, whose direction `TauCeti.sphericalPendulumDirection` seen from `(1, 0)` has
nonzero degree. This file proves that the fibration over `U` then has **no global action–angle
coordinates** (`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumVec`): there is no
injective local diffeomorphism `Φ` from the states over `U` into the cotangent bundle of a torus
`(ℝ/pℤ)^ι` pulling the canonical symplectic form back to the symplectic form of the pendulum, whose
actions are functions `a` of the values of `F`. This is Duistermaat's conclusion from the
nontrivial Hamiltonian monodromy of the pendulum. Every circle `(1 + r cos t, r sin t)` about
`(1, 0)` is such a loop, which gives the statements for an open set containing a circle
(`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumVec_of_circle`).

Global action–angle coordinates would make the period lattice at every `b ∈ U` the lattice spanned
by the covectors `p • daⱼ(b)` (`periodLattice_eq_closure_of_actionAngle`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`), so they would frame the
period lattices by exact one-forms. No `C¹` map `a` does that
(`TauCeti.not_forall_periodLattice_eq_closure_sphericalPendulum`). The period lattices over `U`
are those over `B` (`TauCeti.mem_periodLattice_sphericalPendulum_iff_of_le`), so the functions
`p aⱼ`, extended from `U` to `B`, have differentials which are periods at every point of `U`.
Transport of periods along `ℓ` follows these differentials
(`IsLagrangianTorusFibration.latticeMonodromy_mk_mvfderiv`), so it fixes the period lattice at the
base point of `ℓ`, which they span. But the linear monodromy of the fibration over `B` is faithful
(`TauCeti.latticeMonodromyHom_sphericalPendulum_injective`): transport around `ℓ` is trivial only
when `ℓ` is null-homotopic in `B`, that is when its winding number vanishes
(`TauCeti.fromPath_eq_one_iff_degree_map_sphericalPendulumDirection_eq_zero`).

## Main results

* `TauCeti.not_forall_periodLattice_eq_closure_sphericalPendulum`: the period lattices over an
  open set of regular values containing a loop of nonzero winding number around `(1, 0)` are not
  framed by exact forms.
* `TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumVec`: there are no global
  action–angle coordinates over any open set of regular values containing a loop of nonzero
  winding number around `(1, 0)`.
* `TauCeti.not_forall_periodLattice_eq_closure_sphericalPendulum_of_circle`,
  `TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumVec_of_circle`: the same over an
  open set of regular values containing a circle about `(1, 0)`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 3 (the spherical pendulum).
* R. H. Cushman and L. M. Bates, *Global Aspects of Classical Integrable Systems*, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the spherical pendulum and its monodromy).
-/

public section

open Function Set Real TopologicalSpace
open TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
open scoped Manifold ContDiff

namespace TauCeti

variable {U : Opens (Fin 2 → ℝ)}

/-- The functions `p aⱼ` on an open set `U` of regular values, extended to all regular values: they
are `C¹` at the points of `U`, with differential `p • daⱼ` there. -/
private theorem exists_contMDiffAt_and_mvfderiv_eq {ι : Type*} [Fintype ι] (p : ℝ)
    {a : U → ι → ℝ} (ha : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) 1 a) :
    ∃ G : ι → sphericalPendulumRegularValues → ℝ,
      ∀ (j : ι) (b : sphericalPendulumRegularValues) (hb : (b : Fin 2 → ℝ) ∈ U),
        ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) 1 (G j) b ∧
          mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (G j) b = p • (ContinuousLinearMap.proj j).comp
            (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) a ⟨b, hb⟩ : (Fin 2 → ℝ) →L[ℝ] ι → ℝ) := by
  -- Extend `p aⱼ` by zero to the plane, then restrict to the regular values.
  let φ (j : ι) : (ι → ℝ) →L[ℝ] ℝ := p • ContinuousLinearMap.proj j
  let g (j : ι) : (Fin 2 → ℝ) → ℝ := extend Subtype.val (φ j ∘ a) (0 : (Fin 2 → ℝ) → ℝ)
  have hgU (j : ι) : g j ∘ (Subtype.val : U → Fin 2 → ℝ) = φ j ∘ a :=
    funext fun c ↦ Subtype.val_injective.extend_apply _ _ c
  refine ⟨fun j ↦ g j ∘ Subtype.val, fun j b hb ↦ ⟨?_, ?_⟩⟩
  · have h : ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) 1 (g j ∘ (Subtype.val : U → Fin 2 → ℝ)) ⟨b, hb⟩ := by
      rw [hgU]
      exact ((φ j).contMDiff.comp ha).contMDiffAt
    exact contMDiffAt_subtype_iff.2 ((contMDiffAt_subtype_iff (U := U) (x := ⟨b, hb⟩)).1 h)
  · have e : mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (φ j ∘ a) ⟨b, hb⟩ =
        p • (ContinuousLinearMap.proj j).comp
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) a ⟨b, hb⟩ : (Fin 2 → ℝ) →L[ℝ] ι → ℝ) :=
      ContinuousLinearMap.ext fun v ↦ by
        rw [(φ j).mvfderiv_comp_apply ((ha.mdifferentiable one_ne_zero) _),
          mvfderiv_apply_eq_mfderiv_apply]
        -- Both sides are `p • (daⱼ v)`; the tangent spaces of `ι → ℝ` are `ι → ℝ` itself.
        rfl
    -- Both differentials are that of the extension `g j` on the plane.
    rw [← hgU] at e
    exact (Manifold.mvfderiv_comp_subtype_val (𝕜 := ℝ) (g j) b).trans
      ((Manifold.mvfderiv_comp_subtype_val (J := 𝓘(ℝ, Fin 2 → ℝ)) (U := U) (g j) ⟨b, hb⟩).symm.trans
        e)

/-- **The period lattices around the focus–focus value are not framed by exact forms.** Let `U`
be an open set of regular values of the energy–momentum map `![H, J]` of the spherical pendulum
containing a loop `ℓ` of regular values whose winding number around the focus–focus value `(1, 0)`,
the degree of its direction `TauCeti.sphericalPendulumDirection`, is not zero. Then no `C¹` map
`a : U → ℝ^ι` and no `p` make the covectors `p • daⱼ(b)` span the period lattice of the Lagrangian
torus fibration over `U` at every `b ∈ U`: transport of periods around `ℓ` would follow these
differentials and be trivial, whereas the monodromy of the pendulum is faithful. -/
theorem not_forall_periodLattice_eq_closure_sphericalPendulum
    (hU : U ≤ sphericalPendulumRegularValues) {x₀ : sphericalPendulumRegularValues}
    (ℓ : Path x₀ x₀) (hℓU : ∀ s, (ℓ s : Fin 2 → ℝ) ∈ U)
    (hℓ : Circle.degree (ℓ.map sphericalPendulumDirection.continuous) ≠ 0)
    {ι : Type*} [Fintype ι] (p : ℝ) {a : U → ι → ℝ}
    (ha : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) 1 a) :
    ¬ ∀ b, (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumVec hU).periodLattice
        (isSymplectic_sphericalPendulumSymplecticForm.mpullback_subtype_val _).isClosed b =
      AddSubgroup.closure (range fun j ↦ p • (ContinuousLinearMap.proj j).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) a b : (Fin 2 → ℝ) →L[ℝ] ι → ℝ)) := by
  intro hΛ
  -- The functions `p aⱼ`, extended to the set `B` of all regular values, have differentials which
  -- span the period lattices over `B` at the points of `U`.
  obtain ⟨G, hG⟩ := exists_contMDiffAt_and_mvfderiv_eq p ha
  have hΛB (b : sphericalPendulumRegularValues) (hb : (b : Fin 2 → ℝ) ∈ U) :
      (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumVec le_rfl).periodLattice
          (isSymplectic_sphericalPendulumSymplecticForm.mpullback_subtype_val _).isClosed b =
        AddSubgroup.closure (range fun j ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (G j) b) := by
    have hd (j : ι) := (hG j b hb).2
    ext α
    rw [← mem_periodLattice_sphericalPendulum_iff_of_le (U := U) hU le_rfl ⟨b, hb⟩, hΛ]
    simp only [hd]
    -- The two sides differ only in the types `TangentSpace` assigns to the covectors at `b` in `B`
    -- and at `b` in `U`, both the model space.
    exact Iff.rfl
  -- Transport around `ℓ` follows these differentials, so it is trivial. By faithfulness of the
  -- monodromy, `ℓ` is null-homotopic, so its winding number vanishes.
  refine hℓ ((fromPath_eq_one_iff_degree_map_sphericalPendulumDirection_eq_zero ℓ).1
    (latticeMonodromyHom_sphericalPendulum_injective x₀ ?_))
  rw [map_one]
  exact latticeMonodromyHom_fromPath_eq_one_of_periodLattice_eq_closure_mvfderiv
    (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumVec le_rfl)
    (isSymplectic_sphericalPendulumSymplecticForm.mpullback_subtype_val _).isClosed _
    (U := {b | (b : Fin 2 → ℝ) ∈ U}) (fun j b hb ↦ (hG j b hb).1) hΛB ℓ hℓU

/-- **The spherical pendulum has no global action–angle coordinates.** Let `U` be an open set of
regular values of the energy–momentum map `![H, J]` of the spherical pendulum containing a loop `ℓ`
of regular values whose winding number around the focus–focus value `(1, 0)`, the degree of its
direction `TauCeti.sphericalPendulumDirection`, is not zero. Then for no period `p > 0` and no
finite index type `ι` is there an injective local diffeomorphism `Φ` from the states over `U` into
the cotangent bundle of the torus `(ℝ/pℤ)^ι` which pulls the canonical symplectic form back to the
symplectic form of the pendulum and whose actions are a function `a` of the values of `![H, J]`:
the regular Lagrangian torus fibration of the pendulum over `U` has no global action–angle
coordinates, because its Hamiltonian monodromy around `ℓ` is nontrivial. -/
theorem not_exists_actionAngle_sphericalPendulumEnergyMomentumVec
    (hU : U ≤ sphericalPendulumRegularValues) {x₀ : sphericalPendulumRegularValues}
    (ℓ : Path x₀ x₀) (hℓU : ∀ s, (ℓ s : Fin 2 → ℝ) ∈ U)
    (hℓ : Circle.degree (ℓ.map sphericalPendulumDirection.continuous) ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (a : U → ι → ℝ) (Φ : U.comap
        ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumVec.contMDiff.continuous⟩ →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
        ∀ y, CotangentBundle.torusActions p (Φ y) =
          a ⟨sphericalPendulumEnergyMomentumVec y, y.property⟩ := by
  rintro ⟨a, Φ, hΦ, hΦi, hΦσ, hΦa⟩
  have h := isLagrangianTorusFibration_sphericalPendulumEnergyMomentumVec hU
  -- Global action–angle coordinates frame the period lattices by the exact forms `p • daⱼ`.
  exact not_forall_periodLattice_eq_closure_sphericalPendulum hU ℓ hℓU hℓ p
    ((h.contMDiff_of_actionAngle p hΦ hΦa).of_le (by simp))
    (h.periodLattice_eq_closure_of_actionAngle p _ hΦ hΦσ hΦa fun _ ↦ hΦi.injOn)

variable {r : ℝ}

/-- An open set of regular values containing a circle `γ(t) = (1 + r cos t, r sin t)` about
`(1, 0)` contains a loop of regular values of winding number one around `(1, 0)`: the circle,
traversed from `(1, |r|)`. -/
private theorem exists_path_degree_eq_one_of_circle (hU : U ≤ sphericalPendulumRegularValues)
    (hγU : ∀ t, ![1 + r * cos t, r * sin t] ∈ U) :
    ∃ (x₀ : sphericalPendulumRegularValues) (ℓ : Path x₀ x₀),
      (∀ s, (ℓ s : Fin 2 → ℝ) ∈ U) ∧
        Circle.degree (ℓ.map sphericalPendulumDirection.continuous) = 1 := by
  -- Only the circle of radius `|r|` traced by `γ` matters.
  have hγ (t : ℝ) : ![1 + |r| * cos t, |r| * sin t] ∈ U := by
    rcases le_or_gt 0 r with h | h
    · simpa [abs_of_nonneg h] using hγU t
    · simpa [abs_of_neg h, cos_add_pi, sin_add_pi] using hγU (t + π)
  have hγB (t : ℝ) := hU (hγ t)
  let x₀ : sphericalPendulumRegularValues := ⟨![1, |r|], by simpa using hγB (π / 2)⟩
  exact ⟨x₀, sphericalPendulumCircleLoop hγB (x₀ := x₀) rfl, fun s ↦ by
    simpa only [coe_sphericalPendulumCircleLoop_apply] using hγ _,
    degree_map_sphericalPendulumDirection_circle _
      (coe_sphericalPendulumCircleLoop_apply hγB (x₀ := x₀) rfl)⟩

/-- **The period lattices around a circle about the focus–focus value are not framed by exact
forms.** Let `U` be an open set of regular values of the energy–momentum map `![H, J]` of the
spherical pendulum containing a circle `γ(t) = (1 + r cos t, r sin t)` about the focus–focus value
`(1, 0)`. Then no `C¹` map `a : U → ℝ^ι` and no `p` make the covectors `p • daⱼ(b)` span the period
lattice of the Lagrangian torus fibration over `U` at every `b ∈ U`. -/
theorem not_forall_periodLattice_eq_closure_sphericalPendulum_of_circle
    (hU : U ≤ sphericalPendulumRegularValues) (hγU : ∀ t, ![1 + r * cos t, r * sin t] ∈ U)
    {ι : Type*} [Fintype ι] (p : ℝ) {a : U → ι → ℝ}
    (ha : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) 1 a) :
    ¬ ∀ b, (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumVec hU).periodLattice
        (isSymplectic_sphericalPendulumSymplecticForm.mpullback_subtype_val _).isClosed b =
      AddSubgroup.closure (range fun j ↦ p • (ContinuousLinearMap.proj j).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) a b : (Fin 2 → ℝ) →L[ℝ] ι → ℝ)) := by
  obtain ⟨x₀, ℓ, hℓU, hℓ⟩ := exists_path_degree_eq_one_of_circle hU hγU
  exact not_forall_periodLattice_eq_closure_sphericalPendulum hU ℓ hℓU (by simp [hℓ]) p ha

/-- **The spherical pendulum has no global action–angle coordinates around a circle about the
focus–focus value.** Let `U` be an open set of regular values of the energy–momentum map `![H, J]`
of the spherical pendulum containing a circle `γ(t) = (1 + r cos t, r sin t)` about the
focus–focus value `(1, 0)`. Then the regular Lagrangian torus fibration of the pendulum over `U` has
no global action–angle coordinates, in the sense of
`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumVec`. -/
theorem not_exists_actionAngle_sphericalPendulumEnergyMomentumVec_of_circle
    (hU : U ≤ sphericalPendulumRegularValues) (hγU : ∀ t, ![1 + r * cos t, r * sin t] ∈ U)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (a : U → ι → ℝ) (Φ : U.comap
        ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumVec.contMDiff.continuous⟩ →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
        ∀ y, CotangentBundle.torusActions p (Φ y) =
          a ⟨sphericalPendulumEnergyMomentumVec y, y.property⟩ := by
  obtain ⟨x₀, ℓ, hℓU, hℓ⟩ := exists_path_degree_eq_one_of_circle hU hγU
  exact not_exists_actionAngle_sphericalPendulumEnergyMomentumVec hU ℓ hℓU (by simp [hℓ]) p

end TauCeti
