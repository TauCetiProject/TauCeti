/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.WindingNumber
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# The spherical pendulum has no global action–angle coordinates around its focus–focus value

Let `F = (H, J)` be the energy–momentum map of the spherical pendulum, let `B` be the open set of
its regular values (`TauCeti.sphericalPendulumRegularValues`), and let `U ⊆ B` be open, so that over
`U` the map `F` is a regular Lagrangian torus fibration
(`TauCeti.isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec`). Suppose that `U`
contains a loop `ℓ` of regular values winding a nonzero number of times around the focus–focus
value `(1, 0)`, that is, whose direction `TauCeti.sphericalPendulumDirection` seen from `(1, 0)`
has nonzero degree. The fibration over `U` then has **no action–angle coordinates on `U × Tⁿ`**
(`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec`). No symplectic local
diffeomorphism `Φ` from the states over `U` into the cotangent bundle of a torus `(ℝ/pℤ)^ι` with
actions `a ∘ F` can be injective on each fibre of `F`, even if different fibres may have overlapping
images. This is Duistermaat's conclusion from the nontrivial Hamiltonian monodromy of the
pendulum. Every circle of regular values `(1 + r cos t, r sin t)` about
`(1, 0)` is such a loop, which gives the statements for an open set containing a circle
(`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_circle`).

The same holds on any open set `W` of states containing the preimage under `F` of such a loop
(`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_preimage_subset`), or of
such a circle of regular values
(`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_preimage_circle_subset`),
where now `W` need not be a union of fibres of `F` and the actions are a function of the values of
`F` on `W`. Since `F` is proper, it is a closed map, so `W` contains the full preimage of an open
set `U` of regular values containing the loop, and injectivity on each regular fibre in `W` gives
injectivity on each fibre over `U`.

Such coordinates would make the period lattice at every `b ∈ U` the lattice spanned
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
* `TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec`: there are no
  fibrewise injective action–angle coordinates over any open set of regular values containing a loop
  of nonzero winding number around `(1, 0)`.
* `TauCeti.not_forall_periodLattice_eq_closure_sphericalPendulum_of_circle`,
  `TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_circle`: the same over an
  open set of regular values containing a circle about `(1, 0)`.
* `TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_preimage_subset`,
  `TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_preimage_circle_subset`:
  there are no fibrewise injective action–angle coordinates on any neighbourhood of the preimage
  of a loop of nonzero winding number around `(1, 0)`, or of a circle of regular values about it.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 3 (the spherical pendulum).
* R. H. Cushman and L. M. Bates, *Global Aspects of Classical Integrable Systems*, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the spherical pendulum and its monodromy).
-/

public section

open Function Set Real TopologicalSpace
open TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
open scoped Manifold ContDiff Topology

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
  refine ⟨fun j ↦ g j ∘ Subtype.val, fun j b hb ↦ ⟨?_, ?_⟩⟩
  · exact contMDiffAt_subtype_iff.2 (TauCeti.contMDiffAt_extend_subtypeVal_iff
      (x := (⟨b, hb⟩ : U)) 0 |>.2 ((φ j).contMDiff.comp ha).contMDiffAt)
  · -- Both differentials are that of the extension `g j` on the plane.
    refine (Manifold.mvfderiv_comp_subtype_val (𝕜 := ℝ) (g j) b).trans
      ((Manifold.mvfderiv_extend_subtype_val (J := 𝓘(ℝ, Fin 2 → ℝ)) _ _ (⟨b, hb⟩ : U)).trans
        (ContinuousLinearMap.ext fun v ↦ ?_))
    rw [(φ j).mvfderiv_comp_apply ((ha.mdifferentiable one_ne_zero) _),
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    -- Both sides are `p • (daⱼ v)`; the tangent spaces of `ι → ℝ` are `ι → ℝ` itself.
    rfl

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
    ¬ ∀ b, (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec hU).periodLattice
        (isSymplectic_sphericalPendulumSymplecticForm.mpullback_subtype_val _).isClosed b =
      AddSubgroup.closure (range fun j ↦ p • (ContinuousLinearMap.proj j).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) a b : (Fin 2 → ℝ) →L[ℝ] ι → ℝ)) := by
  intro hΛ
  -- The functions `p aⱼ`, extended to the set `B` of all regular values, have differentials which
  -- span the period lattices over `B` at the points of `U`.
  obtain ⟨G, hG⟩ := exists_contMDiffAt_and_mvfderiv_eq p ha
  have hΛB (b : sphericalPendulumRegularValues) (hb : (b : Fin 2 → ℝ) ∈ U) :
      (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec le_rfl).periodLattice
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
    (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec le_rfl)
    (isSymplectic_sphericalPendulumSymplecticForm.mpullback_subtype_val _).isClosed _
    (U := {b | (b : Fin 2 → ℝ) ∈ U}) (fun j b hb ↦ (hG j b hb).1)
    (fun j b hb ↦ (hΛB b hb).ge (AddSubgroup.subset_closure (mem_range_self j)))
    (hΛB x₀ (by simpa using hℓU 0)) ℓ hℓU

/-- **Obstruction to action–angle coordinates on `U × Tⁿ`.** Let `U` be an open set of
regular values of the energy–momentum map `![H, J]` of the spherical pendulum containing a loop `ℓ`
of regular values whose winding number around the focus–focus value `(1, 0)`, the degree of its
direction `TauCeti.sphericalPendulumDirection`, is not zero. Then for no period `p > 0` and no
finite index type `ι` is there a symplectic local diffeomorphism `Φ` from the states over `U` into
the cotangent bundle of the torus `(ℝ/pℤ)^ι` which is injective on each energy–momentum fibre and
whose actions are a function `a` of the values of `![H, J]`. Such coordinates would contradict the
nontrivial Hamiltonian monodromy around `ℓ`. -/
theorem not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec
    (hU : U ≤ sphericalPendulumRegularValues) {x₀ : sphericalPendulumRegularValues}
    (ℓ : Path x₀ x₀) (hℓU : ∀ s, (ℓ s : Fin 2 → ℝ) ∈ U)
    (hℓ : Circle.degree (ℓ.map sphericalPendulumDirection.continuous) ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (a : U → ι → ℝ) (Φ : U.comap
        ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff.continuous⟩ →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b : U, InjOn Φ {y | sphericalPendulumEnergyMomentumMapVec y = b}) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
        ∀ y, CotangentBundle.torusActions p (Φ y) =
          a ⟨sphericalPendulumEnergyMomentumMapVec y, y.property⟩ := by
  rintro ⟨a, Φ, hΦ, hΦi, hΦσ, hΦa⟩
  have h := isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec hU
  -- Fibrewise injective coordinates frame the period lattices by the exact forms `p • daⱼ`.
  exact not_forall_periodLattice_eq_closure_sphericalPendulum hU ℓ hℓU hℓ p
    ((h.isSubmersion.contMDiff_of_actionAngle p hΦa h.surjective hΦ.contMDiff).of_le (by simp))
    (fun b ↦ h.periodLattice_eq_closure_of_actionAngle p _ hΦ hΦσ hΦa b
      ((hΦi b).mono fun y hy ↦ congrArg (Subtype.val : U → Fin 2 → ℝ) hy))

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
    ¬ ∀ b, (isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec hU).periodLattice
        (isSymplectic_sphericalPendulumSymplecticForm.mpullback_subtype_val _).isClosed b =
      AddSubgroup.closure (range fun j ↦ p • (ContinuousLinearMap.proj j).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ι → ℝ) a b : (Fin 2 → ℝ) →L[ℝ] ι → ℝ)) := by
  obtain ⟨x₀, ℓ, hℓU, hℓ⟩ := exists_path_degree_eq_one_of_circle hU hγU
  exact not_forall_periodLattice_eq_closure_sphericalPendulum hU ℓ hℓU (by simp [hℓ]) p ha

/-- **Obstruction to fibrewise injective action–angle coordinates around a circle.**
Let `U` be an open set of regular values of the energy–momentum map `![H, J]`
of the spherical pendulum containing a circle `γ(t) = (1 + r cos t, r sin t)` about the
focus–focus value `(1, 0)`. Then the regular Lagrangian torus fibration of the pendulum over `U` has
no action–angle coordinates on `U × Tⁿ`, in the sense of
`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec`. -/
theorem not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_circle
    (hU : U ≤ sphericalPendulumRegularValues) (hγU : ∀ t, ![1 + r * cos t, r * sin t] ∈ U)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (a : U → ι → ℝ) (Φ : U.comap
        ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff.continuous⟩ →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b : U, InjOn Φ {y | sphericalPendulumEnergyMomentumMapVec y = b}) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
        ∀ y, CotangentBundle.torusActions p (Φ y) =
          a ⟨sphericalPendulumEnergyMomentumMapVec y, y.property⟩ := by
  obtain ⟨x₀, ℓ, hℓU, hℓ⟩ := exists_path_degree_eq_one_of_circle hU hγU
  exact not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec hU ℓ hℓU (by simp [hℓ]) p

/-! ### Neighbourhoods of the preimage of a loop -/

/-- A neighbourhood `W` of the preimage under `![H, J]` of a set `S` of regular values contains the
full preimage of an open set of regular values containing `S`, since `![H, J]` is proper. -/
private theorem exists_le_and_subset_and_comap_le {W : Opens sphericalPendulumPhaseSpace}
    {S : Set (Fin 2 → ℝ)} (hS : S ⊆ sphericalPendulumRegularValues)
    (hSW : sphericalPendulumEnergyMomentumMapVec ⁻¹' S ⊆ W) :
    ∃ U : Opens (Fin 2 → ℝ), U ≤ sphericalPendulumRegularValues ∧ S ⊆ U ∧
      U.comap ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff.continuous⟩ ≤
        W := by
  have hF := isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff.continuous
  -- A closed map pulls the neighbourhoods of `S` back to those of its preimage.
  have hW : (W : Set sphericalPendulumPhaseSpace) ∈
      Filter.comap sphericalPendulumEnergyMomentumMapVec (𝓝ˢ S) := by
    rw [isProperMap_sphericalPendulumEnergyMomentumMapVec.isClosedMap.comap_nhdsSet_eq hF]
    exact W.isOpen.mem_nhdsSet.2 hSW
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.1 hW
  obtain ⟨V', hV'o, hSV', hV'V⟩ := mem_nhdsSet_iff_exists.1 hV
  exact ⟨⟨V', hV'o⟩ ⊓ sphericalPendulumRegularValues, inf_le_right,
    subset_inter hSV' hS, fun y hy ↦ hVW (hV'V hy.1)⟩

/-- Coordinates on `W` injective on each regular fibre restrict to fibrewise injective
coordinates over any open set `U` of regular values whose full preimage lies in `W`. -/
private theorem exists_actionAngle_comap_of_le {W : Opens sphericalPendulumPhaseSpace}
    (hU : U ≤ sphericalPendulumRegularValues)
    (hUW : U.comap
      ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff.continuous⟩ ≤ W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)]
    (h : ∃ (a : (Fin 2 → ℝ) → ι → ℝ) (Φ : W →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
        (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
        (∀ b : sphericalPendulumRegularValues,
          InjOn Φ {y | sphericalPendulumEnergyMomentumMapVec y = b}) ∧
          SmoothForm.mpullback Φ hΦ.contMDiff
              (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
                (ι → AddCircle p)) =
            SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
          ∀ y, CotangentBundle.torusActions p (Φ y) = a (sphericalPendulumEnergyMomentumMapVec y)) :
    ∃ (a : U → ι → ℝ) (Φ : U.comap
        ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff.continuous⟩ →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b : U, InjOn Φ {y | sphericalPendulumEnergyMomentumMapVec y = b}) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
        ∀ y, CotangentBundle.torusActions p (Φ y) =
          a ⟨sphericalPendulumEnergyMomentumMapVec y, y.property⟩ := by
  obtain ⟨a, Φ, hΦ, hΦi, hΦσ, hΦa⟩ := h
  have hi : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (Opens.inclusion hUW) :=
    isLocalDiffeomorph_inclusion hUW
  refine ⟨fun b ↦ a b, Φ ∘ Opens.inclusion hUW,
    fun y ↦ IsLocalDiffeomorphAt.comp (hf := hi y) (hg := hΦ _),
    fun b ↦ (hΦi ⟨b, hU b.property⟩).comp (Set.inclusion_injective hUW).injOn (fun _ hy ↦ hy),
    ?_, fun y ↦ hΦa _⟩
  -- Restrict both sides of `hΦσ` from `W` to the preimage of `U`.
  rw [← SmoothForm.mpullback_mpullback _ _ hi.contMDiff hΦ.contMDiff, hΦσ,
    SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ contMDiff_subtypeVal (Set.val_comp_inclusion hUW) _

/-- **Obstruction on a neighbourhood of the preimage of a loop.** Let `ℓ` be
a loop of regular values of the energy–momentum map `![H, J]` of the spherical pendulum whose
winding number around the focus–focus value `(1, 0)`, the degree of its direction
`TauCeti.sphericalPendulumDirection`, is not zero, and let `W` be an open set of states containing
every state whose value lies on `ℓ`. Then for no period `p > 0` and no finite index type `ι` is
there a symplectic local diffeomorphism `Φ` from `W` into the cotangent bundle of the torus
`(ℝ/pℤ)^ι` which is injective on the intersection of `W` with each regular fibre and whose actions
are a function `a` of the values of `![H, J]`. Unlike
`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec`, the set `W` need not be a
union of fibres of `![H, J]`. -/
theorem not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_preimage_subset
    {W : Opens sphericalPendulumPhaseSpace} {x₀ : sphericalPendulumRegularValues}
    (ℓ : Path x₀ x₀)
    (hℓW : sphericalPendulumEnergyMomentumMapVec ⁻¹' range (fun s ↦ (ℓ s : Fin 2 → ℝ)) ⊆ W)
    (hℓ : Circle.degree (ℓ.map sphericalPendulumDirection.continuous) ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (a : (Fin 2 → ℝ) → ι → ℝ) (Φ : W →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
        (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
        (∀ b : sphericalPendulumRegularValues,
          InjOn Φ {y | sphericalPendulumEnergyMomentumMapVec y = b}) ∧
          SmoothForm.mpullback Φ hΦ.contMDiff
              (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
                (ι → AddCircle p)) =
            SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
          ∀ y, CotangentBundle.torusActions p (Φ y) =
            a (sphericalPendulumEnergyMomentumMapVec y) := by
  intro h
  obtain ⟨U, hU, hℓU, hUW⟩ := exists_le_and_subset_and_comap_le
    (range_subset_iff.2 fun s ↦ (ℓ s).property) hℓW
  exact not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec hU ℓ
    (fun s ↦ hℓU (mem_range_self s)) hℓ p (exists_actionAngle_comap_of_le hU hUW p h)

/-- **Obstruction on a neighbourhood of the preimage of a circle.**
Let the circle `γ(t) = (1 + r cos t, r sin t)` about the focus–focus value
`(1, 0)` consist of regular values of the energy–momentum map `![H, J]` of the spherical pendulum,
and let `W` be an open set of states containing every state whose value lies on `γ`. Then there are
no fibrewise injective action–angle coordinates on `W`, in the sense of
`TauCeti.not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_preimage_subset`. -/
theorem not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_preimage_circle_subset
    {W : Opens sphericalPendulumPhaseSpace}
    (hγ : ∀ t, ![1 + r * cos t, r * sin t] ∈ sphericalPendulumRegularValues)
    (hγW :
      sphericalPendulumEnergyMomentumMapVec ⁻¹' range (fun t ↦ ![1 + r * cos t, r * sin t]) ⊆ W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (a : (Fin 2 → ℝ) → ι → ℝ) (Φ : W →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
        (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ)
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
        (∀ b : sphericalPendulumRegularValues,
          InjOn Φ {y | sphericalPendulumEnergyMomentumMapVec y = b}) ∧
          SmoothForm.mpullback Φ hΦ.contMDiff
              (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
                (ι → AddCircle p)) =
            SmoothForm.mpullback Subtype.val contMDiff_subtypeVal sphericalPendulumSymplecticForm ∧
          ∀ y, CotangentBundle.torusActions p (Φ y) =
            a (sphericalPendulumEnergyMomentumMapVec y) := by
  intro h
  obtain ⟨U, hU, hγU, hUW⟩ := exists_le_and_subset_and_comap_le (range_subset_iff.2 hγ) hγW
  exact not_exists_actionAngle_sphericalPendulumEnergyMomentumMapVec_of_circle hU
    (fun t ↦ hγU (mem_range_self t)) p (exists_actionAngle_comap_of_le hU hUW p h)

end TauCeti
