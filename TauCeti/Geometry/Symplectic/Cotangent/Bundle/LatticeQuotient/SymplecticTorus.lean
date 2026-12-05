/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.PeriodLattice
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Compact
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality

/-!
# The standard symplectic torus as a cotangent lattice quotient

Let `p > 0`, let `Tⁿ = ι → AddCircle p` be the torus with coordinates `φ_j`, and let
`T²ⁿ = ι ⊕ ι → AddCircle p` be the torus with coordinates `θ_j = x (inl j)` and `φ_j = x (inr j)`,
carrying its standard symplectic form `σ = ∑ j, dθ_j ∧ dφ_j` (`TauCeti.torusSymplecticForm`). The
projection `(θ, φ) ↦ φ` is the simplest regular Lagrangian torus fibration over a compact base.
This file identifies it with the model torus bundle `T*Tⁿ / Λ` of action–angle theory, for the
lattice `Λ = ⊕ j, p ℤ dφ_j` spanned by the **period forms** `p • dφ_j`
(`TauCeti.torusPeriodForm`), which form a global frame of closed one-forms
(`TauCeti.isLocalFrameOn_torusPeriodForm`, `TauCeti.isClosed_torusPeriodForm`).

* **The model.** The map `T*Tⁿ / Λ → T²ⁿ` sending the class of a covector `ξ` over `[φ]` with
  actions `I_j = ξ(e_j)` (`TauCeti.CotangentBundle.torusActions`) to `θ = [-I]`, `φ = [φ]` is well
  defined, since the lattice translations shift the actions by `p ℤ^ι`, and it is a diffeomorphism
  (`TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph`). Its inverse sends `(θ, φ)` to the
  class of the covector `-∑ j, θ_j dφ_j` at `[φ]`, that is `p_φ = -θ`
  (`TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph_symm_apply`). It covers the identity
  of `Tⁿ` (`TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph_apply_inr`) and pulls `σ` back
  to the symplectic form of `T*Tⁿ / Λ` descended from `ω = -dλ`
  (`TauCeti.CotangentBundle.LatticeQuotient.mpullback_torusDiffeomorph_torusSymplecticForm`). On
  the cover `κ(φ, I) = ∑ j, I_j dφ_j` (`TauCeti.CotangentBundle.actionAngleCover`) both sides are
  `∑ j, dφ_j ∧ dI_j`, which is `∑ j, dθ_j ∧ dφ_j` for `θ = -I`.
* **Consequences for the fibration.** Transporting the properties of `T*Tⁿ / Λ → Tⁿ` along this
  symplectomorphism, `(θ, φ) ↦ φ` is a regular Lagrangian torus fibration of `(T²ⁿ, σ)`
  (`TauCeti.isLagrangianTorusFibration_torusSymplecticForm`). Its period lattice at every point is
  spanned by the global closed coframe `p • dφ_j` (`TauCeti.periodLattice_torusSymplecticForm`), so
  its linear monodromy is trivial, and the section `θ = 0` is Lagrangian
  (`TauCeti.isLagrangianMap_torusSymplecticForm_sumElim_zero`), so its Lagrangian class vanishes
  (`TauCeti.lagrangianClass_torusSymplecticForm`). Nevertheless, for `n ≥ 1` no real
  functions on `Tⁿ` have differentials spanning its period lattice
  (`TauCeti.not_forall_periodLattice_le_closure_torusSymplecticForm`): the action `φ` is
  circle-valued, and its period forms `p • dφ_j` are closed but not exact. For `p = 2π` and a single
  index this is the fibration `T² → S¹`, `(θ, φ) ↦ φ`, with `σ = dθ ∧ dφ`, identified with
  `T*S¹ / 2πℤ dφ`.

## Main definitions

* `TauCeti.torusPeriodForm p j`: the period form `p • dφ_j` of the torus `ι → AddCircle p`.
* `TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph p`: the diffeomorphism
  `T*Tⁿ / Λ ≃ T²ⁿ`, `[ξ] ↦ ([-I(ξ)], π ξ)`.

## Main results

* `TauCeti.CotangentBundle.LatticeQuotient.mpullback_torusDiffeomorph_torusSymplecticForm`: the
  diffeomorphism is symplectic.
* `TauCeti.isLagrangianTorusFibration_torusSymplecticForm`: `(θ, φ) ↦ φ` is a regular Lagrangian
  torus fibration of `(T²ⁿ, σ)`.
* `TauCeti.periodLattice_torusSymplecticForm`: its period lattice is `⊕ j, p ℤ dφ_j`.
* `TauCeti.isLagrangianMap_torusSymplecticForm_sumElim_zero`: the section `θ = 0` is Lagrangian.
* `TauCeti.lagrangianClass_torusSymplecticForm`: the Lagrangian class vanishes.
* `TauCeti.not_forall_periodLattice_le_closure_torusSymplecticForm`: there are no global real
  action coordinates.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706 (the torus bundle `T*B/Λ` and the obstructions to global action–angle coordinates).
-/

public section

noncomputable section

open Bundle Set Function
open scoped Manifold ContDiff

namespace TauCeti

variable (p : ℝ) [Fact (0 < p)] {ι : Type*} [Fintype ι]

/-! ### The period coframe of the torus -/

/-- The **period forms** `p • dφ_j` of the torus `ι → AddCircle p`: the coordinate time forms
scaled by the period. Their integer combinations `∑ j, k_j p dφ_j` form the period lattice of the
fibration `(θ, φ) ↦ φ` of the standard symplectic torus `ι ⊕ ι → AddCircle p`
(`TauCeti.periodLattice_torusSymplecticForm`). -/
def torusPeriodForm (j : ι) :
    SmoothForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p) ℝ 1 :=
  p • torusTimeForm (fun _ ↦ p) j

/-- The period form `p • dφ_j` sends a tangent vector `v : ι → ℝ` of the torus to `p * v j`. -/
theorem degreeOneEquiv_torusPeriodForm_apply (j : ι) (x : ι → AddCircle p)
    (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :
    SmoothForm.degreeOneEquiv (torusPeriodForm p j) x v = p * v j := by
  rw [SmoothForm.degreeOneEquiv_apply_apply]
  simp [torusPeriodForm]

/-- The period form `p • dφ_j` evaluates the one-element family `![v]` to `p * v j`; this is the
simp normal form of `degreeOneEquiv_torusPeriodForm_apply`. -/
@[simp]
theorem torusPeriodForm_apply_vec (j : ι) (x : ι → AddCircle p)
    (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :
    (torusPeriodForm p j).val x ![v] = p * v j := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, degreeOneEquiv_torusPeriodForm_apply]

/-- The period forms of the torus are closed. -/
theorem isClosed_torusPeriodForm (j : ι) : (torusPeriodForm p j).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, torusPeriodForm, map_smul,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (isClosed_torusTimeForm _ j), smul_zero]

/-- The period forms `p • dφ_j` form a global frame of the cotangent bundle of the torus, being
nonzero multiples of the coordinate time forms. -/
theorem isLocalFrameOn_torusPeriodForm :
    IsLocalFrameOn (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ((ι → ℝ) →L[ℝ] ℝ) ∞
      (fun j : ι ↦ ⇑(SmoothForm.degreeOneEquiv (torusPeriodForm p j))) univ := by
  have hp : p ≠ 0 := (Fact.out : 0 < p).ne'
  refine isLocalFrameOn_degreeOneEquiv_iff.2 fun x hx ↦ ?_
  obtain ⟨hli, hspan⟩ :=
    isLocalFrameOn_degreeOneEquiv_iff.1 (isLocalFrameOn_torusTimeForm fun _ : ι ↦ p) x hx
  have hsmul : (fun j ↦ SmoothForm.degreeOneEquiv (torusPeriodForm p j) x) =
      fun j ↦ p • SmoothForm.degreeOneEquiv (torusTimeForm (fun _ ↦ p) j) x := by
    funext j
    rw [torusPeriodForm, map_smul]
    -- The value at `x` of a scalar multiple of a section is the multiple of its value.
    rfl
  rw [hsmul]
  refine ⟨hli.units_smul fun _ ↦ Units.mk0 p hp, hspan.trans (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨j, rfl⟩
  have h := Submodule.smul_mem _ p⁻¹ (Submodule.subset_span (R := ℝ) (mem_range_self (f :=
    fun j ↦ p • SmoothForm.degreeOneEquiv (torusTimeForm (fun _ ↦ p) j) x) j))
  rwa [inv_smul_smul₀ hp] at h

namespace CotangentBundle

namespace LatticeQuotient

open LatticeCover

/-! ### The cover -/

/-- The linear isomorphism `(φ, I) ↦ (-I, φ)` from `ℝ^ι × ℝ^ι` onto `ℝ^(ι ⊕ ι)`: the left copy of
`ι` receives the negated actions and the right copy the angles of the base. -/
private def anglesActionsEquiv : ((ι → ℝ) × (ι → ℝ)) ≃L[ℝ] (ι ⊕ ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ Sum.elim (-x.2) x.1
      invFun := fun t ↦ (fun j ↦ t (.inr j), fun j ↦ -t (.inl j))
      map_add' := fun x y ↦ by ext (i | i) <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext (i | i) <;> simp
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun t ↦ by ext (i | i) <;> simp }

private theorem anglesActionsEquiv_apply (x : (ι → ℝ) × (ι → ℝ)) :
    anglesActionsEquiv (ι := ι) x = Sum.elim (-x.2) x.1 :=
  (rfl)

/-- The comparison map after the cover, `(φ, I) ↦ ([-I], [φ])`. -/
private def torusCoverMap : (ι → ℝ) × (ι → ℝ) → ι ⊕ ι → AddCircle p :=
  (fun t i ↦ (t i : AddCircle p)) ∘ anglesActionsEquiv

private theorem hasMFDerivAt_torusCoverMap (x : (ι → ℝ) × (ι → ℝ)) :
    HasMFDerivAt 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (torusCoverMap (ι := ι) p) x
      ((ContinuousLinearMap.id ℝ (ι ⊕ ι → ℝ)).comp
        (anglesActionsEquiv (ι := ι) : (ι → ℝ) × (ι → ℝ) →L[ℝ] ι ⊕ ι → ℝ)) :=
  (AddCircle.hasMFDerivAt_coe_pi (fun _ : ι ⊕ ι ↦ p) _).comp x
    (anglesActionsEquiv (ι := ι) : (ι → ℝ) × (ι → ℝ) →L[ℝ] ι ⊕ ι → ℝ).hasMFDerivAt

private theorem mfderiv_torusCoverMap_apply (x : (ι → ℝ) × (ι → ℝ))
    (v : TangentSpace 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) x) :
    mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (torusCoverMap (ι := ι) p) x v = Sum.elim (-v.2) v.1 := by
  rw [(hasMFDerivAt_torusCoverMap p x).mfderiv]
  -- The tangent spaces of the model spaces are the spaces themselves, and the composite with the
  -- identity applies `anglesActionsEquiv`, which is `(φ, I) ↦ (-I, φ)` by definition.
  rfl

private theorem isLocalDiffeomorph_torusCoverMap :
    IsLocalDiffeomorph 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) ∞
      (torusCoverMap (ι := ι) p) := fun x ↦
  ((anglesActionsEquiv (ι := ι)).toDiffeomorph.isLocalDiffeomorph x).comp
    (hg := AddCircle.isLocalDiffeomorph_coe_pi (fun _ : ι ⊕ ι ↦ p) ∞ _)

private theorem isLocalDiffeomorph_mk_comp_actionAngleCover :
    IsLocalDiffeomorph 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (mk (isLocalFrameOn_torusPeriodForm p) ∘ actionAngleCover (ι := ι) p) := fun x ↦
  (isLocalDiffeomorph_actionAngleCover p x).comp (hg := isLocalDiffeomorph_mk _ _)

private theorem surjective_mk_comp_actionAngleCover :
    Surjective (mk (isLocalFrameOn_torusPeriodForm p) ∘ actionAngleCover (ι := ι) p) :=
  (mk_surjective _).comp (surjective_actionAngleCover p)

/-- On the cover `κ`, the standard form of the torus pulled back along the comparison map is the
canonical form `∑ j, dφ_j ∧ dI_j` of `T*Tⁿ`. -/
private theorem mpullback_torusCoverMap_torusSymplecticForm :
    SmoothForm.mpullback (torusCoverMap (ι := ι) p) (isLocalDiffeomorph_torusCoverMap p).contMDiff
        (torusSymplecticForm fun _ ↦ p) =
      SmoothForm.mpullback (actionAngleCover p) (contMDiff_actionAngleCover p)
        (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)) := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    eval₂_symplecticForm_mfderiv_actionAngleCover, mfderiv_torusCoverMap_apply,
    mfderiv_torusCoverMap_apply]
  refine (eval₂_torusSymplecticForm _ _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  ring

/-! ### The comparison map -/

/-- The comparison map on a covector `ξ` of `Tⁿ`: the angles `θ = [-I(ξ)]`, for the actions
`I_j(ξ) = ξ(e_j)`, and the base point. -/
private def toTorusCover
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    ι ⊕ ι → AddCircle p :=
  Sum.elim (fun j ↦ ((-z.snd (Pi.basisFun ℝ ι j) : ℝ) : AddCircle p)) z.proj

private theorem toTorusCover_eq [DecidableEq ι]
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    toTorusCover p z = Sum.elim (fun j ↦ ((-torusActions p z j : ℝ) : AddCircle p)) z.proj := by
  simp only [toTorusCover, torusActions_apply, Pi.basisFun_apply]

/-- Translating a covector by `∑ i, k_i p dφ_i` shifts its actions by `p k`. -/
private theorem torusActions_add_sum [DecidableEq ι]
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) (k : ι → ℤ) :
    torusActions p
        ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (torusPeriodForm p i) z.proj⟩ =
      torusActions p z + fun j ↦ k j * p := by
  funext j
  -- Evaluate the translated covector on the `j`-th coordinate vector, a tangent vector at `z.proj`.
  let v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) z.proj := Pi.single j 1
  have hv : (z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (torusPeriodForm p i) z.proj) v =
      z.snd v + k j * p := by
    rw [add_apply, sum_apply]
    simp only [smul_apply, degreeOneEquiv_torusPeriodForm_apply, smul_eq_mul]
    simp [v, Pi.single_apply, mul_comm]
  rw [Pi.add_apply, torusActions_apply, torusActions_apply]
  exact hv

/-- Translating a covector by a lattice vector does not change its comparison map. -/
private theorem toTorusCover_add_sum
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) (k : ι → ℤ) :
    toTorusCover p
        ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (torusPeriodForm p i) z.proj⟩ =
      toTorusCover p z := by
  classical
  simp only [toTorusCover_eq, torusActions_add_sum]
  congr 1
  funext j
  rw [Pi.add_apply, neg_add, AddCircle.coe_add, ← neg_mul, ← Int.cast_neg, ← zsmul_eq_mul,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Raising the actions by `p m`, `m ∈ ℤ^ι`, does not change the class of a covector. -/
private theorem mk_actionAngleCover_add (θ I : ι → ℝ) (m : ι → ℤ) :
    mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (θ, I + fun j ↦ m j * p)) =
      mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (θ, I)) := by
  classical
  refine (mk_eq_mk_iff _).2 ⟨m, ext_torusActions p (by simp) ?_⟩
  rw [torusActions_add_sum, torusActions_actionAngleCover, torusActions_actionAngleCover]

/-- The comparison map `T*Tⁿ / Λ → T²ⁿ`, `[ξ] ↦ ([-I(ξ)], π ξ)`. -/
private def toTorus
    (z : LatticeQuotient (torusPeriodForm p) (isLocalFrameOn_torusPeriodForm (ι := ι) p)) :
    ι ⊕ ι → AddCircle p :=
  Quotient.liftOn z (fun w ↦ toTorusCover p ((ofCotangent _).symm w)) fun z w h ↦ by
    have hzw : mk (isLocalFrameOn_torusPeriodForm p) ((ofCotangent _).symm z) =
        mk (isLocalFrameOn_torusPeriodForm p) ((ofCotangent _).symm w) := by
      simpa only [mk_def, Equiv.apply_symm_apply] using Quotient.sound h
    obtain ⟨k, hk⟩ := (mk_eq_mk_iff _).1 hzw
    rw [hk]
    exact toTorusCover_add_sum p _ k

private theorem toTorus_mk
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    toTorus p (mk (isLocalFrameOn_torusPeriodForm p) z) = toTorusCover p z := by
  rw [mk_def]
  exact congrArg (toTorusCover p) ((ofCotangent _).symm_apply_apply z)

private theorem toTorus_mk_actionAngleCover (θ I : ι → ℝ) :
    toTorus p (mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (θ, I))) =
      Sum.elim (fun j ↦ ((-I j : ℝ) : AddCircle p)) fun j ↦ (θ j : AddCircle p) := by
  classical
  rw [toTorus_mk, toTorusCover_eq, torusActions_actionAngleCover, proj_actionAngleCover]

private theorem toTorus_comp_mk_comp_actionAngleCover :
    toTorus p ∘ (mk (isLocalFrameOn_torusPeriodForm p) ∘ actionAngleCover (ι := ι) p) =
      torusCoverMap p := funext fun x ↦ by
  rw [comp_apply, comp_apply, toTorus_mk_actionAngleCover]
  funext i
  cases i <;> simp [torusCoverMap, anglesActionsEquiv_apply]

private theorem isLocalDiffeomorph_toTorus :
    IsLocalDiffeomorph ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) ∞ (toTorus (ι := ι) p) := fun z ↦ by
  obtain ⟨x, rfl⟩ := surjective_mk_comp_actionAngleCover p z
  have h := isLocalDiffeomorph_torusCoverMap p x
  rw [← toTorus_comp_mk_comp_actionAngleCover p] at h
  exact h.of_comp_right (isLocalDiffeomorph_mk_comp_actionAngleCover p x)

private theorem bijective_toTorus : Bijective (toTorus (ι := ι) p) := by
  refine ⟨fun z z' hzz' ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨⟨θ, I⟩, rfl⟩ := surjective_mk_comp_actionAngleCover p z
    obtain ⟨⟨θ', I'⟩, rfl⟩ := surjective_mk_comp_actionAngleCover p z'
    simp only [comp_apply, toTorus_mk_actionAngleCover] at hzz' ⊢
    have hθ : (fun j ↦ (θ j : AddCircle p)) = fun j ↦ (θ' j : AddCircle p) :=
      funext fun j ↦ congrFun hzz' (.inr j)
    have hI : (fun j ↦ ((-I j : ℝ) : AddCircle p)) = fun j ↦ ((-I' j : ℝ) : AddCircle p) :=
      funext fun j ↦ congrFun hzz' (.inl j)
    -- Actions with the same classes in the torus differ by `p ℤ^ι`.
    obtain ⟨-, m, hm⟩ :=
      (actionAngleCover_eq_actionAngleCover_iff p).1 (actionAngleCover_congr_coe p hI 0)
    have hII' : I = I' + fun j ↦ m j * p := by
      funext j
      have hj := congrFun hm j
      simp only [Pi.add_apply] at hj ⊢
      linarith
    rw [actionAngleCover_congr_coe p hθ, hII', mk_actionAngleCover_add]
  · choose t ht using fun i ↦ QuotientAddGroup.mk_surjective (y i)
    refine ⟨mk _ (actionAngleCover p (anglesActionsEquiv.symm t)), ?_⟩
    have h := congrFun (toTorus_comp_mk_comp_actionAngleCover (ι := ι) p)
      (anglesActionsEquiv.symm t)
    simp only [comp_apply, torusCoverMap, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.trans (funext ht)

/-! ### The diffeomorphism -/

/-- **The standard symplectic torus as a lattice quotient.** For the lattice `Λ` spanned by the
period forms `p • dφ_j` of the torus `Tⁿ = ι → AddCircle p`, the diffeomorphism
`T*Tⁿ / Λ ≃ (ι ⊕ ι → AddCircle p)` sends the class of a covector `ξ` with actions `I(ξ)` to the
angles `θ = [-I(ξ)]` and the base point `φ = π ξ`. It is symplectic for the standard form
`∑ j, dθ_j ∧ dφ_j` of the torus
(`TauCeti.CotangentBundle.LatticeQuotient.mpullback_torusDiffeomorph_torusSymplecticForm`). -/
def torusDiffeomorph :
    LatticeQuotient (torusPeriodForm p) (isLocalFrameOn_torusPeriodForm (ι := ι) p) ≃ₘ⟮
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ),
      ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)⟯ (ι ⊕ ι → AddCircle p) :=
  (isLocalDiffeomorph_toTorus p).diffeomorphOfBijective (bijective_toTorus p)

/-- The diffeomorphism sends the class of a covector `ξ` to `([-I(ξ)], π ξ)`. -/
@[simp]
theorem torusDiffeomorph_mk [DecidableEq ι]
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    torusDiffeomorph p (mk (isLocalFrameOn_torusPeriodForm p) z) =
      Sum.elim (fun j ↦ ((-torusActions p z j : ℝ) : AddCircle p)) z.proj := by
  rw [torusDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective, toTorus_mk, toTorusCover_eq]

/-- The diffeomorphism sends the class of `κ(φ, I) = ∑ j, I_j dφ_j` to `([-I], [φ])`. -/
theorem torusDiffeomorph_mk_actionAngleCover (φ I : ι → ℝ) :
    torusDiffeomorph p (mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (φ, I))) =
      Sum.elim (fun j ↦ ((-I j : ℝ) : AddCircle p)) fun j ↦ (φ j : AddCircle p) := by
  rw [torusDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective,
    toTorus_mk_actionAngleCover]

/-- The inverse diffeomorphism sends `(θ, φ)` to the class of the covector `-∑ j, θ_j dφ_j` at
`[φ]`, with momenta `p_φ = -θ`. -/
theorem torusDiffeomorph_symm_apply (θ φ : ι → ℝ) :
    (torusDiffeomorph p).symm
        (Sum.elim (fun j ↦ (θ j : AddCircle p)) fun j ↦ (φ j : AddCircle p)) =
      mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (φ, -θ)) := by
  have h := torusDiffeomorph_mk_actionAngleCover p φ (-θ)
  simp only [Pi.neg_apply, neg_neg] at h
  rw [← h, Diffeomorph.symm_apply_apply]

/-- **The diffeomorphism covers the identity of the base**: the `φ`-coordinates of the image of a
class are its base point. -/
@[simp]
theorem torusDiffeomorph_apply_inr
    (z : LatticeQuotient (torusPeriodForm p) (isLocalFrameOn_torusPeriodForm (ι := ι) p)) (j : ι) :
    torusDiffeomorph p z (.inr j) = proj (isLocalFrameOn_torusPeriodForm p) z j := by
  classical
  obtain ⟨z, rfl⟩ := mk_surjective _ z
  simp

/-- **The comparison diffeomorphism is symplectic**: it pulls the standard symplectic form
`∑ j, dθ_j ∧ dφ_j` of `ι ⊕ ι → AddCircle p` back to the symplectic form of `T*Tⁿ / Λ` descended
from the canonical form `ω = -dλ`. -/
theorem mpullback_torusDiffeomorph_torusSymplecticForm :
    SmoothForm.mpullback (torusDiffeomorph (ι := ι) p) (torusDiffeomorph p).contMDiff
        (torusSymplecticForm fun _ ↦ p) =
      symplecticForm (isLocalFrameOn_torusPeriodForm p) (isClosed_torusPeriodForm p) := by
  have hΨ := isLocalDiffeomorph_mk_comp_actionAngleCover (ι := ι) p
  -- Both forms pull back along the cover `(φ, I) ↦ [κ(φ, I)]` to `∑ j, dφ_j ∧ dI_j`.
  have key : SmoothForm.mpullback _ hΨ.contMDiff
      (SmoothForm.mpullback (torusDiffeomorph (ι := ι) p) (torusDiffeomorph (ι := ι) p).contMDiff
        (torusSymplecticForm fun _ ↦ p)) =
      SmoothForm.mpullback _ hΨ.contMDiff
        (symplecticForm (isLocalFrameOn_torusPeriodForm p) (isClosed_torusPeriodForm p)) := by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq hΨ.contMDiff (torusDiffeomorph p).contMDiff
      contMDiff_id (isLocalDiffeomorph_torusCoverMap p).contMDiff
      (by rw [torusDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
          exact toTorus_comp_mk_comp_actionAngleCover p),
      SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_torusCoverMap_torusSymplecticForm,
      ← mpullback_mk_symplecticForm (isLocalFrameOn_torusPeriodForm p)
        (isClosed_torusPeriodForm p), SmoothForm.mpullback_mpullback]
  refine Subtype.ext (hΨ.mpullback_injective (by simp) (surjective_mk_comp_actionAngleCover p) ?_)
  rw [← SmoothForm.coe_mpullback _ hΨ.contMDiff, ← SmoothForm.coe_mpullback _ hΨ.contMDiff, key]

end LatticeQuotient

end CotangentBundle

/-! ### The fibration of the standard symplectic torus -/

open CotangentBundle LatticeQuotient

/-- The inverse comparison diffeomorphism pulls the descended form of `T*Tⁿ / Λ` back to the
standard symplectic form of the torus. -/
private theorem mpullback_torusDiffeomorph_symm_symplecticForm :
    SmoothForm.mpullback (torusDiffeomorph (ι := ι) p).symm
        (torusDiffeomorph (ι := ι) p).symm.contMDiff
        (symplecticForm (isLocalFrameOn_torusPeriodForm p) (isClosed_torusPeriodForm p)) =
      torusSymplecticForm fun _ ↦ p := by
  rw [← mpullback_torusDiffeomorph_torusSymplecticForm,
    SmoothForm.mpullback_mpullback_of_comp_eq (torusDiffeomorph (ι := ι) p).symm.contMDiff
      (torusDiffeomorph p).contMDiff contMDiff_id contMDiff_id
      (funext (torusDiffeomorph p).apply_symm_apply),
    SmoothForm.mpullback_id, LinearMap.id_apply, LinearMap.id_apply]

/-- **The standard symplectic torus fibres over its `φ`-coordinates.** The projection
`(θ, φ) ↦ φ` of `ι ⊕ ι → AddCircle p` onto `ι → AddCircle p` is a regular Lagrangian torus
fibration for the standard symplectic form `∑ j, dθ_j ∧ dφ_j`. -/
theorem isLagrangianTorusFibration_torusSymplecticForm :
    (isSymplectic_torusSymplecticForm fun _ : ι ⊕ ι ↦ p).isNondegenerate.IsLagrangianTorusFibration
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) fun x j ↦ x (.inr j) := by
  have h := (isLagrangianTorusFibration_proj (isLocalFrameOn_torusPeriodForm p)
    (isClosed_torusPeriodForm p)).comp_diffeomorph
      (hσ := (isSymplectic_torusSymplecticForm _).isNondegenerate)
      (torusDiffeomorph (ι := ι) p).symm
      (mpullback_torusDiffeomorph_symm_symplecticForm p)
  have hπ : proj (isLocalFrameOn_torusPeriodForm p) ∘ (torusDiffeomorph (ι := ι) p).symm =
      fun x j ↦ x (.inr j) := funext fun x ↦ funext fun j ↦ by
    rw [comp_apply, ← torusDiffeomorph_apply_inr, Diffeomorph.apply_symm_apply]
  rwa [hπ] at h

/-- **Trivial linear monodromy.** The period lattice of the fibration `(θ, φ) ↦ φ` of the standard
symplectic torus `ι ⊕ ι → AddCircle p` at every point `b` is `⊕ j, p ℤ dφ_j`, spanned over `ℤ` by
the global closed coframe of the period forms `p • dφ_j`. -/
theorem periodLattice_torusSymplecticForm (b : ι → AddCircle p) :
    (isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p).periodLattice
        (isSymplectic_torusSymplecticForm _).isClosed b =
      AddSubgroup.closure
        (range fun j ↦ (SmoothForm.degreeOneEquiv (torusPeriodForm p j) b : (ι → ℝ) →L[ℝ] ℝ)) := by
  have hπ : (fun x j ↦ x (.inr j)) ∘ torusDiffeomorph (ι := ι) p =
      proj (isLocalFrameOn_torusPeriodForm p) :=
    funext fun z ↦ funext fun j ↦ torusDiffeomorph_apply_inr p z j
  refine ((isLagrangianTorusFibration_proj (isLocalFrameOn_torusPeriodForm p)
    (isClosed_torusPeriodForm p)).periodLattice_eq_of_comp_eq
      (isSymplectic_symplecticForm (isLocalFrameOn_torusPeriodForm p)
        (isClosed_torusPeriodForm p)).isClosed
      (isSymplectic_torusSymplecticForm _).isClosed
      (torusDiffeomorph (ι := ι) p).contMDiff (mpullback_torusDiffeomorph_torusSymplecticForm p)
      (fun z ↦ ((torusDiffeomorph (ι := ι) p).isLocalDiffeomorph.isInvertible_mfderiv (by simp)
        z).surjective) hπ (isLagrangianTorusFibration_torusSymplecticForm p)
      (torusDiffeomorph (ι := ι) p).injective.injOn).trans ?_
  exact periodLattice_eq_closure (isLocalFrameOn_torusPeriodForm p) (isClosed_torusPeriodForm p) b

/-- **A Lagrangian section.** The section `φ ↦ (0, φ)` of the fibration `(θ, φ) ↦ φ` of the
standard symplectic torus is a Lagrangian map. -/
theorem isLagrangianMap_torusSymplecticForm_sumElim_zero :
    (isSymplectic_torusSymplecticForm fun _ : ι ⊕ ι ↦ p).isNondegenerate.IsLagrangianMap
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) fun φ : ι → AddCircle p ↦ Sum.elim 0 φ := by
  classical
  -- The section is the image of the zero section of `T*Tⁿ / Λ`, which is Lagrangian.
  have hsec : (fun φ : ι → AddCircle p ↦ Sum.elim (0 : ι → AddCircle p) φ) =
      torusDiffeomorph (ι := ι) p ∘
      fun φ ↦ mk (isLocalFrameOn_torusPeriodForm p) (TotalSpace.mk' ((ι → ℝ) →L[ℝ] ℝ) φ
        (SmoothForm.degreeOneEquiv 0 φ)) := by
    funext φ
    rw [comp_apply, torusDiffeomorph_mk]
    congr 1
    funext j
    have h0 : torusActions p (TotalSpace.mk' ((ι → ℝ) →L[ℝ] ℝ) φ
        (SmoothForm.degreeOneEquiv (0 : SmoothForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p) ℝ 1) φ)) j = 0 := by
      rw [torusActions_apply, map_zero]
      -- The zero section takes the zero covector at `φ`.
      exact zero_apply _
    rw [h0, neg_zero, AddCircle.coe_zero, Pi.zero_apply]
  rw [hsec, (isSymplectic_symplecticForm (isLocalFrameOn_torusPeriodForm p)
      (isClosed_torusPeriodForm p)).isNondegenerate.isLagrangianMap_diffeomorph_comp_iff
      (hσ₂ := (isSymplectic_torusSymplecticForm _).isNondegenerate)
      (torusDiffeomorph p) (mpullback_torusDiffeomorph_torusSymplecticForm p)]
  exact (isLagrangianMap_mk_comp_section_iff (isLocalFrameOn_torusPeriodForm p)
    (isClosed_torusPeriodForm p) 0).2 SmoothForm.isClosed_zero

/-- The section `φ ↦ (0, φ)` of the standard symplectic torus is smooth. -/
private theorem contMDiff_sumElim_zero :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) ∞
      fun φ : ι → AddCircle p ↦ Sum.elim (0 : ι → AddCircle p) φ :=
  contMDiff_pi_iff.2 fun i ↦ by
    cases i with
    | inl j => exact contMDiff_const
    | inr j => exact contMDiff_apply

/-- **Trivial Lagrangian class.** The Lagrangian class in `H¹(Tⁿ; Z¹/Λ)` of the fibration
`(θ, φ) ↦ φ` of the standard symplectic torus vanishes: `θ = 0` is a smooth Lagrangian section. -/
theorem lagrangianClass_torusSymplecticForm :
    (isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p).lagrangianClass
      (isSymplectic_torusSymplecticForm _).isClosed = 0 :=
  ((isLagrangianTorusFibration_torusSymplecticForm p)
    |>.exists_isLagrangianMap_iff_lagrangianClass_eq_zero _).1
      ⟨fun φ ↦ Sum.elim 0 φ, contMDiff_sumElim_zero p, fun _ ↦ rfl,
        isLagrangianMap_torusSymplecticForm_sumElim_zero p⟩

/-- **No global action coordinates.** For `n ≥ 1`, no functions `a i` on `Tⁿ = ι → AddCircle p`
have differentials whose integer span contains the period lattice of the fibration
`(θ, φ) ↦ φ` of the standard symplectic torus at every point. Its action is the circle-valued
`φ`, whose period forms `p • dφ_j` are closed but not exact. -/
theorem not_forall_periodLattice_le_closure_torusSymplecticForm [Nonempty ι]
    (a : (ι → AddCircle p) → ι → ℝ) :
    ¬ ∀ b, (isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p).periodLattice
        (isSymplectic_torusSymplecticForm _).isClosed b ≤
      AddSubgroup.closure
        (range fun i ↦ mvfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun y ↦ a y i) b) :=
  (isLagrangianTorusFibration_torusSymplecticForm p)
    |>.not_forall_periodLattice_le_closure_of_compactSpace _ (by simp)

end TauCeti
