/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian.Volume
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Contact.StableHamiltonian.Product
import TauCeti.Geometry.Contact.StableHamiltonian.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm
import TauCeti.Geometry.Symplectic.Manifold.Volume
import TauCeti.Geometry.Symplectic.Plane

/-!
# The stable Hamiltonian structure of a mapping torus

Let `φ` be a diffeomorphism of `M` preserving a two-form `σ`, and let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its mapping torus. Let `dt` be the time form of
`Y_φ` and `σ_v` the fiber form, which restricts to `σ` on each fiber. Then `(dt, σ_v)` is a stable
Hamiltonian structure exactly when `σ` is symplectic
(`TauCeti.SmoothMappingTorus.isStableHamiltonian_timeForm_fiberForm_iff`). On the cover `ℝ × M` it
is the product structure `(dt, σ)`, and being a stable Hamiltonian structure can be tested there.

Its characteristic vector field is the suspension vector field `∂_t`
(`TauCeti.SmoothMappingTorus.characteristicVectorField_timeForm_fiberForm`), so its flow is the
suspension flow `[t, x] ↦ [t + s, x]`. The closed orbits of this flow are the periodic orbits of
`φ`. Thus the periodic points of a symplectomorphism are the closed orbits of a stable Hamiltonian
structure, as closed Reeb orbits are those of a contact form. This is the dynamical input of
periodic Floer homology, the counterpart of embedded contact homology for mapping tori of surfaces.

In dimension `2 n + 1` the volume form `dt ∧ σ_vⁿ` defines the orientation of `Y_φ` given by `dt`
followed by the symplectic orientation of the fiber
(`TauCeti.SmoothMappingTorus.volumeOrientation_timeForm_fiberForm`). For a surface `M` with an
orientation `o` for which `σ` is positive this is `dt` followed by `o`
(`TauCeti.SmoothMappingTorus.volumeOrientation_timeForm_fiberForm_of_pos`), since
`(dt ∧ σ_v)(∂_t, v, w) = σ(v, w)` for `v` and `w` tangent to the fiber
(`TauCeti.SmoothMappingTorus.wedge_timeForm_fiberForm_apply`). Replacing `σ` by `-σ` leaves the
characteristic vector field unchanged and reverses this orientation, so the sign of `σ` matters
although the dynamics does not see it.

Except for the orientation, nothing here assumes `M` finite-dimensional, and `M` may have boundary.

## Main results

* `TauCeti.SmoothMappingTorus.isContact_timeForm_fiberForm_iff`: at `[t, x]`, the covector `dt` is
  contact for `σ_v` exactly when `σ` is nondegenerate at `x`.
* `TauCeti.SmoothMappingTorus.isStableHamiltonian_timeForm_fiberForm_iff`: `(dt, σ_v)` is a stable
  Hamiltonian structure exactly when `σ` is symplectic.
* `TauCeti.SmoothMappingTorus.characteristicVectorField_timeForm_fiberForm`: its characteristic
  vector field is the suspension vector field.
* `TauCeti.SmoothMappingTorus.isStableHamiltonian_timeForm_fiberForm`: the structure, and the lines
  of the suspension flow as integral curves of its characteristic vector field.
* `TauCeti.SmoothMappingTorus.volumeOrientation_timeForm_fiberForm`,
  `TauCeti.SmoothMappingTorus.volumeOrientation_timeForm_fiberForm_of_pos`: its orientation.

## References

* M. Hutchings, M. Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic & Geometric
  Topology 5 (2005), 301–354, §2.
* M. Hutchings, *The embedded contact homology index revisited*, arXiv:0805.1240, §2 (stable
  Hamiltonian structures and the example of mapping tori).
* D. Cristofaro-Gardiner, V. Humilière, S. Seyfaddini, *Proof of the simplicity conjecture*, Ann.
  of Math. 199 (2024), arXiv:2001.01792, §3.
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-! ### The stable Hamiltonian structure -/

/-- On `ℝ × M`, the time form is the pullback of the coordinate form of the real line. -/
private theorem mpullback_uncurry_mk_timeForm_eq_realLineCoordForm :
    SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ) =
      SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm := by
  refine Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  rw [hv, mpullback_uncurry_mk_timeForm_apply, SmoothForm.mpullback_fst_realLineCoordForm_apply,
    NormedSpace.fromTangentSpace_apply, Manifold.tangentSpaceProdEquiv_apply]

/-- At the point `[t, x]` of the mapping torus, the time form `dt` is contact for the fiber form
`σ_v` exactly when `σ` is nondegenerate at `x`. -/
theorem isContact_timeForm_fiberForm_iff (t : ℝ) (x : M) :
    Module.Dual.IsContact
        (SmoothForm.degreeOneEquiv (timeForm φ) (mk φ t x) :
          TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ)
        ((fiberForm φ σ hσ).bilinFormAt (mk φ t x)) ↔
      (σ.bilinFormAt x).Nondegenerate := by
  have hdf := ((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)).bijective
  refine (SmoothForm.isContact_mpullback_iff (contMDiff_uncurry_mk φ) hdf).symm.trans ?_
  rw [mpullback_uncurry_mk_timeForm_eq_realLineCoordForm, mpullback_uncurry_mk_fiberForm]
  exact SmoothForm.isContact_mpullback_fst_realLineCoordForm_iff σ (t, x)

/-- **The stable Hamiltonian structure of a mapping torus.** The time form `dt` and the fiber form
`σ_v` of a two-form `σ` preserved by `φ` form a stable Hamiltonian structure on the mapping torus of
`φ` exactly when `σ` is symplectic. -/
theorem isStableHamiltonian_timeForm_fiberForm_iff :
    (timeForm φ).IsStableHamiltonian (fiberForm φ σ hσ) ↔ σ.IsSymplectic := by
  have key (hcl : σ.IsClosed) :
      (timeForm φ).IsStableHamiltonian (fiberForm φ σ hσ) ↔
        ∀ x, (σ.bilinFormAt x).Nondegenerate := by
    rw [← (isLocalDiffeomorph_uncurry_mk φ).isStableHamiltonian_mpullback_iff
      (uncurry_mk_surjective φ), mpullback_uncurry_mk_timeForm_eq_realLineCoordForm,
      mpullback_uncurry_mk_fiberForm]
    exact SmoothForm.isStableHamiltonian_mpullback_fst_realLineCoordForm_iff hcl
  refine ⟨fun h ↦ ?_, fun h ↦ (key h.isClosed).2 h.isNondegenerate.nondegenerate_bilinFormAt⟩
  have hcl := isClosed_fiberForm_iff.1 h.isClosed
  exact ⟨hcl, SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x v hv ↦
    ((key hcl).1 h x).1 v fun w ↦ (SmoothForm.bilinFormAt_apply σ x v w).trans (hv w)⟩

/-- **The characteristic vector field of a mapping torus** with the forms `(dt, σ_v)`, for `σ`
nondegenerate, is the suspension vector field `∂_t`. -/
theorem characteristicVectorField_timeForm_fiberForm (hN : σ.IsNondegenerate) :
    (timeForm φ).characteristicVectorField (fiberForm φ σ hσ) = timeVectorField φ := by
  funext y
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  exact (SmoothForm.eq_characteristicVectorField
    ((isContact_timeForm_fiberForm_iff t x).2 (hN.nondegenerate_bilinFormAt x))
    (timeForm_timeVectorField φ _) fun w _ ↦ fiberForm_apply_vecCons_timeVectorField φ _ ![w]).symm

variable (φ hσ) in
/-- **Symplectomorphisms give stable Hamiltonian structures.** For a symplectic form `σ` preserved
by `φ`, the forms `(dt, σ_v)` are a stable Hamiltonian structure on the mapping torus of `φ`, and
the integral curves of its characteristic vector field are the lines of the suspension flow. -/
theorem isStableHamiltonian_timeForm_fiberForm (hsymp : σ.IsSymplectic) :
    (timeForm φ).IsStableHamiltonian (fiberForm φ σ hσ) ∧
      ∀ y : SmoothMappingTorus φ,
        IsMIntegralCurve (fun s : ℝ ↦ flow φ s y)
          ((timeForm φ).characteristicVectorField (fiberForm φ σ hσ)) := by
  refine ⟨isStableHamiltonian_timeForm_fiberForm_iff.2 hsymp, fun y ↦ ?_⟩
  rw [characteristicVectorField_timeForm_fiberForm hsymp.isNondegenerate]
  exact isMIntegralCurve_flow φ y

/-- **The form `dt ∧ σ_v` on a mapping torus.** For vectors `v` and `w` tangent to `M` at `x`,
viewed as tangent to the fiber through `[t, x]`, `(dt ∧ σ_v)(∂_t, v, w) = σ(v, w)`. On the mapping
torus of a surface with an area form `σ`, the form `dt ∧ σ_v` is the volume form of `(dt, σ_v)`. -/
theorem wedge_timeForm_fiberForm_apply (t : ℝ) (x : M) (v w : TangentSpace I x) :
    (SmoothForm.wedge (timeForm φ) (fiberForm φ σ hσ)).val (mk φ t x)
        ![timeVectorField φ (mk φ t x), mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v,
          mfderiv I (𝓘(ℝ).prod I) (mk φ t) x w] =
      σ.val x ![v, w] := by
  have hT (u) : (fiberForm φ σ hσ).val (mk φ t x) ![timeVectorField φ (mk φ t x), u] = 0 :=
    fiberForm_apply_vecCons_timeVectorField φ _ ![u]
  rw [SmoothForm.wedge_def, SmoothForm.wedgeWith_apply_one_two, hT, hT, timeForm_timeVectorField,
    ← SmoothBundleForm.eval₂_apply (fiberForm φ σ hσ), eval₂_fiberForm_mfderiv_mk,
    SmoothBundleForm.eval₂_apply]
  simp

/-! ### The orientation -/

variable [FiniteDimensional ℝ E] {n : ℕ}

/-- **The orientation of a mapping torus by its stable Hamiltonian structure.** For a symplectic
form `σ` preserved by `φ` on a manifold of dimension `2 n`, the orientation of the mapping torus on
which `dt ∧ σ_vⁿ` is positive is `dt` followed by the symplectic orientation of `σ`. -/
theorem volumeOrientation_timeForm_fiberForm (hsymp : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) :
    ((isStableHamiltonian_timeForm_fiberForm_iff (hσ := hσ)).2 hsymp).volumeOrientation (n := n)
        (by rw [finrank_prod, finrank_self, hn, Nat.add_comm]) =
      orientation φ (hsymp.isNondegenerate.orientation hn)
        (hsymp.isNondegenerate.isOrientationPreservingAt_orientation hn hsymp.isNondegenerate hn
          φ.contMDiff hσ) := by
  have hN := hsymp.isNondegenerate
  refine Manifold.Orientation.ext fun y ↦ ?_
  obtain ⟨⟨t, x⟩, rfl⟩ : ∃ p : ℝ × M, mk φ p.1 p.2 = y := uncurry_mk_surjective φ y
  -- Compare the two on a basis `b = (∂_t, c)` of the tangent space at `[t, x]`. It is positive for
  -- each of them exactly when `σⁿ(c) > 0`.
  let c : Basis (Fin (2 * n)) ℝ (TangentSpace I x) := finBasisOfFinrankEq ℝ E hn
  obtain ⟨b, hb₀, hb₁⟩ := exists_basis_mfderiv_mk φ t c
  have hval : ((fiberForm φ σ hσ).wedgePow n).val (mk φ t x) (fun i ↦ b (Fin.natAdd 1 i)) =
      (SmoothForm.wedgePow σ n).val x c := by
    have h := congrArg (fun τ ↦ (SmoothForm.wedgePow τ n).val x c)
      (mpullback_mk_fiberForm (hσ := hσ) t)
    rw [← h, ← SmoothForm.mpullback_wedgePow, SmoothForm.mpullback_apply]
    exact congrArg _ (funext hb₁)
  refine (Basis.eq_iff_eq_orientation_iff b _ _).2 (eq_comm.trans (Iff.trans ?_ eq_comm))
  rw [SmoothForm.IsStableHamiltonian.orientation_eq_iff_of_apply_zero_eq _ _ b
      (by
        rw [characteristicVectorField_timeForm_fiberForm hN]
        exact hb₀.trans (timeVectorField_mk φ t x).symm),
    hval, orientation_eq_orientationAt_orientation_iff φ _ _ c b hb₀ hb₁,
    hN.orientationAt_orientation, ← hN.orientationAt_volumeOrientation hn,
    hN.orientation_eq_orientationAt_volumeOrientation_iff hn,
    SmoothTwoForm.wedgePow_eq_factorial_smul_volumeForm, Submodule.coe_smul, Pi.smul_apply,
    smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left (by positivity)]

/-- **The orientation of the mapping torus of an oriented surface.** Let `M` be a surface with an
orientation `o` preserved by `φ`, and let `σ` be a symplectic form preserved by `φ` which is
positive for `o`. Then the orientation of the mapping torus on which `dt ∧ σ_v` is positive is `dt`
followed by `o`. -/
theorem volumeOrientation_timeForm_fiberForm_of_pos (hsymp : σ.IsSymplectic)
    {o : Manifold.Orientation I M (Fin (2 * 1))}
    (hφ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o φ x)
    (ho : ∀ (x : M) (c : Basis (Fin (2 * 1)) ℝ (TangentSpace I x)),
      c.orientation = o.orientationAt x → 0 < σ.val x ![c 0, c 1]) :
    ((isStableHamiltonian_timeForm_fiberForm_iff (hσ := hσ)).2 hsymp).volumeOrientation (n := 1)
        (by rw [finrank_prod, finrank_self, ← o.card_eq, Fintype.card_fin]) =
      orientation φ o hφ := by
  have hE : finrank ℝ E = 2 := o.card_eq.symm.trans (Fintype.card_fin _)
  obtain rfl : hsymp.isNondegenerate.orientation (k := 2 * 1) hE = o := by
    refine Manifold.Orientation.ext fun x ↦ ?_
    let c := (o.orientationAt x).someBasis (o.card_eq)
    have hc : c.orientation = o.orientationAt x := Orientation.someBasis_orientation _ _
    rw [hsymp.isNondegenerate.orientationAt_orientation, ← hc]
    refine (((hsymp.isNondegenerate.symplecticFormAt x).basis_orientation_eq_orientation_iff hE
      c).2 ?_).symm
    rw [hsymp.isNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_apply]
    exact ho x c hc
  exact volumeOrientation_timeForm_fiberForm hsymp (n := 1) hE

end SmoothMappingTorus

end TauCeti
