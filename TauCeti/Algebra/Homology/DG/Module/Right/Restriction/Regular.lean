/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Basic

/-!
# A morphism of DG algebras as a morphism of right DG modules

A differential graded algebra is a right DG module over itself
(`TauCeti.IsDGAlgebra.isDGRightModule`). A morphism of DG algebras `f : A → B` is then a morphism
of right DG `A`-modules from `A` to `B` restricted along `f` (`TauCeti.DGAlgHom.toRestrictScalars`),
since `f (a * a') = f a * f a'`.

Through this morphism, coefficients in `A` and in `f^* B` compare the twisted complex of a
twisting cocycle `m` over `A` with the twisted complex of its image `f ∘ m` over `B`. This is the
intended use: when `f.toRestrictScalars` is a quasi-isomorphism, K-flatness of semi-free modules
(`TauCeti.RowFiniteTwistingCocycle.exists_coefficientDifferential_eq_of_forall_exists`) compares the
two free modules.

## Main definitions

* `TauCeti.DGAlgHom.toRestrictScalars`: a morphism of DG algebras `A → B` as a morphism of right DG
  `A`-modules `A → f^* B`.

## Main results

* `TauCeti.DGAlgHom.isQuasiIso_toRestrictScalars_iff`: `f.toRestrictScalars` is a
  quasi-isomorphism exactly when every relative cycle of `f` is a relative boundary.
* `TauCeti.DGAlgHom.isQuasiIso_toRestrictScalars_of_bijective_cohomologyMap`: a quasi-isomorphism
  of DG algebras is a quasi-isomorphism of right DG modules.

## References

* B. Keller, *Deriving DG categories*, Sections 2 and 6.
-/

public section

namespace TauCeti

universe uR uA uB

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}

namespace DGAlgHom

variable (f : DGAlgHom hA hB)

/-- A morphism of DG algebras `f : A → B` as a morphism of right DG `A`-modules, from `A` acting
on itself by right multiplication to `B` acting on itself and restricted along `f`:
`f (a * a') = f a * f a'`. -/
noncomputable def toRestrictScalars :
    DGRightModuleHom hA.isDGRightModule (hB.isDGRightModule.restrictScalars f) where
  toFun a := DGRightModule.RestrictScalars.mk (f a)
  map_add' a a' := DGRightModule.RestrictScalars.ext (map_add f a a')
  map_smul' a a' := DGRightModule.RestrictScalars.ext <| by
    induction a using MulOpposite.rec' with
    | _ a => simp [MulOpposite.smul_eq_mul_unop]
  map_mem' hx := by
    rw [IsDGRightModule.mem_restrictScalarsGrading_iff,
      DGRightModule.RestrictScalars.linearEquiv_apply]
    exact Graded.map_mem f hx
  map_d' a := DGRightModule.RestrictScalars.ext <| by
    rw [IsDGRightModule.val_restrictScalarsDifferential]
    exact f.map_d a

@[simp]
theorem val_toRestrictScalars (a : A) : (f.toRestrictScalars a).val = f a :=
  (rfl)

/-- **When a morphism of DG algebras is a quasi-isomorphism of right DG modules, on elements.**
`f.toRestrictScalars` is a quasi-isomorphism exactly when every relative cycle `(c, w)` of `f`,
with `d c = 0` and `f c = d w`, is a relative boundary `(d u, f u + d v)`. -/
theorem isQuasiIso_toRestrictScalars_iff :
    f.toRestrictScalars.IsQuasiIso ↔
      ∀ c w, dA c = 0 → f c = dB w → ∃ u v, dA u = c ∧ f u + dB v = w := by
  rw [DGRightModuleHom.isQuasiIso_iff_forall_exists]
  refine ⟨fun h c w hc hcw ↦ ?_, fun h c w hc hcw ↦ ?_⟩
  · obtain ⟨u, v, hu, huv⟩ := h c (DGRightModule.RestrictScalars.mk w) hc
      (DGRightModule.RestrictScalars.ext (by simpa using hcw))
    exact ⟨u, v.val, hu, by simpa using congrArg DGRightModule.RestrictScalars.val huv⟩
  · obtain ⟨u, v, hu, huv⟩ := h c w.val hc (by
      simpa using congrArg DGRightModule.RestrictScalars.val hcw)
    exact ⟨u, DGRightModule.RestrictScalars.mk v, hu,
      DGRightModule.RestrictScalars.ext (by simpa using huv)⟩

/-- **A quasi-isomorphism of DG algebras is a quasi-isomorphism of right DG modules.** If `f`
induces a bijection on cohomology, then `f.toRestrictScalars` is a quasi-isomorphism. -/
theorem isQuasiIso_toRestrictScalars_of_bijective_cohomologyMap
    (hf : Function.Bijective f.cohomologyMap) : f.toRestrictScalars.IsQuasiIso := by
  obtain ⟨hsurj, hinj⟩ := f.bijective_cohomologyMap_iff_forall_cycles.1 hf
  refine (isQuasiIso_toRestrictScalars_iff f).2 fun c w hc hcw ↦ ?_
  -- The cycle `c` is mapped to the boundary `dB w`, so it is a boundary `dA u`.
  obtain ⟨u, rfl⟩ := hinj c (hA.mem_cycles.2 hc) ⟨w, hcw.symm⟩
  -- Then `w - f u` is a cycle, the image of a cycle `z` up to a boundary `dB v`.
  obtain ⟨z, hz, v, hv⟩ := hsurj (w - f u) (by
    rw [hB.mem_cycles, map_sub, f.map_d, hcw, sub_self])
  exact ⟨u + z, -v, by rw [map_add, hA.mem_cycles.1 hz, add_zero], by
    rw [map_add, map_neg, hv]
    abel⟩

end DGAlgHom

end TauCeti
