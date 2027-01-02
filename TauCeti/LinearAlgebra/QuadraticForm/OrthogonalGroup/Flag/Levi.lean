/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Flag.Unipotent
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.Span.Singleton
import TauCeti.LinearAlgebra.Span.UnitsSMul

/-!
# The Levi subgroup of a hyperbolic family

Let `(eᵢ, fᵢ)` be a family of mutually orthogonal hyperbolic pairs for a quadratic form `Q` over a
commutative ring (`QuadraticMap.IsHyperbolicFamily`), with polar form `B = polar Q`. Its *Levi
subgroup* consists of the special orthogonal transformations mapping every line `⟨eᵢ⟩` and every
line `⟨fᵢ⟩` into itself. Such a transformation scales `eᵢ` by a unit `tᵢ` and `fᵢ` by `tᵢ⁻¹`. For a
finite family `e₁, …, e_r` the Levi subgroup stabilizes the flag `⟨e₁⟩ ⊂ ⋯ ⊂ ⟨e₁, …, e_r⟩`.

The name comes from finite-dimensional nondegenerate quadratic spaces over a field of
characteristic not two, where this is the group of rational points of a Levi subgroup of the
parabolic subgroup stabilizing the flag. In general it is a complement of the unipotent subgroup of
the flag in the flag stabilizer; see
`TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Flag.Decomposition`.

## Main definitions

* `QuadraticMap.IsHyperbolicFamily.leviSubgroup`: the Levi subgroup.
* `QuadraticMap.IsHyperbolicFamily.leviUnits`: the homomorphism reading off the scalars `tᵢ` by
  which an element of the Levi subgroup acts on the `eᵢ`.

## Main results

* `QuadraticMap.IsHyperbolicFamily.apply_left_eq_leviUnits_smul`,
  `QuadraticMap.IsHyperbolicFamily.apply_right_eq_leviUnits_inv_smul`: an element of the Levi
  subgroup scales `eᵢ` by `tᵢ` and `fᵢ` by `tᵢ⁻¹`.
* `QuadraticMap.IsHyperbolicFamily.specialTorus_mem_leviSubgroup`,
  `QuadraticMap.IsHyperbolicFamily.leviUnits_specialTorus`: the torus of a finite hyperbolic family
  lies in the Levi subgroup and is a section of `leviUnits`.
* `QuadraticMap.IsHyperbolicFamily.leviSubgroup_le_flagStabilizer`: the Levi subgroup stabilizes
  the flag of the `eᵢ`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 (the parabolic subgroups of isotropic flags).
-/

public section

open TauCeti TauCeti.QuadraticMap

namespace QuadraticMap.IsHyperbolicFamily

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

variable {e f : ι → M} (h : IsHyperbolicFamily Q e f)

/-- The *Levi subgroup* of a hyperbolic family: the special orthogonal transformations mapping every
line `⟨eᵢ⟩` and every line `⟨fᵢ⟩` into itself. Such a transformation scales `eᵢ` by a unit `tᵢ` and
`fᵢ` by `tᵢ⁻¹` (`apply_left_eq_leviUnits_smul`, `apply_right_eq_leviUnits_inv_smul`). -/
noncomputable def leviSubgroup : Subgroup (specialOrthogonalGroup Q) where
  carrier := {g | ∀ i, (g : M ≃ₗ[R] M) (e i) ∈ R ∙ e i ∧ (g : M ≃ₗ[R] M) (f i) ∈ R ∙ f i}
  mul_mem' {g g'} hg hg' i := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hg' i).1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hg' i).2
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, ← ha, ← hb, map_smul]
    exact ⟨Submodule.smul_mem _ _ (hg i).1, Submodule.smul_mem _ _ (hg i).2⟩
  one_mem' i := by simp [Submodule.mem_span_singleton_self]
  inv_mem' {g} hg i := by
    rw [Subgroup.coe_inv, LinearEquiv.coe_inv]
    exact ⟨LinearEquiv.symm_apply_mem_span_singleton _ (Q.polarBilin (f i))
        (h.polar_right_left i) (hg i).1,
      LinearEquiv.symm_apply_mem_span_singleton _ (Q.polarBilin (e i))
        (h.polar_left_right i) (hg i).2⟩

@[simp]
theorem mem_leviSubgroup_iff {g : specialOrthogonalGroup Q} :
    g ∈ h.leviSubgroup ↔
      ∀ i, (g : M ≃ₗ[R] M) (e i) ∈ R ∙ e i ∧ (g : M ≃ₗ[R] M) (f i) ∈ R ∙ f i :=
  Iff.rfl

/-- The scalars by which an element of the Levi subgroup acts on the vectors `eᵢ`, as a
homomorphism: `g eᵢ = tᵢ • eᵢ` (`apply_left_eq_leviUnits_smul`) and `g fᵢ = tᵢ⁻¹ • fᵢ`
(`apply_right_eq_leviUnits_inv_smul`). -/
noncomputable def leviUnits : h.leviSubgroup →* (ι → Rˣ) where
  toFun g i :=
    Units.mkOfMulEqOne (polar Q (f i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (e i)))
      (polar Q (e i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (f i)))
      (polar_apply_mul_polar_apply_eq_one
        (specialOrthogonalGroup_le_orthogonalGroup Q (g : specialOrthogonalGroup Q).property)
        (g.property i).1 (h.polar_left_right i))
  map_one' := by
    funext i
    ext
    simp [h.polar_right_left]
  map_mul' g g' := by
    funext i
    ext
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, Pi.mul_apply, Units.val_mul,
      Units.val_mkOfMulEqOne]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (g'.property i).1
    simp [← ha, polar_smul_right, h.polar_right_left, mul_comm]

theorem coe_leviUnits_apply (g : h.leviSubgroup) (i : ι) :
    (h.leviUnits g i : R) =
      polar Q (f i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (e i)) :=
  (rfl)

theorem coe_inv_leviUnits_apply (g : h.leviSubgroup) (i : ι) :
    (((h.leviUnits g i)⁻¹ : Rˣ) : R) =
      polar Q (e i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (f i)) :=
  (rfl)

/-- An element of the Levi subgroup scales `eᵢ` by the unit `tᵢ`. -/
@[simp]
theorem apply_left_eq_leviUnits_smul (g : h.leviSubgroup) (i : ι) :
    ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (e i) = (h.leviUnits g i : R) • e i :=
  (Submodule.apply_smul_eq_self_of_mem_span_singleton (Q.polarBilin (f i))
    (h.polar_right_left i) (g.property i).1).symm

/-- An element of the Levi subgroup scales `fᵢ` by the unit `tᵢ⁻¹`. -/
@[simp]
theorem apply_right_eq_leviUnits_inv_smul (g : h.leviSubgroup) (i : ι) :
    ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (f i) =
      (((h.leviUnits g i)⁻¹ : Rˣ) : R) • f i :=
  (Submodule.apply_smul_eq_self_of_mem_span_singleton (Q.polarBilin (e i))
    (h.polar_left_right i) (g.property i).2).symm

/-- The torus of a finite hyperbolic family lies in the Levi subgroup. -/
theorem specialTorus_mem_leviSubgroup [Fintype ι] (t : ι → Rˣ) :
    h.specialTorus t ∈ h.leviSubgroup := fun i ↦ by
  rw [specialTorus_apply_left, specialTorus_apply_right]
  exact ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

/-- The torus is a section of `leviUnits`: the torus element `t` scales `eᵢ` by `tᵢ`. -/
@[simp]
theorem leviUnits_specialTorus [Fintype ι] (t : ι → Rˣ) :
    h.leviUnits ⟨h.specialTorus t, h.specialTorus_mem_leviSubgroup t⟩ = t := by
  funext i
  ext
  simp [coe_leviUnits_apply, polar_smul_right, h.polar_right_left]

/-- The vector `fᵢ` is orthogonal to `⟨e₁, …, e_{i-1}⟩`, the `i`-th subspace of the flag of the `eᵢ`
(counting `i : Fin r` from `0`). -/
theorem polar_right_eq_zero_of_mem_spanFlag {r : ℕ} {e f : Fin r → M} (h : IsHyperbolicFamily Q e f)
    {i : Fin r} {y : M} (hy : y ∈ spanFlag R e i) : polar Q y (f i) = 0 := by
  simpa using LinearMap.apply_eq_zero_of_mem_spanFlag (B := Q.polarBilin) (v := f i)
    (fun _ hk ↦ by simpa using h.polar_left_right_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr hk))) hy

/-- The Levi subgroup stabilizes the flag of the `eᵢ`. -/
theorem leviSubgroup_le_flagStabilizer {r : ℕ} {e f : Fin r → M} (h : IsHyperbolicFamily Q e f) :
    h.leviSubgroup ≤ flagStabilizer Q e := by
  refine fun g hg ↦ Subgroup.mem_flagStabilizer_iff.mpr fun j ↦ ?_
  -- An element of the Levi subgroup rescales the `eᵢ` by units.
  have hge : (g : M ≃ₗ[R] M).toLinearMap ∘ e = fun i ↦ h.leviUnits ⟨g, hg⟩ i • e i :=
    funext (h.apply_left_eq_leviUnits_smul ⟨g, hg⟩)
  rw [map_spanFlag, hge]
  simp only [spanFlag_def, Submodule.span_image_units_smul]

end QuadraticMap.IsHyperbolicFamily
