/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Flag.Unipotent
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair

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

section Lines

variable {e f : ι → M} (h : IsHyperbolicFamily Q e f) {g : M ≃ₗ[R] M} {i : ι}

include h

/-- A map sending `eᵢ` into the line `⟨eᵢ⟩` scales it by `B(fᵢ, g eᵢ)`. -/
private theorem apply_left_eq_smul (he : g (e i) ∈ R ∙ e i) :
    g (e i) = polar Q (f i) (g (e i)) • e i := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
  simp [← ha, polar_comm Q (f i), h.polar_left_right]

/-- A map sending `fᵢ` into the line `⟨fᵢ⟩` scales it by `B(eᵢ, g fᵢ)`. -/
private theorem apply_right_eq_smul (hf : g (f i) ∈ R ∙ f i) :
    g (f i) = polar Q (e i) (g (f i)) • f i := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
  simp [← ha, polar_smul_right, h.polar_left_right]

/-- If an orthogonal map scales `eᵢ`, its scalar there is inverse to `B(eᵢ, g fᵢ)`, since it
preserves `B(eᵢ, fᵢ) = 1`. -/
private theorem polar_apply_left_mul_polar_apply_right (hg : g ∈ orthogonalGroup Q)
    (he : g (e i) ∈ R ∙ e i) : polar Q (f i) (g (e i)) * polar Q (e i) (g (f i)) = 1 := by
  calc polar Q (f i) (g (e i)) * polar Q (e i) (g (f i))
      = polar Q (polar Q (f i) (g (e i)) • e i) (g (f i)) := by rw [polar_smul_left, smul_eq_mul]
    _ = polar Q (g (e i)) (g (f i)) := by rw [← h.apply_left_eq_smul he]
    _ = 1 := by rw [polar_apply_of_mem_orthogonalGroup hg, h.polar_left_right]

omit h in
/-- If a linear automorphism `g` maps `u` into the line `⟨u⟩` and `B(u, u') = 1`, then `g⁻¹` maps
`u` into `⟨u⟩` as well: with `g u = a • u`, the scalar `a` is inverse to `B(g⁻¹ u, u')`. -/
private theorem symm_apply_mem_span_singleton {u u' : M} (hu : g u ∈ R ∙ u)
    (huu' : polar Q u u' = 1) : g.symm u ∈ R ∙ u := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
  have hz : a • g.symm u = u := by rw [← map_smul, ha, g.symm_apply_apply]
  have ha1 : polar Q (g.symm u) u' * a = 1 := by
    simpa [polar_smul_left, huu', mul_comm] using congrArg (polar Q · u') hz
  refine Submodule.mem_span_singleton.mpr ⟨polar Q (g.symm u) u', ?_⟩
  calc polar Q (g.symm u) u' • u
      = polar Q (g.symm u) u' • a • g.symm u := congrArg _ hz.symm
    _ = g.symm u := by rw [smul_smul, ha1, one_smul]

end Lines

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
    exact ⟨symm_apply_mem_span_singleton (hg i).1 (h.polar_left_right i),
      symm_apply_mem_span_singleton (hg i).2 ((polar_comm _ _ _).trans (h.polar_left_right i))⟩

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
    { val := polar Q (f i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (e i))
      inv := polar Q (e i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (f i))
      val_inv := h.polar_apply_left_mul_polar_apply_right
        (specialOrthogonalGroup_le_orthogonalGroup Q (g : specialOrthogonalGroup Q).property)
        (g.property i).1
      inv_val := by
        rw [mul_comm]
        exact h.polar_apply_left_mul_polar_apply_right
          (specialOrthogonalGroup_le_orthogonalGroup Q (g : specialOrthogonalGroup Q).property)
          (g.property i).1 }
  map_one' := by
    funext i
    ext
    simp [polar_comm Q (f i), h.polar_left_right]
  map_mul' g g' := by
    funext i
    ext
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, Pi.mul_apply, Units.val_mul]
    rw [h.apply_left_eq_smul (g'.property i).1]
    simp [polar_smul_right, polar_comm Q (f i) (e i), h.polar_left_right, mul_comm]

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
  h.apply_left_eq_smul (g.property i).1

/-- An element of the Levi subgroup scales `fᵢ` by the unit `tᵢ⁻¹`. -/
@[simp]
theorem apply_right_eq_leviUnits_inv_smul (g : h.leviSubgroup) (i : ι) :
    ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (f i) =
      (((h.leviUnits g i)⁻¹ : Rˣ) : R) • f i :=
  h.apply_right_eq_smul (g.property i).2

/-- The vector `fᵢ` is orthogonal to `⟨e₁, …, e_{i-1}⟩`, the `i`-th subspace of the flag of the `eᵢ`
(counting `i : Fin r` from `0`). -/
theorem polar_right_eq_zero_of_mem_spanFlag {r : ℕ} {e f : Fin r → M} (h : IsHyperbolicFamily Q e f)
    {i : Fin r} {y : M} (hy : y ∈ spanFlag R e i) : polar Q y (f i) = 0 :=
  polar_eq_zero_of_mem_spanFlag
    (fun _ hk ↦ h.polar_left_right_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr hk))) hy

/-- The Levi subgroup stabilizes the flag of the `eᵢ`. -/
theorem leviSubgroup_le_flagStabilizer {r : ℕ} {e f : Fin r → M} (h : IsHyperbolicFamily Q e f) :
    h.leviSubgroup ≤ flagStabilizer Q e := by
  refine fun g hg ↦ mem_flagStabilizer_iff.mpr fun j ↦ ?_
  -- Each step of the flag adjoins a line `⟨eᵢ⟩`, which `g` maps to `⟨tᵢ • eᵢ⟩ = ⟨eᵢ⟩`.
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < r
    · have hsucc := spanFlag_succ (R := R) (x := e) ⟨j, hj⟩
      rw [Fin.val_mk] at hsucc
      rw [hsucc]
      simp [Submodule.map_sup, ih, Submodule.map_span, h.apply_left_eq_leviUnits_smul ⟨g, hg⟩,
        Submodule.span_singleton_smul_eq (Units.isUnit _)]
    · rwa [spanFlag_of_le (Nat.le_succ_of_le (not_lt.mp hj)), ← spanFlag_of_le (not_lt.mp hj)]

end QuadraticMap.IsHyperbolicFamily
