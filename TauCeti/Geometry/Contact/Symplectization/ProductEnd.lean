/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Cylindrical
public import TauCeti.Geometry.Symplectic.Transport

/-!
# The product end `ℝ × Σ` of cylindrical Heegaard Floer homology

In Lipshitz's cylindrical reformulation of Heegaard Floer homology the holomorphic curves live in
`(ℝ_s × ℝ_t) × Σ`, for almost complex structures `J` with `J ∂ₛ = ∂ₜ` that are tamed by
`ds ∧ dt + τ`, where `τ` is an area form on the surface `Σ`
(`TauCeti.SmoothAlmostComplexStructure.IsCylindrical`). The compactness theorem of
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder is stated instead for the cylinder `ℝ_a × V` over a
manifold `V` with a stable Hamiltonian structure `(λ, ω)`, for almost complex structures with
`J ∂_a = R`, the characteristic vector field, that preserve `ker λ` and are compatible with `ω`
there (`Module.Dual.IsCylindricalComplexStructure`). This file sets up the dictionary between the
two conventions:

`V = ℝ_s × Σ`, `λ = ds`, `ω = τ`, `R = ∂ₛ`, `a = -t`.

**The stable Hamiltonian structure.** On `ℝ × Σ`, the pair `(ds, τ)` of the coordinate one-form
and an area form `τ` on `Σ` is a stable Hamiltonian structure, the closed-`λ` (Levi-flat) case,
with characteristic vector field `∂ₛ`; see `TauCeti.Geometry.Contact.StableHamiltonian.Product`.

**The linear dictionary.** Pointwise, the tangent space of `ℝ × Σ` is `ℝ × F` for the tangent
plane `F` of `Σ`, the covector `ds` is the first projection, and `ω` is `τ` read on the second
components (`Module.Dual.isContact_fst_compl₁₂_snd_iff`,
`Module.Dual.reebVector_fst_compl₁₂_snd`). The coordinate change
`(a, (s, w)) ↦ ((s, -a), w)` (`TauCeti.heegaardEndEquiv`) identifies `ℝ_a × (ℝ_s × F)` with
`(ℝ_s × ℝ_t) × F`, and:

* it carries the symplectization form `da ∧ ds + τ` of `(ds, τ)` to the split form
  `ds ∧ dt + τ` of Lipshitz (`TauCeti.symplectizationForm_heegaardEndEquiv_symm_apply`);
* a complex structure `J` on `(ℝ × ℝ) × F` corresponds to a cylindrical one for `(ds, τ)` exactly
  when `J ∂ₛ = ∂ₜ`, `J` preserves `{0} × F`, and its restriction to `F` is compatible with `τ`
  (`TauCeti.isCylindricalComplexStructure_transport_heegaardEndEquiv_symm_iff`); such a `J` is
  then tamed by `ds ∧ dt + τ`
  (`TauCeti.mul_sub_mul_add_apply_pos_of_isCylindricalComplexStructure_transport`).

The sign of `a = -t` is forced: under the orientation-reversing identification `a = t`, no
structure with `J ∂ₛ = ∂ₜ` is cylindrical, since it sends `∂_a = ∂ₜ` to `-∂ₛ = -R`
(`TauCeti.not_isCylindricalComplexStructure_transport_symm_of_apply_eq`).

The vertical preservation in the dictionary is Lipshitz's condition that the projection to
`ℝ_s × ℝ_t` is holomorphic
(`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_fst_iff_of_apply_stripTangent`). The
cylinder `ℝ_s × Σ` here has no boundary; the strip `[0, 1]_s × Σ` of Heegaard Floer homology, with
its Lagrangian boundary conditions, needs a separate boundary adapter.

## Main declarations

* `TauCeti.heegaardEndEquiv`: the coordinate change `(a, (s, w)) ↦ ((s, -a), w)`.
* `TauCeti.isCylindricalComplexStructure_transport_heegaardEndEquiv_symm_iff`: the dictionary
  between cylindrical complex structures in the two conventions.
* `TauCeti.symplectizationForm_heegaardEndEquiv_symm_apply`: the symplectization form is the
  split form of Lipshitz.
* `TauCeti.not_isCylindricalComplexStructure_transport_symm_of_apply_eq`: the sign of `a = -t` is
  forced.

## References

* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. 10 (2006),
  955–1097, arXiv:math/0502404, Section 1 (the almost complex structures on `Σ × [0, 1] × ℝ`).
* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1 and §2.2
  (stable Hamiltonian structures and the almost complex structures on their cylinders).
-/

public section

noncomputable section

open Module

namespace TauCeti

/-! ### The coordinate change `a = -t` -/

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

variable (F) in
/-- The **coordinate change of the Heegaard Floer end**: the linear equivalence
`(a, (s, w)) ↦ ((s, -a), w)` from `ℝ_a × (ℝ_s × F)` to `(ℝ_s × ℝ_t) × F`. It reads the
symplectization coordinate `a` of a cylinder `ℝ_a × V` over `V = ℝ_s × Σ` as `-t`, where `t` is
the translation coordinate of Lipshitz's cylindrical reformulation. -/
def heegaardEndEquiv : (ℝ × (ℝ × F)) ≃ₗ[ℝ] ((ℝ × ℝ) × F) where
  toFun x := ((x.2.1, -x.1), x.2.2)
  invFun y := (-y.1.2, (y.1.1, y.2))
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, neg_add, Prod.mk_add_mk]
  map_smul' _ _ := by simp
  left_inv _ := by simp
  right_inv _ := by simp

@[simp]
theorem heegaardEndEquiv_apply (x : ℝ × (ℝ × F)) :
    heegaardEndEquiv F x = ((x.2.1, -x.1), x.2.2) :=
  (rfl)

@[simp]
theorem heegaardEndEquiv_symm_apply (y : (ℝ × ℝ) × F) :
    (heegaardEndEquiv F).symm y = (-y.1.2, (y.1.1, y.2)) :=
  (rfl)

variable {τ : LinearMap.BilinForm ℝ F}

/-- **The symplectization form is the split form of Lipshitz.** Read through the coordinate change
`a = -t`, the symplectization form `da ∧ ds + τ` of the first projection of `ℝ_s × F` and of `τ`
on the second components is `ds ∧ dt + τ`, the form taming Lipshitz's almost complex structures. -/
theorem symplectizationForm_heegaardEndEquiv_symm_apply (x y : (ℝ × ℝ) × F) :
    Module.Dual.symplectizationForm (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
        ((heegaardEndEquiv F).symm x) ((heegaardEndEquiv F).symm y) =
      x.1.1 * y.1.2 - x.1.2 * y.1.1 + τ x.2 y.2 := by
  simp only [Module.Dual.symplectizationForm_apply, heegaardEndEquiv_symm_apply,
    LinearMap.fst_apply, LinearMap.compl₁₂_apply, LinearMap.snd_apply]
  ring

/-! ### Cylindrical complex structures in the two conventions -/

/-- `J ∂ₜ = -∂ₛ` exactly when `J ∂ₛ = ∂ₜ`. -/
private theorem apply_zero_neg_one_eq_iff {J : AlmostComplexStructure ((ℝ × ℝ) × F)} :
    J ((0, -1), 0) = ((1, 0), 0) ↔ J ((1, 0), 0) = ((0, 1), 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [J.apply_eq_neg_of_apply_eq h]
    ext <;> simp
  · rw [show (((0 : ℝ), (-1 : ℝ)), (0 : F)) = -(((0 : ℝ), (1 : ℝ)), (0 : F)) by ext <;> simp,
      J.toLinearMap.map_neg, J.apply_eq_neg_of_apply_eq h, neg_neg]

/-- A complex structure on `ℝ × (ℝ × F)` that is cylindrical for the first projection of `ℝ × F`
and for `τ` on the second components forces `τ` to be left-separating, by its positivity. -/
private theorem separatingLeft_of_isCylindricalComplexStructure
    {J : AlmostComplexStructure (ℝ × (ℝ × F))}
    (hJ : Module.Dual.IsCylindricalComplexStructure (LinearMap.fst ℝ ℝ F)
      (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F)) J) :
    τ.SeparatingLeft := fun w hw ↦ by
  by_contra hne
  have h := hJ.pos (0, w) rfl (by simpa using hne)
  rw [LinearMap.compl₁₂_apply, LinearMap.snd_apply, hw] at h
  exact lt_irrefl 0 h

/-- **The dictionary between cylindrical complex structures.** Let `J` be a complex structure on
`(ℝ_s × ℝ_t) × F`. Read through the coordinate change `a = -t`, `J` is cylindrical for the first
projection of `ℝ_s × F` and for `τ` on the second components, that is `J ∂_a = ∂ₛ`, `J` preserves
`{0} × F` and is compatible with `τ` there, exactly when

* `J ∂ₛ = ∂ₜ`, as for Lipshitz's almost complex structures;
* `J` preserves the vertical subspace `{0} × F`;
* `τ (w, J w) > 0` for every nonzero vertical `w`, and `τ` is invariant under `J` on vertical
  vectors. -/
theorem isCylindricalComplexStructure_transport_heegaardEndEquiv_symm_iff
    (J : AlmostComplexStructure ((ℝ × ℝ) × F)) :
    Module.Dual.IsCylindricalComplexStructure (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
        (J.transport (heegaardEndEquiv F).symm) ↔
      J ((1, 0), 0) = ((0, 1), 0) ∧ (∀ w, (J ((0, 0), w)).1 = 0) ∧
        (∀ w, w ≠ 0 → 0 < τ w (J ((0, 0), w)).2) ∧
        ∀ v w, τ (J ((0, 0), v)).2 (J ((0, 0), w)).2 = τ v w := by
  -- The vertical vectors of `ℝ_s × F` are those of `ker ds`.
  have hker : ∀ v : ℝ × F, LinearMap.fst ℝ ℝ F v = 0 ↔ v = (0, v.2) := fun v ↦
    ⟨fun h ↦ Prod.ext h rfl, fun h ↦ by rw [h, LinearMap.fst_apply]⟩
  constructor
  · intro hJ
    refine ⟨apply_zero_neg_one_eq_iff.1 ?_, fun w ↦ ?_, fun w hw ↦ ?_, fun v w ↦ ?_⟩
    · have h := hJ.apply_one_zero
      rw [Module.Dual.reebVector_fst_compl₁₂_snd
        (separatingLeft_of_isCylindricalComplexStructure hJ),
        AlmostComplexStructure.transport_symm_apply, heegaardEndEquiv_apply] at h
      simpa using congrArg (heegaardEndEquiv F) h
    · have h₁ := hJ.fst_apply_zero (0, w) rfl
      have h₂ := hJ.apply_snd_apply_zero (0, w) rfl
      simp only [AlmostComplexStructure.transport_symm_apply, heegaardEndEquiv_apply,
        heegaardEndEquiv_symm_apply, LinearMap.fst_apply, neg_eq_zero, neg_zero] at h₁ h₂
      exact Prod.ext h₂ h₁
    · simpa using hJ.pos (0, w) rfl (by simpa using hw)
    · simpa using hJ.invariant (0, v) (0, w) rfl rfl
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    -- Positivity on the vertical vectors makes `τ` left-separating.
    have hτ : τ.SeparatingLeft := fun w hw ↦ by
      by_contra hne
      exact (h₃ w hne).ne' (hw _)
    have hvert : ∀ w, J.transport (heegaardEndEquiv F).symm (0, (0, w)) =
        (0, (0, (J ((0, 0), w)).2)) := fun w ↦ by
      simp only [AlmostComplexStructure.transport_symm_apply, heegaardEndEquiv_apply,
        heegaardEndEquiv_symm_apply, neg_zero]
      rw [h₂ w]
      simp
    refine ⟨?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv hv0 ↦ ?_, fun v w hv hw ↦ ?_⟩
    · rw [Module.Dual.reebVector_fst_compl₁₂_snd hτ, AlmostComplexStructure.transport_symm_apply,
        heegaardEndEquiv_apply]
      simp only [Prod.fst_zero, Prod.snd_zero]
      rw [apply_zero_neg_one_eq_iff.2 h₁]
      simp
    · rw [(hker v).1 hv, hvert]
    · rw [(hker v).1 hv, hvert, LinearMap.fst_apply]
    · rw [(hker v).1 hv, hvert]
      refine h₃ v.2 fun h ↦ hv0 ?_
      rw [(hker v).1 hv, h, Prod.mk_zero_zero]
    · rw [(hker v).1 hv, (hker w).1 hw, hvert, hvert]
      exact h₄ v.2 w.2

/-- **The sign of `a = -t` is forced.** Under an identification of `ℝ_a × (ℝ_s × F)` with
`(ℝ_s × ℝ_t) × F` reading `a` as `t`, that is `(a, (s, w)) ↦ ((s, a), w)`, no complex structure `J`
on `(ℝ_s × ℝ_t) × F` with `J ∂ₛ = ∂ₜ` is cylindrical for the first projection of `ℝ_s × F` and any
form `τ` on the second components: it sends `∂_a = ∂ₜ` to `-∂ₛ`, the negative of the Reeb
vector. -/
theorem not_isCylindricalComplexStructure_transport_symm_of_apply_eq
    {e : (ℝ × (ℝ × F)) ≃ₗ[ℝ] ((ℝ × ℝ) × F)}
    (he : ∀ x, e x = ((x.2.1, x.1), x.2.2)) {J : AlmostComplexStructure ((ℝ × ℝ) × F)}
    (hJ : J ((1, 0), 0) = ((0, 1), 0)) :
    ¬Module.Dual.IsCylindricalComplexStructure (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F)) (J.transport e.symm) := by
  intro h
  have h₁ := h.apply_one_zero
  have ht : J ((0, 1), 0) = ((-1, 0), 0) := by
    rw [J.apply_eq_neg_of_apply_eq hJ]
    ext <;> simp
  have hs : e.symm ((-1, 0), 0) = (0, (-1, 0)) := by
    rw [LinearEquiv.symm_apply_eq, he]
  rw [Module.Dual.reebVector_fst_compl₁₂_snd (separatingLeft_of_isCylindricalComplexStructure h),
    AlmostComplexStructure.transport_symm_apply, he] at h₁
  simp only [Prod.fst_zero, Prod.snd_zero, ht, hs] at h₁
  have h₂ := congrArg (fun x : ℝ × (ℝ × F) ↦ x.2.1) h₁
  norm_num at h₂

variable [FiniteDimensional ℝ F]

/-- **The dictionary produces tame structures.** If `J` on `(ℝ_s × ℝ_t) × F` is cylindrical for
the first projection of `ℝ_s × F` and for an alternating form `τ` on the second components, read
through the coordinate change `a = -t`, then `J` is tamed by the split form `ds ∧ dt + τ`. This is
the tameness condition of Lipshitz's cylindrical almost complex structures. -/
theorem mul_sub_mul_add_apply_pos_of_isCylindricalComplexStructure_transport
    (hτ : τ.IsAlt) {J : AlmostComplexStructure ((ℝ × ℝ) × F)}
    (hJ : Module.Dual.IsCylindricalComplexStructure (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
        (J.transport (heegaardEndEquiv F).symm)) (x : (ℝ × ℝ) × F) (hx : x ≠ 0) :
    0 < x.1.1 * (J x).1.2 - x.1.2 * (J x).1.1 + τ x.2 (J x).2 := by
  have hB : LinearMap.BilinForm.IsAlt (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F)) :=
    fun v ↦ hτ v.2
  -- An alternating form is nondegenerate once it is left-separating.
  have ha := Module.Dual.isContact_fst_compl₁₂_snd_iff.2
    (hτ.isRefl.nondegenerate_iff_separatingLeft.2
      (separatingLeft_of_isCylindricalComplexStructure hJ))
  have h : 0 < (Module.Dual.symplectizationSymplecticForm _ _ hB ha).toBilinForm
      ((heegaardEndEquiv F).symm x)
      ((J.transport (heegaardEndEquiv F).symm) ((heegaardEndEquiv F).symm x)) :=
    (hJ.compatible hB ha).tames _ ((LinearEquiv.map_ne_zero_iff _).2 hx)
  simp only [Module.Dual.symplectizationSymplecticForm_toBilinForm] at h
  rwa [AlmostComplexStructure.transport_symm_apply, LinearEquiv.apply_symm_apply,
    symplectizationForm_heegaardEndEquiv_symm_apply] at h

end TauCeti
