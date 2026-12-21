/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpecialLinearGroup.GramSchmidt
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Covariant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The jet normalization of Möbius transformations

A Möbius transformation `g` sending `0` to a finite point `p` has, at `0`, a spherical derivative
`ρ = |v| / (1 + |p| ^ 2)` and a covariant second derivative `W` (`OnePoint.sphericalDeriv`,
`OnePoint.covariantSecondDeriv`), and it is a rotation exactly when `ρ = 1` and `W = 0`
(`OnePoint.mem_range_toPSL_iff_sphericalDeriv_eq_one_and_covariantSecondDeriv_eq_zero`). The
Gram–Schmidt deformation of `PSL(2, ℂ)` onto `PSU(2)`
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy`, constructed in
`TauCeti.Analysis.Matrix.SpecialLinearGroup.GramSchmidt`) keeps `p`, normalizes the derivative and
contracts the covariant second derivative linearly:

`(p, v, W) ↦ (p, ρ ^ (-t) v, (1 - t) W)`, `t ∈ [0, 1]`.

At time `t` the spherical derivative is `ρ ^ (1 - t)`, so at `t = 1` the transformation has
spherical derivative `1` and covariant second derivative `0`: it is a rotation. A rotation has
`ρ = 1` and `W = 0` and stays fixed throughout.

**The computation in matrices.** For `A = !![a, b; c, d] ∈ SL(2, ℂ)` with `d ≠ 0` put
`N = |b| ^ 2 + |d| ^ 2`. The class of `A` sends `0` to `b / d` with derivative `1 / d ^ 2`,
spherical derivative `1 / N` and covariant second derivative
`-2 (a conj b + c conj d) / (d ^ 2 N)`, by `OnePoint.sphericalDeriv_pslSecondJetHomeomorph_mk` and
`OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_mk`. At time `t` the deformation multiplies
the second column `(b, d)` by `λ = N ^ (-t / 2)`, so it keeps `b / d` and multiplies the derivative
by `λ ^ (-2) = N ^ t = ρ ^ (-t)`; it turns `N` into `N ^ (1 - t)` and multiplies
`a conj b + c conj d` by `(1 - t) N ^ (-2 t)`, which makes the covariant second derivative exactly
`(1 - t) W`. In summary:

* the image of `0` is unchanged
  (`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy_smul_zero`);
* the derivative at `0` is multiplied by `ρ ^ (-t)`
  (`OnePoint.coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy`), so the spherical
  derivative becomes `ρ ^ (1 - t)`
  (`OnePoint.sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`);
* the covariant second derivative is multiplied by `1 - t`
  (`OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`).

These statements are made in the affine chart at the target, where `g • 0` is finite. The
spherical derivative and the covariant second derivative transform as functions and as tangent
vectors under the change to the inverted chart (`OnePoint.sphericalDeriv_inv_neg_div`,
`OnePoint.covariantSecondDeriv_inv_neg_div`), and the scalings `ρ ^ (-t)` and `1 - t` commute with
that change, so the formulas take the same form in either chart.

**The jet normalization at another point.** The rotations of the sphere act transitively on it
(`Matrix.ProjectiveSpecialLinearGroup.exists_mem_range_toPSL_smul_zero_eq`), and the jet
normalization commutes with right multiplication by the rotations fixing `0`
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy_mul_of_smul_zero`), which are the
classes of the diagonal matrices of `SU(2)`. So for a point `p` and any rotation `k` sending `0` to
`p`, the deformation `g ↦ (g k)_t k⁻¹` does not depend on `k`: this is the jet normalization at `p`
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt`), a strong deformation retraction
of `PSL(2, ℂ)` onto `PSU(2)` that keeps the image of `p`. Read through the rotation `k`, an
isometry of the round sphere carrying `0` to `p`, it is the jet normalization of `g k` at `0`,
whose derivative it normalizes and whose covariant second derivative it contracts.

## Main definitions

* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationRetractionAt`,
  `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt`: the jet normalization
  retraction and deformation at a point `p` of the Riemann sphere.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy_smul_zero`: the deformation keeps
  the image of `0`.
* `OnePoint.coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy`,
  `OnePoint.sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy` and
  `OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`: its action on
  the derivative, the spherical derivative and the covariant second derivative at `0`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_mem_range_toPSL_smul_zero_eq`: a rotation sends `0`
  to any given point.
* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt_apply`: the jet normalization
  at `p` is transported from `0` by any rotation sending `0` to `p`.
* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt_smul`: it keeps the image of
  `p`.

## References

* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second
  edition, American Mathematical Society Colloquium Publications 52, 2012, §9.4, for the
  deformation of the reparametrizations of a ruling sphere onto the rotations.
-/

public section

open ComplexConjugate Matrix Set unitInterval

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **The jet normalization keeps the image of `0`.** -/
@[simp]
theorem jetNormalizationHomotopy_smul_zero (t : I) (g : PSL(2, ℂ)) :
    jetNormalizationHomotopy (t, g) • ((0 : ℂ) : OnePoint ℂ) = g • ((0 : ℂ) : OnePoint ℂ) := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hl : ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2
        (SpecialLinearGroup.sqrt_sq_norm_add_sq_norm_rpow_pos_fin_two A _).ne'
    rw [jetNormalizationHomotopy_mk]
    by_cases hd : A 1 1 = 0
    · rw [(mk_smul_zero_eq_infty_iff A).2 hd, mk_smul_zero_eq_infty_iff,
        SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one, hd, mul_zero]
    · rw [(mk_smul_zero_eq_coe_iff (e := A 0 1 / A 1 1)).2 ⟨hd, (div_mul_cancel₀ _ hd).symm⟩,
        mk_smul_zero_eq_coe_iff, SpecialLinearGroup.jetNormalizationHomotopy_apply_zero_one,
        SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one]
      exact ⟨mul_ne_zero hl hd, by field_simp⟩

end Matrix.ProjectiveSpecialLinearGroup

namespace OnePoint

/-! ### The jets of the deformation -/

open Matrix.ProjectiveSpecialLinearGroup

variable (t : I) (g : ↥{g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞})

/-- The jet normalization of a Möbius transformation sending `0` to a finite point still sends `0`
to a finite point. -/
theorem jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty :
    jetNormalizationHomotopy (t, (g : PSL(2, ℂ))) ∈
      {g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞} := by
  rw [Set.mem_ofPred_eq, jetNormalizationHomotopy_smul_zero]
  exact g.property

/-- The second-jet coordinates of the jet normalization at time `t` of the class of `A` are those
of the class of the jet normalization of `A`. -/
private theorem pslSecondJetHomeomorph_jetNormalizationHomotopy_mk (A : SL(2, ℂ))
    (h : jetNormalizationHomotopy (t, (A : PSL(2, ℂ))) ∈
      {g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞})
    (h' : ((Matrix.SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) : PSL(2, ℂ)) •
      ((0 : ℂ) : OnePoint ℂ) ≠ ∞) :
    pslSecondJetHomeomorph ⟨_, h⟩ =
      pslSecondJetHomeomorph
        ⟨((Matrix.SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) : PSL(2, ℂ)),
          h'⟩ :=
  congrArg _ (Subtype.ext (jetNormalizationHomotopy_mk t A))

/-- The jet normalization at time `t` of a matrix whose class sends `0` to a finite point still
has a class sending `0` to a finite point. -/
private theorem mk_jetNormalizationHomotopy_smul_zero_ne_infty {A : SL(2, ℂ)}
    (hA : (A : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) ≠ ∞) :
    ((Matrix.SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) : PSL(2, ℂ)) •
      ((0 : ℂ) : OnePoint ℂ) ≠ ∞ := by
  rwa [← jetNormalizationHomotopy_mk, jetNormalizationHomotopy_smul_zero]

/-- **The jet normalization keeps the point of the second jet.** -/
@[simp]
theorem fst_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1 =
      (pslSecondJetHomeomorph g).1 := by
  apply coe_injective
  rw [coe_fst_pslSecondJetHomeomorph, coe_fst_pslSecondJetHomeomorph,
    jetNormalizationHomotopy_smul_zero]

/-- **The jet normalization multiplies the derivative at `0` by `ρ ^ (-t)`**, where `ρ` is the
spherical derivative at `0`. -/
@[simp]
theorem coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    ((pslSecondJetHomeomorph
        ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1 : ℂ) =
      ((sphericalDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1 ^
        (-(t : ℝ)) : ℝ) : ℂ) * (pslSecondJetHomeomorph g).2.1 := by
  obtain ⟨g, hg⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hN := Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A
    have h' := mk_jetNormalizationHomotopy_smul_zero_ne_infty t hg
    rw [pslSecondJetHomeomorph_jetNormalizationHomotopy_mk t A _ h',
      sphericalDeriv_pslSecondJetHomeomorph_mk hg, pslSecondJetHomeomorph_mk _ h',
      pslSecondJetHomeomorph_mk _ hg]
    simp only [Units.val_mk0]
    rw [Matrix.SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one_sq, Real.inv_rpow hN.le,
      Complex.ofReal_inv, mul_inv]

/-- **The jet normalization at time `t` has spherical derivative `ρ ^ (1 - t)`**, where `ρ` is the
spherical derivative at `0` of the original transformation. -/
@[simp]
theorem sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    sphericalDeriv
        (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1 =
      sphericalDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1 ^
        (1 - (t : ℝ)) := by
  have hρ := sphericalDeriv_pos (p := (pslSecondJetHomeomorph g).1)
    (pslSecondJetHomeomorph g).2.1.ne_zero
  rw [fst_pslSecondJetHomeomorph_jetNormalizationHomotopy,
    coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy, sphericalDeriv_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _), sub_eq_neg_add,
    Real.rpow_add_one hρ.ne']

/-- **The jet normalization at time `t` multiplies the covariant second derivative at `0` by
`1 - t`.** -/
@[simp]
theorem covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    covariantSecondDeriv
        (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.2 =
      (1 - t : ℝ) * covariantSecondDeriv (pslSecondJetHomeomorph g).1
        (pslSecondJetHomeomorph g).2.1 (pslSecondJetHomeomorph g).2.2 := by
  obtain ⟨g, hg⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hN := Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A
    have hx : 0 < (‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) := Real.rpow_pos_of_pos hN _
    have hd := (mk_smul_zero_eq_infty_iff A).not.1 hg
    have h' := mk_jetNormalizationHomotopy_smul_zero_ne_infty t hg
    rw [pslSecondJetHomeomorph_jetNormalizationHomotopy_mk t A _ h',
      covariantSecondDeriv_pslSecondJetHomeomorph_mk h',
      covariantSecondDeriv_pslSecondJetHomeomorph_mk hg,
      Matrix.SpecialLinearGroup.mul_conj_add_mul_conj_jetNormalizationHomotopy,
      Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_jetNormalizationHomotopy,
      Matrix.SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one_sq, sub_eq_neg_add,
      Real.rpow_add_one hN.ne']
    have hx' : (((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hx.ne'
    have hN' : ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    push_cast at hx' hN' ⊢
    field_simp

end OnePoint

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.specialUnitaryGroup

/-! ### The jet normalization at another point -/

/-- **The jet normalization commutes with right multiplication by the rotations fixing `0`.** A
rotation `k ∈ PSU(2)` fixing `0` is the class of a diagonal matrix of `SU(2)`, so
`(g k)_t = g_t k` for the jet normalization `g ↦ g_t`. -/
theorem jetNormalizationHomotopy_mul_of_smul_zero (t : I) (g : PSL(2, ℂ)) {k : PSL(2, ℂ)}
    (hk : k ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range)
    (hk₀ : k • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)) :
    jetNormalizationHomotopy (t, g * k) = jetNormalizationHomotopy (t, g) * k := by
  obtain ⟨U, rfl⟩ := hk
  induction g using QuotientGroup.induction_on with
  | H A =>
    rw [toPSL_apply] at hk₀ ⊢
    -- The class of `U` fixes `0` exactly when the upper right entry of `U` vanishes.
    have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      simpa using ((mk_smul_zero_eq_coe_iff (A := toSL U) (e := 0)).1 hk₀).2
    rw [← QuotientGroup.mk_mul, jetNormalizationHomotopy_mk, jetNormalizationHomotopy_mk,
      SpecialLinearGroup.jetNormalizationHomotopy_mul_toSL t A U hU, QuotientGroup.mk_mul]

/-- **The jet normalization retraction keeps the image of `0`.** -/
@[simp]
theorem jetNormalizationRetraction_smul_zero (g : PSL(2, ℂ)) :
    (jetNormalizationRetraction g : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) =
      g • ((0 : ℂ) : OnePoint ℂ) := by
  have h := jetNormalizationHomotopy_smul_zero 1 g
  rwa [ContinuousMap.HomotopyWith.apply_one, ContinuousMap.comp_apply] at h

/-- **The rotations of the Riemann sphere act transitively on it**: some element of `PSU(2)` sends
`0` to any given point `p`. The jet normalization of any Möbius transformation sending `0` to `p`
is one. -/
theorem exists_mem_range_toPSL_smul_zero_eq (p : OnePoint ℂ) :
    ∃ k ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range,
      k • ((0 : ℂ) : OnePoint ℂ) = p := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℂ) ((0 : ℂ) : OnePoint ℂ) p
  exact ⟨_, (jetNormalizationRetraction g).property, jetNormalizationRetraction_smul_zero g⟩

/-- A rotation sending `0` to `p`, used to transport the jet normalization from `0` to `p`; the
transported deformation does not depend on this choice
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt_apply`). -/
private noncomputable def rotationTo (p : OnePoint ℂ) :
    (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range :=
  ⟨_, (exists_mem_range_toPSL_smul_zero_eq p).choose_spec.1⟩

private theorem rotationTo_smul_zero (p : OnePoint ℂ) :
    (rotationTo p : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) = p :=
  (exists_mem_range_toPSL_smul_zero_eq p).choose_spec.2

/-- **The jet normalization retraction at a point `p`** `PSL(2, ℂ) → PSU(2)`: for any rotation `k`
sending `0` to `p`, it sends `g` to `r(g k) k⁻¹`, where `r` is the jet normalization retraction at
`0` (`Matrix.ProjectiveSpecialLinearGroup.coe_jetNormalizationRetractionAt_apply`). It keeps the
image of `p`. -/
noncomputable def jetNormalizationRetractionAt (p : OnePoint ℂ) :
    C(PSL(2, ℂ), (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range) where
  toFun g := jetNormalizationRetraction (g * rotationTo p) * (rotationTo p)⁻¹
  continuous_toFun := by fun_prop

/-- **The jet normalization at a point `p`.** For any rotation `k` sending `0` to `p`, the
deformation sends `g` at time `t` to `(g k)_t k⁻¹`, where `g ↦ g_t` is the jet normalization at
`0` (`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt_apply`). It is a strong
deformation retraction of `PSL(2, ℂ)` onto `PSU(2)` that keeps the image `g • p` of `p`
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt_smul`). Read through the
rotation `k`, an isometry of the round sphere carrying `0` to `p`, it is the jet normalization of
`g k` at `0`, which normalizes the derivative and contracts the covariant second derivative. -/
noncomputable def jetNormalizationHomotopyAt (p : OnePoint ℂ) :
    (ContinuousMap.id PSL(2, ℂ)).HomotopyRel
      ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C((toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range, PSL(2, ℂ))).comp
          (jetNormalizationRetractionAt p))
      (Set.range (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ))) where
  toFun x := jetNormalizationHomotopy (x.1, x.2 * rotationTo p) * (rotationTo p : PSL(2, ℂ))⁻¹
  continuous_toFun := by fun_prop
  map_zero_left g := by
    simp only [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.id_apply, mul_inv_cancel_right]
  map_one_left g := by
    simp only [ContinuousMap.HomotopyWith.apply_one, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, jetNormalizationRetractionAt, Subgroup.coe_mul, Subgroup.coe_inv]
  prop' t g hg := by
    have hgk := mul_mem (MonoidHom.mem_range.2 hg) (rotationTo p).property
    simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, jetNormalizationHomotopy.eq_fst t hgk,
      mul_inv_cancel_right]

private theorem jetNormalizationHomotopyAt_apply_rotationTo (p : OnePoint ℂ) (t : I)
    (g : PSL(2, ℂ)) :
    jetNormalizationHomotopyAt p (t, g) =
      jetNormalizationHomotopy (t, g * rotationTo p) * (rotationTo p : PSL(2, ℂ))⁻¹ :=
  (rfl)

/-- **The jet normalization at `p` is transported from `0` by any rotation sending `0` to `p`.**
Two such rotations differ by a rotation fixing `0`, with which the jet normalization at `0`
commutes. -/
theorem jetNormalizationHomotopyAt_apply (p : OnePoint ℂ) {k : PSL(2, ℂ)}
    (hk : k ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range)
    (hkp : k • ((0 : ℂ) : OnePoint ℂ) = p) (t : I) (g : PSL(2, ℂ)) :
    jetNormalizationHomotopyAt p (t, g) = jetNormalizationHomotopy (t, g * k) * k⁻¹ := by
  set k₀ : PSL(2, ℂ) := (rotationTo p : PSL(2, ℂ))
  have hr : k₀⁻¹ * k ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range :=
    mul_mem (inv_mem (rotationTo p).property) hk
  have hr₀ : (k₀⁻¹ * k) • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [mul_smul, hkp, inv_smul_eq_iff, rotationTo_smul_zero]
  have h := jetNormalizationHomotopy_mul_of_smul_zero t (g * k₀) hr hr₀
  rw [mul_assoc, mul_inv_cancel_left] at h
  rw [jetNormalizationHomotopyAt_apply_rotationTo, h, mul_assoc, mul_inv_cancel_right]

/-- **The jet normalization at `p` keeps the image of `p`.** -/
@[simp]
theorem jetNormalizationHomotopyAt_smul (p : OnePoint ℂ) (t : I) (g : PSL(2, ℂ)) :
    jetNormalizationHomotopyAt p (t, g) • p = g • p := by
  have hp : (rotationTo p : PSL(2, ℂ))⁻¹ • p = ((0 : ℂ) : OnePoint ℂ) := by
    rw [inv_smul_eq_iff, rotationTo_smul_zero]
  rw [jetNormalizationHomotopyAt_apply_rotationTo, mul_smul, hp,
    jetNormalizationHomotopy_smul_zero, mul_smul, rotationTo_smul_zero]

/-- At `0` the jet normalization at a point is the jet normalization. -/
@[simp]
theorem jetNormalizationHomotopyAt_coe_zero (t : I) (g : PSL(2, ℂ)) :
    jetNormalizationHomotopyAt ((0 : ℂ) : OnePoint ℂ) (t, g) = jetNormalizationHomotopy (t, g) := by
  rw [jetNormalizationHomotopyAt_apply _ (one_mem _) (one_smul _ _), mul_one, inv_one, mul_one]

/-- The jet normalization retraction at `p` sends `g` to `r(g k) k⁻¹` for any rotation `k`
sending `0` to `p`, where `r` is the jet normalization retraction at `0`. -/
theorem coe_jetNormalizationRetractionAt_apply (p : OnePoint ℂ) {k : PSL(2, ℂ)}
    (hk : k ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range)
    (hkp : k • ((0 : ℂ) : OnePoint ℂ) = p) (g : PSL(2, ℂ)) :
    (jetNormalizationRetractionAt p g : PSL(2, ℂ)) = jetNormalizationRetraction (g * k) * k⁻¹ := by
  have h := jetNormalizationHomotopyAt_apply p hk hkp 1 g
  rwa [ContinuousMap.HomotopyWith.apply_one, ContinuousMap.HomotopyWith.apply_one] at h

/-- At `0` the jet normalization retraction at a point is the jet normalization retraction. -/
@[simp]
theorem jetNormalizationRetractionAt_coe_zero (g : PSL(2, ℂ)) :
    (jetNormalizationRetractionAt ((0 : ℂ) : OnePoint ℂ) g : PSL(2, ℂ)) =
      jetNormalizationRetraction g := by
  rw [coe_jetNormalizationRetractionAt_apply _ (one_mem _) (one_smul _ _), mul_one, inv_one,
    mul_one]

/-- **The jet normalization retraction at `p` keeps the image of `p`.** -/
@[simp]
theorem jetNormalizationRetractionAt_smul (p : OnePoint ℂ) (g : PSL(2, ℂ)) :
    (jetNormalizationRetractionAt p g : PSL(2, ℂ)) • p = g • p := by
  have h := jetNormalizationHomotopyAt_smul p 1 g
  rwa [ContinuousMap.HomotopyWith.apply_one] at h

/-- **The jet normalization retraction at `p` fixes `PSU(2)`.** -/
@[simp]
theorem jetNormalizationRetractionAt_coe (p : OnePoint ℂ)
    (k : (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range) :
    jetNormalizationRetractionAt p k = k :=
  Subtype.ext ((jetNormalizationHomotopyAt p).fst_eq_snd (MonoidHom.mem_range.1 k.property)).symm

end Matrix.ProjectiveSpecialLinearGroup
