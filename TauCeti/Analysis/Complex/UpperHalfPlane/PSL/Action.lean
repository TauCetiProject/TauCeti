/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
-- supplies the `FaithfulSMul PGL(2, ℝ) ℍ` instance behind the projective faithfulness
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Topology.Homeomorph.Quotient

/-!
# `PSL(2)` actions on the upper half-plane

The projective special linear groups `PSL(2, ℤ)` and `PSL(2, ℝ)` (quotients of `SL(2, ·)`
by their centers `{±I}`) act faithfully on the upper half-plane `ℍ`. The `PSL(2, ℝ)`-action
is the central-quotient descent of the `SL(2, R)`-action, uniformly in the coefficients;
it agrees with Mathlib's `PGL(2, ℝ)`-action along `toPGL` (`toPGL_smul`) and with
the `PSL(2, ℤ)`-action along the injective descent `psl2zToPSL2R` from
`TauCeti/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean`. The actions are
measurable and preserve the invariant measure `volume : Measure ℍ` (inherited from
Mathlib's `GL(2, ℝ)`-invariance).

## Main results

* `UpperHalfPlane.smul_eq_self_of_mem_center` — the center of `SL(2, R)` acts trivially,
  for any coefficients mapping to `ℝ`.
* `UpperHalfPlane.instMulActionPSL2` — the `PSL(2, R)`-action for any coefficients mapping
  to `ℝ`, descending the `SL(2, R)`-action along the central quotient, with the
  representative compatibility `pslMk_smul` and its pointwise-image form
  `Matrix.SpecialLinearGroup.pslMk_smul_set`.
* `Subgroup.exists_mem_forall_smul_eq_of_le_map` and
  `Subgroup.exists_smul_mem_iff_mem_smul_set_of_map_eq` — a subgroup of `PSL(2, R)` lying in the
  image of `Γ' ≤ SL(2, R)` acts through lifts in `Γ'`, so its orbits meet `W` exactly over the
  saturation `Γ' • W`.
* `FaithfulSMul` instances for `PSL(2, ℤ)` and `PSL(2, ℝ)` on `ℍ`, restricting Mathlib's
  faithful `PGL(2, ℝ)`-action along the injective `toPGL` and `psl2zToPSL2R`.
* `SMulInvariantMeasure` instances for `SL(2, R)` and `PSL(2, R)` (any coefficients
  mapping to `ℝ`) on `(ℍ, volume)`.
* `UpperHalfPlane.psl2zToPSL2R_smul` and `UpperHalfPlane.sl2zToPSL2R_smul` — the integral
  actions factor through the `PSL(2, ℝ)`-action along `psl2zToPSL2R` and `sl2zToPSL2R`.
* `Subgroup.exists_upperHalfPlane_notMem_orbit` — every orbit of a countable subgroup of
  `PSL(2, ℝ)` misses a point of the upper half-plane.
* `Subgroup.orbitRel_map_sl2zToPSL2R_iff` — the orbits of the image in `PSL(2, ℝ)` of a
  subgroup `Γ ≤ SL(2, ℤ)` are the orbits of `Γ`, so the coarse quotients by `Γ` and by its image
  are homeomorphic (`Subgroup.quotientHomeomorphQuotientMap`).
* `Matrix.GLPos.toPSL_smul` — the det-normalized projective representative
  `Matrix.GLPos.toPSL g` of a `GL(2, ℝ)⁺` element acts on `ℍ` exactly as the original element.
* `TauCeti.UpperHalfPlane.pslS_smul` — `TauCeti.pslS` (the `PSL(2, ℝ)` image of
  `ModularGroup.S`) acts on `ℍ` as `ModularGroup.S` does; `re_pslS_smul` gives its effect on
  the real part, up to the `normSq` factor.
* `TauCeti.UpperHalfPlane.exists_psl_smul_eq_iff_mem_range`: an element of `PGL(2, ℝ)` acts on
  `ℍ` as an element of `PSL(2, ℝ)` exactly when it lies in the image of `toPGL`.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/PSL2Action.lean`); the AINTLIB Jacobian computation of
`SL(2, ℤ)`-invariance of the hyperbolic measure is **not** ported — Mathlib's
`SMulInvariantMeasure (GL (Fin 2) ℝ) ℍ volume` subsumes it, and all invariance instances
here descend from it.

## References

* [DS] Diamond–Shurman, *A First Course in Modular Forms*, §5.4
* [Shi] Shimura, *Arithmetic Theory of Automorphic Functions*, §1.5
* The AINTLIB `LeanModularForms` project,
  <https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>
  (`Modularforms/PSL2Action.lean`)
-/

public section

noncomputable section

open scoped MatrixGroups Pointwise

open ModularGroup UpperHalfPlane Matrix.SpecialLinearGroup MeasureTheory

namespace UpperHalfPlane

variable {R : Type*} [CommRing R] [Algebra R ℝ]

/-- Each special linear transformation acts continuously on the upper half-plane. -/
instance : ContinuousConstSMul SL(2, R) ℍ where
  continuous_const_smul g := by
    -- the `SL(2, R)`-action on `ℍ` is `MulAction.compHom` along `mapGL ℝ`
    simp only [MulAction.compHom_smul_def]
    exact continuous_const_smul (mapGL ℝ g)

/-- `SL(2, R)` preserves the invariant measure on `ℍ` for any coefficients mapping to `ℝ`;
the action factors through `GL(2, ℝ)`, whose invariance is Mathlib's. -/
instance : SMulInvariantMeasure SL(2, R) ℍ volume where
  measure_preimage_smul g s hs := by
    -- as above, rewrite through the `compHom` definition of the action
    simp only [MulAction.compHom_smul_def]
    exact (measurePreserving_smul (mapGL ℝ g) volume).measure_preimage hs.nullMeasurableSet

/-- Central elements of `SL(2, R)` fix every point of `ℍ`, for any coefficients mapping
to `ℝ`: they are the scalar matrices `r • 1` with `r ^ 2 = 1`, and nonzero-scalar
matrices act as the identity Möbius transformation. -/
@[simp]
theorem smul_eq_self_of_mem_center (c : SL(2, R)) (hc : c ∈ Subgroup.center SL(2, R))
    (τ : ℍ) : c • τ = τ := by
  obtain ⟨r, _, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  -- the representative acts as the nonzero scalar matrix `algebraMap R ℝ r • 1`, which is
  -- the identity Möbius transformation
  have h1 : mapGL ℝ c • τ = (1 : GL (Fin 2) ℝ) • τ := by
    refine smul_eq_smul_of_coe_eq_smul (c := algebraMap R ℝ r) ?_ τ
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    ext i j
    simp [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      ← hrc, Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply,
      apply_ite (algebraMap R ℝ)]
  -- rewrite the action through its `compHom` definition
  rw [MulAction.compHom_smul_def, h1, one_smul]

/-- The `PSL(2, R)`-action on `ℍ` for any coefficients mapping to `ℝ`: the descent of the
`SL(2, R)`-action along the central quotient, well-defined since central elements fix
every point (`smul_eq_self_of_mem_center`). The underlying permutation homomorphism is
recoverable as `MulAction.toPermHom`. -/
noncomputable instance instMulActionPSL2 : MulAction PSL(2, R) ℍ :=
  MulAction.compHom ℍ <| QuotientGroup.lift (Subgroup.center SL(2, R))
    (MulAction.toPermHom SL(2, R) ℍ) fun c hc ↦ Equiv.ext fun τ ↦ by
      simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]
        using smul_eq_self_of_mem_center c hc τ

/-- The `PSL(2, R)` action of a representative coincides with the `SL(2, R)` action. -/
@[simp]
theorem pslMk_smul (g : SL(2, R)) (τ : ℍ) : (↑g : PSL(2, R)) • τ = g • τ := (rfl)

/-- **The `PSL(2, R)`-action on subsets of `ℍ` is the `SL(2, R)`-action of any representative**,
the pointwise-image counterpart of `UpperHalfPlane.pslMk_smul`. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.pslMk_smul_set (g : SL(2, R)) (S : Set ℍ) :
    (↑g : PSL(2, R)) • S = g • S :=
  Set.image_congr fun τ _ ↦ pslMk_smul g τ

/-- If `Γ ≤ PSL(2, R)` lies in the image of `Γ' ≤ SL(2, R)`, then every element of `Γ` acts on `ℍ`
as one of its lifts in `Γ'`. -/
theorem _root_.Subgroup.exists_mem_forall_smul_eq_of_le_map {Γ : Subgroup PSL(2, R)}
    {Γ' : Subgroup SL(2, R)} (hΓ : Γ ≤ Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, R))))
    (γ : Γ) : ∃ h ∈ Γ', ∀ τ : ℍ, h • τ = γ • τ := by
  obtain ⟨h, hh, hhγ⟩ := Subgroup.mem_map.mp (hΓ γ.property)
  exact ⟨h, hh, fun τ ↦ by rw [← pslMk_smul]; exact congrArg (· • τ) hhγ⟩

/-- If `Γ ≤ PSL(2, R)` is the image of `Γ' ≤ SL(2, R)`, then a point of `ℍ` is moved into `W` by an
element of `Γ` exactly when it lies in the saturation `Γ' • W`. -/
theorem _root_.Subgroup.exists_smul_mem_iff_mem_smul_set_of_map_eq {Γ : Subgroup PSL(2, R)}
    {Γ' : Subgroup SL(2, R)} (hΓ : Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, R))) = Γ)
    {W : Set ℍ} {τ : ℍ} : (∃ γ : Γ, γ • τ ∈ W) ↔ τ ∈ (Γ' : Set SL(2, R)) • W := by
  rw [Subgroup.mem_smul_set_iff_exists_smul_mem]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨h, hh, hhτ⟩ ↦ ⟨⟨h, hΓ ▸ Subgroup.mem_map_of_mem _ hh⟩, hhτ⟩⟩
  obtain ⟨h, hh, hhγ⟩ := Subgroup.exists_mem_forall_smul_eq_of_le_map hΓ.ge γ
  exact ⟨h, hh, (hhγ τ).symm ▸ hγ⟩

noncomputable instance : MeasurableConstSMul PSL(2, R) ℍ where
  measurable_const_smul g := by
    refine QuotientGroup.induction_on g fun a ↦ ?_
    simp only [pslMk_smul]
    exact measurable_const_smul a

/-- `PSL(2, R)` preserves the invariant measure on `ℍ`, descending the `SL(2, R)`
invariance. -/
noncomputable instance : SMulInvariantMeasure PSL(2, R) ℍ volume where
  measure_preimage_smul g s hs := by
    refine QuotientGroup.induction_on g fun a ↦ ?_
    simp only [pslMk_smul]
    exact (measurePreserving_smul a (volume : Measure ℍ)).measure_preimage
      hs.nullMeasurableSet

/-- Mathlib's `PGL(2, ℝ)`-action along `toPGL` agrees with the `PSL(2, ℝ)`-action. -/
@[simp]
theorem toPGL_smul (g : PSL(2, ℝ)) (τ : ℍ) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • τ = g • τ := by
  refine QuotientGroup.induction_on g fun a ↦ ?_
  rw [pslMk_smul, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, pglMk_smul]
  -- the `SL(2, ℝ)`-action is definitionally the `GL(2, ℝ)`-action of the coercion;
  -- no rewriting lemma crosses this definitional boundary
  rfl

/-- The `PSL(2, ℝ)`-action on `ℍ` is faithful, through the faithful `PGL(2, ℝ)`-action
and the injective `toPGL`. -/
instance : FaithfulSMul PSL(2, ℝ) ℍ where
  eq_of_smul_eq_smul {g₁ g₂} h :=
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective <| eq_of_smul_eq_smul
      fun τ : ℍ ↦ by rw [toPGL_smul, toPGL_smul, h τ]

/-- The `PSL(2, ℤ)`-action factors through the `PSL(2, ℝ)`-action along the descent
`psl2zToPSL2R`. -/
@[simp]
theorem psl2zToPSL2R_smul (g : PSL(2, ℤ)) (τ : ℍ) : psl2zToPSL2R g • τ = g • τ := by
  refine QuotientGroup.induction_on g fun a ↦ ?_
  rw [psl2zToPSL2R_mk, sl2zToPSL2R_apply, pslMk_smul, pslMk_smul]
  -- the `SL(2, ℤ)`-action and the cast `SL(2, ℝ)`-action are definitionally the
  -- `GL(2, ℝ)`-action of the common `mapGL ℝ` image
  rfl

/-- The `SL(2, ℤ)`-action factors through the `PSL(2, ℝ)`-action along `sl2zToPSL2R`. -/
-- not `@[simp]`: `sl2zToPSL2R_apply` rewrites the left-hand side out of simp normal form
theorem sl2zToPSL2R_smul (g : SL(2, ℤ)) (τ : ℍ) : sl2zToPSL2R g • τ = g • τ := by
  rw [← psl2zToPSL2R_mk, psl2zToPSL2R_smul, pslMk_smul]

/-- The orbit of a point under a countable subgroup misses a point of the upper half-plane. -/
theorem _root_.Subgroup.exists_upperHalfPlane_notMem_orbit
    (Γ : Subgroup PSL(2, ℝ)) [Countable Γ] (w : ℍ) :
    ∃ z : ℍ, z ∉ MulAction.orbit Γ w := by
  by_contra! hall
  have hcount : (Set.univ : Set ℍ).Countable :=
    (Set.countable_range fun g : Γ ↦ g • w).mono fun z _ ↦ hall z
  -- the horizontal line `t ↦ t + I` embeds the uncountable `ℝ` into the upper half-plane
  have hinj : Function.Injective fun t : ℝ ↦ (⟨t + Complex.I, by simp⟩ : ℍ) := fun s t hst ↦ by
    simpa using congrArg (fun z : ℍ ↦ (z : ℂ).re) hst
  have : Countable ℍ := Set.countable_univ_iff.mp hcount
  exact not_countable (α := ℝ) hinj.countable

/-- **Orbits of the effective image of `Γ`** are the orbits of `Γ` itself: two points are related
exactly when an element of `Γ` carries one to the other. -/
theorem _root_.Subgroup.orbitRel_map_sl2zToPSL2R_iff (Γ : Subgroup SL(2, ℤ)) {z w : ℍ} :
    MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ z w ↔ ∃ g ∈ Γ, g • w = z := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨_, g, hg, rfl⟩, h⟩
    exact ⟨g, hg, by rwa [Subgroup.smul_def, sl2zToPSL2R_smul] at h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨sl2zToPSL2R g, Subgroup.mem_map_of_mem _ hg⟩,
      by rwa [Subgroup.smul_def, sl2zToPSL2R_smul]⟩

/-- **`Γ` and its effective image have the same coarse quotient.** For `Γ ≤ SL(2, ℤ)`, the orbits
of `Γ` on `ℍ` are those of its image `Γ.map sl2zToPSL2R` in `PSL(2, ℝ)`
(`Subgroup.orbitRel_map_sl2zToPSL2R_iff`), so the identity of `ℍ` descends to a homeomorphism of
the coarse quotients. -/
def _root_.Subgroup.quotientHomeomorphQuotientMap (Γ : Subgroup SL(2, ℤ)) :
    MulAction.orbitRel.Quotient Γ ℍ ≃ₜ MulAction.orbitRel.Quotient (Γ.map sl2zToPSL2R) ℍ :=
  Homeomorph.Quotient.congrRight fun z w ↦ by
    rw [Subgroup.orbitRel_map_sl2zToPSL2R_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      Subtype.exists]
    simp only [Subgroup.mk_smul, exists_prop]

/-- `Subgroup.quotientHomeomorphQuotientMap` sends the `Γ`-orbit of `z` to its orbit under the
effective image of `Γ`. -/
@[simp]
theorem _root_.Subgroup.quotientHomeomorphQuotientMap_mk (Γ : Subgroup SL(2, ℤ)) (z : ℍ) :
    Γ.quotientHomeomorphQuotientMap (Quotient.mk _ z) = Quotient.mk _ z :=
  Homeomorph.Quotient.congrRight_mk _ z

/-- The inverse of `Subgroup.quotientHomeomorphQuotientMap` sends the orbit of `z` under the
effective image of `Γ` to its `Γ`-orbit. -/
@[simp]
theorem _root_.Subgroup.quotientHomeomorphQuotientMap_symm_mk (Γ : Subgroup SL(2, ℤ)) (z : ℍ) :
    Γ.quotientHomeomorphQuotientMap.symm (Quotient.mk _ z) = Quotient.mk _ z :=
  Γ.quotientHomeomorphQuotientMap.symm_apply_eq.2 (Γ.quotientHomeomorphQuotientMap_mk z).symm

/-- The `PSL(2, ℤ)`-action on `ℍ` is faithful, through the injective descent
`psl2zToPSL2R` and the faithfulness of the `PSL(2, ℝ)`-action. -/
instance : FaithfulSMul PSL(2, ℤ) ℍ where
  eq_of_smul_eq_smul {g₁ g₂} h :=
    psl2zToPSL2R_injective <| eq_of_smul_eq_smul
      fun τ : ℍ ↦ by rw [psl2zToPSL2R_smul, psl2zToPSL2R_smul, h τ]

end UpperHalfPlane

namespace Matrix.GLPos

/-- Action equivariance: the projective representative `toPSL g` acts on `ℍ` exactly as `g` does,
even though `det g` need not be `1`. -/
@[simp]
theorem toPSL_smul (g : GL(2, ℝ)⁺) (τ : ℍ) : toPSL g • τ = g • τ := by
  rw [← UpperHalfPlane.toPGL_smul, toPGL_toPSL, UpperHalfPlane.pglMk_smul, Subgroup.mk_smul]

end Matrix.GLPos

namespace TauCeti.UpperHalfPlane

/-- `pslS` acts on `ℍ` as `ModularGroup.S` does, i.e. as `z ↦ -1/z`. -/
theorem pslS_smul (τ : ℍ) : pslS • τ = _root_.ModularGroup.S • τ := by
  rw [pslS_def, psl2zToPSL2R_smul, pslMk_smul]

/-- `pslS` reverses the sign of the real part, up to the norm-square factor. -/
theorem re_pslS_smul (τ : ℍ) : (pslS • τ : ℍ).re = -τ.re / Complex.normSq (τ : ℂ) := by
  rw [pslS_smul, _root_.ModularGroup.re_S_smul]

/-- Translating by `(g * pslS)⁻¹` negates the real part of the `g⁻¹`-translate `w = g⁻¹ • z`
and divides it by `normSq w`: `((g * pslS)⁻¹ • z).re = -w.re / normSq w`. -/
theorem re_mul_pslS_inv_smul (g : PSL(2, ℝ)) (z : ℍ) :
    ((g * pslS)⁻¹ • z : ℍ).re = -(g⁻¹ • z : ℍ).re / Complex.normSq ((g⁻¹ • z : ℍ) : ℂ) := by
  rw [mul_inv_rev, pslS_inv, mul_smul, re_pslS_smul]

/-- The action of `c : PGL(2, ℝ)` on `ℍ` is the action of an element of `PSL(2, ℝ)` exactly when
`c` lies in the image of `PSL(2, ℝ)`, the action of `PGL(2, ℝ)` being faithful. -/
theorem exists_psl_smul_eq_iff_mem_range (c : PGL(2, ℝ)) :
    (∃ q : PSL(2, ℝ), ∀ z : ℍ, q • z = c • z) ↔
      c ∈ (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, eq_of_smul_eq_smul fun z : ℍ ↦ by rw [toPGL_smul, hq]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, fun z ↦ (toPGL_smul q z).symm⟩

end TauCeti.UpperHalfPlane
