/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine
public import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# Orientation lines along linear equivalences

Let `f : E ≃ₗ[ℝ] F` be a linear equivalence of finite-dimensional real normed spaces. An
orientation `ω` of `E` is carried by `f` to the orientation `f_* ω` of `F`
(`LinearEquiv.mapOrientation`, in `TauCeti.LinearAlgebra.Orientation.Basic`: the image
`Orientation.map` of `ω` read with the `dim F` vectors indexed by `Fin (dim F)`). The
orientations of a space select the isomorphisms of its integral orientation line
`o_E = H_m(E, E ∖ {0}; ℤ)`, `m = dim E`, with `ℤ` (`Orientation.localHomologyIso`), and this file
identifies the orientation lines of `E` and `F` along `f`:

* **The integral orientation lines** (`LinearEquiv.orientationModuleEquiv`). The identification
  `o_E ≃ o_F` is the isomorphism selected by an orientation `ω` of `E` followed by the inverse of
  the isomorphism selected by `f_* ω`. Reversing `ω` reverses `f_* ω`, so it negates both
  isomorphisms and the identification does not depend on `ω`: for every `ω`, the isomorphism of
  `f_* ω` after it is the isomorphism of `ω`
  (`LinearEquiv.localHomologyIso_hom_orientationModuleEquiv`). In positive dimension the local
  orientation selected by `ω` therefore goes to the one selected by `f_* ω`; up to the
  identification of the degrees `dim E = dim F`, the latter is also the image of the former under
  the map of pairs `f : (E, E ∖ {0}) ⟶ (F, F ∖ {0})` (`Orientation.localOrientation_map`).
* **The scalar extensions and their duals** (`LinearEquiv.dualOrientationModuleIso`). Extending
  scalars to a commutative ring `k`, the identification carries the trivialization
  `k ⊗ o_E ≃ k` of `ω` to the trivialization of `f_* ω`
  (`LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv`), and its dual
  inverse
  is an isomorphism `(k ⊗ o_E)^∨ ≅ (k ⊗ o_F)^∨` of the dual orientation lines, the coefficient
  modules of the classes `[E]` and `[F]` of `TauCeti.dualOrientationClass`. It sends the
  trivialization of `ω`, a functional on `k ⊗ o_E`, to the trivialization of `f_* ω`
  (`LinearEquiv.dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv`), and its inverse
  carries the trivialization of `f_* ω` back to that of `ω`
  (`LinearEquiv.dualOrientationModuleIso_inv_baseChangeOrientationModuleEquiv`).

The identifications are functorial: the identity of `E` gives the identity
(`LinearEquiv.orientationModuleEquiv_refl`), a composite of linear equivalences gives the
composite of the identifications (`LinearEquiv.orientationModuleEquiv_trans`), and the inverse of
a linear equivalence gives the inverse identification (`LinearEquiv.orientationModuleEquiv_symm`).
The same holds for the identifications of the dual orientation lines
(`LinearEquiv.dualOrientationModuleIso_refl`, `LinearEquiv.dualOrientationModuleIso_trans`,
`LinearEquiv.dualOrientationModuleIso_symm`).

For implicit atlases these identify the orientation line of the obstruction space
`E_B = ⊕_(α ∈ B) E_α` with that of any other presentation of it, such as the product
`E₁_(B₁) × E₂_(B₂)` for a product atlas.

## Main definitions

* `LinearEquiv.orientationModuleEquiv`: the identification `o_E ≃ o_F`.
* `LinearEquiv.dualOrientationModuleIso`: the identification `(k ⊗ o_E)^∨ ≅ (k ⊗ o_F)^∨`.

## Main results

* `LinearEquiv.localHomologyIso_hom_orientationModuleEquiv`: the identification carries the
  isomorphism with `ℤ` selected by `ω` to the one selected by `f_* ω`, for every `ω`.
* `LinearEquiv.dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv`,
  `LinearEquiv.dualOrientationModuleIso_inv_baseChangeOrientationModuleEquiv`: the dual
  identification carries the trivialization of `ω` to the trivialization of `f_* ω`, and its
  inverse carries it back.
* `LinearEquiv.orientationModuleEquiv_refl`, `LinearEquiv.orientationModuleEquiv_trans`,
  `LinearEquiv.orientationModuleEquiv_symm`, `LinearEquiv.dualOrientationModuleIso_refl`,
  `LinearEquiv.dualOrientationModuleIso_trans`, `LinearEquiv.dualOrientationModuleIso_symm`:
  functoriality.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines and
  their identifications along isomorphisms).
-/

public section

noncomputable section

open CategoryTheory Module TauCeti Orientation
open scoped TensorProduct

universe w

namespace LinearEquiv

variable {E F G : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### The integral orientation lines -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- **The identification of the integral orientation lines along a linear equivalence**
`f : E ≃ₗ[ℝ] F`, `o_E ≃ o_F`: the isomorphism `o_E ≅ ℤ` selected by an orientation `ω` of `E`
(`Orientation.localHomologyIso`) followed by the inverse of the isomorphism `o_F ≅ ℤ` selected by
`f_* ω` (`LinearEquiv.mapOrientation`). It is computed here with the orientation of the standard
basis of `E`; it does not depend on `ω`
(`LinearEquiv.localHomologyIso_hom_orientationModuleEquiv`). -/
def orientationModuleEquiv (f : E ≃ₗ[ℝ] F) : orientationModule E ≃ₗ[ℤ] orientationModule F :=
  (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (Module.finBasis ℝ E).orientation
      rfl).toLinearEquiv ≪≫ₗ
    (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
      (f.mapOrientation (Module.finBasis ℝ E).orientation) rfl).toLinearEquiv.symm

/-- **The identification of the orientation lines carries the isomorphism with `ℤ` selected by
`ω` to the isomorphism selected by `f_* ω`**, for every orientation `ω` of `E`. -/
@[simp]
theorem localHomologyIso_hom_orientationModuleEquiv (f : E ≃ₗ[ℝ] F)
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) (x : orientationModule E) :
    (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (f.mapOrientation ω) rfl).hom
        (f.orientationModuleEquiv x) =
      (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω rfl).hom x := by
  -- For the orientation of the standard basis this is the definition; reversing it negates both
  -- isomorphisms.
  have href : (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
      (f.mapOrientation (Module.finBasis ℝ E).orientation) rfl).hom (f.orientationModuleEquiv x) =
      (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (Module.finBasis ℝ E).orientation
        rfl).hom x := by
    simp [orientationModuleEquiv, Iso.toLinearEquiv]
  rcases ω.eq_or_eq_neg (Module.finBasis ℝ E).orientation (by simp) with rfl | rfl
  · exact href
  · rw [mapOrientation_neg, localHomologyIso_neg_hom, localHomologyIso_neg_hom]
    simp only [ModuleCat.hom_neg, LinearMap.neg_apply, href]

/-- The identification of the orientation lines along the identity is the identity. -/
@[simp]
theorem orientationModuleEquiv_refl :
    (LinearEquiv.refl ℝ E).orientationModuleEquiv = LinearEquiv.refl ℤ (orientationModule E) := by
  ext x
  apply (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (Module.finBasis ℝ E).orientation
    rfl).toLinearEquiv.injective
  have h := localHomologyIso_hom_orientationModuleEquiv (LinearEquiv.refl ℝ E)
    (Module.finBasis ℝ E).orientation x
  rw [mapOrientation_refl] at h
  simpa [Iso.toLinearEquiv] using h

/-- **The identification of the orientation lines along a composite** is the composite of the
identifications. -/
@[simp]
theorem orientationModuleEquiv_trans (f : E ≃ₗ[ℝ] F) (g : F ≃ₗ[ℝ] G) :
    (f.trans g).orientationModuleEquiv =
      f.orientationModuleEquiv.trans g.orientationModuleEquiv := by
  ext x
  apply (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
    ((f.trans g).mapOrientation (Module.finBasis ℝ E).orientation) rfl).toLinearEquiv.injective
  have h := localHomologyIso_hom_orientationModuleEquiv (f.trans g)
    (Module.finBasis ℝ E).orientation x
  have hg := localHomologyIso_hom_orientationModuleEquiv g
    (f.mapOrientation (Module.finBasis ℝ E).orientation) (f.orientationModuleEquiv x)
  have hf := localHomologyIso_hom_orientationModuleEquiv f (Module.finBasis ℝ E).orientation x
  rw [← mapOrientation_trans] at hg
  exact (h.trans hf.symm).trans hg.symm

/-- The identification of the orientation lines along the inverse of a linear equivalence is the
inverse of the identification. -/
@[simp]
theorem orientationModuleEquiv_symm (f : E ≃ₗ[ℝ] F) :
    f.symm.orientationModuleEquiv = f.orientationModuleEquiv.symm := by
  have h := orientationModuleEquiv_trans f.symm f
  rw [LinearEquiv.symm_trans_self, orientationModuleEquiv_refl] at h
  ext x
  apply f.orientationModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearEquiv.congr_fun h x).symm

/-! ### Scalar extensions and dual orientation lines -/

variable (k : Type w) [CommRing k]

/-- **The identification of the orientation lines carries the trivialization of `ω` to that of
`f_* ω`**: after extending scalars to `k`, the trivialization `k ⊗ o_F ≃ k` selected by `f_* ω`
(`Orientation.baseChangeOrientationModuleEquiv`) after the identification is the trivialization
`k ⊗ o_E ≃ k` selected by `ω`. -/
@[simp]
theorem baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv
    (f : E ≃ₗ[ℝ] F) (ω : Orientation ℝ E (Fin (finrank ℝ E))) (y : k ⊗[ℤ] orientationModule E) :
    baseChangeOrientationModuleEquiv k (f.mapOrientation ω)
        (f.orientationModuleEquiv.baseChange ℤ k _ _ y) =
      baseChangeOrientationModuleEquiv k ω y := by
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearEquiv.baseChange_tmul, baseChangeOrientationModuleEquiv_tmul,
      baseChangeOrientationModuleEquiv_tmul, localHomologyIso_hom_orientationModuleEquiv]
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- **The identification of the dual orientation lines along a linear equivalence**
`f : E ≃ₗ[ℝ] F`, `(k ⊗ o_E)^∨ ≅ (k ⊗ o_F)^∨`: the dual of the inverse of the scalar extension of
`LinearEquiv.orientationModuleEquiv`. A functional `φ` on `k ⊗ o_E` goes to `φ` composed with the
inverse identification (`LinearEquiv.dualOrientationModuleIso_hom_apply`), and the trivialization
selected by `ω` goes to the trivialization selected by `f_* ω`
(`LinearEquiv.dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv`). -/
def dualOrientationModuleIso (f : E ≃ₗ[ℝ] F) :
    dualOrientationModule k E ≅ dualOrientationModule k F :=
  (f.orientationModuleEquiv.baseChange ℤ k _ _).symm.dualMap.toModuleIso

/-- The identification of the dual orientation lines composes a functional with the inverse of the
identification of the orientation lines. -/
@[simp]
theorem dualOrientationModuleIso_hom_apply (f : E ≃ₗ[ℝ] F)
    (φ : Dual k (k ⊗[ℤ] orientationModule E)) (y : k ⊗[ℤ] orientationModule F) :
    (f.dualOrientationModuleIso k).hom.hom φ y =
      φ ((f.orientationModuleEquiv.baseChange ℤ k _ _).symm y) :=
  (rfl)

/-- The inverse identification of the dual orientation lines composes a functional with the
identification of the orientation lines. -/
@[simp]
theorem dualOrientationModuleIso_inv_apply (f : E ≃ₗ[ℝ] F)
    (φ : Dual k (k ⊗[ℤ] orientationModule F)) (y : k ⊗[ℤ] orientationModule E) :
    (f.dualOrientationModuleIso k).inv.hom φ y =
      φ (f.orientationModuleEquiv.baseChange ℤ k _ _ y) :=
  (rfl)

/-- **The identification of the dual orientation lines carries the trivialization of `ω` to the
trivialization of `f_* ω`**, both read as functionals on the scalar extensions of the orientation
lines. -/
@[simp]
theorem dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv (f : E ≃ₗ[ℝ] F)
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) :
    (f.dualOrientationModuleIso k).hom.hom (baseChangeOrientationModuleEquiv k ω).toLinearMap =
      (baseChangeOrientationModuleEquiv k (f.mapOrientation ω)).toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  rw [dualOrientationModuleIso_hom_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap,
    ← baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv k f ω,
    LinearEquiv.apply_symm_apply]

/-- **The inverse identification of the dual orientation lines carries the trivialization of
`f_* ω` to the trivialization of `ω`**, both read as functionals on the scalar extensions of the
orientation lines. -/
@[simp]
theorem dualOrientationModuleIso_inv_baseChangeOrientationModuleEquiv (f : E ≃ₗ[ℝ] F)
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) :
    (f.dualOrientationModuleIso k).inv.hom
        (baseChangeOrientationModuleEquiv k (f.mapOrientation ω)).toLinearMap =
      (baseChangeOrientationModuleEquiv k ω).toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  rw [dualOrientationModuleIso_inv_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv]

/-- The identification of the dual orientation lines along the identity is the identity. -/
@[simp]
theorem dualOrientationModuleIso_refl :
    (LinearEquiv.refl ℝ E).dualOrientationModuleIso k = Iso.refl _ := by
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun y ↦ ?_))
  rw [dualOrientationModuleIso_hom_apply, orientationModuleEquiv_refl, ← LinearEquiv.one_eq_refl,
    LinearEquiv.baseChange_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]
  rfl

/-- **The identification of the dual orientation lines along a composite** is the composite of the
identifications. -/
@[simp]
theorem dualOrientationModuleIso_trans (f : E ≃ₗ[ℝ] F) (g : F ≃ₗ[ℝ] G) :
    (f.trans g).dualOrientationModuleIso k =
      f.dualOrientationModuleIso k ≪≫ g.dualOrientationModuleIso k := by
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun y ↦ ?_))
  rw [dualOrientationModuleIso_hom_apply, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    dualOrientationModuleIso_hom_apply, dualOrientationModuleIso_hom_apply,
    orientationModuleEquiv_trans, LinearEquiv.baseChange_trans, LinearEquiv.symm_trans_apply]

/-- The identification of the dual orientation lines along the inverse of a linear equivalence is
the inverse of the identification. -/
@[simp]
theorem dualOrientationModuleIso_symm (f : E ≃ₗ[ℝ] F) :
    f.symm.dualOrientationModuleIso k = (f.dualOrientationModuleIso k).symm := by
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun y ↦ ?_))
  rw [dualOrientationModuleIso_hom_apply, Iso.symm_hom, dualOrientationModuleIso_inv_apply,
    orientationModuleEquiv_symm, LinearEquiv.baseChange_symm, LinearEquiv.symm_symm]

end LinearEquiv
