/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Geometry.Hodge.Conjugation
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.RingTheory.IsTensorProduct.Basic

/-!
# Rational subspaces in an abstract complexification

This file develops the `ℤ → ℚ → ℂ` base-change tower used by pure and mixed Hodge structures.
Given abstract models `Vℚ` and `Vℂ` of the rational and complex scalar extensions of an integral
module `Vℤ`, `TauCeti.Hodge.rationalToComplexLinearEquiv` canonically identifies `ℂ ⊗[ℚ] Vℚ` with
`Vℂ`. Rational subspaces and rational linear maps can therefore be complexified directly inside
the chosen ambient complex spaces.

The constructions use Mathlib's `IsBaseChange` interface rather than requiring the ambient spaces
to be definitionally equal to concrete tensor products. This is essential for geometric Hodge
structures, whose rational and complex cohomology spaces arrive as abstract base-change models.

Rationality of a subspace is what makes its complexification stable under the lattice-induced
conjugation, so that stability is proved here, for an arbitrary rational subspace, rather than
imposed later as structure data.

## Main declarations

* `TauCeti.Hodge.rationalToComplexMap`: the canonical structure map from an abstract
  rationalification to an abstract complexification.
* `TauCeti.Hodge.isBaseChange_rationalToComplexMap`: the complex space is the base change of the
  rational space along this structure map.
* `TauCeti.Hodge.rationalToComplexLinearEquiv`: the canonical tower equivalence between the
  concrete rational base change and the abstract complexification.
* `TauCeti.Hodge.rationalToComplexSubmodule`: the complexification of a rational subspace inside
  the chosen ambient complexification.
* `TauCeti.Hodge.rationalToComplexSubmoduleEquiv`: the canonical identification of the concrete
  complexification `ℂ ⊗[ℚ] W` of a rational subspace with that complexified subspace.
* `TauCeti.Hodge.rationalMapToComplex`: scalar extension of a rational linear map between two
  abstract base-change models.
* `TauCeti.Hodge.rationalMapToComplex_lift`: the complexification of the rational extension of an
  integral map is its complexification.
* `TauCeti.Hodge.range_rationalMapToComplex` and `TauCeti.Hodge.ker_rationalMapToComplex`: that
  scalar extension has the complexified range and the complexified kernel as its range and
  kernel.
* `TauCeti.Hodge.isIdempotentElem_rationalMapToComplex`: that scalar extension preserves
  idempotents.
* `TauCeti.Hodge.disjoint_rationalToComplexSubmodule` and
  `TauCeti.Hodge.rationalToComplexSubmodule_inf`: complexification of rational subspaces preserves
  disjointness and meets.
* `TauCeti.Hodge.rationalMapToComplex_commutes_conj`: that scalar extension commutes with lattice
  conjugation, for arbitrary complex models.
* `TauCeti.Hodge.latticeConj_rationalToComplexLinearEquiv_one_tmul`: lattice conjugation fixes
  every purely rational vector of the ambient complexification.
* `TauCeti.Hodge.rationalBasis` and `TauCeti.Hodge.latticeConjugation_toEquiv_rationalBasis`: the
  basis of the complexification induced by a rational basis, which lattice conjugation fixes.
* `TauCeti.Hodge.rationalBasis_eq_map`: that basis is the base change of the rational basis, read
  through `TauCeti.Hodge.rationalToComplexLinearEquiv`, and
  `TauCeti.Hodge.toMatrix_rationalMapToComplex`: in such bases a complexified rational map has the
  matrix of the rational map.
* `TauCeti.Hodge.tensorPiEquiv_rationalBasis_one_tmul_piScalarRight`: in such a basis, the vector
  with rational coordinates `w` is the image of the rational vector with coordinates `w`.
* `TauCeti.Hodge.rationalToComplexMap_dual_apply` and `TauCeti.Hodge.rationalBasis_dualBasis`: for
  the dual lattice, the values of the rational-to-complex map on rational vectors, and the basis
  induced by the dual of a rational basis.
* `TauCeti.Hodge.rationalToComplexSubmodule_conj`: the complexification of a rational subspace is
  stable under lattice-induced conjugation.
* `TauCeti.Hodge.rationalToComplexSubmodule_sup` and
  `TauCeti.Hodge.rationalToComplexSubmodule_iSup`: complexification preserves finite and arbitrary
  joins of rational subspaces.
* `TauCeti.Hodge.rationalToComplexSubmodule_eq_bot_iff`: only the zero subspace has trivial
  complexification.
* `TauCeti.Hodge.rationalToComplexSubmodule_le_iff`: an inclusion of rational subspaces can be
  tested on their complexifications.

The tower is available in two presentations. The structure map `rationalToComplexMap` and the
witness `isBaseChange_rationalToComplexMap` describe `Vℂ` as the complex scalar extension of `Vℚ`;
that is what a construction needs when it extends a `ℚ`-linear datum to a `ℂ`-linear one and is
therefore determined by its values on rational vectors. The equivalence
`rationalToComplexLinearEquiv` is the canonical `IsBaseChange.equiv` of this witness, used when a
construction manipulates the concrete
tensor product `ℂ ⊗[ℚ] Vℚ` as data, as the complexification of a rational subspace does. On purely
rational vectors the two agree, by `rationalToComplexLinearEquiv_one_tmul`.
-/

public section

namespace TauCeti.Hodge

open scoped TensorProduct

universe u v w u' v' w'

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ]
variable [AddCommGroup Vℚ] [Module ℚ Vℚ]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- Lattice conjugation on the complexification `ℂ ⊗[ℚ] U` of a rational vector space conjugates
the scalar factor of a pure tensor. It is the unique conjugate-linear map fixing `1 ⊗ₜ u`. -/
@[simp]
theorem latticeConj_ratTensorMap_tmul (U : Type*) [AddCommGroup U] [Module ℚ U]
    (z : ℂ) (u : U) :
    latticeConj (isBaseChange_ratTensorMap ℂ U) (z ⊗ₜ[ℚ] u) =
      (starRingEnd ℂ) z ⊗ₜ[ℚ] u := by
  have hz : z ⊗ₜ[ℚ] u = z • ratTensorMap ℂ U u := by
    rw [ratTensorMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hz, map_smulₛₗ, latticeConj_ι, ratTensorMap_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

/-- On the canonical complexification `ℂ ⊗[ℚ] U` of a rational vector space, the complexification
of a `ℚ`-linear map read as an integral map is its rational base change. -/
theorem integralMapToComplex_ratTensorMap {U U' : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup U'] [Module ℚ U'] (g : U →ₗ[ℚ] U') :
    integralMapToComplex (isBaseChange_ratTensorMap ℂ U) (ratTensorMap ℂ U')
        (g.restrictScalars ℤ) = g.baseChange ℂ :=
  (isBaseChange_ratTensorMap ℂ U).algHom_ext _ _ fun u ↦ by
    rw [integralMapToComplex_apply_ι, ratTensorMap_apply, ratTensorMap_apply,
      LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul]

noncomputable section RationalComplexMap

/-- The `ℚ`-module structure on an abstract complexification, obtained by restricting its
`ℂ`-module structure along `ℚ → ℂ`. It is local to this section, where it is needed to state that
the rational-to-complex structure map is `ℚ`-linear, and has low priority so that `ℂ` itself keeps
its `Algebra`-derived `ℚ`-module structure. -/
local instance (priority := low) moduleRatOfComplex : Module ℚ Vℂ :=
  Module.restrictScalars ℚ ℂ Vℂ
local instance ratComplexScalarTower : IsScalarTower ℚ ℂ Vℂ :=
  IsScalarTower.restrictScalars ℚ ℂ Vℂ
local instance intRatComplexScalarTower : IsScalarTower ℤ ℚ ℂ where
  smul_assoc z q w := by
    norm_num [Algebra.smul_def, smul_eq_mul]
    ring
local instance intRatOfComplexScalarTower : IsScalarTower ℤ ℚ Vℂ :=
  IsScalarTower.to₁₂₄ ℤ ℚ ℂ Vℂ

/-- The canonical `ℚ`-linear structure map from an abstract rationalification to an abstract
complexification of the same integral module.

It is the unique map whose composite with the integral structure map `ιℚ` is `ιℂ`. -/
noncomputable def rationalToComplexMap (hℚ : IsBaseChange ℚ ιℚ) (ιℂ : Vℤ →ₗ[ℤ] Vℂ) :
    Vℚ →ₗ[ℚ] Vℂ :=
  hℚ.lift ιℂ

/-- The rational-to-complex structure map carries an integral vector to the corresponding vector
in the complexification. -/
@[simp]
theorem rationalToComplexMap_apply_ι (hℚ : IsBaseChange ℚ ιℚ) (ιℂ : Vℤ →ₗ[ℤ] Vℂ) (x : Vℤ) :
    rationalToComplexMap hℚ ιℂ (ιℚ x) = ιℂ x :=
  hℚ.lift_eq ιℂ x

/-- Composing the rational-to-complex structure map with rationalification recovers the given
integral-to-complex structure map. -/
@[simp]
theorem rationalToComplexMap_restrictScalars_comp (hℚ : IsBaseChange ℚ ιℚ)
    (ιℂ : Vℤ →ₗ[ℤ] Vℂ) :
    (rationalToComplexMap hℚ ιℂ).restrictScalars ℤ ∘ₗ ιℚ = ιℂ :=
  hℚ.lift_comp ιℂ

/-- The rational-to-complex structure map is the unique `ℚ`-linear map extending `ιℂ` along
`ιℚ`. -/
theorem eq_rationalToComplexMap_of_restrictScalars_comp_eq (hℚ : IsBaseChange ℚ ιℚ)
    (ιℂ : Vℤ →ₗ[ℤ] Vℂ) (f : Vℚ →ₗ[ℚ] Vℂ)
    (hf : f.restrictScalars ℤ ∘ₗ ιℚ = ιℂ) : f = rationalToComplexMap hℚ ιℂ := by
  apply hℚ.algHom_ext'
  rw [hf, rationalToComplexMap_restrictScalars_comp]

/-- The abstract complexification is the base change of the abstract rationalification along the
canonical rational-to-complex structure map. -/
theorem isBaseChange_rationalToComplexMap (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) : IsBaseChange ℂ (rationalToComplexMap hℚ ιℂ) := by
  apply IsBaseChange.of_comp hℚ
  simpa only [rationalToComplexMap_restrictScalars_comp] using hℂ

/-- The canonical equivalence from the complex base change of an abstract rationalification
to the abstract complexification of the same integral module. -/
noncomputable def rationalToComplexLinearEquiv (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) : ℂ ⊗[ℚ] Vℚ ≃ₗ[ℂ] Vℂ :=
  (isBaseChange_rationalToComplexMap hℚ hℂ).equiv

/-- On a purely rational vector the tower equivalence agrees with the rational-to-complex
structure map. -/
theorem rationalToComplexLinearEquiv_one_tmul (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (x : Vℚ) :
    rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x) = rationalToComplexMap hℚ ιℂ x := by
  simp [rationalToComplexLinearEquiv, IsBaseChange.equiv_tmul]

/-- The tower equivalence carries an integral vector through the rationalification to the same
integral vector in the complexification. -/
@[simp]
theorem rationalToComplexLinearEquiv_one_tmul_ι (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (x : Vℤ) :
    rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] ιℚ x) = ιℂ x := by
  rw [rationalToComplexLinearEquiv_one_tmul, rationalToComplexMap_apply_ι]

/-- The rational-to-complex map is compatible with rational scalars, which act on the
complexification through `ℂ`. Outside this section `Vℂ` carries no `ℚ`-module instance, so this is
the form in which the `ℚ`-linearity of the map is used. -/
theorem rationalToComplexMap_smul (hℚ : IsBaseChange ℚ ιℚ) (ιℂ : Vℤ →ₗ[ℤ] Vℂ) (q : ℚ) (x : Vℚ) :
    rationalToComplexMap hℚ ιℂ (q • x) = algebraMap ℚ ℂ q • rationalToComplexMap hℚ ιℂ x := by
  rw [map_smul, algebraMap_smul]

end RationalComplexMap

/-- The complexification of a rational subspace, realized inside the chosen ambient
complexification. -/
noncomputable def rationalToComplexSubmodule (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : Submodule ℚ Vℚ) : Submodule ℂ Vℂ :=
  (W.baseChange ℂ).map (rationalToComplexLinearEquiv hℚ hℂ).toLinearMap

/-- The complexification of a rational subspace is the complex span of its rational vectors in
the ambient complexification. -/
theorem rationalToComplexSubmodule_eq_span (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : Submodule ℚ Vℚ) :
    rationalToComplexSubmodule hℚ hℂ W =
      Submodule.span ℂ
        ((fun x : Vℚ ↦ rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x)) '' (W : Set Vℚ)) := by
  rw [rationalToComplexSubmodule, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] y, ⟨y, hy, rfl⟩, by simp⟩

/-- Complexification carries the rational span of a set to the complex span of its image. -/
@[simp]
theorem rationalToComplexSubmodule_span (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (s : Set Vℚ) :
    rationalToComplexSubmodule hℚ hℂ (Submodule.span ℚ s) =
      Submodule.span ℂ (rationalToComplexMap hℚ ιℂ '' s) := by
  rw [rationalToComplexSubmodule, Submodule.baseChange_span, Submodule.map_span,
    Set.image_image]
  congr 1
  apply Set.image_congr
  intro x _
  exact rationalToComplexLinearEquiv_one_tmul hℚ hℂ x

/-- A rational vector belonging to a rational subspace belongs to its complexification. -/
theorem rationalToComplexLinearEquiv_one_tmul_mem (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {W : Submodule ℚ Vℚ} {x : Vℚ} (hx : x ∈ W) :
    rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x) ∈
      rationalToComplexSubmodule hℚ hℂ W := by
  rw [rationalToComplexSubmodule_eq_span]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- Complexification of rational subspaces reflects inclusions: `ℂ` is faithfully flat over `ℚ`,
so an inclusion of rational subspaces may be tested on the complexifications. -/
@[simp]
theorem rationalToComplexSubmodule_le_iff (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W₁ W₂ : Submodule ℚ Vℚ) :
    rationalToComplexSubmodule hℚ hℂ W₁ ≤ rationalToComplexSubmodule hℚ hℂ W₂ ↔ W₁ ≤ W₂ := by
  rw [rationalToComplexSubmodule, rationalToComplexSubmodule,
    Submodule.map_le_map_iff_of_injective
      (f := (rationalToComplexLinearEquiv hℚ hℂ).toLinearMap)
      (rationalToComplexLinearEquiv hℚ hℂ).injective,
    Submodule.baseChange_le_iff]

/-- Complexification of rational subspaces is monotone. -/
theorem rationalToComplexSubmodule_mono (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) :
    Monotone (rationalToComplexSubmodule hℚ hℂ) := fun _ _ h ↦
  (rationalToComplexSubmodule_le_iff hℚ hℂ _ _).2 h

@[simp]
theorem rationalToComplexSubmodule_bot (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) :
    rationalToComplexSubmodule hℚ hℂ (⊥ : Submodule ℚ Vℚ) = ⊥ := by
  simp [rationalToComplexSubmodule]

/-- A rational subspace is trivial as soon as its complexification is: `ℂ` is faithfully flat
over `ℚ`. -/
@[simp]
theorem rationalToComplexSubmodule_eq_bot_iff (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : Submodule ℚ Vℚ) :
    rationalToComplexSubmodule hℚ hℂ W = ⊥ ↔ W = ⊥ := by
  rw [← le_bot_iff, ← rationalToComplexSubmodule_bot hℚ hℂ,
    rationalToComplexSubmodule_le_iff, le_bot_iff]

@[simp]
theorem rationalToComplexSubmodule_top (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) :
    rationalToComplexSubmodule hℚ hℂ (⊤ : Submodule ℚ Vℚ) = ⊤ := by
  simp [rationalToComplexSubmodule]

/-- Complexification of rational subspaces preserves joins. -/
@[simp]
theorem rationalToComplexSubmodule_sup (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W₁ W₂ : Submodule ℚ Vℚ) :
    rationalToComplexSubmodule hℚ hℂ (W₁ ⊔ W₂) =
      rationalToComplexSubmodule hℚ hℂ W₁ ⊔ rationalToComplexSubmodule hℚ hℂ W₂ := by
  refine le_antisymm ?_ (sup_le (rationalToComplexSubmodule_mono hℚ hℂ le_sup_left)
    (rationalToComplexSubmodule_mono hℚ hℂ le_sup_right))
  rw [rationalToComplexSubmodule_eq_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  simp only [TensorProduct.tmul_add, map_add, SetLike.mem_coe]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ hy))
    (Submodule.mem_sup_right (rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ hz))

/-- Complexification preserves arbitrary joins of rational subspaces. -/
@[simp]
theorem rationalToComplexSubmodule_iSup {ι : Sort*} (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : ι → Submodule ℚ Vℚ) :
    rationalToComplexSubmodule hℚ hℂ (⨆ i, W i) =
      ⨆ i, rationalToComplexSubmodule hℚ hℂ (W i) := by
  simp only [rationalToComplexSubmodule, Submodule.baseChange_iSup, Submodule.map_iSup]

/-- The canonical equivalence from the concrete complexification `ℂ ⊗[ℚ] W` of a rational
subspace onto the complexification of `W` inside the ambient complexification. -/
noncomputable def rationalToComplexSubmoduleEquiv (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : Submodule ℚ Vℚ) :
    ℂ ⊗[ℚ] W ≃ₗ[ℂ] rationalToComplexSubmodule hℚ hℂ W :=
  (Submodule.toBaseChange.toLinearEquiv ℂ W).trans
    ((rationalToComplexLinearEquiv hℚ hℂ).ofSubmodules (W.baseChange ℂ)
      (rationalToComplexSubmodule hℚ hℂ W) (by rw [rationalToComplexSubmodule]))

/-- The equivalence onto the complexification of a rational subspace is the tower equivalence
applied to the base change of the inclusion of that subspace. -/
@[simp]
theorem coe_rationalToComplexSubmoduleEquiv (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : Submodule ℚ Vℚ) (x : ℂ ⊗[ℚ] W) :
    (rationalToComplexSubmoduleEquiv hℚ hℂ W x : Vℂ) =
      rationalToComplexLinearEquiv hℚ hℂ (W.subtype.baseChange ℂ x) := by
  rw [rationalToComplexSubmoduleEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofSubmodules_apply, Submodule.toBaseChange.toLinearEquiv_apply]
  rfl

/-- Lattice conjugation fixes the image in `Vℂ` of a purely rational vector `1 ⊗ₜ x`. -/
theorem latticeConj_rationalToComplexLinearEquiv_one_tmul (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (x : Vℚ) :
    latticeConj hℂ (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x)) =
      rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x) := by
  induction x using hℚ.inductionOn with
  | tmul x => simp
  | smul q x hx =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ q, map_smul, map_smulₛₗ, hx]
      simp
  | add x y hx hy =>
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (fun a b ↦ a + b) hx hy

/-- Lattice conjugation of the image in `Vℂ` of a pure tensor `z ⊗ₜ x` with `x` rational
conjugates the scalar. -/
theorem latticeConj_rationalToComplexLinearEquiv_tmul (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (z : ℂ) (x : Vℚ) :
    latticeConj hℂ (rationalToComplexLinearEquiv hℚ hℂ (z ⊗ₜ[ℚ] x)) =
      rationalToComplexLinearEquiv hℚ hℂ ((starRingEnd ℂ) z ⊗ₜ[ℚ] x) := by
  have hz : ∀ w : ℂ, w ⊗ₜ[ℚ] x = w • (1 : ℂ) ⊗ₜ[ℚ] x := by
    intro w
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hz z, hz ((starRingEnd ℂ) z), map_smul, map_smulₛₗ, map_smul,
    latticeConj_rationalToComplexLinearEquiv_one_tmul]

/-- Lattice conjugation fixes the image in `Vℂ` of a rational vector. -/
@[simp]
theorem latticeConj_rationalToComplexMap (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (x : Vℚ) : latticeConj hℂ (rationalToComplexMap hℚ ιℂ x) = rationalToComplexMap hℚ ιℂ x := by
  rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
    latticeConj_rationalToComplexLinearEquiv_one_tmul]

section RationalBasis

attribute [local instance low] moduleRatOfComplex
attribute [local instance] ratComplexScalarTower

/-- The basis of the complexification `Vℂ` induced by a basis of the rational structure `Vℚ`. -/
noncomputable def rationalBasis {ι : Type*} (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (b : Module.Basis ι ℚ Vℚ) : Module.Basis ι ℂ Vℂ :=
  (isBaseChange_rationalToComplexMap hℚ hℂ).basis b

/-- The induced basis consists of the images of the rational basis vectors. -/
@[simp]
theorem rationalBasis_apply {ι : Type*} (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    (b : Module.Basis ι ℚ Vℚ) (i : ι) :
    rationalBasis hℚ hℂ b i = rationalToComplexMap hℚ ιℂ (b i) :=
  IsBaseChange.basis_apply _ _ i

/-- The induced basis is the base change of the rational basis, read through the comparison
`ℂ ⊗[ℚ] Vℚ ≃ Vℂ`. -/
theorem rationalBasis_eq_map {ι : Type*} (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (b : Module.Basis ι ℚ Vℚ) : rationalBasis hℚ hℂ b =
      (Algebra.TensorProduct.basis ℂ b).map (rationalToComplexLinearEquiv hℚ hℂ) :=
  Module.Basis.eq_of_apply_eq fun i ↦ by
    rw [rationalBasis_apply, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
      rationalToComplexLinearEquiv_one_tmul]

/-- **Rational vectors in coordinates.** The identification of `ℂ ⊗[ℝ] ℝ^ι` with `Vℂ` in the basis
induced by `b` carries the real coordinate vector of `w : ι → ℚ` to the vector of `Vℚ` with
coordinates `w`, read in `Vℂ`. -/
theorem tensorPiEquiv_rationalBasis_one_tmul_piScalarRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} (b : Module.Basis ι ℚ Vℚ) (w : ι → ℚ) :
    (rationalBasis hℚ hℂ b).tensorPiEquiv ℝ
        (1 ⊗ₜ[ℝ] TensorProduct.piScalarRight ℚ ℝ ℝ ι (1 ⊗ₜ[ℚ] w)) =
      rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] b.equivFun.symm w) := by
  simp only [Module.Basis.equivFun_symm_apply, TensorProduct.tmul_sum, map_sum]
  rw [TensorProduct.piScalarRight_one_tmul, Module.Basis.tensorPiEquiv_tmul, one_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rationalBasis_apply, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
    TensorProduct.tmul_smul, ← algebraMap_smul ℂ (w i), map_smul, Function.comp_apply,
    ← IsScalarTower.algebraMap_apply ℚ ℝ ℂ]

/-- The lattice conjugation fixes a basis induced by a rational basis. -/
theorem latticeConjugation_toEquiv_rationalBasis {ι : Type*} (hℚ : IsBaseChange ℚ ιℚ)
    {hℂ : IsBaseChange ℂ ιℂ} (b : Module.Basis ι ℚ Vℚ) (i : ι) :
    (latticeConjugation hℂ).toEquiv (rationalBasis hℚ hℂ b i) = rationalBasis hℚ hℂ b i := by
  simp

end RationalBasis

section RationalDual

variable [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ] (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}

/-- The rational-to-complex map of the dual lattice extends a rational functional complex-linearly:
it takes the same rational values on rational vectors. -/
@[simp]
theorem rationalToComplexMap_dual_apply (φ : Module.Dual ℚ Vℚ) (x : Vℚ) :
    rationalToComplexMap (isBaseChange_dualLatticeMap hℚ) (dualLatticeMap hℂ) φ
        (rationalToComplexMap hℚ ιℂ x) =
      algebraMap ℚ ℂ (φ x) := by
  induction φ using (isBaseChange_dualLatticeMap hℚ).inductionOn with
  | tmul f =>
    induction x using hℚ.inductionOn with
    | tmul v => simp
    | smul q x hx =>
      rw [rationalToComplexMap_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul,
        map_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | smul q φ hφ =>
    rw [rationalToComplexMap_smul, LinearMap.smul_apply, LinearMap.smul_apply, hφ, smul_eq_mul,
      smul_eq_mul, map_mul]
  | add φ ψ hφ hψ => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hφ, hψ, map_add]

/-- The basis of the complex dual induced by the dual of a rational basis is the dual of the
induced basis. -/
theorem rationalBasis_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι ℚ Vℚ) :
    rationalBasis (isBaseChange_dualLatticeMap hℚ) (isBaseChange_dualLatticeMap hℂ) b.dualBasis =
      (rationalBasis hℚ hℂ b).dualBasis := by
  refine Module.Basis.eq_of_apply_eq fun i ↦ (rationalBasis hℚ hℂ b).ext fun j ↦ ?_
  rw [rationalBasis_apply, Module.Basis.dualBasis_apply_self, rationalBasis_apply,
    rationalToComplexMap_dual_apply, Module.Basis.dualBasis_apply_self]
  split_ifs <;> simp

end RationalDual

/-- The complexification of a rational subspace is stable under lattice-induced conjugation. -/
@[simp]
theorem rationalToComplexSubmodule_conj (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : Submodule ℚ Vℚ) :
    (rationalToComplexSubmodule hℚ hℂ W).map (latticeConj hℂ) =
      rationalToComplexSubmodule hℚ hℂ W := by
  have hle : (rationalToComplexSubmodule hℚ hℂ W).map (latticeConj hℂ) ≤
      rationalToComplexSubmodule hℚ hℂ W := by
    rw [rationalToComplexSubmodule_eq_span, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨x, hx, rfl⟩
    rw [latticeConj_rationalToComplexLinearEquiv_one_tmul]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  apply le_antisymm hle
  intro x hx
  refine ⟨latticeConj hℂ x, hle ⟨x, hx, rfl⟩, ?_⟩
  simp

section Map

variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup V'ℤ]
variable [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}

/-- The complexification of rational linear maps between abstract rational and complex
base-change models, bundled as a map that is linear along `ℚ → ℂ`, so that `map_add`, `map_sub`,
`map_zsmul` and `map_smulₛₗ` (with the rational scalar acting through `ℚ → ℂ`) apply to it. -/
noncomputable def rationalMapToComplex (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (h'ℚ : IsBaseChange ℚ ι'ℚ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) :
    (Vℚ →ₗ[ℚ] V'ℚ) →ₛₗ[algebraMap ℚ ℂ] (Vℂ →ₗ[ℂ] V'ℂ) where
  toFun f := (rationalToComplexLinearEquiv h'ℚ h'ℂ).toLinearMap ∘ₗ
    f.baseChange ℂ ∘ₗ (rationalToComplexLinearEquiv hℚ hℂ).symm.toLinearMap
  map_add' f g := by
    ext x
    simp [LinearMap.baseChange_add]
  map_smul' q f := by
    ext x
    simp only [LinearMap.baseChange_smul, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]
    rw [← algebraMap_smul ℂ q, map_smul]

/-- Complexification of a rational map sends the image of the pure tensor `z ⊗ₜ x` to the image
of `z ⊗ₜ f x`. -/
@[simp]
theorem rationalMapToComplex_rationalToComplexLinearEquiv_tmul
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (h'ℚ : IsBaseChange ℚ ι'ℚ) (h'ℂ : IsBaseChange ℂ ι'ℂ)
    (f : Vℚ →ₗ[ℚ] V'ℚ) (z : ℂ) (x : Vℚ) :
    rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f
        (rationalToComplexLinearEquiv hℚ hℂ (z ⊗ₜ[ℚ] x)) =
      rationalToComplexLinearEquiv h'ℚ h'ℂ (z ⊗ₜ[ℚ] f x) := by
  simp [rationalMapToComplex]

/-- Complexification of a rational map is natural for the rational-to-complex structure maps:
it carries the image of a rational vector to the image of its value under the map. -/
@[simp]
theorem rationalMapToComplex_rationalToComplexMap
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (h'ℚ : IsBaseChange ℚ ι'ℚ) (h'ℂ : IsBaseChange ℂ ι'ℂ)
    (f : Vℚ →ₗ[ℚ] V'ℚ) (x : Vℚ) :
    rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f (rationalToComplexMap hℚ ιℂ x) =
      rationalToComplexMap h'ℚ ι'ℂ (f x) := by
  rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
    ← rationalToComplexLinearEquiv_one_tmul h'ℚ h'ℂ,
    rationalMapToComplex_rationalToComplexLinearEquiv_tmul]

/-- The complexification of the rational extension of an integral map is its complexification. -/
@[simp]
theorem rationalMapToComplex_lift (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (h'ℚ : IsBaseChange ℚ ι'ℚ) (h'ℂ : IsBaseChange ℂ ι'ℂ) (f : Vℤ →ₗ[ℤ] V'ℤ) :
    rationalMapToComplex hℚ hℂ h'ℚ h'ℂ (hℚ.lift (ι'ℚ ∘ₗ f)) = integralMapToComplex hℂ ι'ℂ f := by
  refine hℂ.algHom_ext _ _ fun x ↦ ?_
  rw [← rationalToComplexMap_apply_ι hℚ ιℂ x, rationalMapToComplex_rationalToComplexMap,
    hℚ.lift_eq, LinearMap.comp_apply, rationalToComplexMap_apply_ι, rationalToComplexMap_apply_ι,
    integralMapToComplex_apply_ι]

/-- The matrix of the complexification of a rational linear map, in the bases induced by rational
bases, is the image of its rational matrix. -/
theorem toMatrix_rationalMapToComplex {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Finite ι']
    (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} (b : Module.Basis ι ℚ Vℚ)
    (h'ℚ : IsBaseChange ℚ ι'ℚ) {h'ℂ : IsBaseChange ℂ ι'ℂ} (b' : Module.Basis ι' ℚ V'ℚ)
    (f : Vℚ →ₗ[ℚ] V'ℚ) :
    LinearMap.toMatrix (rationalBasis hℚ hℂ b) (rationalBasis h'ℚ h'ℂ b')
        (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) =
      (LinearMap.toMatrix b b' f).map (algebraMap ℚ ℂ) := by
  rw [← LinearMap.toMatrix_baseChange, rationalBasis_eq_map, rationalBasis_eq_map,
    LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  congr 1
  ext x
  simp

/-- Complexification sends the identity rational map to the identity complex map. -/
@[simp]
theorem rationalMapToComplex_id (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) :
    rationalMapToComplex hℚ hℂ hℚ hℂ (LinearMap.id : Vℚ →ₗ[ℚ] Vℚ) = LinearMap.id := by
  ext x
  simp [rationalMapToComplex]

/-- **The complexification of a rational map commutes with lattice conjugation.** The abstract
base-change interface makes this a statement about arbitrary complex models, not only about the
concrete tensor product. -/
@[simp]
theorem rationalMapToComplex_commutes_conj (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (h'ℚ : IsBaseChange ℚ ι'ℚ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) (f : Vℚ →ₗ[ℚ] V'ℚ) (x : Vℂ) :
    rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f (latticeConj hℂ x) =
      latticeConj h'ℂ (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f x) := by
  induction x using hℂ.inductionOn with
  | tmul v =>
      rw [latticeConj_ι, ← rationalToComplexLinearEquiv_one_tmul_ι hℚ hℂ,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        latticeConj_rationalToComplexLinearEquiv_one_tmul]
  | smul z x hx => simp only [map_smulₛₗ, RingHom.id_apply, hx]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The complexification of a rational map commutes with lattice conjugation, as an identity of
conjugate-linear maps. -/
theorem rationalMapToComplex_comp_latticeConj (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (h'ℚ : IsBaseChange ℚ ι'ℚ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) (f : Vℚ →ₗ[ℚ] V'ℚ) :
    (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f).comp (latticeConj hℂ) =
      (latticeConj h'ℂ).comp (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) :=
  LinearMap.ext (rationalMapToComplex_commutes_conj hℚ hℂ h'ℚ h'ℂ f)

section Comp

variable {V''ℤ V''ℚ V''ℂ : Type*}
variable [AddCommGroup V''ℤ]
variable [AddCommGroup V''ℚ] [Module ℚ V''ℚ]
variable [AddCommGroup V''ℂ] [Module ℂ V''ℂ]
variable {ι''ℚ : V''ℤ →ₗ[ℤ] V''ℚ} {ι''ℂ : V''ℤ →ₗ[ℤ] V''ℂ}

/-- Complexification preserves composition of rational linear maps. -/
theorem rationalMapToComplex_comp
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (h'ℚ : IsBaseChange ℚ ι'ℚ) (h'ℂ : IsBaseChange ℂ ι'ℂ)
    (h''ℚ : IsBaseChange ℚ ι''ℚ) (h''ℂ : IsBaseChange ℂ ι''ℂ)
    (f : Vℚ →ₗ[ℚ] V'ℚ) (g : V'ℚ →ₗ[ℚ] V''ℚ) :
    rationalMapToComplex hℚ hℂ h''ℚ h''ℂ (g ∘ₗ f) =
      rationalMapToComplex h'ℚ h'ℂ h''ℚ h''ℂ g ∘ₗ
        rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f := by
  ext x
  simp [rationalMapToComplex, LinearMap.baseChange_comp]

/-- Extension of scalars along `ℚ → ℂ` preserves idempotents: the complexification of an
idempotent rational endomorphism is idempotent. -/
theorem isIdempotentElem_rationalMapToComplex (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {e : Vℚ →ₗ[ℚ] Vℚ} (he : IsIdempotentElem e) :
    IsIdempotentElem (rationalMapToComplex hℚ hℂ hℚ hℂ e) := by
  have hcomp : e ∘ₗ e = e := by
    rw [← Module.End.mul_eq_comp]
    exact he
  have hkey : rationalMapToComplex hℚ hℂ hℚ hℂ e * rationalMapToComplex hℚ hℂ hℚ hℂ e =
      rationalMapToComplex hℚ hℂ hℚ hℂ e := by
    rw [Module.End.mul_eq_comp, ← rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ e e, hcomp]
  exact hkey

end Comp

/-- Complexifying the image of a rational subspace is the image of its complexification. -/
theorem map_rationalToComplexSubmodule (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (h'ℚ : IsBaseChange ℚ ι'ℚ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) (f : Vℚ →ₗ[ℚ] V'ℚ) (W : Submodule ℚ Vℚ) :
    (rationalToComplexSubmodule hℚ hℂ W).map
        (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) =
      rationalToComplexSubmodule h'ℚ h'ℂ (W.map f) := by
  rw [rationalToComplexSubmodule_eq_span, Submodule.map_span,
    rationalToComplexSubmodule_eq_span]
  congr 1
  ext x
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨f y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] y), ⟨y, hy, rfl⟩, by simp⟩

/-- A rational map carrying one rational subspace into another carries their complexifications
into one another. -/
theorem map_rationalToComplexSubmodule_le (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (h'ℚ : IsBaseChange ℚ ι'ℚ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) (f : Vℚ →ₗ[ℚ] V'ℚ)
    {W : Submodule ℚ Vℚ} {W' : Submodule ℚ V'ℚ} (hW : W.map f ≤ W') :
    (rationalToComplexSubmodule hℚ hℂ W).map
        (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) ≤
      rationalToComplexSubmodule h'ℚ h'ℂ W' := by
  rw [map_rationalToComplexSubmodule]
  exact rationalToComplexSubmodule_mono h'ℚ h'ℂ hW

/-- The scalar extension of a rational linear map has the complexification of its range as its
range. -/
@[simp]
theorem range_rationalMapToComplex (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (h'ℚ : IsBaseChange ℚ ι'ℚ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) (f : Vℚ →ₗ[ℚ] V'ℚ) :
    LinearMap.range (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) =
      rationalToComplexSubmodule h'ℚ h'ℂ (LinearMap.range f) := by
  rw [LinearMap.range_eq_map, LinearMap.range_eq_map, ← rationalToComplexSubmodule_top hℚ hℂ,
    map_rationalToComplexSubmodule]

/-- The scalar extension of a rational linear map has the complexification of its kernel as its
kernel: extension of scalars along `ℚ → ℂ` is exact. -/
@[simp]
theorem ker_rationalMapToComplex (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (h'ℚ : IsBaseChange ℚ ι'ℚ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) (f : Vℚ →ₗ[ℚ] V'ℚ) :
    LinearMap.ker (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) =
      rationalToComplexSubmodule hℚ hℂ (LinearMap.ker f) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg⟩ := f.exists_comp_comp_eq_self
    have hrange : LinearMap.range (LinearMap.id - g ∘ₗ f) ≤ LinearMap.ker f := by
      rintro _ ⟨x, rfl⟩
      have hgx : f (g (f x)) = f x := by
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hg x
      simp [hgx]
    intro x hx
    have hfix : rationalMapToComplex hℚ hℂ hℚ hℂ (LinearMap.id - g ∘ₗ f) x = x := by
      rw [map_sub, rationalMapToComplex_id,
        rationalMapToComplex_comp hℚ hℂ h'ℚ h'ℂ hℚ hℂ f g]
      simp [LinearMap.mem_ker.1 hx]
    refine rationalToComplexSubmodule_mono hℚ hℂ hrange ?_
    rw [← range_rationalMapToComplex hℚ hℂ hℚ hℂ]
    exact ⟨x, hfix⟩
  · rw [rationalToComplexSubmodule_eq_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mem_ker.1 hx]

/-- Complexification of rational subspaces preserves disjointness. -/
theorem disjoint_rationalToComplexSubmodule (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {W₁ W₂ : Submodule ℚ Vℚ} (h : Disjoint W₁ W₂) :
    Disjoint (rationalToComplexSubmodule hℚ hℂ W₁) (rationalToComplexSubmodule hℚ hℂ W₂) := by
  obtain ⟨W, hW, hc⟩ := h.symm.exists_isCompl
  have hidem : W₁.projection W hc.symm ∘ₗ W₁.projection W hc.symm = W₁.projection W hc.symm :=
    Submodule.isIdempotentElem_projection hc.symm
  refine (Submodule.disjoint_def.2 fun x hx₁ hx₂ ↦ ?_).mono_right
    (rationalToComplexSubmodule_mono hℚ hℂ hW)
  rw [← Submodule.range_projection hc.symm, ← range_rationalMapToComplex hℚ hℂ hℚ hℂ] at hx₁
  rw [← Submodule.ker_projection hc.symm, ← ker_rationalMapToComplex hℚ hℂ hℚ hℂ] at hx₂
  obtain ⟨y, rfl⟩ := hx₁
  rwa [LinearMap.mem_ker, ← LinearMap.comp_apply,
    ← rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ, hidem] at hx₂

/-- Complexification of rational subspaces preserves meets. -/
@[simp]
theorem rationalToComplexSubmodule_inf (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W₁ W₂ : Submodule ℚ Vℚ) :
    rationalToComplexSubmodule hℚ hℂ (W₁ ⊓ W₂) =
      rationalToComplexSubmodule hℚ hℂ W₁ ⊓ rationalToComplexSubmodule hℚ hℂ W₂ := by
  refine le_antisymm (le_inf (rationalToComplexSubmodule_mono hℚ hℂ inf_le_left)
    (rationalToComplexSubmodule_mono hℚ hℂ inf_le_right)) ?_
  obtain ⟨C, hC⟩ := (W₁ ⊓ W₂).exists_isCompl
  have hW₁ : W₁ ⊓ W₂ ⊔ W₁ ⊓ C = W₁ := by
    rw [inf_comm W₁ C, ← sup_inf_assoc_of_le C inf_le_left, hC.sup_eq_top, top_inf_eq]
  have hdisj : Disjoint (W₁ ⊓ C) W₂ := disjoint_iff_inf_le.2 <| le_trans
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_right))
    hC.disjoint.le_bot
  refine le_of_eq ?_
  calc rationalToComplexSubmodule hℚ hℂ W₁ ⊓ rationalToComplexSubmodule hℚ hℂ W₂
      = (rationalToComplexSubmodule hℚ hℂ (W₁ ⊓ W₂) ⊔
          rationalToComplexSubmodule hℚ hℂ (W₁ ⊓ C)) ⊓ rationalToComplexSubmodule hℚ hℂ W₂ := by
        rw [← rationalToComplexSubmodule_sup, hW₁]
    _ = rationalToComplexSubmodule hℚ hℂ (W₁ ⊓ W₂) := by
        rw [sup_inf_assoc_of_le _ (rationalToComplexSubmodule_mono hℚ hℂ inf_le_right),
          (disjoint_rationalToComplexSubmodule hℚ hℂ hdisj).eq_bot, sup_bot_eq]

end Map

section Prod

attribute [local instance] moduleRatOfComplex

variable {V'ℤ V'ℚ V'ℂ : Type*}
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
variable (h'ℚ : IsBaseChange ℚ ι'ℚ) (h'ℂ : IsBaseChange ℂ ι'ℂ)

local instance : IsScalarTower ℚ ℂ Vℂ := IsScalarTower.restrictScalars ℚ ℂ Vℂ
local instance : IsScalarTower ℚ ℂ V'ℂ := IsScalarTower.restrictScalars ℚ ℂ V'ℂ

/-- Rational-to-complex structure maps commute with products of base-change models. -/
@[simp]
theorem rationalToComplexMap_prodMap :
    rationalToComplexMap (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ) (ιℂ.prodMap ι'ℂ) =
      (rationalToComplexMap hℚ ιℂ).prodMap (rationalToComplexMap h'ℚ ι'ℂ) := by
  apply (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ).algHom_ext
  intro x
  rw [rationalToComplexMap_apply_ι]
  simp

/-- Complexification commutes with products of rational subspaces. -/
@[simp]
theorem rationalToComplexSubmodule_prod (U : Submodule ℚ Vℚ) (U' : Submodule ℚ V'ℚ) :
    rationalToComplexSubmodule (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ)
        (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ) (U.prod U') =
      (rationalToComplexSubmodule hℚ hℂ U).prod
        (rationalToComplexSubmodule h'ℚ h'ℂ U') := by
  simp only [rationalToComplexSubmodule_eq_span, rationalToComplexLinearEquiv_one_tmul,
    rationalToComplexMap_prodMap hℚ h'ℚ, LinearMap.coe_prodMap, Submodule.prod_coe,
    Set.prodMap_image_prod]
  apply Submodule.span_prod_eq
  · exact ⟨0, U.zero_mem, map_zero _⟩
  · exact ⟨0, U'.zero_mem, map_zero _⟩

/-- Complexification sends the first rational projection to the first complex projection. -/
@[simp]
theorem rationalMapToComplex_fst :
    rationalMapToComplex (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ)
        (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ) hℚ hℂ (LinearMap.fst ℚ Vℚ V'ℚ) =
      LinearMap.fst ℂ Vℂ V'ℂ := by
  apply (isBaseChange_rationalToComplexMap
    (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ) (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ)).algHom_ext
  intro x
  rw [rationalMapToComplex_rationalToComplexMap]
  simp [rationalToComplexMap_prodMap hℚ h'ℚ]

/-- Complexification sends the second rational projection to the second complex projection. -/
@[simp]
theorem rationalMapToComplex_snd :
    rationalMapToComplex (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ)
        (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ) h'ℚ h'ℂ (LinearMap.snd ℚ Vℚ V'ℚ) =
      LinearMap.snd ℂ Vℂ V'ℂ := by
  apply (isBaseChange_rationalToComplexMap
    (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ) (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ)).algHom_ext
  intro x
  rw [rationalMapToComplex_rationalToComplexMap]
  simp [rationalToComplexMap_prodMap hℚ h'ℚ]

/-- Complexification sends the first rational inclusion to the first complex inclusion. -/
@[simp]
theorem rationalMapToComplex_inl :
    rationalMapToComplex hℚ hℂ (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ)
        (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ) (LinearMap.inl ℚ Vℚ V'ℚ) =
      LinearMap.inl ℂ Vℂ V'ℂ := by
  apply (isBaseChange_rationalToComplexMap hℚ hℂ).algHom_ext
  intro x
  rw [rationalMapToComplex_rationalToComplexMap]
  simp [rationalToComplexMap_prodMap hℚ h'ℚ]

/-- Complexification sends the second rational inclusion to the second complex inclusion. -/
@[simp]
theorem rationalMapToComplex_inr :
    rationalMapToComplex h'ℚ h'ℂ (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ)
        (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ) (LinearMap.inr ℚ Vℚ V'ℚ) =
      LinearMap.inr ℂ Vℂ V'ℂ := by
  apply (isBaseChange_rationalToComplexMap h'ℚ h'ℂ).algHom_ext
  intro x
  rw [rationalMapToComplex_rationalToComplexMap]
  simp [rationalToComplexMap_prodMap hℚ h'ℚ]

end Prod

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {I : Type u₁} {J : Type u₂} {A : Type v₁} {B : Type v₂} {X : Type w₁} {Y : Type w₂}
variable [AddCommGroup I] [AddCommGroup J]
variable [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
variable {i : I →ₗ[ℤ] A} {j : J →ₗ[ℤ] B}
variable {c : I →ₗ[ℤ] X} {d : J →ₗ[ℤ] Y}

attribute [local instance low] moduleRatOfComplex
attribute [local instance] ratComplexScalarTower
attribute [local instance] intRatComplexScalarTower intRatOfComplexScalarTower

/-- Complexification of a rational tensor acts componentwise on pure tensors. -/
@[simp]
theorem rationalToComplexMap_tensorProduct_tmul (hi : IsBaseChange ℚ i) (hj : IsBaseChange ℚ j)
    (x : A) (y : B) :
    rationalToComplexMap (isBaseChange_tensorLatticeMap hi hj)
        (tensorLatticeMap (R := ℂ) c d) (x ⊗ₜ[ℚ] y) =
      rationalToComplexMap hi c x ⊗ₜ[ℂ] rationalToComplexMap hj d y := by
  induction x using hi.inductionOn with
  | tmul v =>
    induction y using hj.inductionOn with
    | tmul w =>
      rw [← tensorLatticeMap_tmul (R := ℚ) (ιℂ := i) (ι'ℂ := j) v w,
        rationalToComplexMap_apply_ι, tensorLatticeMap_tmul]
      simp
    | smul q y hy =>
      rw [TensorProduct.tmul_smul, map_smul, hy]
      simp only [map_smul, TensorProduct.tmul_smul]
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add] at *
      rw [hy, hz]
  | smul q x hx =>
    rw [← TensorProduct.smul_tmul' q x y, map_smul, hx]
    simp only [map_smul, ← TensorProduct.smul_tmul']
  | add x z hx hz =>
    simp only [TensorProduct.add_tmul, map_add] at *
    rw [hx, hz]

/-- Complexification of the tensor-product image is the tensor-product image of the
complexifications. -/
@[simp]
theorem rationalToComplexSubmodule_tensorProduct (hi : IsBaseChange ℚ i)
    (hj : IsBaseChange ℚ j) (hc : IsBaseChange ℂ c) (hd : IsBaseChange ℂ d)
    (U : Submodule ℚ A) (V : Submodule ℚ B) :
    rationalToComplexSubmodule (isBaseChange_tensorLatticeMap hi hj)
        (isBaseChange_tensorLatticeMap hc hd) (Submodule.map₂ (TensorProduct.mk ℚ A B) U V) =
      Submodule.map₂ (TensorProduct.mk ℂ X Y)
        (rationalToComplexSubmodule hi hc U) (rationalToComplexSubmodule hj hd V) := by
  rw [Submodule.map₂_eq_span_image2,
    rationalToComplexSubmodule_span (isBaseChange_tensorLatticeMap hi hj)
      (isBaseChange_tensorLatticeMap hc hd),
    rationalToComplexSubmodule_eq_span hi hc U, rationalToComplexSubmodule_eq_span hj hd V,
    Submodule.map₂_span_span]
  simp only [rationalToComplexLinearEquiv_one_tmul]
  rw [Set.image_image2_distrib
    (f := fun a b ↦ (TensorProduct.mk ℚ A B) a b)
    (f' := fun a b ↦ (TensorProduct.mk ℂ X Y) a b)
    (g₁ := rationalToComplexMap hi c) (g₂ := rationalToComplexMap hj d)
    (rationalToComplexMap_tensorProduct_tmul hi hj)]


end TauCeti.Hodge
