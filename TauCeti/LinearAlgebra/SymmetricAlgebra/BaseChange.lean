/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Graded base change of symmetric algebras

The canonical equivalence `S ⊗[R] Sym(M) ≃ Sym(S ⊗[R] M)` identifies the scalar extension
of every homogeneous piece with the corresponding homogeneous piece over `S`. Both directions
are bundled as graded algebra maps, so the equivalence can be used on projective spectra.
This supplies the homogeneous-coordinate comparison needed to construct families of projective
linear transformations. No freeness, flatness, or finite generation of the module is required.

The underlying equivalence is `SymmetricAlgebra.scalarTensorBialgEquiv`; the grading
on its source is Mathlib's `GradedAlgebra.baseChange`.

The image computation follows the image-of-powers argument in
`ExteriorAlgebra.baseChangeEquiv_symm_map_exteriorPower`, and the tensor-product comparison
restricts the graded comparison to each homogeneous component, using
`Submodule.baseChange_map` and `Submodule.baseChange_pow` over commutative semirings.

For the dual `M*` of a finite projective module `M` over a commutative ring, `S ⊗[R] M*` is the dual
of `S ⊗[R] M`. So polynomial functions, the elements of `Sym(M*)`, commute with scalar extension:
`S ⊗[R] Sym(M*) ≃ Sym((S ⊗[R] M)*)`. At the point `1 ⊗ x`, the image of `s ⊗ p` takes the value
`s * p x`. This isomorphism, too, identifies the homogeneous pieces of each degree.

## Main declarations

* `TauCeti.SymmetricAlgebra.homogeneousSubmoduleEquivBaseChange`: symmetric powers commute
  with scalar extension, in tensor-product form.
* `TauCeti.SymmetricAlgebra.homogeneousSubmoduleBaseChangeEquiv`: the equivalence between
  homogeneous submodules of the ambient algebras.
* `TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom` and
  `TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHomSymm`: the mutually inverse graded maps.
* `TensorProduct.scalarTensorBialgEquiv_mem_homogeneousSubmodule_iff` and
  `SymmetricAlgebra.scalarTensorBialgEquiv_symm_mem_baseChange_iff`: preservation and reflection
  of homogeneous degree in both directions.
* `TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_gradedZeroRingHom_comp_algebraMap` and
  its inverse counterpart: the degree-zero comparisons preserve scalars.
* `SymmetricAlgebra.coe_baseChangeHom_eq_mapₛₗ`: the extension of scalars `Sym M → Sym (S ⊗ M)` is
  the map induced by the semilinear map `m ↦ 1 ⊗ m`.
* `SymmetricAlgebra.dualBaseChangeEquiv`: polynomial functions on a finite projective module
  commute with scalar extension.
* `SymmetricAlgebra.lift_eval_dualBaseChangeEquiv_tmul`: the values of an extended polynomial
  function at the points `1 ⊗ x`.
* `SymmetricAlgebra.dualBaseChangeEquiv_mem_homogeneousSubmodule_iff` and
  `SymmetricAlgebra.dualBaseChangeEquiv_symm_mem_baseChange_iff`: `dualBaseChangeEquiv` and its
  inverse preserve and reflect homogeneous degree.
* `TauCeti.SymmetricAlgebra.isIntegral_map_baseChange`: integrality of `Sym(N)` over the image of a
  subalgebra of `Sym(M)` is preserved by scalar extension.
* `TauCeti.SymmetricAlgebra.map_baseChange_eq_zero`: if the elements of `Sym(M)` killed by all the
  `Sym(f i)` are killed by `Sym(g)`, the same holds after a projective scalar extension.

Naturality is provided by `LinearMap.scalarTensorBialgEquiv_comp_map` in
`TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange`.
-/

public section

open SymmetricAlgebra
open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The image of the scalar-extended degree-`n` piece is exactly the degree-`n` piece of the
symmetric algebra on the scalar-extended module. -/
-- Compare degrees before `Submodule.baseChange_pow` expands the source piece.
@[simp↓]
theorem map_scalarTensorBialgEquiv_baseChange_homogeneousSubmodule (n : ℕ) :
    ((homogeneousSubmodule R M n).baseChange S).map
        (scalarTensorBialgEquiv (k := R) (K := S)).toAlgEquiv.toLinearMap =
      homogeneousSubmodule S (S ⊗[R] M) n := by
  simp only [homogeneousSubmodule, Submodule.baseChange_pow]
  rw [← AlgEquiv.toLinearEquiv_toLinearMap, ← AlgEquiv.toAlgHom_toLinearMap,
    Submodule.map_pow]
  congr 1
  rw [← LinearMap.range_baseChange, ← LinearMap.range_comp]
  congr 1
  ext m
  simp

/-- The base-change equivalence preserves every homogeneous degree. -/
theorem scalarTensorBialgEquiv_mem_homogeneousSubmodule {n : ℕ}
    {x : S ⊗[R] SymmetricAlgebra R M}
    (hx : x ∈ (homogeneousSubmodule R M n).baseChange S) :
    scalarTensorBialgEquiv (k := R) (K := S) x ∈ homogeneousSubmodule S (S ⊗[R] M) n := by
  rw [← map_scalarTensorBialgEquiv_baseChange_homogeneousSubmodule n]
  exact Submodule.mem_map_of_mem hx

/-- The inverse base-change equivalence also preserves every homogeneous degree. -/
theorem scalarTensorBialgEquiv_symm_mem_baseChange {n : ℕ}
    {x : SymmetricAlgebra S (S ⊗[R] M)}
    (hx : x ∈ homogeneousSubmodule S (S ⊗[R] M) n) :
    (scalarTensorBialgEquiv (k := R) (K := S)).symm x ∈
      (homogeneousSubmodule R M n).baseChange S := by
  rw [← map_scalarTensorBialgEquiv_baseChange_homogeneousSubmodule n] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa only [AlgEquiv.toLinearMap_apply, BialgEquiv.coe_toAlgEquiv,
    BialgEquiv.symm_apply_apply, SetLike.mem_coe] using hy

end TauCeti.SymmetricAlgebra

namespace TensorProduct

open TauCeti.SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Membership in a homogeneous piece is preserved and reflected by scalar extension. -/
@[simp]
theorem scalarTensorBialgEquiv_mem_homogeneousSubmodule_iff {n : ℕ}
    (x : S ⊗[R] SymmetricAlgebra R M) :
    scalarTensorBialgEquiv (k := R) (K := S) x ∈ homogeneousSubmodule S (S ⊗[R] M) n ↔
      x ∈ (homogeneousSubmodule R M n).baseChange S := by
  constructor
  · intro hx
    simpa only [BialgEquiv.symm_apply_apply] using
      scalarTensorBialgEquiv_symm_mem_baseChange hx
  · exact scalarTensorBialgEquiv_mem_homogeneousSubmodule

end TensorProduct

namespace TauCeti.SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Scalar extension identifies the degree-`n` homogeneous pieces as `S`-modules. -/
noncomputable def homogeneousSubmoduleBaseChangeEquiv (n : ℕ) :
    (homogeneousSubmodule R M n).baseChange S ≃ₗ[S]
      homogeneousSubmodule S (S ⊗[R] M) n :=
  (scalarTensorBialgEquiv (k := R) (K := S)).toAlgEquiv.toLinearEquiv.ofSubmodules _ _
    (map_scalarTensorBialgEquiv_baseChange_homogeneousSubmodule n)

/-- The degreewise equivalence is the restriction of the scalar-extension equivalence. -/
@[simp]
theorem coe_homogeneousSubmoduleBaseChangeEquiv_apply (n : ℕ)
    (x : (homogeneousSubmodule R M n).baseChange S) :
    (homogeneousSubmoduleBaseChangeEquiv n x : SymmetricAlgebra S (S ⊗[R] M)) =
      scalarTensorBialgEquiv (k := R) (K := S) x := by
  exact LinearEquiv.ofSubmodules_apply _ _ x

/-- The inverse degreewise equivalence is the restriction of the inverse scalar-extension
equivalence. -/
@[simp]
theorem coe_homogeneousSubmoduleBaseChangeEquiv_symm_apply (n : ℕ)
    (x : homogeneousSubmodule S (S ⊗[R] M) n) :
    ((homogeneousSubmoduleBaseChangeEquiv n).symm x : S ⊗[R] SymmetricAlgebra R M) =
      (scalarTensorBialgEquiv (k := R) (K := S)).symm x := by
  exact LinearEquiv.ofSubmodules_symm_apply _ _ x

/-- Scalar extension of the inclusion of a homogeneous piece remains injective. -/
theorem homogeneousSubmodule_baseChange_subtype_injective (n : ℕ) :
    Function.Injective ((homogeneousSubmodule R M n).subtype.baseChange S) := by
  intro x y h
  exact DirectSum.toBaseChange_injective (S := S) (homogeneousSubmodule R M) n
    (Subtype.ext h)

/-- Symmetric powers commute with scalar extension, without a flatness assumption. -/
noncomputable def homogeneousSubmoduleEquivBaseChange (n : ℕ) :
    homogeneousSubmodule S (S ⊗[R] M) n ≃ₗ[S] S ⊗[R] homogeneousSubmodule R M n :=
  (homogeneousSubmoduleBaseChangeEquiv n).symm.trans
    (LinearEquiv.ofInjective ((homogeneousSubmodule R M n).subtype.baseChange S)
      (homogeneousSubmodule_baseChange_subtype_injective n)).symm

/-- The tensor-product comparison agrees with the inverse ambient comparison after inclusion. -/
@[simp]
theorem subtype_baseChange_homogeneousSubmoduleEquivBaseChange (n : ℕ)
    (x : homogeneousSubmodule S (S ⊗[R] M) n) :
    (homogeneousSubmodule R M n).subtype.baseChange S
        (homogeneousSubmoduleEquivBaseChange n x) =
      (scalarTensorBialgEquiv (k := R) (K := S)).symm (x : SymmetricAlgebra S (S ⊗[R] M)) := by
  exact (LinearEquiv.ofInjective_symm_apply _
    (h := homogeneousSubmodule_baseChange_subtype_injective n) _).trans
      (coe_homogeneousSubmoduleBaseChangeEquiv_symm_apply n x)

/-- The inverse tensor-product comparison agrees with the forward ambient comparison. -/
@[simp]
theorem coe_homogeneousSubmoduleEquivBaseChange_symm_apply (n : ℕ)
    (x : S ⊗[R] homogeneousSubmodule R M n) :
    ((homogeneousSubmoduleEquivBaseChange n).symm x : SymmetricAlgebra S (S ⊗[R] M)) =
      scalarTensorBialgEquiv (k := R) (K := S)
        ((homogeneousSubmodule R M n).subtype.baseChange S x) := by
  exact coe_homogeneousSubmoduleBaseChangeEquiv_apply n _

/-- The canonical scalar-extension equivalence, bundled as a graded algebra map. -/
noncomputable def scalarTensorGradedAlgHom :
    (fun n ↦ (homogeneousSubmodule R M n).baseChange S) →ₐᵍ[S]
      homogeneousSubmodule S (S ⊗[R] M) where
  __ := (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.toAlgHom
  map_mem := scalarTensorBialgEquiv_mem_homogeneousSubmodule

/-- The inverse scalar-extension equivalence, bundled as a graded algebra map. -/
noncomputable def scalarTensorGradedAlgHomSymm :
    homogeneousSubmodule S (S ⊗[R] M) →ₐᵍ[S]
      (fun n ↦ (homogeneousSubmodule R M n).baseChange S) where
  __ := (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).symm.toAlgEquiv.toAlgHom
  map_mem := scalarTensorBialgEquiv_symm_mem_baseChange

end TauCeti.SymmetricAlgebra

namespace TensorProduct

open TauCeti.SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The forward graded map is the existing scalar-extension equivalence. -/
@[simp]
theorem scalarTensorGradedAlgHom_apply (x : S ⊗[R] SymmetricAlgebra R M) :
    scalarTensorGradedAlgHom x = scalarTensorBialgEquiv (k := R) (K := S) x := (rfl)

end TensorProduct

namespace SymmetricAlgebra

open TauCeti.SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The inverse graded map is the inverse scalar-extension equivalence. -/
@[simp]
theorem scalarTensorGradedAlgHomSymm_apply (x : SymmetricAlgebra S (S ⊗[R] M)) :
    scalarTensorGradedAlgHomSymm x = (scalarTensorBialgEquiv (k := R) (K := S)).symm x := (rfl)

/-- The extension of scalars is the ring homomorphism induced by the semilinear map
`m ↦ 1 ⊗ m`. -/
theorem coe_baseChangeHom_eq_mapₛₗ {f : M →ₛₗ[algebraMap R S] S ⊗[R] M}
    (hf : ∀ m, f m = 1 ⊗ₜ m) :
    (baseChangeHom R M S : SymmetricAlgebra R M →+* SymmetricAlgebra S (S ⊗[R] M)) = mapₛₗ f := by
  ext x <;> simp [hf, IsScalarTower.algebraMap_apply R S (SymmetricAlgebra S (S ⊗[R] M))]

end SymmetricAlgebra

namespace TauCeti.SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The inverse graded map is a right inverse of the forward graded map. -/
theorem scalarTensorGradedAlgHom_rightInverse :
    Function.RightInverse
      (scalarTensorGradedAlgHomSymm (R := R) (S := S) (M := M))
      scalarTensorGradedAlgHom := by
  intro x
  simp only [TensorProduct.scalarTensorGradedAlgHom_apply,
    _root_.SymmetricAlgebra.scalarTensorGradedAlgHomSymm_apply, BialgEquiv.apply_symm_apply]

/-- The inverse graded map is a left inverse of the forward graded map. -/
theorem scalarTensorGradedAlgHom_leftInverse :
    Function.LeftInverse
      (scalarTensorGradedAlgHomSymm (R := R) (S := S) (M := M))
      scalarTensorGradedAlgHom := by
  intro x
  simp only [TensorProduct.scalarTensorGradedAlgHom_apply,
    _root_.SymmetricAlgebra.scalarTensorGradedAlgHomSymm_apply, BialgEquiv.symm_apply_apply]

/-- On degree zero, the forward comparison preserves each scalar from `S`. -/
@[simp]
theorem scalarTensorGradedAlgHom_gradedZeroRingHom_algebraMap (s : S) :
    scalarTensorGradedAlgHom.toGradedRingHom.gradedZeroRingHom
        (algebraMap S ((homogeneousSubmodule R M 0).baseChange S) s) =
      algebraMap S (homogeneousSubmodule S (S ⊗[R] M) 0) s := by
  apply Subtype.ext
  simp only [GradedRingHom.gradedZeroRingHom_apply_coe,
    SetLike.GradeZero.coe_algebraMap]
  -- Mathlib has no coercion lemma for `GradedAlgHom.toGradedRingHom`; identify its
  -- underlying function and scalar inclusions before using the computation lemma.
  change scalarTensorGradedAlgHom (algebraMap S _ s) = algebraMap S _ s
  rw [TensorProduct.scalarTensorGradedAlgHom_apply]
  exact (scalarTensorBialgEquiv (k := R) (K := S)).toAlgEquiv.commutes s

/-- On degree zero, the inverse comparison preserves each scalar from `S`. -/
@[simp]
theorem scalarTensorGradedAlgHomSymm_gradedZeroRingHom_algebraMap (s : S) :
    scalarTensorGradedAlgHomSymm.toGradedRingHom.gradedZeroRingHom
        (algebraMap S (homogeneousSubmodule S (S ⊗[R] M) 0) s) =
      algebraMap S ((homogeneousSubmodule R M 0).baseChange S) s := by
  apply Subtype.ext
  simp only [GradedRingHom.gradedZeroRingHom_apply_coe,
    SetLike.GradeZero.coe_algebraMap]
  -- As above, identify the underlying function of `toGradedRingHom` and scalar inclusions.
  change scalarTensorGradedAlgHomSymm (algebraMap S _ s) = algebraMap S _ s
  rw [_root_.SymmetricAlgebra.scalarTensorGradedAlgHomSymm_apply]
  exact (scalarTensorBialgEquiv (k := R) (K := S)).symm.toAlgEquiv.commutes s

/-- On degree zero, the forward comparison preserves the scalar map from `S`. -/
theorem scalarTensorGradedAlgHom_gradedZeroRingHom_comp_algebraMap :
    scalarTensorGradedAlgHom.toGradedRingHom.gradedZeroRingHom.comp
        (algebraMap S ((homogeneousSubmodule R M 0).baseChange S)) =
      algebraMap S (homogeneousSubmodule S (S ⊗[R] M) 0) := by
  apply RingHom.ext
  intro s
  exact scalarTensorGradedAlgHom_gradedZeroRingHom_algebraMap (R := R) (M := M) s

/-- On degree zero, the inverse comparison preserves the scalar map from `S`. -/
theorem scalarTensorGradedAlgHomSymm_gradedZeroRingHom_comp_algebraMap :
    scalarTensorGradedAlgHomSymm.toGradedRingHom.gradedZeroRingHom.comp
        (algebraMap S (homogeneousSubmodule S (S ⊗[R] M) 0)) =
      algebraMap S ((homogeneousSubmodule R M 0).baseChange S) := by
  apply RingHom.ext
  intro s
  exact scalarTensorGradedAlgHomSymm_gradedZeroRingHom_algebraMap (R := R) (M := M) s

end TauCeti.SymmetricAlgebra

namespace SymmetricAlgebra

open TauCeti.SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The inverse comparison preserves and reflects homogeneous degree as well. -/
-- Compare degrees before `Submodule.baseChange_pow` expands the source piece.
@[simp↓]
theorem scalarTensorBialgEquiv_symm_mem_baseChange_iff {n : ℕ}
    (x : SymmetricAlgebra S (S ⊗[R] M)) :
    (scalarTensorBialgEquiv (k := R) (K := S)).symm x ∈
        (homogeneousSubmodule R M n).baseChange S ↔
      x ∈ homogeneousSubmodule S (S ⊗[R] M) n := by
  rw [← TensorProduct.scalarTensorBialgEquiv_mem_homogeneousSubmodule_iff,
    BialgEquiv.apply_symm_apply]

/-! ### Polynomial functions -/

section Dual

open Module TauCeti.Module.Dual

variable {R M : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]

variable (R M) in
/-- **Polynomial functions commute with extension of scalars.** For a finite projective module `M`,
the algebra isomorphism from `S ⊗[R] Sym(M*)` to the polynomial functions on `S ⊗[R] M` that sends
`s ⊗ φ`, for a linear form `φ` on `M`, to `s` times the extension of `φ`. -/
noncomputable def dualBaseChangeEquiv :
    S ⊗[R] SymmetricAlgebra R (Dual R M) ≃ₐ[S] SymmetricAlgebra S (Dual S (S ⊗[R] M)) :=
  (scalarTensorBialgEquiv (k := R) (K := S) (M := Dual R M)).toAlgEquiv.trans
    (mapEquiv S baseChangeEvaluationEquiv)

/-- On a pure tensor of a linear form, `dualBaseChangeEquiv` is the extension of that linear
form. -/
@[simp]
theorem dualBaseChangeEquiv_tmul_ι (s : S) (φ : Dual R M) :
    dualBaseChangeEquiv R M S (s ⊗ₜ[R] ι R (Dual R M) φ) =
      s • ι S (Dual S (S ⊗[R] M)) (Dual.baseChange S φ) := by
  rw [dualBaseChangeEquiv, AlgEquiv.trans_apply, BialgEquiv.coe_toAlgEquiv,
    scalarTensorBialgEquiv_tmul_ι, mapEquiv_ι, baseChangeEvaluationEquiv_apply,
    Module.Dual.baseChangeEvaluation_tmul_eq_smul, map_smul]

/-- The inverse of `dualBaseChangeEquiv` sends the extension of a linear form `φ` to `1 ⊗ φ`. -/
@[simp]
theorem dualBaseChangeEquiv_symm_ι_baseChange (φ : Dual R M) :
    (dualBaseChangeEquiv R M S).symm (ι S (Dual S (S ⊗[R] M)) (Dual.baseChange S φ)) =
      1 ⊗ₜ[R] ι R (Dual R M) φ := by
  rw [AlgEquiv.symm_apply_eq, dualBaseChangeEquiv_tmul_ι, one_smul]

/-- **Values of an extended polynomial function**: at the point `1 ⊗ x`, the polynomial function
corresponding to `s ⊗ p` takes the value `s * p x`. -/
@[simp]
theorem lift_eval_dualBaseChangeEquiv_tmul (s : S) (p : SymmetricAlgebra R (Dual R M)) (x : M) :
    lift (Dual.eval S (S ⊗[R] M) (1 ⊗ₜ[R] x)) (dualBaseChangeEquiv R M S (s ⊗ₜ[R] p)) =
      s * algebraMap R S (lift (Dual.eval R M x) p) := by
  have h : (lift (Dual.eval S (S ⊗[R] M) (1 ⊗ₜ[R] x))).comp (dualBaseChangeEquiv R M S).toAlgHom =
      Algebra.TensorProduct.lift (AlgHom.id S S) ((Algebra.ofId R S).comp (lift (Dual.eval R M x)))
        fun _ _ ↦ Commute.all _ _ := by
    ext φ
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  simpa [Algebra.ofId_apply] using DFunLike.congr_fun h (s ⊗ₜ[R] p)

/-- **Extension of scalars of polynomial functions preserves degrees**: the polynomial function on
`S ⊗[R] M` corresponding to `x` is homogeneous of degree `n` exactly when `x` lies in the scalar
extension of the polynomial functions on `M` of degree `n`. -/
@[simp]
theorem dualBaseChangeEquiv_mem_homogeneousSubmodule_iff {n : ℕ}
    {x : S ⊗[R] SymmetricAlgebra R (Dual R M)} :
    dualBaseChangeEquiv R M S x ∈ homogeneousSubmodule S (Dual S (S ⊗[R] M)) n ↔
      x ∈ (homogeneousSubmodule R (Dual R M) n).baseChange S := by
  rw [← TensorProduct.scalarTensorBialgEquiv_mem_homogeneousSubmodule_iff, dualBaseChangeEquiv,
    AlgEquiv.trans_apply, BialgEquiv.coe_toAlgEquiv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := map_mem_homogeneousSubmodule
      (baseChangeEvaluationEquiv (R := R) (A := S) (M := M)).symm.toLinearMap h
    rwa [← mapEquiv_apply, ← mapEquiv_symm, AlgEquiv.symm_apply_apply] at this
  · rw [mapEquiv_apply]
    exact map_mem_homogeneousSubmodule _ h

/-- The inverse of `dualBaseChangeEquiv` preserves and reflects homogeneous degree as well. -/
-- Compare degrees before `Submodule.baseChange_pow` expands the source piece.
@[simp↓]
theorem dualBaseChangeEquiv_symm_mem_baseChange_iff {n : ℕ}
    {x : SymmetricAlgebra S (Dual S (S ⊗[R] M))} :
    (dualBaseChangeEquiv R M S).symm x ∈ (homogeneousSubmodule R (Dual R M) n).baseChange S ↔
      x ∈ homogeneousSubmodule S (Dual S (S ⊗[R] M)) n := by
  rw [← dualBaseChangeEquiv_mem_homogeneousSubmodule_iff, AlgEquiv.apply_symm_apply]

end Dual

end SymmetricAlgebra

namespace TauCeti.SymmetricAlgebra

variable {R M N : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- **Integrality over the image of a subalgebra is preserved by scalar extension.** Let
`f : M → N` be linear, and suppose that `Sym(N)` is integral over the image of a subalgebra `J` of
`Sym(M)`. If a subalgebra `J'` of `Sym(S ⊗ M)` contains the elements `1 ⊗ p` with `p ∈ J`, then
`Sym(S ⊗ N)` is integral over the image of `J'`. -/
theorem isIntegral_map_baseChange (f : M →ₗ[R] N) {J : Subalgebra R (SymmetricAlgebra R M)}
    {J' : Subalgebra S (SymmetricAlgebra S (S ⊗[R] M))}
    (hJ : ∀ p ∈ J, scalarTensorBialgEquiv (k := R) (K := S) (1 ⊗ₜ[R] p) ∈ J')
    [Algebra.IsIntegral (J.map (map R f)) (SymmetricAlgebra R N)] :
    Algebra.IsIntegral (J'.map (map S (f.baseChange S))) (SymmetricAlgebra S (S ⊗[R] N)) := by
  let ψ : SymmetricAlgebra R N →+* SymmetricAlgebra S (S ⊗[R] N) :=
    ((scalarTensorBialgEquiv (k := R) (K := S) (M := N)).toAlgEquiv : _ →+* _).comp
      (Algebra.TensorProduct.includeRight : _ →ₐ[R] S ⊗[R] SymmetricAlgebra R N).toRingHom
  have hψ (q) : ψ q = scalarTensorBialgEquiv (k := R) (K := S) (1 ⊗ₜ[R] q) := by
    simp [ψ]
  let φ : J.map (map R f) →+* J'.map (map S (f.baseChange S)) :=
    (ψ.comp (J.map (map R f)).val.toRingHom).codRestrict _ <| by
      rintro ⟨_, p, hp, rfl⟩
      exact ⟨_, hJ p hp, by simp [hψ]⟩
  refine isIntegral_of_span_eq_top _ (s := Set.range (TensorProduct.mk R S N 1)) ?_ ?_
  · rw [← Submodule.baseChange_top (R := R), Submodule.baseChange_eq_span, Submodule.map_top,
      LinearMap.coe_range]
  · rintro _ ⟨n, rfl⟩
    have h := IsIntegral.map_of_comp_eq φ ψ (RingHom.ext fun _ ↦ by simp [φ])
      (Algebra.IsIntegral.isIntegral (R := J.map (map R f)) (ι R N n))
    rwa [hψ, scalarTensorBialgEquiv_tmul_ι] at h

/-- **Vanishing under a family of maps, after scalar extension.** Suppose that `Sym(g) p = 0` for
every `p` in `Sym(M)` killed by all the maps `Sym(f i)`. If `S` is projective over `R`, the same
holds for the extensions of scalars of `g` and of the `f i`. -/
theorem map_baseChange_eq_zero [Module.Projective R S] {ι' : Type*} {Q : ι' → Type*}
    [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)] (f : ∀ i, M →ₗ[R] Q i) (g : M →ₗ[R] N)
    (h : ∀ p, (∀ i, map R (f i) p = 0) → map R g p = 0) {p : SymmetricAlgebra S (S ⊗[R] M)}
    (hp : ∀ i, map S ((f i).baseChange S) p = 0) : map S (g.baseChange S) p = 0 := by
  obtain ⟨z, rfl⟩ : ∃ z, scalarTensorBialgEquiv (k := R) (K := S) z = p :=
    (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).surjective p
  simp only [LinearMap.map_baseChange_scalarTensorBialgEquiv, EmbeddingLike.map_eq_zero_iff]
    at hp ⊢
  -- The kernel of the extension of `Sym(f i)` is the extension of its kernel, and so is the
  -- intersection of all of these.
  have hle : ⨅ i, LinearMap.ker (map R (f i)).toLinearMap ≤ LinearMap.ker (map R g).toLinearMap :=
    fun p hp ↦ h p fun i ↦ (Submodule.mem_iInf _).1 hp i
  have hle' := Submodule.baseChange_mono (A := S) hle
  simp only [Submodule.baseChange_iInf_of_projective, ← LinearMap.ker_baseChange_of_flat] at hle'
  exact hle' ((Submodule.mem_iInf _).2 hp)

end TauCeti.SymmetricAlgebra
