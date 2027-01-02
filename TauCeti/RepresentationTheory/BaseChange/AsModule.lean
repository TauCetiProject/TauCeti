/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# The action of the group algebra under base change

Let `ρ` be a representation of a monoid `G` on an `R`-module `V`, and let `A` be a commutative
`R`-algebra. The module `ρ.asModule` over the group algebra `R[G]` has two extensions of scalars:
the action of `A ⊗[R] R[G]` on `A ⊗[R] ρ.asModule` (`TauCeti.CentralBaseChange.lsmul`), and the
action of `A[G]` on `A ⊗[R] V` through `ρ.baseChange A`. They correspond under the identifications
`A ⊗[R] R[G] ≃ A[G]` and `ρ.asModule ≃ V`. This file records this comparison, and its consequences
for generalized eigenspaces and for the Noetherian property.

It also records that, if an `R`-algebra `E` acts on `V` by operators commuting with `ρ`, then the
action of `A ⊗[R] E` on `A ⊗[R] V` commutes with `ρ.baseChange A`.

## Main results

* `Representation.baseChange_asModuleEquiv_lsmul`: the extension of the action of `a : R[G]` on
  `ρ.asModule` corresponds to the extension of its action on `V`.
* `Representation.baseChange_asModuleEquiv_centralBaseChange_lsmul`: the action of `A ⊗[R] R[G]` on
  `A ⊗[R] ρ.asModule` corresponds to the action of `A[G]` on `A ⊗[R] V`.
* `Representation.centralBaseChange_lsmul_baseChange_apply`: the action of `A ⊗[R] E` on `A ⊗[R] V`
  commutes with `ρ.baseChange A g`, if the action of `E` on `V` commutes with `ρ g`.
* `Representation.map_genEigenspace_baseChange_lsmul`,
  `Representation.map_biInf_genEigenspace_baseChange_lsmul_of`: under the same identification, the
  generalized eigenspaces of the two actions correspond, and so do the joint ones of a set of
  elements of `G`.
* `Representation.map_lid_biInf_genEigenspace_baseChange`: for `A = R`, the joint generalized
  eigenspaces of a set of elements of `G` on `R ⊗[R] V` correspond to those on `V`.
* `Representation.isNoetherian_asModule_baseChange_iff`: `A ⊗[R] V` is Noetherian over `A[G]`
  exactly when it is Noetherian over `A ⊗[R] R[G]`.
-/

public section

open TensorProduct

namespace Representation

variable {R A G V : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Monoid G]
  [AddCommMonoid V] [Module R V]

/-- The extension of scalars of the action of `a : R[G]` on `ρ.asModule` corresponds, under the
identification of `ρ.asModule` with `V`, to the extension of its action on `V`. -/
theorem baseChange_asModuleEquiv_lsmul (ρ : Representation R G V) (a : MonoidAlgebra R G)
    (x : A ⊗[R] ρ.asModule) :
    ρ.asModuleEquiv.baseChange R A _ _
        ((Algebra.lsmul R R ρ.asModule a).baseChange A x) =
      (ρ.asAlgebraHom a).baseChange A (ρ.asModuleEquiv.baseChange R A _ _ x) := by
  have h : ρ.asModuleEquiv.toLinearMap ∘ₗ Algebra.lsmul R R ρ.asModule a =
      ρ.asAlgebraHom a ∘ₗ ρ.asModuleEquiv.toLinearMap :=
    LinearMap.ext fun v ↦ ρ.asModuleEquiv_map_smul a v
  have h' := congrArg (LinearMap.baseChange A) h
  simp only [LinearMap.baseChange_comp, ← LinearEquiv.coe_baseChange] at h'
  exact LinearMap.congr_fun h' x

/-- Under the identifications of `A ⊗[R] R[G]` with `A[G]` and of `ρ.asModule` with `V`, the action
of `A ⊗[R] R[G]` on `A ⊗[R] ρ.asModule` corresponds to the action of `A[G]` on `A ⊗[R] V`. -/
theorem baseChange_asModuleEquiv_centralBaseChange_lsmul (ρ : Representation R G V)
    (t : A ⊗[R] MonoidAlgebra R G) (x : A ⊗[R] ρ.asModule) :
    ρ.asModuleEquiv.baseChange R A _ _
        (TauCeti.CentralBaseChange.lsmul R A (MonoidAlgebra R G) ρ.asModule t x) =
      (ρ.baseChange A).asAlgebraHom (MonoidAlgebra.tensorCommAlgEquivL R A G t)
        (ρ.asModuleEquiv.baseChange R A _ _ x) := by
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [TauCeti.CentralBaseChange.lsmul_tmul, LinearMap.smul_apply, map_smul,
      baseChange_asModuleEquiv_lsmul, MonoidAlgebra.tensorCommAlgEquivL_tmul,
      asAlgebraHom_baseChange_mapAlgHom]
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]

/-- If an `R`-algebra `E` acts on `V` by operators commuting with `ρ g`, for instance by
intertwining endomorphisms of `ρ`, then the action of `A ⊗[R] E` on `A ⊗[R] V` commutes with
`ρ.baseChange A g`. -/
theorem centralBaseChange_lsmul_baseChange_apply {E : Type*} [Semiring E] [Algebra R E] [Module E V]
    [IsScalarTower R E V] (ρ : Representation R G V) {g : G}
    (h : ∀ (e : E) (v : V), ρ g (e • v) = e • ρ g v) (t : A ⊗[R] E) (x : A ⊗[R] V) :
    TauCeti.CentralBaseChange.lsmul R A E V t (ρ.baseChange A g x) =
      ρ.baseChange A g (TauCeti.CentralBaseChange.lsmul R A E V t x) := by
  let _ : Module (A ⊗[R] E) (A ⊗[R] V) := TauCeti.CentralBaseChange.module R A E V
  -- `ρ g` is `E`-linear, so its scalar extension is `A ⊗[R] E`-linear.
  let u : V →ₗ[E] V := { ρ g with map_smul' := h }
  have hu' : u.restrictScalars R = ρ g := LinearMap.ext fun _ ↦ rfl
  have hu (y : A ⊗[R] V) : TauCeti.CentralBaseChange.map A u y = ρ.baseChange A g y := by
    rw [baseChange_apply, LinearMap.baseChange_eq_lTensor, TauCeti.CentralBaseChange.coe_map, hu']
  rw [← TauCeti.CentralBaseChange.smul_def, ← TauCeti.CentralBaseChange.smul_def, ← hu, ← hu,
    map_smul]

/-- Under the identification of `ρ.asModule` with `V`, the generalized eigenspaces of the extension
of scalars of the action of `a : R[G]` on `ρ.asModule` correspond to those of the extension of its
action on `V`. -/
theorem map_genEigenspace_baseChange_lsmul {A : Type*} [CommRing A] [Algebra R A]
    (ρ : Representation R G V) (a : MonoidAlgebra R G) (μ : A) (k : ℕ∞) :
    (Module.End.genEigenspace ((Algebra.lsmul R R ρ.asModule a).baseChange A) μ k).map
        (ρ.asModuleEquiv.baseChange R A _ _).toLinearMap =
      Module.End.genEigenspace ((ρ.asAlgebraHom a).baseChange A) μ k := by
  rw [TauCeti.map_genEigenspace_eq_of_intertwine (LinearEquiv.injective _)
    (ρ.baseChange_asModuleEquiv_lsmul a), LinearEquiv.range, top_inf_eq]

/-- Under the identification of `ρ.asModule` with `V`, the joint generalized eigenspace of the basis
elements of `R[G]` indexed by a set `s`, for the eigenvalues `μ g`, corresponds to that of the
operators `ρ.baseChange A g` for `g ∈ s`. -/
theorem map_biInf_genEigenspace_baseChange_lsmul_of {A : Type*} [CommRing A] [Algebra R A]
    (ρ : Representation R G V) (μ : G → A) (s : Set G) (k : ℕ∞) :
    (⨅ g ∈ s, Module.End.genEigenspace
      ((Algebra.lsmul R R ρ.asModule (MonoidAlgebra.of R G g)).baseChange A) (μ g) k).map
        (ρ.asModuleEquiv.baseChange R A _ _).toLinearMap =
      ⨅ g ∈ s, Module.End.genEigenspace (ρ.baseChange A g) (μ g) k := by
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.comap_iInf]
  simp only [← Submodule.map_equiv_eq_comap_symm, map_genEigenspace_baseChange_lsmul,
    asAlgebraHom_of, baseChange_apply]

/-- Under the identification `R ⊗[R] V ≃ V`, a joint generalized eigenspace of the operators
`ρ.baseChange R g`, for `g` in a set `s`, corresponds to that of the operators `ρ g`. -/
theorem map_lid_biInf_genEigenspace_baseChange {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (ρ : Representation R G V) (μ : G → R) (s : Set G) (k : ℕ∞) :
    (⨅ g ∈ s, Module.End.genEigenspace (ρ.baseChange R g) (μ g) k).map
        (_root_.TensorProduct.lid R V).toLinearMap =
      ⨅ g ∈ s, Module.End.genEigenspace (ρ g) (μ g) k := by
  have h (g : G) (x : R ⊗[R] V) :
      _root_.TensorProduct.lid R V (ρ.baseChange R g x) = ρ g (_root_.TensorProduct.lid R V x) := by
    rw [baseChange_apply, LinearMap.baseChange_eq_lTensor, LinearMap.lid_lTensor_apply]
  have h' (g : G) := TauCeti.map_genEigenspace_eq_of_intertwine (LinearEquiv.injective _) (h g)
    (μ g) k
  simp only [LinearEquiv.range, top_inf_eq, Submodule.map_equiv_eq_comap_symm] at h'
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.comap_iInf, h']

attribute [local instance low] TauCeti.CentralBaseChange.module in
/-- The base change `A ⊗[R] V` is Noetherian over the monoid algebra `A[G]` exactly when it is
Noetherian over `A ⊗[R] R[G]`. -/
theorem isNoetherian_asModule_baseChange_iff (ρ : Representation R G V) :
    IsNoetherian (MonoidAlgebra A G) (ρ.baseChange A).asModule ↔
      IsNoetherian (A ⊗[R] MonoidAlgebra R G) (A ⊗[R] ρ.asModule) := by
  -- The identification of the two modules is semilinear along `A ⊗[R] R[G] ≃ A[G]`.
  let σ := MonoidAlgebra.tensorCommAlgEquivL R A G
  let e : A ⊗[R] ρ.asModule ≃ₗ[A] (ρ.baseChange A).asModule :=
    ρ.asModuleEquiv.baseChange R A _ _ ≪≫ₗ (ρ.baseChange A).asModuleEquiv.symm
  have he (t : A ⊗[R] MonoidAlgebra R G) (x : A ⊗[R] ρ.asModule) : e (t • x) = σ t • e x := by
    apply (ρ.baseChange A).asModuleEquiv.injective
    simp only [σ, e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      TauCeti.CentralBaseChange.smul_def, asModuleEquiv_map_smul,
      baseChange_asModuleEquiv_centralBaseChange_lsmul]
  have : RingHomSurjective (σ : A ⊗[R] MonoidAlgebra R G →+* MonoidAlgebra A G) := ⟨σ.surjective⟩
  exact (LinearMap.isNoetherian_iff_of_bijective
    (σ := (σ : A ⊗[R] MonoidAlgebra R G →+* MonoidAlgebra A G))
    { toFun := e, map_add' := map_add e, map_smul' := he } e.bijective).symm

end Representation
