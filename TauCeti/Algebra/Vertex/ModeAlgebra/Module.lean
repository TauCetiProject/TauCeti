/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.ModeAlgebra.Basic
public import TauCeti.Algebra.Vertex.Module.Pullback
public import TauCeti.Topology.Algebra.Module.End.FiniteTopology
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Weak modules as smooth modules over the completed mode algebra

Let `A` be a formal vertex algebra over `R` and `M` an `R`-module. Give `Module.End R M` the finite
topology, in which a family of endomorphisms converges if it is eventually constant at every element
of `M`. This file shows that the structures of a weak `A`-module on `M` are the same as the mode
families of `A` with values in `Module.End R M`, and hence the same as the continuous homomorphisms
from the completed mode algebra `A.ModeAlgebra` to `Module.End R M`. These are the *smooth* actions
of the completed mode algebra on `M`: those for which the annihilator of every element of `M` is
open (`Module.End.continuous_finiteTopology_iff`).

## Main definitions

* `TauCeti.FormalVertexAxioms.weakModuleEquivModeFamily`: weak modules are mode families of
  endomorphisms.
* `TauCeti.FormalVertexAxioms.ModeAlgebra.weakModuleEquiv`: weak modules are smooth modules over the
  completed mode algebra.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.ofModeAlgebra`: the morphism of weak modules given by a
  linear map which commutes with the actions of the completed mode algebra.

## Main results

* `TauCeti.FormalVertexAxioms.ModeAlgebra.isOpen_weakModuleEquiv_apply_eq_zero`: the action of
  the completed mode algebra on a weak module is smooth.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.map_weakModuleEquiv_apply`: morphisms of weak modules
  commute with the actions of the completed mode algebra.
* `TauCeti.FormalVertexAxioms.ModeAlgebra.weakModuleEquiv_pullback`: compatibility with morphisms of
  vertex algebras.

## References

* E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., Mathematical Surveys
  and Monographs 88 (2004), Chapters 4 and 5.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), Section 3.2.
-/

public section

noncomputable section

open Filter Topology
open scoped VertexOperator FiniteTopology

namespace TauCeti.FormalVertexAxioms

variable {R V W M N : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}

/-! ### Mode families of endomorphisms -/

/-- The Borcherds identity for the modes of a family of fields on `M`, as the convergence of a
series of endomorphisms, is the Jacobi identity of a weak module. -/
private theorem hasSum_iff_jacobi (F : V →ₗ[R] VertexOperator R M) (a b : V) (m n r : ℤ) :
    HasSum (fun i : ℕ ↦ ((-1 : ℤ) ^ i * Ring.choose n i) •
        ((F a)[[m + n - i]] * (F b)[[r + i]] -
          (n.negOnePow : ℤ) • ((F b)[[n + r - i]] * (F a)[[m + i]])))
      (∑ᶠ i : ℕ, Ring.choose m i • (F (((A.field a)[[n + i]]) b))[[m + r - i]]) ↔
    ∀ x, (∑ᶠ i : ℕ, Ring.choose m i • ((F (((A.field a)[[n + i]]) b))[[m + r - i]]) x) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((F a)[[m + n - i]]) (((F b)[[r + i]]) x) -
          (n.negOnePow : ℤ) • ((F b)[[n + r - i]]) (((F a)[[m + i]]) x)) := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_add_apply_eq_zero b n
  have h := hasFiniteSupport_of_forall_eq_zero
    (f := fun i : ℕ ↦ Ring.choose m i • (F (((A.field a)[[n + i]]) b))[[m + r - i]]) N
    fun i hi ↦ by simp [hN i hi]
  rw [Module.End.hasSum_finiteTopology_iff_finsum fun x ↦
    VertexOperator.hasFiniteSupport_jacobi_rhs F a b x m n r]
  refine forall_congr' fun x ↦ ?_
  have hx := map_finsum (LinearMap.applyₗ x : Module.End R M →ₗ[R] M) h
  simp only [LinearMap.applyₗ_apply_apply, LinearMap.smul_apply] at hx
  simp only [hx, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  exact eq_comm

/-- The modes of a weak module, as a mode family of endomorphisms. -/
private def modeFamilyOfWeakModule (E : A.WeakModule M) : A.ModeFamily (Module.End R M) where
  mode n :=
    { toFun a := (E.field a)[[n]]
      map_add' := by simp
      map_smul' := by simp }
  mode_vacuum n := by simp
  tendsto_mode_atTop a := Module.End.tendsto_finiteTopology_iff.2 fun x ↦ by
    obtain ⟨K, hK⟩ := (E.field a).exists_forall_ncoeff_apply_eq_zero x
    filter_upwards [eventually_ge_atTop (K : ℤ)] with n hn
    simpa using hK n hn
  hasSum_borcherds a b m n r :=
    (hasSum_iff_jacobi E.field a b m n r).2 fun x ↦ E.jacobi a b x m n r

private theorem modeFamilyOfWeakModule_mode (E : A.WeakModule M) (n : ℤ) (a : V) :
    (modeFamilyOfWeakModule E).mode n a = (E.field a)[[n]] :=
  rfl

/-- The fields whose modes are the members of a mode family of endomorphisms. -/
private def fieldOfModeFamily (Y : A.ModeFamily (Module.End R M)) : V →ₗ[R] VertexOperator R M where
  toFun a := .of_coeff (fun k ↦ Y.mode (-k - 1) a) fun x ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (Module.End.tendsto_finiteTopology_iff.1 (Y.tendsto_mode_atTop a) x)
    refine ⟨-K - 1, fun k hk ↦ le_of_not_gt fun h ↦ hk ?_⟩
    simpa using hK (-k - 1) (by omega)
  map_add' a b := VertexOperator.ext_ncoeff fun n ↦ by simp
  map_smul' r a := VertexOperator.ext_ncoeff fun n ↦ by simp

private theorem ncoeff_fieldOfModeFamily (Y : A.ModeFamily (Module.End R M)) (a : V) (n : ℤ) :
    (fieldOfModeFamily Y a)[[n]] = Y.mode n a := by
  simp [fieldOfModeFamily]

/-- **Weak modules are mode families of endomorphisms.** The structures of a weak `A`-module on an
`R`-module `M` are the mode families of `A` with values in `Module.End R M` with the finite
topology. -/
def weakModuleEquivModeFamily : A.WeakModule M ≃ A.ModeFamily (Module.End R M) where
  toFun := modeFamilyOfWeakModule
  invFun Y :=
    { field := fieldOfModeFamily Y
      field_vacuum := VertexOperator.ext_ncoeff fun n ↦ by simp [ncoeff_fieldOfModeFamily]
      jacobi a b x m n r := by
        refine (hasSum_iff_jacobi (fieldOfModeFamily Y) a b m n r).1 ?_ x
        simpa only [ncoeff_fieldOfModeFamily] using Y.hasSum_borcherds a b m n r }
  left_inv E := WeakModule.ext_ncoeff fun a n x ↦ by
    rw [ncoeff_fieldOfModeFamily, modeFamilyOfWeakModule_mode]
  right_inv Y := by
    ext n a : 3
    rw [modeFamilyOfWeakModule_mode, ncoeff_fieldOfModeFamily]

@[simp]
theorem weakModuleEquivModeFamily_mode (E : A.WeakModule M) (n : ℤ) (a : V) :
    (weakModuleEquivModeFamily E).mode n a = (E.field a)[[n]] :=
  -- By construction `weakModuleEquivModeFamily E` is `modeFamilyOfWeakModule E`.
  modeFamilyOfWeakModule_mode E n a

@[simp]
theorem ncoeff_field_weakModuleEquivModeFamily_symm (Y : A.ModeFamily (Module.End R M)) (a : V)
    (n : ℤ) : ((weakModuleEquivModeFamily.symm Y).field a)[[n]] = Y.mode n a :=
  -- By construction the field of the weak module on the left is `fieldOfModeFamily Y`.
  ncoeff_fieldOfModeFamily Y a n

/-- Restriction of weak modules along a morphism of vertex algebras is restriction of mode
families. -/
theorem weakModuleEquivModeFamily_pullback (E : B.WeakModule M) (f : A.Hom B) :
    weakModuleEquivModeFamily (E.pullback f) = (weakModuleEquivModeFamily E).comp f := by
  ext n a : 3
  simp

/-! ### Smooth modules over the completed mode algebra -/

namespace ModeAlgebra

/-- **Weak modules are smooth modules over the completed mode algebra.** The structures of a weak
`A`-module on an `R`-module `M` are the actions of the completed mode algebra of `A` on `M` which
are continuous for the finite topology on `Module.End R M`. By
`Module.End.continuous_finiteTopology_iff` the continuous actions are those for which every element
of `M` has an open annihilator. -/
def weakModuleEquiv : A.WeakModule M ≃ (A.ModeAlgebra →A[R] Module.End R M) :=
  weakModuleEquivModeFamily.trans lift

/-- The mode `a[n]` in the completed mode algebra acts on a weak module by the `n`-th mode of the
field of `a`. -/
@[simp]
theorem weakModuleEquiv_mode (E : A.WeakModule M) (n : ℤ) (a : V) :
    weakModuleEquiv E ((modes A).mode n a) = (E.field a)[[n]] := by
  simp [weakModuleEquiv]

/-- The `n`-th mode of the field of `a` on the weak module of a smooth action of the completed mode
algebra is the action of `a[n]`. -/
@[simp]
theorem ncoeff_field_weakModuleEquiv_symm (ρ : A.ModeAlgebra →A[R] Module.End R M) (a : V) (n : ℤ) :
    ((weakModuleEquiv.symm ρ).field a)[[n]] = ρ ((modes A).mode n a) := by
  simp [weakModuleEquiv]

/-- The action of the completed mode algebra on a weak module is smooth: the annihilator of every
element of the module is open. -/
theorem isOpen_weakModuleEquiv_apply_eq_zero (E : A.WeakModule M) (x : M) :
    IsOpen {s | weakModuleEquiv E s x = 0} :=
  (Module.End.continuous_finiteTopology_iff _).1 (weakModuleEquiv E).continuous x

/-- Restriction of a weak module along a morphism `f` of vertex algebras corresponds to the
restriction of the action along the homomorphism of completed mode algebras induced by `f`. -/
theorem weakModuleEquiv_pullback (E : B.WeakModule M) (f : A.Hom B) :
    weakModuleEquiv (E.pullback f) = (weakModuleEquiv E).comp (map f) := by
  ext n a : 2
  simp

end ModeAlgebra

namespace WeakModule.Hom

variable {E : A.WeakModule M} {F : A.WeakModule N}

/-- A morphism of weak modules commutes with the actions of the completed mode algebra. -/
@[simp]
theorem map_weakModuleEquiv_apply (f : Hom E F) (s : A.ModeAlgebra) (x : M) :
    f (ModeAlgebra.weakModuleEquiv E s x) = ModeAlgebra.weakModuleEquiv F s (f x) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  let _ : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  induction s using ModeAlgebra.dense_adjoin_range_mode.induction generalizing x with
  | mem s hs =>
    induction hs using Algebra.adjoin_induction generalizing x with
    | mem s hs =>
      obtain ⟨p, rfl⟩ := hs
      simp
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add s t _ _ hs ht => simp [hs, ht]
    | mul s t _ _ hs ht => simp [hs, ht]
  | isClosed =>
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      (continuous_of_discreteTopology.comp <|
        (Module.End.continuous_finiteTopology_apply x).comp
          (ModeAlgebra.weakModuleEquiv E).continuous)
      ((Module.End.continuous_finiteTopology_apply (f x)).comp
        (ModeAlgebra.weakModuleEquiv F).continuous)

/-- A linear map between weak modules which commutes with the actions of the completed mode algebra,
as a morphism of weak modules. -/
def ofModeAlgebra (f : M →ₗ[R] N)
    (h : ∀ s x, f (ModeAlgebra.weakModuleEquiv E s x) = ModeAlgebra.weakModuleEquiv F s (f x)) :
    Hom E F where
  toLinearMap := f
  map_ncoeff_field_apply' a n x := by simpa using h ((ModeAlgebra.modes A).mode n a) x

@[simp]
theorem toLinearMap_ofModeAlgebra (f : M →ₗ[R] N)
    (h : ∀ s x, f (ModeAlgebra.weakModuleEquiv E s x) = ModeAlgebra.weakModuleEquiv F s (f x)) :
    (ofModeAlgebra f h).toLinearMap = f :=
  (rfl)

@[simp]
theorem coe_ofModeAlgebra (f : M →ₗ[R] N)
    (h : ∀ s x, f (ModeAlgebra.weakModuleEquiv E s x) = ModeAlgebra.weakModuleEquiv F s (f x)) :
    ⇑(ofModeAlgebra f h) = f :=
  (rfl)

end WeakModule.Hom

end TauCeti.FormalVertexAxioms
