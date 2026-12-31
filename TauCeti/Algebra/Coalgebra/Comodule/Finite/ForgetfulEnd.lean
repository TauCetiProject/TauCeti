/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Annihilator
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
public import TauCeti.Algebra.Coalgebra.Subcomodule.DirectedUnion

/-!
# Ordinary endomorphisms of the finite-comodule fibre functor

For a coalgebra over a field, the convolution algebra of all linear functionals is the
algebra of natural endomorphisms of the ordinary underlying-module functor on finite
comodules. The source carrier universe includes the finite regular subcomodules of the
coalgebra. No finite-dimensionality of the ambient coalgebra is assumed.

The inverse applies a component on a finite regular subcomodule and then the counit.
Naturality under inclusions makes these local functionals compatible; the existing
finite-subcomodule lift glues them. Naturality under matrix-coefficient morphisms proves
the other inverse law. The component kernel is the coefficient annihilator.

The counit extraction and gluing adapt `TauCeti.Tannaka.localFunctional`,
`TauCeti.Tannaka.localFunctional_eq_comp_inclusion`, `TauCeti.Tannaka.globalFunctional`, and
`TauCeti.Tannaka.existsUnique_algHom_projectiveComponent_eq_endOfPoint`. Here the components are
ordinary natural endomorphisms, without scalar extension or tensor compatibility.
Recovery and its left inverse work over a commutative ring when the coalgebra is
projective. Only the opposite inverse and algebra equivalence use a field.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories* (2015),
  §1.10, equation (1.9) and Theorem 1.10.1, printed p. 14.

Development aided by Muse Spark, Codex, and Claude.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.FGComoduleCat

universe u v w

local instance {k : Type u} [CommSemiring k]
    {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (N : Subcomodule k C C) [Module.Finite k N.toSubmodule] :
    Module.Finite k N := Module.Finite.equiv N.toSubmoduleEquiv.symm

section CommRing

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- Convolution acts naturally on the ordinary finite-comodule fibre functor.
Multiplication applies the right factor first, as in the existing convolution action. -/
noncomputable def moduleFiberFunctorEndAlgHom :
    WithConv (Module.Dual k C) →ₐ[k] End (moduleFiberFunctor.{u, v, w} k C) where
  toFun f := End.of
    { app := fun M => ModuleCat.ofHom (X := M) (Y := M) (Comodule.convolutionAction (M := M) f)
      naturality := fun M N q => by
        ext m
        exact (Comodule.Hom.map_convolutionAction q.hom f m).symm }
  map_zero' := by
    ext M m
    exact LinearMap.congr_fun (map_zero (Comodule.convolutionAction (M := M))) m
  map_add' f g := by
    ext M m
    exact LinearMap.congr_fun (map_add (Comodule.convolutionAction (M := M)) f g) m
  map_one' := by
    ext M m
    exact LinearMap.congr_fun (map_one (Comodule.convolutionAction (M := M))) m
  map_mul' f g := by
    ext M m
    exact LinearMap.congr_fun (map_mul (Comodule.convolutionAction (M := M)) f g) m
  commutes' r := by
    ext M m
    exact LinearMap.congr_fun ((Comodule.convolutionAction (M := M)).commutes r) m

/-- The component of the natural convolution action is the existing linear action. -/
@[simp]
theorem _root_.WithConv.moduleFiberFunctorEndAlgHom_app (f : WithConv (Module.Dual k C))
    (M : FGComoduleCat.{u, v, w} k C) :
    (moduleFiberFunctorEndAlgHom f).asHom.app M =
      ModuleCat.ofHom (X := M) (Y := M) (Comodule.convolutionAction (M := M) f) :=
  (rfl)

end CommRing

section Kernel

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A component of the natural convolution action vanishes exactly on the coefficient
annihilator, provided the tested comodule is projective over the base ring. -/
theorem _root_.WithConv.moduleFiberFunctorEndAlgHom_app_eq_zero_iff
    (f : WithConv (Module.Dual k C))
    (M : FGComoduleCat.{u, v, w} k C) [Module.Projective k M] :
    (moduleFiberFunctorEndAlgHom f).asHom.app M = 0 ↔
      ∀ c ∈ Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := M),
        f.ofConv c = 0 := by
  erw [f.moduleFiberFunctorEndAlgHom_app M]
  constructor
  · intro h
    apply Comodule.convolutionAction_eq_zero_iff.mp
    have h' := congrArg ModuleCat.Hom.hom h
    erw [ModuleCat.hom_ofHom, ModuleCat.hom_zero] at h'
    exact h'
  · intro h
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_ofHom, ModuleCat.hom_zero]
    exact Comodule.convolutionAction_eq_zero_iff.mpr h

end Kernel

section ProjectiveCoalgebra

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [Module.Projective k C]

-- The fibre functor forgets only the categorical wrappers; this lemma records
-- its action on elements so pointwise naturality never unfolds those wrappers.
omit [Module.Projective k C] in
private theorem moduleFiberFunctor_map_ofHom_apply
    {M N : Type v} [AddCommGroup M] [Module k M] [Comodule k C M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Comodule k C N] [Module.Finite k N]
    (q : Comodule.Hom k C M N) (m : M) :
    ((moduleFiberFunctor k C).map (ofHom q)) m = q m :=
  (rfl)

omit [Module.Projective k C] in
private theorem end_naturality_apply
    (η : End (moduleFiberFunctor.{u, v, v} k C))
    {M N : Type v} [AddCommGroup M] [Module k M] [Comodule k C M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Comodule k C N] [Module.Finite k N]
    (q : Comodule.Hom k C M N) (m : M) :
    (η.asHom.app (of (R := k) (C := C) N)).hom (q m) =
      q ((η.asHom.app (of (R := k) (C := C) M)).hom m) := by
  have h := η.asHom.naturality_apply (ofHom q) m
  -- Concrete-category application is the underlying ModuleCat linear map.
  change (η.asHom.app (of (R := k) (C := C) N)).hom
      (((moduleFiberFunctor k C).map (ofHom q)).hom m) =
    ((moduleFiberFunctor k C).map (ofHom q)).hom
      ((η.asHom.app (of (R := k) (C := C) M)).hom m) at h
  erw [moduleFiberFunctor_map_ofHom_apply, moduleFiberFunctor_map_ofHom_apply] at h
  exact h

private noncomputable def counitComponent
    (η : End (moduleFiberFunctor.{u, v, v} k C))
    (N : Subcomodule.finiteSubcomodules (R := k) (C := C) (M := C)) :
    N.val →ₗ[k] k := by
  let : Module.Finite k N.val := Subcomodule.mem_finiteSubcomodules.mp N.property
  exact (Coalgebra.counit ∘ₗ SMulMemClass.subtype N.val).comp
    (η.asHom.app (of (R := k) (C := C) N.val)).hom

private theorem counitComponent_inclusion
    (η : End (moduleFiberFunctor.{u, v, v} k C))
    (N Q : Subcomodule.finiteSubcomodules (R := k) (C := C) (M := C))
    (h : N.val ≤ Q.val) :
    counitComponent η N = (counitComponent η Q).comp (Submodule.inclusion h) := by
  let : Module.Finite k N.val := Subcomodule.mem_finiteSubcomodules.mp N.property
  let : Module.Finite k Q.val := Subcomodule.mem_finiteSubcomodules.mp Q.property
  ext n
  have hn := (congrArg (fun q : Q.val => Coalgebra.counit (R := k) (q : C))
    (end_naturality_apply η (Subcomodule.inclusion h) n)).symm
  erw [Subcomodule.coe_inclusion, Subcomodule.inclusion_apply] at hn
  exact hn

/-- Recover a linear functional from an ordinary natural endomorphism, by gluing its
counit evaluations on finite regular subcomodules. -/
noncomputable def _root_.CategoryTheory.End.moduleFiberFunctorEndFunctional
    (η : End (moduleFiberFunctor.{u, v, v} k C)) : Module.Dual k C :=
  Subcomodule.finiteSubcomoduleLift (counitComponent η) (counitComponent_inclusion η)

/-- The recovered functional can be evaluated in any finite regular subcomodule.
In particular the result is independent of the subcomodule chosen to contain the argument. -/
@[simp]
theorem _root_.CategoryTheory.End.moduleFiberFunctorEndFunctional_apply
    (η : End (moduleFiberFunctor.{u, v, v} k C))
    (N : Subcomodule k C C) [Module.Finite k N.toSubmodule] (n : N) :
    η.moduleFiberFunctorEndFunctional n =
      Coalgebra.counit (SMulMemClass.subtype N
        ((η.asHom.app (of (R := k) (C := C) N)).hom n)) := by
  let N' : Subcomodule.finiteSubcomodules (R := k) (C := C) (M := C) :=
    ⟨N, Subcomodule.mem_finiteSubcomodules.mpr inferInstance⟩
  exact Subcomodule.finiteSubcomoduleLift_apply _ _ N' n

private theorem functional_coefficient_target
    (η : End (moduleFiberFunctor.{u, v, v} k C))
    (M : FGComoduleCat.{u, v, v} k C) (φ : Module.Dual k M)
    (N : Subcomodule k C C) [Module.Finite k N.toSubmodule]
    (q : Comodule.Hom k C M N)
    (hq : ∀ m, (q m : C) = Comodule.matrixCoefficient (C := C) φ m) (m : M) :
    η.moduleFiberFunctorEndFunctional (Comodule.matrixCoefficient (C := C) φ m) =
      φ ((η.asHom.app M).hom m) := by
  rw [← hq m, η.moduleFiberFunctorEndFunctional_apply N (q m)]
  calc
    _ = Coalgebra.counit (R := k) (q ((η.asHom.app M).hom m) : C) :=
      congrArg (fun n : N => Coalgebra.counit (R := k) (n : C))
        (end_naturality_apply η q m)
    _ = φ ((η.asHom.app M).hom m) := by
      erw [hq, ← Comodule.matrixCoefficientHom_apply]
      exact LinearMap.congr_fun (Module.Dual.counit_comp_matrixCoefficientHom (C := C) φ) _

/-- Naturality under coefficient morphisms identifies the recovered functional on every
matrix coefficient with the corresponding component evaluated by the vector functional. -/
@[simp]
theorem _root_.CategoryTheory.End.moduleFiberFunctorEndFunctional_matrixCoefficient
    (η : End (moduleFiberFunctor.{u, v, v} k C))
    (M : FGComoduleCat.{u, v, v} k C) (φ : Module.Dual k M) (m : M) :
    η.moduleFiberFunctorEndFunctional (Comodule.matrixCoefficient (C := C) φ m) =
      φ ((η.asHom.app M).hom m) := by
  classical
  by_cases h : Module.Free k M
  · let : Module.Free k M := h
    exact functional_coefficient_target η M φ
      (Comodule.matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toRegularSubcomodule
      (Comodule.matrixCoefficientSubcoalgebraHom (C := C) φ)
      (fun n => by rw [Comodule.matrixCoefficientSubcoalgebraHom_apply_coe,
        Comodule.matrixCoefficientHom_apply]) m
  · -- The existing coefficient-subcoalgebra API requires a free module. A finite
    -- image supplies the same naturality target for finite modules over general rings.
    let q := Comodule.matrixCoefficientHom (C := C) φ
    let N := q.range
    let : Module.Finite k N.toSubmodule := Module.Finite.equiv N.toSubmoduleEquiv
    exact functional_coefficient_target η M φ N (q.codRestrict N q.mem_range_self)
      (fun n => by rw [Comodule.Hom.codRestrict_apply, Comodule.matrixCoefficientHom_apply]) m

/-- Recovering the functional of its convolution action is the identity. -/
@[simp]
theorem _root_.WithConv.moduleFiberFunctorEndFunctional_algHom
    (f : WithConv (Module.Dual k C)) :
    (moduleFiberFunctorEndAlgHom f).moduleFiberFunctorEndFunctional = f.ofConv := by
  ext c
  obtain ⟨M, φ, m, rfl⟩ := exists_matrixCoefficient_eq (K := k) c
  -- The component carrier is the underlying module of the bundled comodule.
  erw [CategoryTheory.End.moduleFiberFunctorEndFunctional_matrixCoefficient,
    f.moduleFiberFunctorEndAlgHom_app, ModuleCat.hom_ofHom]
  erw [Comodule.convolutionAction_apply (M := M),
    ← Comodule.coactComponent_apply (M := M)]
  exact (LinearMap.apply_matrixCoefficient f.ofConv φ m).symm

end ProjectiveCoalgebra

section Field

variable {k : Type u} [Field k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The convolution action of the recovered functional is the original natural family. -/
@[simp]
theorem _root_.CategoryTheory.End.moduleFiberFunctorEndAlgHom_functional
    (η : End (moduleFiberFunctor.{u, v, v} k C)) :
    moduleFiberFunctorEndAlgHom (toConv (η.moduleFiberFunctorEndFunctional)) = η := by
  ext M m
  -- The fibre functor retains the underlying module; evaluation separates it.
  erw [WithConv.moduleFiberFunctorEndAlgHom_app]
  apply (Module.Free.chooseBasis k M).eval_injective
  ext φ
  erw [Comodule.convolutionAction_apply (M := M),
    ← Comodule.coactComponent_apply (M := M), ofConv_toConv,
    ← LinearMap.apply_matrixCoefficient]
  exact η.moduleFiberFunctorEndFunctional_matrixCoefficient M φ m

/-- The convolution dual of an arbitrary coalgebra over a field is the algebra of ordinary
natural endomorphisms of its finite-comodule underlying-module functor. -/
noncomputable def moduleFiberFunctorEndAlgEquiv :
    WithConv (Module.Dual k C) ≃ₐ[k] End (moduleFiberFunctor.{u, v, v} k C) :=
  AlgEquiv.ofBijective moduleFiberFunctorEndAlgHom
    ⟨fun f g h => by
        have hf := congrArg CategoryTheory.End.moduleFiberFunctorEndFunctional h
        simpa only [WithConv.moduleFiberFunctorEndFunctional_algHom] using
          congrArg WithConv.toConv hf,
      fun η => ⟨toConv (η.moduleFiberFunctorEndFunctional),
        η.moduleFiberFunctorEndAlgHom_functional⟩⟩

/-- The forward map of the algebra equivalence is the natural convolution action. -/
@[simp]
theorem _root_.WithConv.moduleFiberFunctorEndAlgEquiv_apply
    (f : WithConv (Module.Dual k C)) :
    moduleFiberFunctorEndAlgEquiv f = moduleFiberFunctorEndAlgHom f :=
  (rfl)

/-- The equivalence acts at each finite comodule by the existing convolution action. -/
-- The forward identification and the algebra-hom component lemma already simplify this.
theorem _root_.WithConv.moduleFiberFunctorEndAlgEquiv_app (f : WithConv (Module.Dual k C))
    (M : FGComoduleCat.{u, v, v} k C) :
    (moduleFiberFunctorEndAlgEquiv f).asHom.app M =
      ModuleCat.ofHom (X := M) (Y := M) (Comodule.convolutionAction (M := M) f) :=
  f.moduleFiberFunctorEndAlgHom_app M

/-- The inverse algebra equivalence is the counit-glued functional. -/
@[simp]
theorem _root_.CategoryTheory.End.moduleFiberFunctorEndAlgEquiv_symm_apply
    (η : End (moduleFiberFunctor.{u, v, v} k C)) :
    moduleFiberFunctorEndAlgEquiv.symm η = toConv (η.moduleFiberFunctorEndFunctional) := by
  apply moduleFiberFunctorEndAlgEquiv.injective
  exact (moduleFiberFunctorEndAlgEquiv.apply_symm_apply η).trans
    (η.moduleFiberFunctorEndAlgHom_functional).symm

/-- The kernel of a component consists exactly of functionals annihilating its coefficient
submodule; this uses the existing convolution-action annihilator theorem. -/
theorem _root_.WithConv.moduleFiberFunctorEndAlgEquiv_app_eq_zero_iff
    (f : WithConv (Module.Dual k C)) (M : FGComoduleCat.{u, v, v} k C) :
    (moduleFiberFunctorEndAlgEquiv f).asHom.app M = 0 ↔
      ∀ c ∈ Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := M),
        f.ofConv c = 0 := by
  rw [f.moduleFiberFunctorEndAlgEquiv_apply]
  exact f.moduleFiberFunctorEndAlgHom_app_eq_zero_iff M

end Field

end TauCeti.FGComoduleCat
