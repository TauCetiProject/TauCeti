/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Sheaves of modules with an action of a ring

Let `M` be a sheaf of modules on a scheme `S` with an action of a ring `R`, given as a ring
homomorphism `act : R →+* End M`. For example, `R` may be the ring of integers of a number field, or
the endomorphism ring of an abelian scheme acting on its Lie algebra.

The endomorphisms `act r` are `𝒪_S`-linear, so they commute with multiplication by global functions,
and the two actions combine to one of `Γ(S, ⊤) ⊗ R`. An idempotent of this ring then cuts out a
direct summand of `M`. The action of `R` pulls back along every morphism of schemes.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorToEnd act`: the action of `Γ(S, ⊤) ⊗[ℤ] R` on `M`.
* `AlgebraicGeometry.Scheme.Modules.sectionsTensorAction act U`: the action of `Γ(S, U) ⊗[ℤ] R` on
  the sections of `M` over an open `U`, and `sectionsTensorModule act U`, the module structure.
* `AlgebraicGeometry.Scheme.Modules.sectionsTensorLinearEquiv`: the isomorphism of sections over `U`
  induced by an equivariant isomorphism, as a `Γ(S, U) ⊗[ℤ] R`-linear equivalence.
* `AlgebraicGeometry.Scheme.Modules.pullbackAction act f`: the action of `R` on `f^* M`.
* `AlgebraicGeometry.Scheme.Modules.ActsThrough act χ f`: on the image of `f : N ⟶ M`, the ring `R`
  acts through the ring homomorphism `χ : R →+* Γ(S, ⊤)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.tensorToEnd_app_apply`: the action of `Γ(S, ⊤) ⊗[ℤ] R` on `M`
  restricts to the action of `Γ(S, U) ⊗[ℤ] R` on the sections over `U`.
* `AlgebraicGeometry.Scheme.Modules.app_sectionsTensorAction_of_comm` and
  `AlgebraicGeometry.Scheme.Modules.pullbackSectionsLE_sectionsTensorAction`: equivariant morphisms
  and the pullback of sections respect the action of `Γ(S, U) ⊗[ℤ] R` on sections.
* `AlgebraicGeometry.Scheme.Modules.ActsThrough.comp_tensorToEnd`: where `R` acts through `χ`, the
  ring `Γ(S, ⊤) ⊗[ℤ] R` acts through `s ⊗ r ↦ s χ(r)`.
* `AlgebraicGeometry.Scheme.Modules.ActsThrough.pullback`: the condition is stable under pullback.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {S T : Scheme.{u}} {M : S.Modules} {R : Type*}

/-- The action of `Γ(S, ⊤) ⊗ R` on an `𝒪_S`-module carrying an action of `R`: a global function
acts by multiplication, and `R` acts through `act`. -/
def tensorToEnd [Ring R] (act : R →+* End M) : Γ(S, ⊤) ⊗[ℤ] R →+* End M :=
  letI : Algebra ℤ (End M) := Ring.toIntAlgebra _
  (Algebra.TensorProduct.lift (globalSectionsAction M).toIntAlgHom act.toIntAlgHom
    fun s r ↦ End.ext <| by
      simpa using (globalSectionsSmul_naturality (act r).asHom s).symm).toRingHom

/-- The pure tensor `s ⊗ r` acts as `r` followed by multiplication by `s`. -/
@[simp]
theorem tensorToEnd_tmul_asHom [Ring R] (act : R →+* End M) (s : Γ(S, ⊤)) (r : R) :
    (tensorToEnd act (s ⊗ₜ r)).asHom = (act r).asHom ≫ M.globalSectionsSmul s := by
  let : Algebra ℤ (End M) := Ring.toIntAlgebra _
  refine (congrArg End.asHom (Algebra.TensorProduct.lift_tmul _ _ _ s r)).trans ?_
  simp

/-! ### The action on sections over an open -/

/-- The action of `R` on the sections of `M` over an open `U`, by `Γ(S, U)`-linear maps. -/
def sectionsAction [Semiring R] (act : R →+* End M) (U : S.Opens) :
    R →+* Module.End Γ(S, U) Γ(M, U) where
  toFun r := (act r).asHom.appₗ U
  map_one' := by ext m; simp
  map_mul' r s := by ext m; simp
  map_zero' := by ext m; simp
  map_add' r s := by ext m; simp

@[simp]
theorem sectionsAction_apply [Semiring R] (act : R →+* End M) (U : S.Opens) (r : R)
    (m : Γ(M, U)) : sectionsAction act U r m = (act r).asHom.app U m :=
  Hom.appₗ_apply (act r).asHom U m

/-- The action of `Γ(S, U) ⊗[ℤ] R` on the sections over an open `U` of a sheaf of modules with an
action of `R`: a function on `U` acts by multiplication, and `R` acts through `act`. Over `U = ⊤` it
is the action of `tensorToEnd` on global sections (`tensorToEnd_app_top_apply`). -/
def sectionsTensorAction [Ring R] (act : R →+* End M) (U : S.Opens) :
    Γ(S, U) ⊗[ℤ] R →ₐ[Γ(S, U)] Module.End Γ(S, U) Γ(M, U) :=
  letI : Module R Γ(M, U) := Module.compHom _ (sectionsAction act U)
  haveI : SMulCommClass R Γ(S, U) Γ(M, U) := ⟨fun r s m ↦ (sectionsAction act U r).map_smul s m⟩
  TauCeti.tensorToModuleEnd Γ(S, U) R Γ(M, U)

/-- The pure tensor `s ⊗ r` acts on sections as `r` followed by multiplication by `s`. -/
@[simp]
theorem sectionsTensorAction_tmul_apply [Ring R] (act : R →+* End M) (U : S.Opens) (s : Γ(S, U))
    (r : R) (m : Γ(M, U)) :
    sectionsTensorAction act U (s ⊗ₜ r) m = s • (act r).asHom.app U m :=
  letI : Module R Γ(M, U) := Module.compHom _ (sectionsAction act U)
  haveI : SMulCommClass R Γ(S, U) Γ(M, U) := ⟨fun r s m ↦ (sectionsAction act U r).map_smul s m⟩
  -- The scalar action of `R` in `tensorToModuleEnd_tmul` is `sectionsAction act U` by definition.
  (TauCeti.tensorToModuleEnd_tmul s r m).trans (congrArg (s • ·) (sectionsAction_apply act U r m))

/-- An element `t` of `Γ(S, ⊤) ⊗[ℤ] R` acts on the sections over `U` through its restriction to
`Γ(S, U) ⊗[ℤ] R`. -/
theorem tensorToEnd_app_apply [Ring R] (act : R →+* End M) (U : S.Opens) (t : Γ(S, ⊤) ⊗[ℤ] R)
    (m : Γ(M, U)) :
    (tensorToEnd act t).asHom.app U m =
      sectionsTensorAction act U
        (Algebra.TensorProduct.map (S.presheaf.map U.leTop.op).hom.toIntAlgHom (.id ℤ R) t) m := by
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [tensorToEnd_tmul_asHom, Hom.comp_app, ConcreteCategory.comp_apply,
      globalSectionsSmul_app_apply, Algebra.TensorProduct.map_tmul, sectionsTensorAction_tmul_apply,
      RingHom.toIntAlgHom_apply, AlgHom.id_apply]
  | add s t hs ht =>
    rw [map_add, map_add, map_add, End.add_asHom, LinearMap.add_apply, ← hs, ← ht, Hom.add_app,
      AddCommGrpCat.hom_add_apply]

/-- On global sections, `sectionsTensorAction` is the action of `Γ(S, ⊤) ⊗[ℤ] R` on the sheaf. -/
theorem tensorToEnd_app_top_apply [Ring R] (act : R →+* End M) (t : Γ(S, ⊤) ⊗[ℤ] R)
    (m : Γ(M, ⊤)) :
    (tensorToEnd act t).asHom.app ⊤ m = sectionsTensorAction act ⊤ t m := by
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [tensorToEnd_tmul_asHom, Hom.comp_app, ConcreteCategory.comp_apply,
      sectionsTensorAction_tmul_apply, globalSectionsSmul_app_top_apply]
  | add s t hs ht =>
    rw [map_add, map_add, End.add_asHom, LinearMap.add_apply, ← hs, ← ht, Hom.add_app,
      AddCommGrpCat.hom_add_apply]

/-- An equivariant morphism is linear for the actions of `Γ(S, U) ⊗[ℤ] R` on sections over `U`. -/
theorem app_sectionsTensorAction_of_comm [Ring R] {N : S.Modules} {act : R →+* End M}
    {actN : R →+* End N} {φ : M ⟶ N} (hφ : ∀ r, (act r).asHom ≫ φ = φ ≫ (actN r).asHom)
    (U : S.Opens) (t : Γ(S, U) ⊗[ℤ] R) (m : Γ(M, U)) :
    φ.app U (sectionsTensorAction act U t m) = sectionsTensorAction actN U t (φ.app U m) := by
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [sectionsTensorAction_tmul_apply, sectionsTensorAction_tmul_apply, Hom.app_smul,
      Hom.app_app_eq_of_comp_eq (hφ r)]
  | add s t hs ht =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hs, ht]

/-- The sections over an open `U` of a sheaf of modules with an action of `R`, as a module over
`Γ(S, U) ⊗[ℤ] R`. It depends on the action `act`, so it is not an instance. -/
abbrev sectionsTensorModule [Ring R] (act : R →+* End M) (U : S.Opens) :
    Module (Γ(S, U) ⊗[ℤ] R) Γ(M, U) :=
  Module.compHom _ (sectionsTensorAction act U : Γ(S, U) ⊗[ℤ] R →+* Module.End Γ(S, U) Γ(M, U))

theorem sectionsTensorModule_smul [Ring R] (act : R →+* End M) (U : S.Opens)
    (t : Γ(S, U) ⊗[ℤ] R) (m : Γ(M, U)) :
    letI := sectionsTensorModule act U
    t • m = sectionsTensorAction act U t m :=
  rfl

/-- The action of `Γ(S, U) ⊗[ℤ] R` on sections over `U` extends the multiplication by functions. -/
theorem isScalarTower_sectionsTensorModule [Ring R] (act : R →+* End M) (U : S.Opens) :
    letI := sectionsTensorModule act U
    IsScalarTower Γ(S, U) (Γ(S, U) ⊗[ℤ] R) Γ(M, U) :=
  letI := sectionsTensorModule act U
  ⟨fun s t m ↦ by
    rw [sectionsTensorModule_smul, sectionsTensorModule_smul, _root_.map_smul,
      LinearMap.smul_apply]⟩

/-- An `R`-equivariant isomorphism `e : M ≅ N` induces an isomorphism of the sections over `U` that
is linear over `Γ(S, U) ⊗[ℤ] R`. -/
def sectionsTensorLinearEquiv [Ring R] {N : S.Modules} {act : R →+* End M}
    {actN : R →+* End N} (e : M ≅ N)
    (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    Γ(M, U) ≃ₗ[Γ(S, U) ⊗[ℤ] R] Γ(N, U) :=
  letI := sectionsTensorModule act U
  letI := sectionsTensorModule actN U
  (sectionsLinearEquiv e U).toAddEquiv.toLinearEquiv fun t m ↦ by
    simpa [sectionsTensorModule_smul] using app_sectionsTensorAction_of_comm he U t m

@[simp]
theorem sectionsTensorLinearEquiv_apply [Ring R] {N : S.Modules} {act : R →+* End M}
    {actN : R →+* End N} (e : M ≅ N)
    (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens) (m : Γ(M, U)) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    sectionsTensorLinearEquiv e he U m = e.hom.app U m :=
  sectionsLinearEquiv_apply e U m

@[simp]
theorem sectionsTensorLinearEquiv_symm_apply [Ring R] {N : S.Modules} {act : R →+* End M}
    {actN : R →+* End N} (e : M ≅ N)
    (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens) (n : Γ(N, U)) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    (sectionsTensorLinearEquiv e he U).symm n = e.inv.app U n :=
  sectionsLinearEquiv_symm_apply e U n

/-! ### Pullback of actions -/

/-- The action of `R` on the pullback of `M`, by the pullbacks of the endomorphisms `act r`. -/
def pullbackAction [Semiring R] (act : R →+* End M) (f : T ⟶ S) :
    R →+* End ((pullback f).obj M) :=
  ((pullback f).mapEndRingHom M).comp act

/-- An element `r` acts on the pullback of `M` by the pullback of its action on `M`. -/
@[simp]
theorem pullbackAction_asHom [Semiring R] (act : R →+* End M) (f : T ⟶ S) (r : R) :
    (pullbackAction act f r).asHom = (pullback f).map (act r).asHom := by
  simp [pullbackAction]

/-- Pulling back sections along `f : T ⟶ S`, from `U` to `V ≤ f⁻¹ U`, carries the action of
`t : Γ(S, U) ⊗[ℤ] R` to that of the pullback of `t` to `Γ(T, V) ⊗[ℤ] R`. -/
theorem pullbackSectionsLE_sectionsTensorAction [Ring R] (act : R →+* End M) (f : T ⟶ S)
    {U : S.Opens} {V : T.Opens} (hV : V ≤ f ⁻¹ᵁ U) (t : Γ(S, U) ⊗[ℤ] R) (m : Γ(M, U)) :
    f.pullbackSectionsLE M U V hV (sectionsTensorAction act U t m) =
      sectionsTensorAction (pullbackAction act f) V
        (Algebra.TensorProduct.map (f.appLE U V hV).hom.toIntAlgHom (.id ℤ R) t)
        (f.pullbackSectionsLE M U V hV m) := by
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [sectionsTensorAction_tmul_apply, map_smulₛₗ, Algebra.TensorProduct.map_tmul,
      sectionsTensorAction_tmul_apply, pullbackAction_asHom, f.pullbackSectionsLE_naturality,
      RingHom.toIntAlgHom_apply, AlgHom.id_apply]
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hs, ht]

/-! ### Actions through a ring homomorphism to the global functions -/

section ActsThrough

variable {N P : S.Modules}

/-- The ring `R` acts through the ring homomorphism `χ : R →+* Γ(S, ⊤)` on the image of a morphism
`f : N ⟶ M`: composing `f` with the action of `r` is multiplication by the global function
`χ r`. -/
def ActsThrough [Semiring R] (act : R →+* End M) (χ : R →+* Γ(S, ⊤)) (f : N ⟶ M) : Prop :=
  ∀ r : R, f ≫ (act r).asHom = N.globalSectionsSmul (χ r) ≫ f

theorem actsThrough_iff [Semiring R] {act : R →+* End M} {χ : R →+* Γ(S, ⊤)} {f : N ⟶ M} :
    ActsThrough act χ f ↔ ∀ r : R, f ≫ (act r).asHom = N.globalSectionsSmul (χ r) ≫ f :=
  Iff.rfl

/-- Precomposition preserves the condition that `R` acts through `χ`. -/
theorem ActsThrough.comp [Semiring R] {act : R →+* End M} {χ : R →+* Γ(S, ⊤)} {f : N ⟶ M}
    (hf : ActsThrough act χ f) (g : P ⟶ N) : ActsThrough act χ (g ≫ f) := fun r ↦ by
  rw [Category.assoc, hf r, ← globalSectionsSmul_naturality_assoc]

/-- An equivariant morphism carries morphisms on which `R` acts through `χ` to such morphisms. -/
theorem ActsThrough.comp_of_comm [Semiring R] {act : R →+* End M} {χ : R →+* Γ(S, ⊤)}
    {f : P ⟶ M} (hf : ActsThrough act χ f) {φ : M ⟶ N} {actN : R →+* End N}
    (hφ : ∀ r, (act r).asHom ≫ φ = φ ≫ (actN r).asHom) : ActsThrough actN χ (f ≫ φ) := fun r ↦ by
  rw [Category.assoc, ← hφ, reassoc_of% (hf r)]

/-- If `R` acts through `χ` on a morphism, it acts on the pullback of that morphism through `χ`
followed by the map on global functions. -/
theorem ActsThrough.pullback [Semiring R] {act : R →+* End M} {χ : R →+* Γ(S, ⊤)} {g : N ⟶ M}
    (hg : ActsThrough act χ g) (f : T ⟶ S) :
    ActsThrough (pullbackAction act f) (f.appTop.hom.comp χ) ((pullback f).map g) := fun r ↦ by
  rw [pullbackAction_asHom, ← Functor.map_comp, hg r, Functor.map_comp,
    pullback_map_globalSectionsSmul, RingHom.comp_apply]

/-- If `R` acts through `χ` on `f : N ⟶ M`, then `t : Γ(S, ⊤) ⊗ R` acts on `f` as the scalar `e t`,
where `e` is the ring homomorphism `s ⊗ r ↦ s χ(r)`. -/
theorem ActsThrough.comp_tensorToEnd [Ring R] {act : R →+* End M} {χ : R →+* Γ(S, ⊤)} {f : N ⟶ M}
    (hf : ActsThrough act χ f) {e : Γ(S, ⊤) ⊗[ℤ] R →+* Γ(S, ⊤)}
    (he : ∀ s r, e (s ⊗ₜ r) = s * χ r) (t : Γ(S, ⊤) ⊗[ℤ] R) :
    f ≫ (tensorToEnd act t).asHom = N.globalSectionsSmul (e t) ≫ f := by
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [tensorToEnd_tmul_asHom, he, globalSectionsSmul_mul, Category.assoc, reassoc_of% (hf r),
      ← globalSectionsSmul_naturality]
  | add s t hs ht =>
    rw [map_add, map_add, End.add_asHom, Preadditive.comp_add, hs, ht, globalSectionsSmul_add,
      Preadditive.add_comp]

/-- On a section `m` on which `R` acts through `χ`, the action of `t : Γ(S, ⊤) ⊗ R` is
multiplication by the scalar `e t`, where `e` is the ring homomorphism `s ⊗ r ↦ s χ(r)`. -/
theorem tensorToEnd_app_apply_of_forall_app_eq_smul [Ring R] {act : R →+* End M}
    {χ : R →+* Γ(S, ⊤)} {U : S.Opens} {m : Γ(M, U)}
    (hm : ∀ r : R, (act r).asHom.app U m = S.presheaf.map U.leTop.op (χ r) • m)
    {e : Γ(S, ⊤) ⊗[ℤ] R →+* Γ(S, ⊤)} (he : ∀ s r, e (s ⊗ₜ r) = s * χ r)
    (t : Γ(S, ⊤) ⊗[ℤ] R) :
    (tensorToEnd act t).asHom.app U m = S.presheaf.map U.leTop.op (e t) • m := by
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [tensorToEnd_tmul_asHom, he, Hom.comp_app, ConcreteCategory.comp_apply, hm,
      globalSectionsSmul_app_apply, map_mul, mul_smul]
  | add s t hs ht =>
    rw [map_add, map_add, map_add, End.add_asHom, add_smul, ← hs, ← ht, Hom.add_app,
      AddCommGrpCat.hom_add_apply]

end ActsThrough

end AlgebraicGeometry.Scheme.Modules
