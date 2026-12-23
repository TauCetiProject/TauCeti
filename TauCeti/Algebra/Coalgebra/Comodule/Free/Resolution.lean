/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Basic
public import TauCeti.Algebra.Homology.LeftResolution
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Resolutions by free comodules

Let `C` be a coalgebra over a commutative ring `R` whose underlying module is finite and
projective. Every `C`-comodule `V` is a quotient of the free comodule on its underlying module,
naturally in `V`. Iterating this on the kernels gives a resolution of `V` by free comodules, which
is functorial in `V` and in general unbounded to the left. If `V` is finite and projective over
`R`, then every term of the resolution is isomorphic to the free comodule on a finite projective
module. Throughout, a comodule is called finite or projective if its underlying `R`-module is.

The complex is Mathlib's `CategoryTheory.Abelian.LeftResolution.chainComplexFunctor`.

## Main declarations

* `TauCeti.ComoduleCat.freeCover`: comodules as quotients of free comodules, functorially.
* `TauCeti.ComoduleCat.freeResolution`: the free resolution, as a functor to chain complexes.
* `TauCeti.ComoduleCat.freeResolutionAugmentation`: its natural augmentation.
* `TauCeti.ComoduleCat.freeResolution_exact_zero`,
  `TauCeti.ComoduleCat.freeResolution_exact_succ`: exactness of the augmented complex.
* `TauCeti.ComoduleCat.exists_freeResolution_X_iso`: the terms for a finite projective comodule.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, comodules and modules over the dual algebra.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w

section Kernel

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Flat R C]

/-- A morphism of comodules which factors as an epimorphism between finite projective comodules
followed by a monomorphism has finite projective kernel. -/
private theorem finite_projective_kernel_comp {X K Y : ComoduleCat.{u, v, w} R C}
    [Module.Finite R X] [Module.Projective R X] [Module.Projective R K]
    (p : X ⟶ K) [Epi p] (m : K ⟶ Y) [Mono m] :
    Module.Finite R (kernel (p ≫ m) : ComoduleCat.{u, v, w} R C) ∧
      Module.Projective R (kernel (p ≫ m) : ComoduleCat.{u, v, w} R C) := by
  have hp : Function.Surjective p.toLinearMap := surjective_of_epi p
  have : Module.Finite R K := .of_surjective _ hp
  -- The morphism `FGComoduleCat.ofHom p` of finite comodules has the underlying function of `p`.
  obtain ⟨L, i, hL, hi, hip⟩ := FGComoduleCat.exists_isProjective_exact_of_surjective
    (FGComoduleCat.ofHom (R := R) (C := C) p) hp
  have : Module.Projective R L := (FGComoduleCat.isProjective_iff L).mp hL
  let e : (kernel (p ≫ m) : ComoduleCat.{u, v, w} R C) ≃ₗ[R] L :=
    isoToLinearEquiv (R := R) (C := C) (kernelCompMono p m ≪≫ kernelIsoKer p) ≪≫ₗ
      LinearEquiv.ofEq _ _ ((Comodule.Hom.ker_toSubmodule p).trans hip.linearMap_ker_eq) ≪≫ₗ
        (LinearEquiv.ofInjective i.hom.toLinearMap hi).symm
  exact ⟨.equiv e.symm, .of_equiv e.symm⟩

end Kernel

variable (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Projective R C] [Module.Finite R C]

attribute [local instance] Comodule.free

/-- The functor sending a comodule to the free comodule on its underlying module. -/
@[expose] def freeOnUnderlying :
    ComoduleCat.{u, v, max u v w} R C ⥤ ComoduleCat.{u, v, max u v w} R C where
  obj V := of R C (WithConv (Module.Dual R C) ⊗[R] V)
  map f := ofHom R C (Comodule.Hom.freeMap f.toLinearMap)
  map_id _ := Comodule.Hom.freeMap_id
  map_comp f g := Comodule.Hom.freeMap_comp g.toLinearMap f.toLinearMap

/-- The object map of `freeOnUnderlying` is the free comodule. -/
@[simp]
theorem freeOnUnderlying_obj (V : ComoduleCat.{u, v, max u v w} R C) :
    (freeOnUnderlying.{u, v, w} R C).obj V = of R C (WithConv (Module.Dual R C) ⊗[R] V) := (rfl)

/-- On underlying modules, `freeOnUnderlying` sends `f` to `id ⊗ f`. -/
@[simp]
theorem freeOnUnderlying_map_toLinearMap {V W : ComoduleCat.{u, v, max u v w} R C} (f : V ⟶ W) :
    ((freeOnUnderlying.{u, v, w} R C).map f).toLinearMap = f.toLinearMap.lTensor _ :=
  Comodule.Hom.freeMap_toLinearMap _

variable {R C} in
/-- The cover of a comodule by the free comodule on its underlying module. -/
def freeCounit (V : ComoduleCat.{u, v, max u v w} R C) :
    (freeOnUnderlying.{u, v, w} R C).obj V ⟶ V :=
  ofHom R C (Comodule.Hom.freeCounit R C V)

variable {R C} in
/-- The cover of a comodule contracts the coaction. -/
@[simp]
theorem freeCounit_tmul (V : ComoduleCat.{u, v, max u v w} R C)
    (φ : WithConv (Module.Dual R C)) (v : V) :
    hom R C (freeCounit.{u, v, w} V) (φ ⊗ₜ v) =
      LinearMap.tensorComponent φ.ofConv (Comodule.coact (R := R) (C := C) v) :=
  Comodule.Hom.freeCounit_tmul φ v

variable {R C} in
/-- The cover of a comodule takes the value `v` on the generator `1 ⊗ v`. As a simp lemma it has
priority over `freeCounit_tmul`, which also applies to `1 ⊗ v`. -/
@[simp high]
theorem freeCounit_one_tmul (V : ComoduleCat.{u, v, max u v w} R C) (v : V) :
    hom R C (freeCounit.{u, v, w} V) (1 ⊗ₜ v) = v :=
  Comodule.Hom.freeCounit_one_tmul v

/-- The cover of a comodule by a free comodule is an epimorphism. -/
instance (V : ComoduleCat.{u, v, max u v w} R C) : Epi (freeCounit.{u, v, w} V) :=
  ConcreteCategory.epi_of_surjective _ Comodule.Hom.freeCounit_surjective

variable {R C} in
/-- The cover of a comodule by a free comodule is natural in the comodule. -/
@[reassoc (attr := simp)]
theorem freeOnUnderlying_map_comp_freeCounit {V W : ComoduleCat.{u, v, max u v w} R C}
    (f : V ⟶ W) :
    (freeOnUnderlying.{u, v, w} R C).map f ≫ freeCounit.{u, v, w} W =
      freeCounit.{u, v, w} V ≫ f :=
  Comodule.Hom.freeCounit_naturality f

/-- The functorial presentation of comodules as quotients of free comodules. The definition is
exposed because the two sides of `freeCover_π_app` have the same source only after unfolding the
functor of the presentation. -/
@[expose] def freeCover : Abelian.LeftResolution (𝟭 (ComoduleCat.{u, v, max u v w} R C)) where
  F := freeOnUnderlying.{u, v, w} R C
  π :=
    { app V := freeCounit.{u, v, w} V
      naturality _ _ f := freeOnUnderlying_map_comp_freeCounit.{u, v, w} f }
  epi_π_app V := inferInstanceAs (Epi (freeCounit.{u, v, w} V))

/-- The functor of the presentation `freeCover` is `freeOnUnderlying`. -/
@[simp]
theorem freeCover_F : (freeCover.{u, v, w} R C).F = freeOnUnderlying.{u, v, w} R C := (rfl)

variable {R C} in
/-- The epimorphism of the presentation `freeCover` at `V` is `freeCounit V`. -/
@[simp]
theorem freeCover_π_app (V : ComoduleCat.{u, v, max u v w} R C) :
    (freeCover.{u, v, w} R C).π.app V = freeCounit.{u, v, w} V := (rfl)

/-- The free resolution of a comodule, functorial in the comodule. The definition is exposed because
the two sides of `freeResolution_map` and of `freeResolutionAugmentation_def` have the same source
only after unfolding the object map. -/
@[expose] def freeResolution : ComoduleCat.{u, v, max u v w} R C ⥤
    ChainComplex (ComoduleCat.{u, v, max u v w} R C) ℕ :=
  (freeCover.{u, v, w} R C).chainComplexFunctor

variable {R C}

/-- The free resolution of `V` is the resolution attached to the presentation `freeCover`. -/
theorem freeResolution_obj (V : ComoduleCat.{u, v, max u v w} R C) :
    (freeResolution.{u, v, w} R C).obj V = (freeCover.{u, v, w} R C).chainComplex V := (rfl)

/-- The free resolution of a morphism is the morphism of resolutions attached to the presentation
`freeCover`. -/
theorem freeResolution_map {V W : ComoduleCat.{u, v, max u v w} R C} (f : V ⟶ W) :
    (freeResolution.{u, v, w} R C).map f = (freeCover.{u, v, w} R C).chainComplexMap f := (rfl)

/-- The augmentation of the free resolution of `V` towards `V`. -/
def freeResolutionAugmentation (V : ComoduleCat.{u, v, max u v w} R C) :
    ((freeResolution.{u, v, w} R C).obj V).X 0 ⟶ V :=
  (freeCover.{u, v, w} R C).augmentation V

/-- The augmentation of the free resolution is the augmentation attached to the presentation
`freeCover`. -/
theorem freeResolutionAugmentation_def (V : ComoduleCat.{u, v, max u v w} R C) :
    freeResolutionAugmentation.{u, v, w} V = (freeCover.{u, v, w} R C).augmentation V := (rfl)

-- The next four proofs apply lemmas on `Abelian.LeftResolution` to the presentation `freeCover`.
-- These are stated for the image of `(freeCover R C).chainComplex V` under the identity functor,
-- which `Functor.id_map` removes from the morphisms. After rewriting with `freeResolution_map` and
-- `freeResolutionAugmentation_def`, the final `exact` identifies the objects
-- `(freeResolution R C).obj V` and `(freeCover R C).chainComplex V`, by `freeResolution_obj`.

/-- The augmentation of the free resolution is natural. -/
@[reassoc]
theorem freeResolution_map_f_zero_comp_augmentation {V W : ComoduleCat.{u, v, max u v w} R C}
    (f : V ⟶ W) :
    ((freeResolution.{u, v, w} R C).map f).f 0 ≫ freeResolutionAugmentation.{u, v, w} W =
      freeResolutionAugmentation.{u, v, w} V ≫ f := by
  have h := (freeCover.{u, v, w} R C).map_chainComplexMap_f_zero_comp_augmentation f
  rw [Functor.id_map] at h
  rw [freeResolution_map, freeResolutionAugmentation_def, freeResolutionAugmentation_def]
  exact h

/-- The augmentation of the free resolution is surjective. -/
theorem freeResolutionAugmentation_surjective (V : ComoduleCat.{u, v, max u v w} R C) :
    Function.Surjective (freeResolutionAugmentation.{u, v, w} V) := by
  rw [freeResolutionAugmentation_def]
  exact surjective_of_epi ((freeCover.{u, v, w} R C).augmentation V)

/-- The free resolution of `V`, augmented towards `V`, is exact at its degree zero term. -/
theorem freeResolution_exact_zero (V : ComoduleCat.{u, v, max u v w} R C) :
    Function.Exact (((freeResolution.{u, v, w} R C).obj V).d 1 0)
      (freeResolutionAugmentation.{u, v, w} V) := by
  have h := (freeCover.{u, v, w} R C).exact_augmentation V
  rw [ShortComplex.comoduleCat_exact_iff_function_exact] at h
  dsimp only [Functor.id_map] at h
  rw [freeResolutionAugmentation_def]
  exact h

/-- The free resolution of `V` is exact in positive degrees. -/
theorem freeResolution_exact_succ (V : ComoduleCat.{u, v, max u v w} R C) (n : ℕ) :
    Function.Exact (((freeResolution.{u, v, w} R C).obj V).d (n + 2) (n + 1))
      (((freeResolution.{u, v, w} R C).obj V).d (n + 1) n) := by
  have h := (freeCover.{u, v, w} R C).exactAt_map_chainComplex_succ V n
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.comoduleCat_exact_iff_function_exact] at h
  dsimp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, Functor.mapHomologicalComplex_obj_d,
    Functor.id_map] at h
  rw [freeResolution_obj]
  exact h

section FiniteProjective

variable (V : ComoduleCat.{u, v, max u v w} R C) [Module.Finite R V] [Module.Projective R V]

/-- The free comodule on the underlying module of a finite comodule is finite. -/
instance : Module.Finite R ((freeOnUnderlying.{u, v, w} R C).obj V) := by
  rw [freeOnUnderlying_obj]
  infer_instance

/-- The free comodule on the underlying module of a projective comodule is projective. -/
instance : Module.Projective R ((freeOnUnderlying.{u, v, w} R C).obj V) := by
  rw [freeOnUnderlying_obj]
  infer_instance

/-- If a differential `d` out of `X` is, up to an isomorphism `i`, the cover of a finite projective
comodule `V` followed by a monomorphism, then its kernel is finite projective. -/
private theorem finite_projective_kernel_of_eq {X Y : ComoduleCat.{u, v, max u v w} R C}
    (i : X ≅ (𝟭 _).obj ((freeCover.{u, v, w} R C).F.obj V)) (m : V ⟶ Y) [Mono m] (d : X ⟶ Y)
    (hd : d = i.hom ≫ (freeCover.{u, v, w} R C).π.app V ≫ m) :
    Module.Finite R (kernel d : ComoduleCat.{u, v, max u v w} R C) ∧
      Module.Projective R (kernel d : ComoduleCat.{u, v, max u v w} R C) := by
  let e : X ≃ₗ[R] (freeOnUnderlying.{u, v, w} R C).obj V :=
    isoToLinearEquiv R C (i ≪≫ eqToIso (by rw [Functor.id_obj, freeCover_F]))
  have : Module.Finite R X := .equiv e.symm
  have : Module.Projective R X := .of_equiv e.symm
  rw [hd, ← Category.assoc]
  -- The target of `(freeCover R C).π.app V` is `(𝟭 _).obj V`, that is, `V` (`Functor.id_obj`).
  exact finite_projective_kernel_comp (K := V) (i.hom ≫ (freeCover.{u, v, w} R C).π.app V) m

/-- The first syzygy of a finite projective comodule is finite projective. -/
private theorem finite_projective_kernel_π :
    Module.Finite R (kernel ((freeCover.{u, v, w} R C).π.app V) :
        ComoduleCat.{u, v, max u v w} R C) ∧
      Module.Projective R (kernel ((freeCover.{u, v, w} R C).π.app V) :
        ComoduleCat.{u, v, max u v w} R C) :=
  finite_projective_kernel_of_eq.{u, v, w} V (.refl _) (𝟙 V) _
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Every syzygy of the free resolution of a finite projective comodule is finite projective. The
differentials are written as in `Abelian.LeftResolution.chainComplexXIso`. -/
private theorem finite_projective_kernel_d (n : ℕ) :
    Module.Finite R (kernel ((𝟭 (ComoduleCat.{u, v, max u v w} R C)).map
        (((freeCover.{u, v, w} R C).chainComplex V).d (n + 1) n)) :
          ComoduleCat.{u, v, max u v w} R C) ∧
      Module.Projective R (kernel ((𝟭 (ComoduleCat.{u, v, max u v w} R C)).map
        (((freeCover.{u, v, w} R C).chainComplex V).d (n + 1) n)) :
          ComoduleCat.{u, v, max u v w} R C) := by
  let Λ := freeCover.{u, v, w} R C
  induction n with
  | zero =>
    obtain ⟨_, _⟩ := finite_projective_kernel_π.{u, v, w} V
    exact finite_projective_kernel_of_eq.{u, v, w} (kernel (Λ.π.app V))
      ((𝟭 _).mapIso (Λ.chainComplexXOneIso V))
      (kernel.ι (Λ.π.app V) ≫ (𝟭 _).map (Λ.chainComplexXZeroIso V).inv) _
      (Λ.map_chainComplex_d_1_0 V)
  | succ n ih =>
    obtain ⟨_, _⟩ := ih
    exact finite_projective_kernel_of_eq.{u, v, w}
      (kernel ((𝟭 _).map ((Λ.chainComplex V).d (n + 1) n)))
      ((𝟭 _).mapIso (Λ.chainComplexXIso V n)) (kernel.ι _) _ (Λ.map_chainComplex_d V n)

/-- Every term of the free resolution of a finite projective comodule is isomorphic to the free
comodule on the underlying module of a finite projective comodule. -/
theorem exists_freeResolution_X_iso (n : ℕ) :
    ∃ K : ComoduleCat.{u, v, max u v w} R C, Module.Finite R K ∧ Module.Projective R K ∧
      Nonempty (((freeResolution.{u, v, w} R C).obj V).X n ≅
        (freeOnUnderlying.{u, v, w} R C).obj K) := by
  let Λ := freeCover.{u, v, w} R C
  rw [freeResolution_obj, ← freeCover_F]
  match n with
  | 0 => exact ⟨V, inferInstance, inferInstance, ⟨Λ.chainComplexXZeroIso V⟩⟩
  | 1 =>
    obtain ⟨h₁, h₂⟩ := finite_projective_kernel_π.{u, v, w} V
    exact ⟨_, h₁, h₂, ⟨Λ.chainComplexXOneIso V⟩⟩
  | n + 2 =>
    obtain ⟨h₁, h₂⟩ := finite_projective_kernel_d.{u, v, w} V n
    exact ⟨_, h₁, h₂, ⟨Λ.chainComplexXIso V n⟩⟩

end FiniteProjective

end TauCeti.ComoduleCat
