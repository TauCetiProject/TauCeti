/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Free.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Free.ExternalTensor
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Finite free comodules

Let `C` be a finite projective coalgebra over `R`. The free `C`-comodule on a finite `R`-module `K`
is finite over `R`, so it is an object `TauCeti.FGComoduleCat.free R C K` of the category of finite
comodules. Morphisms from it to a finite comodule `V` are the linear maps from `K` to `V`. Every
finite comodule is a quotient of the free comodule on some `R^n`, and of a finite direct sum of
copies of the free comodule on `R`. A surjection onto the free comodule on a projective module `K`
splits.

## Main definitions

* `TauCeti.FGComoduleCat.free`: the free comodule on a finite module, as a finite comodule.
* `TauCeti.FGComoduleCat.freeOne`: the free comodule of rank one.
* `TauCeti.FGComoduleCat.freeHomEquiv`: the universal property of the free comodule. The morphism
  which extends a linear map is computed by `LinearMap.freeHomEquiv_symm_tmul` and
  `LinearMap.freeHomEquiv_symm_one_tmul`. It is natural in the comodule
  (`TauCeti.FGComoduleCat.freeHomEquiv_comp`) and in the module
  (`LinearMap.freeHomEquiv_freeMap_comp`).
* `TauCeti.FGComoduleCat.freeMap`: functoriality in the module, linear in the map.
* `TauCeti.FGComoduleCat.freeIsoOfLinearEquiv`: linearly equivalent modules have isomorphic free
  comodules.
* `TauCeti.FGComoduleCat.freePiIso`: the free comodule on a finite product is the direct sum of the
  free comodules on the factors.
* `TauCeti.FGComoduleCat.externalTensorFreeIso`: the external tensor product of free comodules is
  free.
* `TauCeti.FGComoduleCat.baseChangeFreeIso`: the scalar extension of a free comodule is free.

## Main results

* `TauCeti.FGComoduleCat.exists_free_surjective`: every finite comodule is a quotient of a free one.
* `TauCeti.FGComoduleCat.exists_biproduct_freeOne_surjective`: covers by finite direct sums of
  copies of the free comodule of rank one.
* `TauCeti.FGComoduleCat.exists_comp_eq_of_free`: the lifting property of free comodules on
  projective modules, and `TauCeti.FGComoduleCat.nonempty_retract_free_of_surjective`, the splitting
  of surjections onto them.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, comodules and modules over the dual algebra.
-/

public noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w x

attribute [local instance] Comodule.free Comodule.externalTensor

section CommSemiring

variable (R : Type u) [CommSemiring R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Finite R C] [Module.Projective R C]
  (K : Type w) [AddCommMonoid K] [Module R K] [Module.Finite R K]

/-- The free comodule on a finite module `K` over a finite projective coalgebra, as a finite
comodule. Its comodule structure is `Comodule.free`. The definition is exposed, so that linear maps
between the underlying modules can be compared. -/
@[expose] def free : FGComoduleCat.{u, v, max u v w} R C :=
  of (WithConv (Module.Dual R C) ⊗[R] K)

/-- The comodule underlying `free R C K` is the free comodule `Comodule.free`. -/
theorem free_def : free R C K = of (R := R) (C := C) (WithConv (Module.Dual R C) ⊗[R] K) :=
  (rfl)

/-- The free comodule of rank one over a finite projective coalgebra `C`, as an object of
`FGComoduleCat`. It is the free comodule on the module `R`, and its underlying module is isomorphic
to the dual of `C`. -/
abbrev freeOne : FGComoduleCat.{u, v, max u v} R C :=
  free R C R

/-- The free comodule on a finite projective module is a projective `R`-module. -/
instance projective_free [Module.Projective R K] : Module.Projective R (free R C K) :=
  -- By `free_def`, the module `free R C K` is `WithConv (Module.Dual R C) ⊗[R] K` by definition.
  inferInstanceAs (Module.Projective R (WithConv (Module.Dual R C) ⊗[R] K))

/-- The free comodule on a finite projective module lies in the class `isProjective`. -/
theorem isProjective_free [Module.Projective R K] : isProjective R C (free R C K) :=
  (isProjective_iff _).mpr inferInstance

/-- Over a coalgebra which is a free `R`-module, the free comodule on a free module is a free
`R`-module. -/
instance moduleFree_free [Module.Free R C] [Module.Free R K] : Module.Free R (free R C K) :=
  have : Module.Free R (WithConv (Module.Dual R C)) :=
    .of_equiv (WithConv.linearEquiv R (Module.Dual R C)).symm
  -- By `free_def`, the module `free R C K` is `WithConv (Module.Dual R C) ⊗[R] K` by definition.
  inferInstanceAs (Module.Free R (WithConv (Module.Dual R C) ⊗[R] K))

section Map

variable {K} {K' K'' : Type w} [AddCommMonoid K'] [Module R K'] [Module.Finite R K']
  [AddCommMonoid K''] [Module R K''] [Module.Finite R K'']

/-- The morphism of free comodules induced by a linear map `g`, `φ ⊗ k ↦ φ ⊗ g k`. -/
def freeMap (g : K →ₗ[R] K') : free R C K ⟶ free R C K' :=
  -- By `free_def`, both sides are the free comodules `Comodule.free`. The lemmas on `freeMap` and
  -- `freeIsoOfLinearEquiv` use this as well.
  ofHom (Comodule.Hom.freeMap g)

/-- The morphism `freeMap R C g` is `id ⊗ g` on the underlying modules. -/
@[simp]
theorem freeMap_toLinearMap (g : K →ₗ[R] K') :
    (freeMap R C g).hom.toLinearMap = g.lTensor _ :=
  Comodule.Hom.freeMap_toLinearMap g

/-- The value of `freeMap R C g` on a pure tensor. -/
@[simp]
theorem freeMap_tmul (g : K →ₗ[R] K') (φ : WithConv (Module.Dual R C)) (k : K) :
    freeMap R C g (φ ⊗ₜ[R] k) = φ ⊗ₜ[R] g k :=
  (Comodule.Hom.freeMap_apply g _).trans (LinearMap.lTensor_tmul _ g φ k)

variable (K) in
/-- The free comodule construction preserves identities. -/
@[simp]
theorem freeMap_id : freeMap R C (.id : K →ₗ[R] K) = 𝟙 (free R C K) :=
  (congrArg ofHom Comodule.Hom.freeMap_id).trans ofHom_id

/-- The free comodule construction preserves composition. -/
@[simp]
theorem freeMap_comp (h : K' →ₗ[R] K'') (g : K →ₗ[R] K') :
    freeMap R C (h ∘ₗ g) = freeMap R C g ≫ freeMap R C h :=
  (congrArg ofHom (Comodule.Hom.freeMap_comp h g)).trans (ofHom_comp _ _)

/-- The free comodule construction sends the zero map to the zero morphism. -/
@[simp]
theorem freeMap_zero : freeMap R C (0 : K →ₗ[R] K') = 0 :=
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [zero_apply, ← hom_toLinearMap_apply, freeMap_toLinearMap, LinearMap.lTensor_zero]
    -- By `free_def`, `x` is an element of `WithConv (Module.Dual R C) ⊗[R] K`.
    exact LinearMap.zero_apply (M := WithConv (Module.Dual R C) ⊗[R] K)
      (M₂ := WithConv (Module.Dual R C) ⊗[R] K') x

/-- The free comodule construction preserves sums of two linear maps. -/
@[simp]
theorem freeMap_add (g h : K →ₗ[R] K') :
    freeMap R C (g + h) = freeMap R C g + freeMap R C h :=
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [add_apply]
    simp only [← hom_toLinearMap_apply _ x, freeMap_toLinearMap, LinearMap.lTensor_add]
    -- By `free_def`, `x` is an element of `WithConv (Module.Dual R C) ⊗[R] K`.
    exact LinearMap.add_apply (g.lTensor (WithConv (Module.Dual R C))) (h.lTensor _) x

/-- The free comodule construction preserves scalar multiples of linear maps. -/
@[simp]
theorem freeMap_smul (r : R) (g : K →ₗ[R] K') : freeMap R C (r • g) = r • freeMap R C g :=
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [smul_apply]
    simp only [← hom_toLinearMap_apply _ x, freeMap_toLinearMap, LinearMap.lTensor_smul]
    -- By `free_def`, `x` is an element of `WithConv (Module.Dual R C) ⊗[R] K`.
    exact LinearMap.smul_apply r (g.lTensor (WithConv (Module.Dual R C))) x

/-- The free comodule construction preserves finite sums of linear maps. -/
@[simp]
theorem freeMap_sum {ι : Type*} (s : Finset ι) (g : ι → K →ₗ[R] K') :
    freeMap R C (∑ i ∈ s, g i) = ∑ i ∈ s, freeMap R C (g i) :=
  map_sum (⟨⟨freeMap R C, freeMap_zero R C⟩, freeMap_add R C⟩ :
    (K →ₗ[R] K') →+ (free R C K ⟶ free R C K')) g s

/-- Linearly equivalent modules have isomorphic free comodules. -/
def freeIsoOfLinearEquiv (e : K ≃ₗ[R] K') : free R C K ≅ free R C K' :=
  (ComoduleCat.isFG (R := R) (C := C)).isoMk (ComoduleCat.freeIsoOfLinearEquiv R C e)

/-- The forward map of `freeIsoOfLinearEquiv R C e` is `freeMap R C e`. -/
@[simp]
theorem freeIsoOfLinearEquiv_hom (e : K ≃ₗ[R] K') :
    (freeIsoOfLinearEquiv R C e).hom = freeMap R C e.toLinearMap :=
  congrArg ObjectProperty.homMk (ComoduleCat.freeIsoOfLinearEquiv_hom R C e)

/-- The inverse map of `freeIsoOfLinearEquiv R C e` is `freeMap R C e.symm`. -/
@[simp]
theorem freeIsoOfLinearEquiv_inv (e : K ≃ₗ[R] K') :
    (freeIsoOfLinearEquiv R C e).inv = freeMap R C e.symm.toLinearMap :=
  congrArg ObjectProperty.homMk (ComoduleCat.freeIsoOfLinearEquiv_inv R C e)

end Map

variable {R C K}

section HomEquiv

variable {V W : FGComoduleCat.{u, v, max u v w} R C}

/-- **The universal property of the free comodule.** Morphisms from the free comodule on `K` to a
finite comodule `V` are the linear maps from `K` to `V`. -/
def freeHomEquiv : (free R C K ⟶ V) ≃ₗ[R] (K →ₗ[R] V) :=
  -- By definition, `free R C K` is the module `WithConv (Module.Dual R C) ⊗[R] K` with the comodule
  -- structure `Comodule.free`. This is used in the next lemmas as well.
  homLinearEquiv _ _ ≪≫ₗ Comodule.Hom.freeEquiv

/-- The universal property restricts a morphism to the generators `1 ⊗ k`. -/
@[simp]
theorem freeHomEquiv_apply (f : free R C K ⟶ V) (k : K) :
    freeHomEquiv f k = f ((1 : WithConv (Module.Dual R C)) ⊗ₜ[R] k) :=
  (congrArg (fun q ↦ Comodule.Hom.freeEquiv (R := R) (C := C) (M := K) (V := V) q k)
    (homLinearEquiv_apply f)).trans (Comodule.Hom.freeEquiv_apply _ k)

/-- The morphism which extends a linear map is `Comodule.Hom.freeLift`. -/
private theorem _root_.LinearMap.freeHomEquiv_symm_eq (g : K →ₗ[R] V) :
    (freeHomEquiv.symm g : free R C K ⟶ V) = ofHom (Comodule.Hom.freeLift g) :=
  (homLinearEquiv_symm_apply _).trans <|
    congrArg ObjectProperty.homMk (Comodule.Hom.freeEquiv_symm_apply g)

/-- The morphism which extends the linear map `g` contracts the coaction of `g k`. -/
@[simp]
theorem _root_.LinearMap.freeHomEquiv_symm_tmul (g : K →ₗ[R] V)
    (φ : WithConv (Module.Dual R C)) (k : K) :
    (freeHomEquiv.symm g : free R C K ⟶ V) (φ ⊗ₜ[R] k) =
      LinearMap.tensorComponent φ.ofConv (Comodule.coact (R := R) (C := C) (g k)) :=
  (congrArg (fun q : free R C K ⟶ V ↦ q (φ ⊗ₜ[R] k)) g.freeHomEquiv_symm_eq).trans
    (Comodule.Hom.freeLift_tmul g φ k)

/-- The morphism which extends the linear map `g` takes the value `g k` on the generator `1 ⊗ k`. As
a simp lemma it has priority over `LinearMap.freeHomEquiv_symm_tmul`, which also applies to
`1 ⊗ k`. -/
@[simp high]
theorem _root_.LinearMap.freeHomEquiv_symm_one_tmul (g : K →ₗ[R] V) (k : K) :
    (freeHomEquiv.symm g : free R C K ⟶ V) ((1 : WithConv (Module.Dual R C)) ⊗ₜ[R] k) = g k :=
  (congrArg (fun q : free R C K ⟶ V ↦ q ((1 : WithConv (Module.Dual R C)) ⊗ₜ[R] k))
    g.freeHomEquiv_symm_eq).trans (Comodule.Hom.freeLift_one_tmul g k)

/-- The universal property is natural in the target. -/
theorem freeHomEquiv_comp (f : free R C K ⟶ V) (p : V ⟶ W) :
    freeHomEquiv (f ≫ p) = p.hom.toLinearMap ∘ₗ freeHomEquiv f :=
  LinearMap.ext fun k ↦ (freeHomEquiv_apply (f ≫ p) k).trans <|
    (ConcreteCategory.comp_apply f p _).trans (congrArg p (freeHomEquiv_apply f k)).symm

/-- The universal property is natural in the module of generators. -/
theorem _root_.LinearMap.freeHomEquiv_freeMap_comp {K' : Type w} [AddCommMonoid K'] [Module R K']
    [Module.Finite R K'] (g : K' →ₗ[R] K) (f : free R C K ⟶ V) :
    freeHomEquiv (freeMap R C g ≫ f) = freeHomEquiv f ∘ₗ g :=
  LinearMap.ext fun k ↦ (freeHomEquiv_apply (freeMap R C g ≫ f) k).trans <|
    (ConcreteCategory.comp_apply (freeMap R C g) f _).trans <|
      (congrArg f (freeMap_tmul R C g 1 k)).trans (freeHomEquiv_apply f (g k)).symm

end HomEquiv

/-- Every finite comodule over a finite projective coalgebra is a quotient of the free comodule on
some `R^n`. -/
theorem exists_free_surjective (V : FGComoduleCat.{u, v, max u v} R C) :
    ∃ (n : ℕ) (p : free R C (Fin n → R) ⟶ V), Function.Surjective p := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R V
  refine ⟨n, freeHomEquiv.symm g, fun v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hg v
  exact ⟨_, g.freeHomEquiv_symm_one_tmul x⟩

variable (K) in
/-- **Free comodules on projective modules are projective.** A morphism from the free comodule on a
projective module lifts along every surjective morphism. -/
theorem exists_comp_eq_of_free [Module.Projective R K] {V W : FGComoduleCat.{u, v, max u v w} R C}
    (f : free R C K ⟶ V) (p : W ⟶ V) (hp : Function.Surjective p) :
    ∃ g : free R C K ⟶ W, g ≫ p = f := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property p.hom.toLinearMap (freeHomEquiv f) hp
  exact ⟨freeHomEquiv.symm g, freeHomEquiv.injective <| by
    rw [freeHomEquiv_comp, LinearEquiv.apply_symm_apply, hg]⟩

/-- A surjection onto the free comodule on a projective module splits. -/
theorem nonempty_retract_free_of_surjective [Module.Projective R K]
    {W : FGComoduleCat.{u, v, max u v w} R C} (p : W ⟶ free R C K) (hp : Function.Surjective p) :
    Nonempty (Retract (free R C K) W) := by
  obtain ⟨g, hg⟩ := exists_comp_eq_of_free K (𝟙 _) p hp
  exact ⟨⟨g, p, hg⟩⟩

end CommSemiring

/-- Every finitely generated comodule over a finite projective coalgebra is a quotient of a finite
direct sum of copies of the free comodule of rank one. -/
theorem exists_biproduct_freeOne_surjective {R : Type u} [CommRing R] {C : Type v}
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Finite R C] [Module.Projective R C]
    (V : FGComoduleCat.{u, v, max u v} R C) :
    ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ freeOne R C) ⟶ V), Function.Surjective p := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let g (i : Fin n) : freeOne R C ⟶ V := freeHomEquiv.symm (LinearMap.toSpanSingleton R V (s i))
  have hg (i : Fin n) :
      biproduct.desc g (freeHomEquiv (biproduct.ι (fun _ ↦ freeOne R C) i) 1) = s i := by
    have h := LinearMap.congr_fun
      (freeHomEquiv_comp (biproduct.ι (fun _ ↦ freeOne R C) i) (biproduct.desc g)) 1
    rw [biproduct.ι_desc, LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply,
      one_smul] at h
    exact h.symm
  exact ⟨n, biproduct.desc g, (biproduct.desc g).hom.toLinearMap.surjective_of_span_range_eq_top hs
    fun i ↦ ⟨_, hg i⟩⟩

section Pi

variable (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Finite R C] [Module.Projective R C]

variable {J : Type} [Fintype J] [DecidableEq J] (K : J → Type w) [∀ j, AddCommMonoid (K j)]
  [∀ j, Module R (K j)] [∀ j, Module.Finite R (K j)]

/-- The free comodule on a finite product of modules is the direct sum of the free comodules on the
factors. -/
def freePiIso : free R C (∀ j, K j) ≅ ⨁ fun j ↦ free R C (K j) :=
  biproduct.uniqueUpToIso _ <| isBilimitOfTotal (f := fun j ↦ free R C (K j))
    { pt := free R C (∀ j, K j)
      π j := freeMap R C (LinearMap.proj j)
      ι j := freeMap R C (LinearMap.single R K j)
      ι_π i j := by
        rw [← freeMap_comp]
        split_ifs with h
        · subst h
          rw [LinearMap.proj_comp_single_same, freeMap_id, eqToHom_refl]
        · rw [LinearMap.proj_comp_single_ne _ _ _ _ (Ne.symm h), freeMap_zero] } <| by
    simp only [← freeMap_comp]
    exact (freeMap_sum R C _ _).symm.trans <| (congrArg _
      (LinearMap.completeOrthogonalIdempotents_single_comp_proj R K).complete).trans
        (freeMap_id R C _)

/-- The components of `freePiIso` are induced by the projections of the product. -/
@[reassoc (attr := simp)]
theorem freePiIso_hom_π (j : J) :
    (freePiIso R C K).hom ≫ biproduct.π _ j = freeMap R C (LinearMap.proj j) :=
  biproduct.lift_π _ j

/-- The inverse of `freePiIso` is induced by the inclusions of the factors. -/
@[reassoc (attr := simp)]
theorem ι_freePiIso_inv (j : J) :
    biproduct.ι _ j ≫ (freePiIso R C K).inv = freeMap R C (LinearMap.single R K j) :=
  biproduct.ι_desc _ j

end Pi

section ExternalTensor

variable (R : Type u) [CommSemiring R]
  (B C : Type v) [AddCommMonoid B] [Module R B] [Coalgebra R B] [Module.Finite R B]
  [Module.Projective R B] [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Finite R C]
  [Module.Projective R C]
  (K L : Type w) [AddCommMonoid K] [Module R K] [Module.Finite R K]
  [AddCommMonoid L] [Module R L] [Module.Finite R L]

/-- The external tensor product of the free comodules on `K` and `L` is the free comodule on
`K ⊗[R] L`. -/
def externalTensorFreeIso :
    externalTensor R B C (free R B K) (free R C L) ≅ free R (B ⊗[R] C) (K ⊗[R] L) :=
  -- By definition, `free` and `externalTensor` for finite comodules have the same underlying
  -- comodules as in `ComoduleCat`. The next two lemmas use this as well.
  (ComoduleCat.isFG (R := R) (C := B ⊗[R] C)).isoMk (ComoduleCat.externalTensorFreeIso R B C K L)

/-- The isomorphism `externalTensorFreeIso` is `Comodule.externalTensorFreeEquiv` on the underlying
modules. -/
@[simp]
theorem externalTensorFreeIso_hom_toLinearMap :
    (externalTensorFreeIso R B C K L).hom.hom.toLinearMap =
      (Comodule.externalTensorFreeEquiv R B C K L).toLinearMap :=
  ComoduleCat.externalTensorFreeIso_hom_toLinearMap R B C K L

/-- The inverse of `externalTensorFreeIso` is the inverse of `Comodule.externalTensorFreeEquiv` on
the underlying modules. -/
@[simp]
theorem externalTensorFreeIso_inv_toLinearMap :
    (externalTensorFreeIso R B C K L).inv.hom.toLinearMap =
      (Comodule.externalTensorFreeEquiv R B C K L).symm.toLinearMap :=
  ComoduleCat.externalTensorFreeIso_inv_toLinearMap R B C K L

end ExternalTensor

section BaseChange

variable (R : Type u) [CommSemiring R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Finite R C] [Module.Projective R C]
  (K : Type w) [AddCommMonoid K] [Module R K] [Module.Finite R K]
  (A : Type (max u x)) [CommSemiring A] [Algebra R A]

/-- The scalar extension of the free comodule on `K` is the free comodule on `A ⊗[R] K`. -/
def baseChangeFreeIso :
    (baseChange.{u, v, max u v w, max u x} R C A).obj (free R C K) ≅ free A (A ⊗[R] C) (A ⊗[R] K) :=
  -- By `baseChange_obj_obj` and `free_def`, the comodule on the left is the module
  -- `A ⊗[R] (WithConv (Module.Dual R C) ⊗[R] K)` with the structure `Comodule.baseChange`.
  (isoOfLinearEquiv (M := free A (A ⊗[R] C) (A ⊗[R] K))
    (N := (baseChange.{u, v, max u v w, max u x} R C A).obj (free R C K))
    (Comodule.baseChangeFreeEquiv R C K A).symm <| by
      let := Comodule.baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] K) A
      rw [← Comodule.freeBaseChangeHom_toLinearMap]
      exact (Comodule.freeBaseChangeHom R C K A).map_coact).symm

/-- The isomorphism `baseChangeFreeIso` is `Comodule.baseChangeFreeEquiv` on the underlying
modules. -/
@[simp]
theorem baseChangeFreeIso_hom_toLinearMap :
    (baseChangeFreeIso R C K A).hom.hom.toLinearMap =
      (Comodule.baseChangeFreeEquiv R C K A).toLinearMap :=
  (isoOfLinearEquiv_inv_toLinearMap _ _).trans
    (congrArg _ (Comodule.baseChangeFreeEquiv R C K A).symm_symm)

/-- The inverse of `baseChangeFreeIso` is the inverse of `Comodule.baseChangeFreeEquiv` on the
underlying modules. -/
@[simp]
theorem baseChangeFreeIso_inv_toLinearMap :
    (baseChangeFreeIso R C K A).inv.hom.toLinearMap =
      (Comodule.baseChangeFreeEquiv R C K A).symm.toLinearMap :=
  isoOfLinearEquiv_hom_toLinearMap _ _

end BaseChange

end TauCeti.FGComoduleCat
