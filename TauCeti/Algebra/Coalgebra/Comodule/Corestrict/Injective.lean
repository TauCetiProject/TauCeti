/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Restriction of injective comodules

Let `f : C → D` be a morphism of coalgebras over a field. The restriction to `D` of an injective
`C`-comodule is not injective in general. This file proves that it is injective if there is a
linear map `g : C → W` such that `(g ⊗ f) ∘ Δ : C → W ⊗ D` is bijective. In this case the
restriction of the cofree comodule `V ⊗ C` is the cofree comodule `(V ⊗ W) ⊗ D`, and every
injective comodule is a direct summand of a cofree comodule.

The main example is a short exact sequence `1 → N → G → Q → 1` of affine groups with a regular
section `s : Q → G`. The morphism `Q × N → G`, `(q, n) ↦ s(q)⁻¹ n`, is an isomorphism of schemes,
and its coordinate map has the form `(g ⊗ f) ∘ Δ`. So the restriction to `N` of an injective
representation of `G` is injective, and it has no cohomology in positive degree.

## Main definitions

* `TauCeti.Comodule.corestrictCofreeHom`: the morphism `V ⊗ C → (V ⊗ W) ⊗ D` of `D`-comodules.

## Main results

* `TauCeti.Comodule.bijective_corestrictCofreeHom`: this morphism is bijective if
  `(g ⊗ f) ∘ Δ` is bijective.
* `TauCeti.ComoduleCat.preservesInjectiveObjects_corestrict_of_bijective`: restriction preserves
  injective comodules.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_corestrict_of_bijective`: the restriction of
  an injective comodule is acyclic.
* `TauCeti.CommHopfAlgCat.IsShortExact.preservesInjectiveObjects_corestrict`: the case of a normal
  subgroup with a regular section of the quotient map.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.12, I.5.13 and I.6.5.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w y

namespace TauCeti

attribute [local instance] Comodule.cofree

namespace Comodule

variable {R C D W : Type*} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup D] [Module R D] [Coalgebra R D]
variable [AddCommGroup W] [Module R W]
variable (V : Type*) [AddCommGroup V] [Module R V]
variable (f : C →ₗc[R] D) (g : C →ₗ[R] W)

/-- For a morphism of coalgebras `f : C → D` and a linear map `g : C → W`, the morphism of
`D`-comodules `V ⊗ C → (V ⊗ W) ⊗ D`, `v ⊗ c ↦ ∑ (v ⊗ g c₁) ⊗ f c₂`, from the restriction of the
cofree `C`-comodule on `V` to the cofree `D`-comodule on `V ⊗ W`. -/
noncomputable def corestrictCofreeHom :
    letI := Corestrict (M := V ⊗[R] C) f
    Hom R D (V ⊗[R] C) ((V ⊗[R] W) ⊗[R] D) :=
  letI := Corestrict (M := V ⊗[R] C) f
  Hom.cofreeLift (C := D) (g.lTensor V)

/-- The map `corestrictCofreeHom` is `id ⊗ ((g ⊗ f) ∘ Δ)`, up to associativity. -/
theorem corestrictCofreeHom_apply (t : V ⊗[R] C) :
    corestrictCofreeHom V f g t = (TensorProduct.assoc R V W D).symm
      ((TensorProduct.map g (f : C →ₗ[R] D) ∘ₗ Coalgebra.comul).lTensor V t) := by
  let _ := Corestrict (M := V ⊗[R] C) f
  rw [corestrictCofreeHom, Hom.cofreeLift_apply, corestrict_coact_apply]
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c =>
    rw [cofree_coact_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply]
    induction Coalgebra.comul (R := R) c with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul x y => simp

/-- If `(g ⊗ f) ∘ Δ : C → W ⊗ D` is bijective, then the restriction to `D` of a cofree
`C`-comodule is cofree. -/
theorem bijective_corestrictCofreeHom
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[R] D) ∘ₗ Coalgebra.comul)) :
    Function.Bijective (corestrictCofreeHom V f g) := by
  have e : ⇑(corestrictCofreeHom V f g) =
      ((LinearEquiv.ofBijective _ h).lTensor V ≪≫ₗ (TensorProduct.assoc R V W D).symm) :=
    funext fun t ↦ corestrictCofreeHom_apply V f g t
  rw [e]
  exact LinearEquiv.bijective _

end Comodule

namespace ComoduleCat

variable {k : Type u} [Field k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D]
variable {W : Type v} [AddCommGroup W] [Module k W] {f : C →ₗc[k] D} {g : C →ₗ[k] W}

/-- **Restriction preserves injective comodules.** Let `f : C → D` be a morphism of coalgebras over
a field and let `g : C → W` be a linear map such that `(g ⊗ f) ∘ Δ : C → W ⊗ D` is bijective. Then
the restriction to `D` of an injective `C`-comodule is injective. -/
theorem preservesInjectiveObjects_corestrict_of_bijective
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul)) :
    (corestrict.{u, v, w, max v w y} f).PreservesInjectiveObjects where
  injective_obj {V} _ := by
    let η : V ⟶ cofree k C (ModuleCat.of k V) :=
      ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) V)
    have : Mono η := (forget₂ _ (ModuleCat.{max v w y} k)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).2
        (by exact Comodule.coact_injective (R := k) (C := C) (M := V)))
    let F := corestrict.{u, v, w, max v w y} f
    let _ := Comodule.Corestrict (M := V ⊗[k] C) f
    let φ : F.obj (cofree k C (ModuleCat.of k V)) ⟶ cofree k D (ModuleCat.of k (V ⊗[k] W)) :=
      ofHom (R := k) (C := D) (Comodule.corestrictCofreeHom V f g)
    have : IsIso ((forget₂ _ (ModuleCat.{max v w y} k)).map φ) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (Comodule.bijective_corestrictCofreeHom V f g h)
    have : IsIso φ := isIso_of_reflects_iso φ (forget₂ _ (ModuleCat.{max v w y} k))
    have : Module.Injective k (V ⊗[k] W) := Module.injective_of_isSemisimpleRing k _
    have : Injective (ModuleCat.of k (V ⊗[k] W)) := Module.injective_object_of_injective_module k _
    have hD : Injective (cofree k D (ModuleCat.of k (V ⊗[k] W))) :=
      Injective.injective_of_adjoint (cofreeAdjunction.{u, w, max v y} k D) _
    have : Injective (F.obj (cofree k C (ModuleCat.of k V))) := Injective.of_iso (asIso φ).symm hD
    exact Retract.injective
      { i := F.map η
        r := F.map (Injective.factorThru (𝟙 V) η)
        retract := by rw [← F.map_comp, Injective.comp_factorThru, F.map_id] }

end ComoduleCat

namespace Comodule.Cohomology

/-- Let `(g ⊗ f) ∘ Δ : C → W ⊗ D` be bijective. An injective `C`-comodule has no Hochschild
cohomology over `D` in positive degree. Thus the invariants of `D` can be derived with injective
resolutions over `C`. -/
theorem isZero_cohomology_succ_corestrict_of_bijective {k : Type u} [Field k] {C : Type v}
    [AddCommGroup C] [Module k C] [Coalgebra k C] {D : Type w} [Ring D] [Bialgebra k D]
    {W : Type v} [AddCommGroup W] [Module k W] {f : C →ₗc[k] D} {g : C →ₗ[k] W}
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul))
    (V : ComoduleCat.{u, v, max v w y} k C) [Injective V] (n : ℕ) :
    IsZero (cohomology.{u, w, max v w y} k D ((ComoduleCat.corestrict f).obj V) (n + 1)) := by
  have := ComoduleCat.preservesInjectiveObjects_corestrict_of_bijective.{u, v, w, y} h
  have := (ComoduleCat.corestrict.{u, v, w, max v w y} f).injective_obj V
  exact isZero_cohomology_succ_of_injective.{u, w, max v y} k D _ n

end Comodule.Cohomology

namespace CommHopfAlgCat.IsShortExact

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- For a short exact sequence `1 → N → G → Q → 1` of affine groups with a regular section `s` of
`G → Q`, the morphism `Q × N → G`, `(q, n) ↦ s(q)⁻¹ n`, is an isomorphism: its coordinate map is
bijective. -/
theorem bijective_map_comp_antipode_comul (h : IsShortExact p i) (s : G →ₐ[R] Q)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    Function.Bijective
      (TensorProduct.map (s.toLinearMap ∘ₗ HopfAlgebra.antipode R)
        (i.hom.toCoalgHom : G →ₗ[R] N) ∘ₗ Coalgebra.comul) := by
  let SG : G ≃ₗ[R] G := LinearEquiv.ofInvolutive (HopfAlgebra.antipode R)
    (HopfAlgebra.antipode_antipode (R := R))
  let SN : N ≃ₗ[R] N := LinearEquiv.ofInvolutive (HopfAlgebra.antipode R)
    (HopfAlgebra.antipode_antipode (R := R))
  let e : G ≃ₗ[R] Q ⊗[R] N := SG ≪≫ₗ (h.sectionProductAlgEquiv s hs).toLinearEquiv ≪≫ₗ
    TensorProduct.comm R N Q ≪≫ₗ SN.lTensor Q
  convert e.bijective using 1
  funext x
  change _ = SN.lTensor Q (TensorProduct.comm R N Q
    (h.sectionProductAlgEquiv s hs (HopfAlgebra.antipode R x)))
  rw [h.sectionProductAlgEquiv_apply, sectionProductAlgHom_def, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, HopfAlgebra.antipode_comul_antidistrib_apply,
    LinearMap.comp_apply]
  induction Coalgebra.comul (R := R) x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    have hb : HopfAlgebra.antipode R (i.hom (HopfAlgebra.antipode R b)) = i.hom b := by
      rw [← BialgHomClass.map_antipode, HopfAlgebra.antipode_antipode]
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    exact congrArg (s (HopfAlgebra.antipode R a) ⊗ₜ[R] ·) hb.symm

/-- **Restriction to a normal subgroup preserves injective representations if the quotient map has
a regular section.** -/
theorem preservesInjectiveObjects_corestrict {k : Type u} [Field k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i)
    (s : G →ₐ[k] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id k Q) :
    (ComoduleCat.corestrict.{u, v, v, max v y} i.hom.toCoalgHom).PreservesInjectiveObjects :=
  ComoduleCat.preservesInjectiveObjects_corestrict_of_bijective.{u, v, v, y}
    (h.bijective_map_comp_antipode_comul s hs)

end CommHopfAlgCat.IsShortExact

end TauCeti
