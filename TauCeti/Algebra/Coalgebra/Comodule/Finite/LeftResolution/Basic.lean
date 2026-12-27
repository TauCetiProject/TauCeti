/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LeftResolution
import TauCeti.Algebra.Coalgebra.Comodule.OfInjective
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap

/-!
# Left resolutions of finite projective comodules

Let `C` be a coalgebra over a commutative ring `R`. An augmented chain complex
`⋯ → K₂ → K₁ → K₀ → V` of finitely generated `C`-comodules is a left resolution of `V` if the
sequence `⋯ → K₂ → K₁ → K₀ → V → 0` of underlying modules is exact. The complex may be unbounded.
The ring `R` is not assumed to be Noetherian, so the finitely generated comodules need not form an
abelian category, and exactness is stated on the underlying modules.

A surjection between comodules with finite projective underlying modules has a kernel of the same
kind, because it splits over `R`. This does not need `C` to be flat over `R`. So a class of finite
projective comodules which contains enough covers contains the terms of a left resolution of each
comodule that it covers.

## Main definitions

* `TauCeti.FGComoduleCat.IsLeftResolution`: an augmentation `K₀ → V` makes `K` a left resolution.
  This is `TauCeti.ComoduleCat.IsLeftResolution` for complexes of finitely generated comodules.

## Main results

* `TauCeti.FGComoduleCat.exists_isProjective_exact_of_surjective`: the kernel of a surjection of
  finite projective comodules.
* `TauCeti.ComoduleCat.finite_projective_kernel`: the same for the categorical kernel of an
  epimorphism of comodules, and `TauCeti.ComoduleCat.finite_projective_kernel_comp` for an
  epimorphism followed by a monomorphism.
* `TauCeti.FGComoduleCat.exists_isLeftResolution`: left resolutions from covers.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w x

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- An augmented chain complex `⋯ → K₂ → K₁ → K₀ → V` of finitely generated comodules is a **left
resolution** of `V` when it is one as a complex of comodules, that is, when the sequence of
underlying modules `⋯ → K₂ → K₁ → K₀ → V → 0` is exact (`isLeftResolution_iff`). It is an
abbreviation, so the fields and lemmas of `ComoduleCat.IsLeftResolution` apply to it. -/
abbrev IsLeftResolution {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} (ε : K.X 0 ⟶ V) : Prop :=
  ComoduleCat.IsLeftResolution (K := (incl.mapHomologicalComplex _).obj K) (incl.map ε)

/-- A left resolution of finitely generated comodules is an augmented complex whose augmentation is
surjective, and which is exact at `K₀` and in positive degrees. -/
theorem isLeftResolution_iff {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} :
    IsLeftResolution ε ↔ Function.Surjective ε ∧ Function.Exact (K.d 1 0) ε ∧
      ∀ n, Function.Exact (K.d (n + 2) (n + 1)) (K.d (n + 1) n) :=
  -- By definition, `incl` changes neither the underlying modules nor the underlying functions of
  -- morphisms.
  ⟨fun h ↦ ⟨h.surjective, h.exact_zero, h.exact_succ⟩, fun ⟨h, h₀, h₁⟩ ↦ ⟨h, h₀, h₁⟩⟩

/-- The complex built from a sequence of morphisms `d n : X (n + 1) ⟶ X n` is a left resolution as
soon as the sequence is exact. -/
theorem IsLeftResolution.of {X : ℕ → FGComoduleCat.{u, v, w} R C} {d : ∀ n, X (n + 1) ⟶ X n}
    (hd : ∀ n, d (n + 1) ≫ d n = 0) {V : FGComoduleCat.{u, v, w} R C} {ε : X 0 ⟶ V}
    (surjective : Function.Surjective ε) (exact_zero : Function.Exact (d 0) ε)
    (exact_succ : ∀ n, Function.Exact (d (n + 1)) (d n)) :
    IsLeftResolution (K := ChainComplex.of X d hd) ε := by
  have h (n : ℕ) : (ChainComplex.of X d hd).d (n + 1) n = d n := ChainComplex.of_d X d n
  exact isLeftResolution_iff.mpr
    ⟨surjective, (h 0).symm ▸ exact_zero, fun n ↦ (h (n + 1)).symm ▸ (h n).symm ▸ exact_succ n⟩

/-- Restriction along a morphism of coalgebras carries left resolutions to left resolutions. -/
theorem IsLeftResolution.corestrict {D : Type x} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε) :
    IsLeftResolution (K := ((FGComoduleCat.corestrict f).mapHomologicalComplex _).obj K)
      ((FGComoduleCat.corestrict f).map ε) :=
  -- `FGComoduleCat.corestrict f` is a lift of `incl ⋙ ComoduleCat.corestrict f` to the full
  -- subcategory, so its composite with `incl` is this functor by definition.
  ComoduleCat.IsLeftResolution.corestrict f h

section Kernel

/-- A surjection between finite projective comodules has a finite projective kernel. The coalgebra
need not be flat: the kernel is a direct summand as a module, so it inherits a coaction. -/
theorem exists_isProjective_exact_of_surjective {W V : FGComoduleCat.{u, v, w} R C}
    [Module.Projective R W] [Module.Projective R V] (p : W ⟶ V) (hp : Function.Surjective p) :
    ∃ (K : FGComoduleCat.{u, v, w} R C) (i : K ⟶ W), isProjective R C K ∧
      Function.Injective i ∧ Function.Exact i p := by
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  let f : W →ₗ[R] V := p.hom.toLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hp
  let j : LinearMap.ker f →ₗ[R] W := (LinearMap.ker f).subtype
  -- The splitting `s` of `f` gives a retraction `r` of the inclusion `j` of the kernel.
  let r : W →ₗ[R] LinearMap.ker f := (LinearMap.id - s ∘ₗ f).codRestrict _ fun x ↦ by
    simpa [sub_eq_zero] using (LinearMap.congr_fun hs (f x)).symm
  have hjr : j ∘ₗ r = LinearMap.id - s ∘ₗ f := LinearMap.subtype_comp_codRestrict ..
  have hrj : r ∘ₗ j = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext <| by
    have h := LinearMap.congr_fun hjr (x : W)
    simpa [j, LinearMap.mem_ker.mp x.property] using h
  have hrC : j.rTensor C ∘ₗ r.rTensor C ∘ₗ Comodule.coact (R := R) (C := C) (M := W) ∘ₗ j =
      Comodule.coact (R := R) (C := C) (M := W) ∘ₗ j := LinearMap.ext fun x ↦ by
    have h : f.rTensor C (Comodule.coact (R := R) (C := C) (x : W)) = 0 :=
      (p.hom.map_coact_apply (x : W)).trans <| by
        rw [← Comodule.Hom.coe_toLinearMap, LinearMap.mem_ker.mp x.property, map_zero]
    rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hjr, LinearMap.rTensor_sub,
      LinearMap.rTensor_comp]
    simp [j, h]
  have hj : Function.Injective (j.rTensor (C ⊗[R] C)) :=
    LinearMap.injective_of_comp_eq_id _ (r.rTensor _) <| by
      rw [← LinearMap.rTensor_comp, hrj, LinearMap.rTensor_id]
  let _ : Comodule R C (LinearMap.ker f) := .ofInjective _ j Subtype.val_injective hj hrC
  have : Module.Projective R (LinearMap.ker f) := .of_split j r hrj
  have : Module.Finite R (LinearMap.ker f) :=
    .of_surjective r (LinearMap.surjective_of_comp_eq_id j r hrj)
  let i : of (R := R) (C := C) (LinearMap.ker f) ⟶ W := ofHom
    { toLinearMap := j
      map_coact := (congrArg (TensorProduct.map j .id ∘ₗ ·)
        (Comodule.ofInjective_coact _ j Subtype.val_injective hj hrC)).trans hrC }
  exact ⟨_, i, (isProjective_iff _).mpr ‹Module.Projective R (LinearMap.ker f)›,
    Subtype.val_injective, fun w ↦ ⟨fun hw ↦ ⟨⟨w, hw⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩⟩

/-- **Left resolutions from covers.** Let `T` be a property of finitely generated comodules which
passes to subobjects, and let `𝒲` be a class of finite projective comodules with property `T`, such
that every finite projective comodule with property `T` is a quotient of one in `𝒲`. Then every
finite projective comodule with property `T` has a left resolution with terms in `𝒲`. -/
theorem exists_isLeftResolution (T 𝒲 : ObjectProperty (FGComoduleCat.{u, v, w} R C))
    (hT : ∀ ⦃X Y : FGComoduleCat.{u, v, w} R C⦄ (i : X ⟶ Y), Function.Injective i → T Y → T X)
    (h𝒲 : 𝒲 ≤ isProjective R C ⊓ T)
    (hcover : ∀ V, isProjective R C V → T V →
      ∃ W, 𝒲 W ∧ ∃ p : W ⟶ V, Function.Surjective p)
    (V : FGComoduleCat.{u, v, w} R C) (hV : isProjective R C V) (hTV : T V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, 𝒲 (K.X n) := by
  -- Choose a cover `p V : W V ⟶ V` and its kernel `i V : N V ⟶ W V` for each `V`.
  have step (V : (isProjective R C ⊓ T).FullSubcategory) :
      ∃ (W : FGComoduleCat.{u, v, w} R C) (N : (isProjective R C ⊓ T).FullSubcategory)
        (p : W ⟶ V.obj) (i : N.obj ⟶ W),
        𝒲 W ∧ Function.Surjective p ∧ Function.Injective i ∧ Function.Exact i p := by
    obtain ⟨W, hW, p, hp⟩ := hcover V.obj V.property.1 V.property.2
    have : Module.Projective R W := (isProjective_iff _).mp (h𝒲 W hW).1
    have : Module.Projective R V.obj := (isProjective_iff _).mp V.property.1
    obtain ⟨N, i, hN, hi, hip⟩ := exists_isProjective_exact_of_surjective p hp
    exact ⟨W, ⟨N, hN, hT i hi (h𝒲 W hW).2⟩, p, i, hW, hp, hi, hip⟩
  choose W N p i hW hp hi hip using step
  -- The iterated kernels, and the complex obtained by splicing.
  let Z : ℕ → (isProjective R C ⊓ T).FullSubcategory := Nat.rec ⟨V, hV, hTV⟩ fun _ ↦ N
  let d (n : ℕ) : W (Z (n + 1)) ⟶ W (Z n) := p (Z (n + 1)) ≫ i (Z n)
  have hd (n : ℕ) (x) : d n x = i (Z n) (p (Z (n + 1)) x) :=
    ConcreteCategory.comp_apply (p (Z (n + 1))) (i (Z n)) x
  have hdp (n : ℕ) : Function.Exact (d n) (p (Z n)) := fun y ↦ by
    refine (hip (Z n) y).trans ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨_, (hd n x).symm.trans hx⟩⟩
    obtain ⟨x', rfl⟩ := hp (Z (n + 1)) x
    exact ⟨x', (hd n x').trans hx⟩
  have hdd (n : ℕ) : Function.Exact (d (n + 1)) (d n) := fun y ↦ by
    rw [hd, (map_eq_zero_iff _ (hi (Z n)))]
    exact hdp (n + 1) y
  have hzero (n : ℕ) : d (n + 1) ≫ d n = 0 := ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [ConcreteCategory.comp_apply, zero_apply]
    exact (hdd n).apply_apply_eq_zero x
  exact ⟨ChainComplex.of (fun n ↦ W (Z n)) d hzero, p (Z 0),
    IsLeftResolution.of (X := fun n ↦ W (Z n)) (d := d) (V := V) (ε := p (Z 0)) hzero (hp (Z 0))
      (hdp 0) hdd, fun n ↦ hW (Z n)⟩

end Kernel

end TauCeti.FGComoduleCat

namespace TauCeti.ComoduleCat

open Limits

universe u v w

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Flat R C]

/-- Over a flat coalgebra, the kernel of an epimorphism from a finite projective comodule to a
projective comodule is finite and projective. -/
theorem finite_projective_kernel {X Y : ComoduleCat.{u, v, w} R C} [Module.Finite R X]
    [Module.Projective R X] [Module.Projective R Y] (p : X ⟶ Y) [Epi p] :
    Module.Finite R (kernel p : ComoduleCat.{u, v, w} R C) ∧
      Module.Projective R (kernel p : ComoduleCat.{u, v, w} R C) := by
  have hp : Function.Surjective p.toLinearMap := surjective_of_epi p
  have : Module.Finite R Y := .of_surjective _ hp
  -- The morphism `FGComoduleCat.ofHom p` of finite comodules has the underlying function of `p`.
  obtain ⟨L, i, hL, hi, hip⟩ := FGComoduleCat.exists_isProjective_exact_of_surjective
    (FGComoduleCat.ofHom (R := R) (C := C) p) hp
  have : Module.Projective R L := (FGComoduleCat.isProjective_iff L).mp hL
  let e : (kernel p : ComoduleCat.{u, v, w} R C) ≃ₗ[R] L :=
    isoToLinearEquiv (R := R) (C := C) (kernelIsoKer p) ≪≫ₗ
      LinearEquiv.ofEq _ _ ((Comodule.Hom.ker_toSubmodule p).trans hip.linearMap_ker_eq) ≪≫ₗ
        (LinearEquiv.ofInjective i.hom.toLinearMap hi).symm
  exact ⟨.equiv e.symm, .of_equiv e.symm⟩

/-- Over a flat coalgebra, a morphism of comodules which factors as an epimorphism from a finite
projective comodule to a projective one, followed by a monomorphism, has finite projective kernel.
-/
theorem finite_projective_kernel_comp {X K Y : ComoduleCat.{u, v, w} R C}
    [Module.Finite R X] [Module.Projective R X] [Module.Projective R K]
    (p : X ⟶ K) [Epi p] (m : K ⟶ Y) [Mono m] :
    Module.Finite R (kernel (p ≫ m) : ComoduleCat.{u, v, w} R C) ∧
      Module.Projective R (kernel (p ≫ m) : ComoduleCat.{u, v, w} R C) := by
  obtain ⟨_, _⟩ := finite_projective_kernel p
  let e := isoToLinearEquiv R C (kernelCompMono p m)
  exact ⟨.equiv e.symm, .of_equiv e.symm⟩

end TauCeti.ComoduleCat
