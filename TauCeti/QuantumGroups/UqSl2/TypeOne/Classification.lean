/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.TypeOne.Sign
public import TauCeti.QuantumGroups.UqSl2.TypeOne.Split
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Positive simple representations

The native simple-module classification has a positive sign on every type-1 module.

## References

* J. C. Jantzen, Lectures on Quantum Groups, Sections 5.2--5.4.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]

/-- A finite-dimensional simple type-1 module is a positive ladder module. -/
theorem IsTypeOne.exists_linearEquiv_ladderModule [FiniteDimensional ℂ V]
    [IsSimpleModule (UqSl2 q) V] (hq : IsGenericQuantumParameter q) (hV : IsTypeOne q V) :
    ∃ m : ℕ, Nonempty (LadderModule q m 1 ≃ₗ[UqSl2 q] V) := by
  obtain ⟨m, ε, ⟨e⟩⟩ := TauCeti.UqSl2.exists_linearEquiv_ladderModule hq (V := V)
  have hε : ε = 1 := hV.eq_one_of_injective hq e.toLinearMap e.injective
  subst ε
  exact ⟨m, ⟨e⟩⟩


namespace TypeOne

omit [Fact (q ≠ 0)] in
/-- Monomorphisms in the positive category are precisely injective native module maps.
The kernel is itself a finite positive module by submodule closure. -/
theorem mono_iff_injective {X Y : TypeOne q} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom.hom.hom := by
  constructor
  · intro hf
    let : Mono f := hf
    let K := LinearMap.ker f.hom.hom.hom
    let : FiniteDimensional ℂ K := FiniteDimensional.of_injective
      (K.subtype.restrictScalars ℂ) K.subtype_injective
    let Z := of q K (IsWeightModule.submodule X.property K)
    let g : Z ⟶ X := ObjectProperty.homMk
      (ObjectProperty.homMk (ModuleCat.ofHom K.subtype))
    have hg : g ≫ f = 0 ≫ f := by
      ext x
      change f.hom.hom.hom x.val = f.hom.hom.hom 0
      rw [map_zero]
      exact x.property
    have h0 : g = 0 := (cancel_mono f).mp hg
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    have he := congrArg (fun h : Z ⟶ X => h.hom.hom.hom (⟨v, hv⟩ : K)) h0
    change v = 0 at he
    exact he
  · intro hf
    refine ⟨fun g h hh => ?_⟩
    ext z
    apply hf
    exact congrArg (fun k => k.hom.hom.hom z) hh


omit [Fact (q ≠ 0)] in
/-- A simple object of the positive category has a simple native underlying module. Every
native submodule is an object of the same category, so simplicity detects all submodules. -/
theorem isSimpleModule_of_simple (X : TypeOne q) [Simple X] : IsSimpleModule (UqSl2 q) X.obj := by
  have hn : ¬Subsingleton X.obj := by
    intro h
    let := h
    apply CategoryTheory.id_ne_zero X
    ext x
    exact Subsingleton.elim _ _
  let : Nontrivial X.obj := not_subsingleton_iff_nontrivial.mp hn
  apply (isSimpleModule_iff (UqSl2 q) X.obj).mpr
  constructor
  intro N
  by_cases hN : N = ⊥
  · exact Or.inl hN
  let : FiniteDimensional ℂ N := FiniteDimensional.of_injective
    (N.subtype.restrictScalars ℂ) N.subtype_injective
  let Z := of q N (IsWeightModule.submodule X.property N)
  let g : Z ⟶ X := ObjectProperty.homMk
    (ObjectProperty.homMk (ModuleCat.ofHom N.subtype))
  let : Mono g := (mono_iff_injective g).mpr N.subtype_injective
  have hg : g ≠ 0 := by
    intro h0
    apply hN
    apply bot_unique
    intro v hv
    have he := congrArg (fun h : Z ⟶ X => h.hom.hom.hom (⟨v, hv⟩ : N)) h0
    change v = 0 at he
    exact he
  let := isIso_of_mono_of_ne_zero hg
  let e := FiniteHopfModuleCat.isoToLinearEquiv ((typeOne q).ι.mapIso (asIso g))
  have he : ⇑e = N.subtype := by
    funext n
    simp only [e, FiniteHopfModuleCat.isoToLinearEquiv_apply, Functor.mapIso_hom,
      ObjectProperty.ι_map, asIso_hom]
    rfl
  have hs : Function.Surjective N.subtype := he ▸ e.surjective
  exact Or.inr (by simpa only [Submodule.range_subtype] using LinearMap.range_eq_top.mpr hs)

omit [Fact (q ≠ 0)] in
/-- Native simple modules and simple objects of the positive category are the same. -/
theorem simple_iff_isSimpleModule (X : TypeOne q) : Simple X ↔ IsSimpleModule (UqSl2 q) X.obj := by
  constructor
  · intro h
    let := h
    exact isSimpleModule_of_simple X
  · intro h
    let := h
    let F : TypeOne q ⥤ ModuleCat (UqSl2 q) :=
      inclusion q ⋙ FiniteHopfModuleCat.toHopfModuleCat ℂ (UqSl2 q)
    let : F.Full := ⟨fun f =>
      ⟨ObjectProperty.homMk (ObjectProperty.homMk f), rfl⟩⟩
    let : F.Faithful := ⟨fun h => (typeOne q).hom_ext
      ((HopfModuleCat.isFinite ℂ (UqSl2 q)).hom_ext h)⟩
    let : F.PreservesMonomorphisms := ⟨fun f hf =>
      (ModuleCat.mono_iff_injective (F.map f)).mpr ((mono_iff_injective f).mp hf)⟩
    let : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
    let : Simple (F.obj X) := (_root_.simple_iff_isSimpleModule' (F.obj X)).mpr h
    exact Functor.simple_of_simple_obj F X


/-- At a generic parameter the simple objects of the positive category are exactly the
positive ladder modules. The witness is an isomorphism in that category. -/
theorem simple_iff_exists_ladderModule (hq : IsGenericQuantumParameter q) (X : TypeOne q) :
    Simple X ↔ ∃ m : ℕ, Nonempty (X ≅ ladderModule q m) := by
  constructor
  · intro h
    let : IsSimpleModule (UqSl2 q) X.obj := (simple_iff_isSimpleModule X).mp h
    obtain ⟨m, ⟨e⟩⟩ := IsTypeOne.exists_linearEquiv_ladderModule hq X.property
    let eB : (ladderModule q m).obj ≃ₗ[UqSl2 q] X.obj := e
    exact ⟨m, ⟨((typeOne q).isoMk eB.toFiniteHopfModuleCatIso).symm⟩⟩
  · rintro ⟨m, ⟨e⟩⟩
    have hm : IsSimpleModule (UqSl2 q) (ladderModule q m).obj :=
      LadderModule.isSimpleModule (quantumFactorial_ne_zero hq _)
    let : Simple (ladderModule q m) := (simple_iff_isSimpleModule _).mpr hm
    exact Simple.of_iso e

end TypeOne

end TauCeti.UqSl2
