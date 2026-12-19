/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.FiniteLength

/-!
# Socles of graded modules

The graded socle is the sum of the images of all maps from simple graded modules. A nonzero
map from a simple object is a monomorphism, so this is precisely the sum of the simple graded
submodules. It need not agree with the socle of the underlying ungraded module.

The socle inherits the grading of its ambient module. Every graded morphism restricts to a
map of socles, giving a functor and a natural inclusion into the identity functor. In particular,
isomorphisms preserve graded socles. Every map from a simple graded module factors uniquely
through this inclusion.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, §2.3.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Limits _root_.DirectSum

universe uk uA v

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {M N : GradedModuleCat.{v} 𝒜}

/-- The graded socle, as a submodule of the underlying module: the sum of all images of
morphisms from simple graded modules in the same universe. -/
def socleSubmodule (M : GradedModuleCat.{v} 𝒜) : Submodule A M :=
  ⨆ (S : GradedModuleCat.{v} 𝒜) (_ : Simple S) (f : S ⟶ M), LinearMap.range f.hom

/-- The defining sum of images for the graded socle. -/
theorem socleSubmodule_def (M : GradedModuleCat.{v} 𝒜) :
    socleSubmodule M =
      ⨆ (S : GradedModuleCat.{v} 𝒜) (_ : Simple S) (f : S ⟶ M), LinearMap.range f.hom :=
  (rfl)

/-- Every map from a simple graded module has image in the graded socle. -/
theorem range_le_socleSubmodule {S : GradedModuleCat.{v} 𝒜} [Simple S] (f : S ⟶ M) :
    LinearMap.range f.hom ≤ socleSubmodule M := by
  rw [socleSubmodule_def]
  exact le_iSup_of_le S (le_iSup_of_le inferInstance (le_iSup_of_le f le_rfl))

/-- To contain the graded socle, it suffices to contain the images of all simple sources. -/
theorem socleSubmodule_le_iff (U : Submodule A M) :
    socleSubmodule M ≤ U ↔ ∀ (S : GradedModuleCat.{v} 𝒜) [Simple S] (f : S ⟶ M),
      LinearMap.range f.hom ≤ U := by
  simp only [socleSubmodule_def, iSup_le_iff]

/-- Induction on the sum of simple images defining the graded socle. -/
@[elab_as_elim]
theorem socleSubmodule_induction {motive : M → Prop} {x : M} (hx : x ∈ socleSubmodule M)
    (mem : ∀ (S : GradedModuleCat.{v} 𝒜) [Simple S] (f : S ⟶ M) (s : S), motive (f.hom s))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rw [socleSubmodule_def] at hx
  refine Submodule.iSup_induction _ (motive := motive) hx (fun S x hx ↦ ?_) zero add
  refine Submodule.iSup_induction _ (motive := motive) hx (fun hS x hx ↦ ?_) zero add
  refine Submodule.iSup_induction _ (motive := motive) hx (fun f x hx ↦ ?_) zero add
  obtain ⟨s, rfl⟩ := hx
  exact @mem S hS f s

/-- The graded socle is closed under taking homogeneous components. -/
theorem isHomogeneous_socleSubmodule (M : GradedModuleCat.{v} 𝒜) :
    SetLike.IsHomogeneous M.grading.piece (socleSubmodule M) := by
  intro p x hx
  refine socleSubmodule_induction hx (fun S hS f s ↦ ?_) (by simp)
    (fun x y hx hy ↦ by simpa using add_mem hx hy)
  exact range_le_socleSubmodule f (f.isHomogeneous.isHomogeneous_range p
    (LinearMap.mem_range_self f.hom s))

/-- Graded morphisms carry the graded socle into the graded socle. -/
theorem map_socleSubmodule_le (f : M ⟶ N) :
    (socleSubmodule M).map f.hom ≤ socleSubmodule N := by
  rw [Submodule.map_le_iff_le_comap, socleSubmodule_le_iff]
  intro S hS g x hx
  obtain ⟨s, rfl⟩ := hx
  exact range_le_socleSubmodule (g ≫ f) (LinearMap.mem_range_self _ s)

/-- The socle of a simple graded module is the whole module. -/
@[simp]
theorem socleSubmodule_eq_top (M : GradedModuleCat.{v} 𝒜) [Simple M] :
    socleSubmodule M = ⊤ := by
  apply top_unique
  simpa using range_le_socleSubmodule (𝟙 M)

/-- The graded socle, equipped with the grading induced from its ambient module. -/
abbrev socle (M : GradedModuleCat.{v} 𝒜) : GradedModuleCat.{v} 𝒜 where
  carrier := socleSubmodule M
  grading := M.grading.submodule _ (isHomogeneous_socleSubmodule M)
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [InternalGrading.mem_submodule_piece] at hx ⊢
    exact SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hx⟩

/-- The inclusion of the graded socle in the original module. -/
def socleι (M : GradedModuleCat.{v} 𝒜) : socle M ⟶ M :=
  ofHom (socleSubmodule M).subtype
    (M.grading.isHomogeneous_subtype _ (isHomogeneous_socleSubmodule M))

@[simp]
theorem hom_socleι (M : GradedModuleCat.{v} 𝒜) :
    (socleι M).hom = (socleSubmodule M).subtype :=
  (rfl)

instance (M : GradedModuleCat.{v} 𝒜) : Mono (socleι M) :=
  (mono_iff_injective _).2 Subtype.val_injective

/-- A graded morphism whose range lies in the graded socle, viewed as a morphism into the
socle. -/
def socleCodRestrict {X : GradedModuleCat.{v} 𝒜} (f : X ⟶ M)
    (hf : LinearMap.range f.hom ≤ socleSubmodule M) : X ⟶ socle M :=
  ofHom (LinearMap.codRestrict _ f.hom fun x ↦ hf (LinearMap.mem_range_self _ x))
    (LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      rw [InternalGrading.mem_submodule_piece]
      simpa only [add_zero, LinearMap.codRestrict_apply] using map_mem f (p := p) hx)

@[simp]
theorem socleCodRestrict_apply {X : GradedModuleCat.{v} 𝒜} (f : X ⟶ M)
    (hf : LinearMap.range f.hom ≤ socleSubmodule M) (x : X) :
    ((socleCodRestrict f hf).hom x : M) = f.hom x :=
  (rfl)

@[reassoc (attr := simp)]
theorem socleCodRestrict_comp_socleι {X : GradedModuleCat.{v} 𝒜} (f : X ⟶ M)
    (hf : LinearMap.range f.hom ≤ socleSubmodule M) :
    socleCodRestrict f hf ≫ socleι M = f := by
  ext x
  rfl

/-- The restriction of a graded morphism to the socles. -/
def socleMap (f : M ⟶ N) : socle M ⟶ socle N :=
  socleCodRestrict (socleι M ≫ f) <| by
    rintro _ ⟨x, rfl⟩
    exact map_socleSubmodule_le f (Submodule.mem_map_of_mem x.property)

@[simp]
theorem socleMap_apply (f : M ⟶ N) (x : socle M) :
    ((socleMap f).hom x : N) = f.hom x :=
  (rfl)

@[reassoc (attr := simp)]
theorem socleMap_comp_socleι (f : M ⟶ N) :
    socleMap f ≫ socleι N = socleι M ≫ f := by
  ext x
  rfl

/-- The graded socle functor. Its object part reduces to `socle`, so that functorial
constructions such as `Functor.mapIso` have the concrete socles as their endpoints. -/
@[expose]
def socleFunctor (𝒜 : ℤ → Submodule k A) : GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{v} 𝒜 where
  obj := socle
  map := socleMap
  map_id M := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- The natural inclusion of the graded socle into the identity functor. -/
def socleInclusion (𝒜 : ℤ → Submodule k A) : socleFunctor 𝒜 ⟶ 𝟭 _ where
  app := socleι
  naturality _ _ f := socleMap_comp_socleι f

@[simp]
theorem socleFunctor_obj (M : GradedModuleCat.{v} 𝒜) :
    (socleFunctor 𝒜).obj M = socle M :=
  (rfl)

@[simp]
theorem socleFunctor_map (f : M ⟶ N) : (socleFunctor 𝒜).map f = socleMap f :=
  (rfl)

@[simp]
theorem socleInclusion_app (M : GradedModuleCat.{v} 𝒜) :
    (socleInclusion 𝒜).app M = socleι M :=
  (rfl)

/-- Every map from a simple graded module factors through the socle. -/
def socleLift {S : GradedModuleCat.{v} 𝒜} [Simple S] (f : S ⟶ M) : S ⟶ socle M :=
  socleCodRestrict f (range_le_socleSubmodule f)

@[simp]
theorem socleLift_apply {S : GradedModuleCat.{v} 𝒜} [Simple S] (f : S ⟶ M) (s : S) :
    ((socleLift f).hom s : M) = f.hom s :=
  (rfl)

@[reassoc (attr := simp)]
theorem socleLift_comp_socleι {S : GradedModuleCat.{v} 𝒜} [Simple S] (f : S ⟶ M) :
    socleLift f ≫ socleι M = f := by
  ext x
  rfl

/-- Factorization of a map from a simple module through the socle is unique. -/
theorem socleLift_unique {S : GradedModuleCat.{v} 𝒜} [Simple S] (f : S ⟶ M)
    (g : S ⟶ socle M) (hg : g ≫ socleι M = f) : g = socleLift f := by
  apply (cancel_mono (socleι M)).1
  simpa using hg

/-- The socle vanishes exactly when every map from a simple graded module vanishes. -/
theorem socleSubmodule_eq_bot_iff (M : GradedModuleCat.{v} 𝒜) :
    socleSubmodule M = ⊥ ↔
      ∀ (S : GradedModuleCat.{v} 𝒜) [Simple S] (f : S ⟶ M), f = 0 := by
  rw [← le_bot_iff, socleSubmodule_le_iff]
  constructor
  · intro h S hS f
    exact hom_ext (by simpa using LinearMap.range_eq_bot.1 (le_bot_iff.1 (h S f)))
  · intro h S hS f
    simp [h S f]

/-- The socle inclusion is an isomorphism exactly when the socle is the whole module. -/
theorem isIso_socleι_iff (M : GradedModuleCat.{v} 𝒜) :
    IsIso (socleι M) ↔ socleSubmodule M = ⊤ := by
  rw [isIso_iff_bijective]
  simp only [hom_socleι, Function.Bijective, Submodule.injective_subtype, true_and,
    ← LinearMap.range_eq_top, Submodule.range_subtype]

end TauCeti.GradedModuleCat

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Limits

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- A nonzero finite-dimensional graded module has nonzero graded socle. -/
theorem socleSubmodule_ne_bot (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M]
    (hM : ¬IsZero M) : socleSubmodule M ≠ ⊥ := by
  obtain ⟨S, i, -, hS, hi⟩ := exists_simple_submodule M hM
  intro h
  have hi₀ := (socleSubmodule_eq_bot_iff M).1 h S i
  exact Simple.not_isZero S (IsZero.of_mono_eq_zero i hi₀)

end TauCeti.GradedModuleCat
