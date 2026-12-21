/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.Logic.Small.Defs
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Extension
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FiniteExact
public import TauCeti.CategoryTheory.GrothendieckGroup.Presentation
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import Mathlib.Logic.Small.Basic
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Marked filtered linearized Frobenius modules

Given a commutative ring `R` with an endomorphism `σ` such that scalar extension along `σ`
preserves finite limits (in particular, any ring automorphism) and a finite tuple
`P : Fin n → FrobeniusModuleCat σ` of graded pieces, a *marked filtered module*
(`TauCeti.FrobeniusModuleCat.MarkedFilteredModule P`) is a finite chain of linearized Frobenius
modules `0 ≅ M₀ ⟶ M₁ ⟶ ⋯ ⟶ Mₙ` together with short exact sequences
`0 → Mᵢ → Mᵢ₊₁ → Pᵢ → 0`.

Morphisms commute with inclusions and markings. By the short five lemma every marked morphism is
an isomorphism, so `MarkedFilteredModule P` is a groupoid. When `Hom(Pⱼ, Pᵢ)` is subsingleton for
all `i < j`, marked morphisms are unique when they exist.

We construct the split object `MarkedFilteredModule.split P`, the change-of-marking action of
`(i : Fin n) → Aut (P i)`, base change along commuting ring homomorphisms for projective graded
pieces, and (via a fixed-carrier model) the small type `MarkedFormalTypeClasses P` of isomorphism
classes. When σ is a ring automorphism, the two-step construction
(`MarkedFilteredModule.ofCocycle`) identifies classes represented by cocycles modulo
coboundaries.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), Definition 2.3.1, §3.1.2, and Appendices A.3 and A.6.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace TauCeti.FrobeniusModuleCat

section MarkedFilteredModule

variable {R : Type u} [CommRing R] {σ : R →+* R} {n : ℕ}

/-- A finite filtration `0 ≅ M₀ ⟶ M₁ ⟶ ⋯ ⟶ Mₙ` of linearized Frobenius modules over `(R, σ)`
equipped with short exact sequences `0 → Mᵢ → Mᵢ₊₁ → Pᵢ → 0` identifying its successive quotients
with `P`. -/
structure MarkedFilteredModule (P : Fin n → FrobeniusModuleCat σ) where
  /-- The filtration steps `M₀, M₁, …, Mₙ`. -/
  step : Fin (n + 1) → FrobeniusModuleCat σ
  /-- The initial step `M₀` is zero. -/
  isZero_zero : IsZero (step 0)
  /-- The inclusion `Mᵢ ⟶ Mᵢ₊₁`. -/
  incl (i : Fin n) : step i.castSucc ⟶ step i.succ
  /-- The marking projection `Mᵢ₊₁ ⟶ Pᵢ`. -/
  proj (i : Fin n) : step i.succ ⟶ P i
  /-- Each inclusion composed with the next projection is zero. -/
  incl_proj (i : Fin n) : incl i ≫ proj i = 0
  /-- Each step sits in a short exact sequence `0 → Mᵢ → Mᵢ₊₁ → Pᵢ → 0`. -/
  shortExact (i : Fin n) : (ShortComplex.mk (incl i) (proj i) (incl_proj i)).ShortExact

namespace MarkedFilteredModule

attribute [reassoc (attr := simp)] incl_proj

variable {P Q W : Fin n → FrobeniusModuleCat σ}

/-- The top object `Mₙ` of a marked filtered module. -/
abbrev top (M : MarkedFilteredModule P) : FrobeniusModuleCat σ := M.step (Fin.last n)

/-- The `i`-th short exact sequence `0 → Mᵢ → Mᵢ₊₁ → Pᵢ → 0`. -/
abbrev stepComplex (M : MarkedFilteredModule P) (i : Fin n) :
    ShortComplex (FrobeniusModuleCat σ) :=
  ShortComplex.mk (M.incl i) (M.proj i) (M.incl_proj i)

-- Fix the carrier types so simp matches the underlying morphism applications.
/-- The filtration projection kills points in the image of the inclusion. -/
@[simp↓] theorem proj_apply_incl (M : MarkedFilteredModule P) (i : Fin n)
    (x : (M.step i.castSucc).carrier) :
    (show (M.step i.succ).carrier ⟶ (P i).carrier from (M.proj i).hom.f)
      ((show (M.step i.castSucc).carrier ⟶ (M.step i.succ).carrier from (M.incl i).hom.f) x) =
        0 := by
  rw [← ModuleCat.comp_apply, ← comp_hom_f, M.incl_proj, zero_hom_f]
  -- Use the underlying linear map of the zero carrier morphism.
  change (0 : (M.step i.castSucc).carrier ⟶ (P i).carrier).hom x = 0
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]

instance mono_incl (M : MarkedFilteredModule P) (i : Fin n) : Mono (M.incl i) :=
  (M.shortExact i).mono_f

instance epi_proj (M : MarkedFilteredModule P) (i : Fin n) : Epi (M.proj i) :=
  (M.shortExact i).epi_g

/-- A morphism of marked filtered modules commutes with the inclusions and the markings. -/
@[ext]
structure Hom (M N : MarkedFilteredModule P) where
  /-- The horizontal map on each filtration step. -/
  stepMap (k : Fin (n + 1)) : M.step k ⟶ N.step k
  /-- Compatibility with the filtration inclusions. -/
  comm_incl (i : Fin n) : M.incl i ≫ stepMap i.succ = stepMap i.castSucc ≫ N.incl i := by
    cat_disch
  /-- Compatibility with the graded markings. -/
  comm_proj (i : Fin n) : stepMap i.succ ≫ N.proj i = M.proj i := by
    cat_disch

attribute [reassoc (attr := simp)] Hom.comm_incl Hom.comm_proj

/-- The category of marked filtered modules with fixed graded tuple `P`. -/
instance : Category (MarkedFilteredModule P) where
  Hom := Hom
  id M := ⟨fun k ↦ 𝟙 (M.step k), fun _ ↦ by simp, fun _ ↦ by simp⟩
  comp f g :=
    ⟨fun k ↦ f.stepMap k ≫ g.stepMap k,
     fun i ↦ by rw [f.comm_incl_assoc, g.comm_incl, Category.assoc],
     fun i ↦ by rw [Category.assoc, g.comm_proj, f.comm_proj]⟩
  id_comp _ := Hom.ext (funext fun _ ↦ Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ ↦ Category.assoc _ _ _)

/-- Extensionality for morphisms of marked filtered modules. -/
@[ext]
theorem hom_ext {M N : MarkedFilteredModule P} {f g : M ⟶ N}
    (h : ∀ k : Fin (n + 1), f.stepMap k = g.stepMap k) : f = g :=
  Hom.ext (funext h)

@[simp]
theorem id_stepMap (M : MarkedFilteredModule P) (k : Fin (n + 1)) :
    (𝟙 M : M ⟶ M).stepMap k = 𝟙 (M.step k) := (rfl)

@[simp]
theorem comp_stepMap {M N K : MarkedFilteredModule P} (f : M ⟶ N) (g : N ⟶ K) (k : Fin (n + 1)) :
    (f ≫ g).stepMap k = f.stepMap k ≫ g.stepMap k := (rfl)

/-- A marked morphism is determined by its map on the top filtration step `Mₙ`. -/
theorem hom_ext_top {M N : MarkedFilteredModule P} {f g : M ⟶ N}
    (h : f.stepMap (Fin.last n) = g.stepMap (Fin.last n)) : f = g := by
  refine hom_ext fun k ↦ ?_
  induction k using Fin.reverseInduction with
  | last => exact h
  | cast i ih => rw [← cancel_mono (N.incl i), ← f.comm_incl, ← g.comm_incl, ih]

/-- The isomorphism induced on a filtration step. -/
def stepIso {M N : MarkedFilteredModule P} (e : M ≅ N) (k : Fin (n + 1)) :
    M.step k ≅ N.step k where
  hom := e.hom.stepMap k
  inv := e.inv.stepMap k
  hom_inv_id := congrArg (fun φ ↦ φ.stepMap k) e.hom_inv_id
  inv_hom_id := congrArg (fun φ ↦ φ.stepMap k) e.inv_hom_id

@[simp] theorem stepIso_hom {M N : MarkedFilteredModule P} (e : M ≅ N) (k : Fin (n + 1)) :
    (stepIso e k).hom = e.hom.stepMap k := (rfl)

@[simp] theorem stepIso_inv {M N : MarkedFilteredModule P} (e : M ≅ N) (k : Fin (n + 1)) :
    (stepIso e k).inv = e.inv.stepMap k := (rfl)


/-- Construct an isomorphism of marked filtered modules from step isomorphisms compatible with
inclusions and markings. -/
def isoMk {M N : MarkedFilteredModule P} (e : ∀ k, M.step k ≅ N.step k)
    (hincl : ∀ i : Fin n, M.incl i ≫ (e i.succ).hom = (e i.castSucc).hom ≫ N.incl i)
    (hproj : ∀ i : Fin n, (e i.succ).hom ≫ N.proj i = M.proj i) : M ≅ N where
  hom := ⟨fun k ↦ (e k).hom, hincl, hproj⟩
  inv :=
    { stepMap := fun k ↦ (e k).inv
      comm_incl := fun i ↦ (CommSq.vert_inv (CommSq.mk (hincl i))).w
      comm_proj := fun i ↦ by rw [← hproj i, Iso.inv_hom_id_assoc] }
  hom_inv_id := hom_ext fun k ↦ (e k).hom_inv_id
  inv_hom_id := hom_ext fun k ↦ (e k).inv_hom_id

@[simp]
theorem isoMk_hom_stepMap {M N : MarkedFilteredModule P} (e : ∀ k, M.step k ≅ N.step k)
    (hincl hproj) (k : Fin (n + 1)) :
    (isoMk e hincl hproj).hom.stepMap k = (e k).hom := (rfl)

@[simp]
theorem isoMk_inv_stepMap {M N : MarkedFilteredModule P} (e : ∀ k, M.step k ≅ N.step k)
    (hincl hproj) (k : Fin (n + 1)) :
    (isoMk e hincl hproj).inv.stepMap k = (e k).inv := (rfl)

/-! ### Split object -/

/-- Recursive partial direct sum `0 ⊞ P₀ ⊞ ⋯ ⊞ P_{k-1}` with `splitStepAux P (k + 1) hk`
definitionally equal to `splitStepAux P k _ ⊞ P ⟨k, hk⟩`. -/
-- Expose the recursive biproduct structure for downstream constructions.
@[expose]
def splitStepAux (P : Fin n → FrobeniusModuleCat σ) :
    ∀ (k : ℕ), k ≤ n → FrobeniusModuleCat σ
  | 0, _ => 0
  | k + 1, hk => splitStepAux P k (Nat.le_of_succ_le hk) ⊞ P ⟨k, hk⟩

/-- The canonical split marked filtered module associated to `P`, with step `k` equal to
`0 ⊞ P₀ ⊞ ⋯ ⊞ P_{k-1}`. -/
-- Expose the defining step objects to type the inclusion and projection formulas.
@[expose]
def split (P : Fin n → FrobeniusModuleCat σ) : MarkedFilteredModule P where
  step k := splitStepAux P k.val (Nat.le_of_lt_succ k.isLt)
  isZero_zero := Limits.isZero_zero (FrobeniusModuleCat σ)
  incl _ := biprod.inl
  proj _ := biprod.snd
  incl_proj _ := biprod.inl_snd
  shortExact _ := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

@[simp] theorem split_step_zero (P : Fin n → FrobeniusModuleCat σ) : (split P).step 0 = 0 := (rfl)
@[simp] theorem split_step_succ (P : Fin n → FrobeniusModuleCat σ) (i : Fin n) :
    (split P).step i.succ = ((split P).step i.castSucc ⊞ P i) := (rfl)

@[simp] theorem split_incl (P : Fin n → FrobeniusModuleCat σ) (i : Fin n) :
    (split P).incl i = biprod.inl := (rfl)
@[simp] theorem split_proj (P : Fin n → FrobeniusModuleCat σ) (i : Fin n) :
    (split P).proj i = biprod.snd := (rfl)

/-! ### Transport of gradings and change-of-marking action -/

/-- Transport marked filtered modules along graded isomorphisms `e i : P i ≅ Q i`. -/
-- Expose the unchanged steps and inclusions for the projection formulas.
@[expose]
def mapGrading (e : ∀ i, P i ≅ Q i) :
    MarkedFilteredModule P ⥤ MarkedFilteredModule Q where
  obj M :=
    { step := M.step
      isZero_zero := M.isZero_zero
      incl := M.incl
      proj := fun i ↦ M.proj i ≫ (e i).hom
      incl_proj := fun i ↦ by rw [← Category.assoc, M.incl_proj i, Limits.zero_comp]
      shortExact := fun i ↦
        ShortComplex.shortExact_of_iso
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (e i) (by simp) (by simp) :
            M.stepComplex i ≅ ShortComplex.mk (M.incl i) (M.proj i ≫ (e i).hom)
              (by rw [← Category.assoc, M.incl_proj i, Limits.zero_comp]))
          (M.shortExact i) }
  map f :=
    { stepMap := f.stepMap
      comm_incl := f.comm_incl
      comm_proj := fun i ↦ by simp [f.comm_proj_assoc] }
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

@[simp] theorem mapGrading_obj_step (e : ∀ i, P i ≅ Q i) (M : MarkedFilteredModule P)
    (k : Fin (n + 1)) : ((mapGrading e).obj M).step k = M.step k := (rfl)
@[simp] theorem mapGrading_obj_incl (e : ∀ i, P i ≅ Q i) (M : MarkedFilteredModule P) (i : Fin n) :
    ((mapGrading e).obj M).incl i = M.incl i := (rfl)
@[simp] theorem mapGrading_obj_proj (e : ∀ i, P i ≅ Q i) (M : MarkedFilteredModule P) (i : Fin n) :
    ((mapGrading e).obj M).proj i = M.proj i ≫ (e i).hom := (rfl)
@[simp] theorem mapGrading_map_stepMap (e : ∀ i, P i ≅ Q i) {M N : MarkedFilteredModule P}
    (f : M ⟶ N) (k : Fin (n + 1)) : ((mapGrading e).map f).stepMap k = f.stepMap k := (rfl)

/-- Transporting along identity graded isomorphisms is the identity on objects. -/
@[simp]
theorem mapGrading_refl_obj (M : MarkedFilteredModule P) :
    (mapGrading fun i ↦ Iso.refl (P i)).obj M = M := by
  cases M; simp [mapGrading]

/-- Transporting along composite graded isomorphisms composes the transports on objects. -/
theorem mapGrading_trans_obj (e₁ : ∀ i, P i ≅ Q i) (e₂ : ∀ i, Q i ≅ W i)
    (M : MarkedFilteredModule P) :
    (mapGrading fun i ↦ e₁ i ≪≫ e₂ i).obj M =
      (mapGrading e₂).obj ((mapGrading e₁).obj M) := by
  cases M; simp [mapGrading, Category.assoc]

/-- Componentwise isomorphism between `split P` and `split Q` induced by `e i : P i ≅ Q i`. -/
def splitStepIso (e : ∀ i, P i ≅ Q i) :
    ∀ (k : ℕ) (hk : k ≤ n), splitStepAux P k hk ≅ splitStepAux Q k hk
  | 0, _ => Iso.refl (0 : FrobeniusModuleCat σ)
  | k + 1, hk => biprod.mapIso (splitStepIso e k (Nat.le_of_succ_le hk)) (e ⟨k, hk⟩)

theorem splitStepIso_zero (e : ∀ i, P i ≅ Q i) (h : 0 ≤ n) :
    splitStepIso e 0 h = Iso.refl 0 := (rfl)

theorem splitStepIso_succ (e : ∀ i, P i ≅ Q i) (k : ℕ) (hk : k + 1 ≤ n) :
    splitStepIso e (k + 1) hk =
      biprod.mapIso (splitStepIso e k (Nat.le_of_succ_le hk)) (e ⟨k, hk⟩) := (rfl)

/-- Graded isomorphisms induce an isomorphism between the corresponding split objects. -/
def mapGradingSplitIso (e : ∀ i, P i ≅ Q i) :
    (mapGrading e).obj (split P) ≅ split Q :=
  isoMk (fun k ↦ splitStepIso e k.val (Nat.le_of_lt_succ k.isLt))
    (fun _ ↦ biprod.inl_map _ _)
    (fun _ ↦ biprod.map_snd _ _)

@[simp] theorem mapGradingSplitIso_hom_stepMap
    (e : ∀ i, P i ≅ Q i)
    (k : Fin (n + 1)) :
    (mapGradingSplitIso e).hom.stepMap k =
      (splitStepIso e k.val (Nat.le_of_lt_succ k.isLt)).hom := by
  rfl

@[simp] theorem mapGradingSplitIso_inv_stepMap
    (e : ∀ i, P i ≅ Q i)
    (k : Fin (n + 1)) :
    (mapGradingSplitIso e).inv.stepMap k =
      (splitStepIso e k.val (Nat.le_of_lt_succ k.isLt)).inv := by
  rfl

/-- Change of marking acts on marked filtered modules by postcomposing each projection with the
corresponding graded automorphism. -/
instance : MulAction ((i : Fin n) → Aut (P i)) (MarkedFilteredModule P) where
  smul h M := (mapGrading fun i ↦ (h i).asIso).obj M
  one_smul M := mapGrading_refl_obj M
  mul_smul h₁ h₂ M := by
    have hmul : (fun i ↦ (h₁ i * h₂ i).asIso) = fun i ↦ (h₂ i).asIso ≪≫ (h₁ i).asIso :=
      by simp only [Aut.mul_asIso]
    -- Unfold `•` to `mapGrading` before rewriting with `hmul`.
    change (mapGrading fun i ↦ (h₁ i * h₂ i).asIso).obj M =
      (mapGrading fun i ↦ (h₁ i).asIso).obj ((mapGrading fun i ↦ (h₂ i).asIso).obj M)
    rw [hmul, mapGrading_trans_obj]

theorem smul_def (h : (i : Fin n) → Aut (P i)) (M : MarkedFilteredModule P) :
    h • M = (mapGrading fun i ↦ (h i).asIso).obj M := (rfl)

@[simp] theorem smul_step (h : ∀ i, Aut (P i)) (M : MarkedFilteredModule P) (k : Fin (n + 1)) :
    (h • M).step k = M.step k := (rfl)

@[simp] theorem smul_incl (h : ∀ i, Aut (P i)) (M : MarkedFilteredModule P) (i : Fin n) :
    (h • M).incl i = M.incl i := (rfl)

@[simp] theorem smul_proj (h : ∀ i, Aut (P i)) (M : MarkedFilteredModule P) (i : Fin n) :
    (h • M).proj i = M.proj i ≫ (h i).asIso.hom := (rfl)

/-- Every change of marking fixes the split object up to isomorphism. -/
theorem nonempty_smul_split_iso (h : (i : Fin n) → Aut (P i)) :
    Nonempty (h • split P ≅ split P) :=
  ⟨mapGradingSplitIso fun i ↦ (h i).asIso⟩

/-- Characterization of when a change of marking carries `M` into the isomorphism class of `N`. -/
theorem nonempty_smul_iso_iff (h : (i : Fin n) → Aut (P i)) (M N : MarkedFilteredModule P) :
    Nonempty (h • M ≅ N) ↔
      ∃ (e : ∀ k : Fin (n + 1), M.step k ≅ N.step k),
        (∀ i : Fin n, M.incl i ≫ (e i.succ).hom = (e i.castSucc).hom ≫ N.incl i) ∧
        ∀ i : Fin n, (e i.succ).hom ≫ N.proj i = M.proj i ≫ (h i).asIso.hom :=
  ⟨fun ⟨α⟩ ↦ ⟨stepIso (M := h • M) α, α.hom.comm_incl, α.hom.comm_proj⟩,
   fun ⟨e, hincl, hproj⟩ ↦ ⟨isoMk e hincl hproj⟩⟩

/-- The underlying module of the initial filtration step is trivial. -/
theorem subsingleton_step_zero (M : MarkedFilteredModule P) : Subsingleton (M.step 0).carrier :=
  ModuleCat.isZero_iff_subsingleton.mp ((forget σ).map_isZero M.isZero_zero)

section SplitBaseChange

variable {S : Type u} [CommRing S] {τ : S →+* S}

/-- The base change comparison for a partial direct sum. -/
def extendScalarsSplitStepIso (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (FrobeniusModuleCat.extendScalars f hf).obj (splitStepAux P k hk) ≅
        splitStepAux (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i)) k hk
  | 0, _ =>
    IsZero.iso
      ((FrobeniusModuleCat.extendScalars f hf).map_isZero (Limits.isZero_zero _))
      (Limits.isZero_zero _)
  | k + 1, hk =>
    have : PreservesBinaryBiproducts (FrobeniusModuleCat.extendScalars f hf) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    (FrobeniusModuleCat.extendScalars f hf).mapBiprod
      (splitStepAux P k (Nat.le_of_succ_le hk)) (P ⟨k, hk⟩) ≪≫
      biprod.mapIso (extendScalarsSplitStepIso f hf k (Nat.le_of_succ_le hk)) (Iso.refl _)

theorem extendScalarsSplitStepIso_zero (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (h : 0 ≤ n) :
    extendScalarsSplitStepIso (P := P) f hf 0 h =
      IsZero.iso ((FrobeniusModuleCat.extendScalars f hf).map_isZero (Limits.isZero_zero _))
        (Limits.isZero_zero _) := (rfl)

theorem extendScalarsSplitStepIso_succ (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (k : ℕ) (hk : k + 1 ≤ n) :
    extendScalarsSplitStepIso (P := P) f hf (k + 1) hk =
      let F := FrobeniusModuleCat.extendScalars f hf
      have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts _
      F.mapBiprod (splitStepAux P k (Nat.le_of_succ_le hk)) (P ⟨k, hk⟩) ≪≫
        biprod.mapIso (extendScalarsSplitStepIso f hf k (Nat.le_of_succ_le hk))
          (Iso.refl _) := (rfl)

@[simp]
theorem extendScalarsSplitStepIso_incl (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (k : ℕ) (hk : k + 1 ≤ n) :
    (FrobeniusModuleCat.extendScalars f hf).map
        (biprod.inl : splitStepAux P k (Nat.le_of_succ_le hk) ⟶
          splitStepAux P k (Nat.le_of_succ_le hk) ⊞ P ⟨k, hk⟩) ≫
      (extendScalarsSplitStepIso f hf (k + 1) hk).hom =
      (extendScalarsSplitStepIso f hf k (Nat.le_of_succ_le hk)).hom ≫ biprod.inl := by
  let F := FrobeniusModuleCat.extendScalars f hf
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  let X := splitStepAux P k (Nat.le_of_succ_le hk)
  let Y := P ⟨k, hk⟩
  let e := extendScalarsSplitStepIso (P := P) f hf k (Nat.le_of_succ_le hk)
  have hcomp : F.map (biprod.inl : X ⟶ X ⊞ Y) ≫ (F.mapBiprod X Y).hom = biprod.inl := by
    rw [Functor.mapBiprod_hom, Functor.map_biprod_inl_comp_biprod_lift_map]
  have h : (F.map (biprod.inl : X ⟶ X ⊞ Y) ≫ (F.mapBiprod X Y).hom) ≫
      biprod.map e.hom (𝟙 (F.obj Y)) = e.hom ≫ biprod.inl := by
    rw [hcomp, biprod.inl_map]
  exact (Category.assoc _ _ _).symm.trans h

@[simp]
theorem extendScalarsSplitStepIso_proj (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (k : ℕ) (hk : k + 1 ≤ n) :
    (extendScalarsSplitStepIso f hf (k + 1) hk).hom ≫
        (biprod.snd :
          splitStepAux (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i)) k
              (Nat.le_of_succ_le hk) ⊞
            (FrobeniusModuleCat.extendScalars f hf).obj (P ⟨k, hk⟩) ⟶
            (FrobeniusModuleCat.extendScalars f hf).obj (P ⟨k, hk⟩)) =
      (FrobeniusModuleCat.extendScalars f hf).map biprod.snd := by
  let F := FrobeniusModuleCat.extendScalars f hf
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  let X := splitStepAux P k (Nat.le_of_succ_le hk)
  let Y := P ⟨k, hk⟩
  let e := extendScalarsSplitStepIso (P := P) f hf k (Nat.le_of_succ_le hk)
  have h : (F.mapBiprod X Y).hom ≫ (biprod.map e.hom (𝟙 (F.obj Y)) ≫ biprod.snd) =
      F.map (biprod.snd : X ⊞ Y ⟶ Y) := by
    rw [biprod.map_snd, Category.comp_id, CategoryTheory.Functor.mapBiprod_hom, biprod.lift_snd]
  exact (Category.assoc _ _ _).trans h

-- At the successor step the biproduct is only definitionally equal to the recursive step.
-- Here `reassoc` leaves both composites left-associated, so the generated lemmas fail
-- `simpNF` and do not rewrite `a ≫ b ≫ g`. State the two right-associated forms explicitly.
@[simp]
theorem extendScalarsSplitStepIso_incl_assoc (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (k : ℕ) (hk : k + 1 ≤ n) {Z : FrobeniusModuleCat τ}
    (g : splitStepAux (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i))
      (k + 1) hk ⟶ Z) :
    (FrobeniusModuleCat.extendScalars f hf).map
        (biprod.inl : splitStepAux P k (Nat.le_of_succ_le hk) ⟶
          splitStepAux P k (Nat.le_of_succ_le hk) ⊞ P ⟨k, hk⟩) ≫
      (extendScalarsSplitStepIso f hf (k + 1) hk).hom ≫ g =
      (extendScalarsSplitStepIso f hf k (Nat.le_of_succ_le hk)).hom ≫ biprod.inl ≫ g := by
  erw [← Category.assoc, extendScalarsSplitStepIso_incl, Category.assoc]

@[simp]
theorem extendScalarsSplitStepIso_proj_assoc (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (k : ℕ) (hk : k + 1 ≤ n) {Z : FrobeniusModuleCat τ}
    (g : (FrobeniusModuleCat.extendScalars f hf).obj (P ⟨k, hk⟩) ⟶ Z) :
    (extendScalarsSplitStepIso f hf (k + 1) hk).hom ≫
        (biprod.snd :
          splitStepAux (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i)) k
              (Nat.le_of_succ_le hk) ⊞
            (FrobeniusModuleCat.extendScalars f hf).obj (P ⟨k, hk⟩) ⟶
            (FrobeniusModuleCat.extendScalars f hf).obj (P ⟨k, hk⟩)) ≫ g =
      (FrobeniusModuleCat.extendScalars f hf).map biprod.snd ≫ g := by
  erw [← Category.assoc, extendScalarsSplitStepIso_proj]
  rfl

end SplitBaseChange

section BalancedBase

variable [Balanced (FrobeniusModuleCat σ)]

/-- Maps into a filtration step vanish if maps to each of its graded pieces vanish. -/
theorem subsingleton_hom_step_of_subsingleton_gradedHom
    (M : MarkedFilteredModule P) (X : FrobeniusModuleCat σ) (k : Fin (n + 1))
    (hHom : ∀ i : Fin n, i.val < k.val → Subsingleton (X ⟶ P i)) :
    Subsingleton (X ⟶ M.step k) := by
  induction k using Fin.induction with
  | zero => exact ⟨fun a b ↦ M.isZero_zero.eq_of_tgt a b⟩
  | succ i ih =>
      have := ih fun j hj ↦ hHom j (Nat.lt_succ_of_lt hj)
      have := hHom i (Nat.lt_succ_self _)
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨c, hc⟩ := (M.shortExact i).exact.lift' (a - b) (Subsingleton.elim _ _)
      exact sub_eq_zero.mp (by rw [← hc, Subsingleton.elim c 0, Limits.zero_comp])

/-- Under graded Hom-vanishing `Hom(Pⱼ, Pᵢ) = 0` for `i < j`, a marked morphism between two
marked filtered modules is unique when it exists. -/
theorem subsingleton_hom_of_subsingleton_gradedHom
    (hHom : ∀ i j : Fin n, i < j → Subsingleton (P j ⟶ P i))
    (M N : MarkedFilteredModule P) : Subsingleton (M ⟶ N) := by
  refine ⟨fun f g ↦ hom_ext fun k ↦ ?_⟩
  induction k using Fin.induction with
  | zero => exact N.isZero_zero.eq_of_tgt _ _
  | succ i ih =>
    let d : M.step i.succ ⟶ N.step i.succ := f.stepMap i.succ - g.stepMap i.succ
    have hpre : M.incl i ≫ d = 0 := by
      simp only [d, Preadditive.comp_sub, f.comm_incl, g.comm_incl, ih, sub_self]
    obtain ⟨h, hh⟩ := (M.shortExact i).exact.desc' d hpre
    have hh_proj : h ≫ N.proj i = 0 := by
      rw [← cancel_epi (M.proj i), comp_zero, ← Category.assoc, hh]
      simp only [d, Preadditive.sub_comp, f.comm_proj, g.comm_proj, sub_self]
    obtain ⟨h', hh'⟩ := (N.shortExact i).exact.lift' h hh_proj
    have := N.subsingleton_hom_step_of_subsingleton_gradedHom (P i) i.castSucc
      fun j hj ↦ hHom j i (Fin.lt_def.mpr hj)
    exact sub_eq_zero.mp (hh.symm.trans (by rw [← hh', Subsingleton.elim h' 0,
      Limits.zero_comp, Limits.comp_zero]))

/-- Every step map of a marked morphism is an isomorphism (by the short five lemma). -/
instance isIso_stepMap {M N : MarkedFilteredModule P} (f : M ⟶ N) :
    ∀ k : Fin (n + 1), IsIso (f.stepMap k) :=
  Fin.induction
    (IsZero.isIso M.isZero_zero N.isZero_zero (f.stepMap 0))
    (fun i ih ↦ by
      have := ih
      let φ : M.stepComplex i ⟶ N.stepComplex i :=
        { τ₁ := f.stepMap i.castSucc, τ₂ := f.stepMap i.succ, τ₃ := 𝟙 (P i),
          comm₁₂ := (f.comm_incl i).symm, comm₂₃ := by simp [f.comm_proj i] }
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ (M.shortExact i) (N.shortExact i))

/-- Marked filtered modules form a groupoid: every marked morphism is an isomorphism. -/
instance : Groupoid (MarkedFilteredModule P) :=
  Groupoid.ofIsIso fun {M N : MarkedFilteredModule P} (f : M ⟶ N) ↦ by
    let e := isoMk (M := M) (N := N) (fun k ↦ asIso (f.stepMap k)) f.comm_incl f.comm_proj
    have he : e.hom = f := hom_ext fun k ↦ isoMk_hom_stepMap _ _ _ k
    exact he ▸ e.isIso_hom

@[simp]
theorem inv_stepMap {M N : MarkedFilteredModule P} (f : M ⟶ N) (k : Fin (n + 1)) :
    (inv f).stepMap k = inv (f.stepMap k) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← comp_stepMap, IsIso.hom_inv_id, id_stepMap]

end BalancedBase

section AbelianBase

variable [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]

/-- Finite generation of all graded pieces propagates to every filtration step. -/
instance finite_step (M : MarkedFilteredModule P) [∀ i, Module.Finite R (P i).carrier] :
    ∀ k : Fin (n + 1), Module.Finite R (M.step k).carrier :=
  Fin.induction
    (by
      have := M.subsingleton_step_zero
      infer_instance)
    (fun i ih ↦ by
      have := ih
      exact isFG_iff.mp ((isFG σ).prop_X₂_of_shortExact (M.shortExact i)
        (isFG_iff.mpr ih) (isFG_iff.mpr inferInstance)))

/-- A projective graded piece splits the carrier of its filtration step as a product. -/
def stepCarrierIsoProd (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] :
    (M.step i.succ).carrier ≅ ModuleCat.of R ((M.step i.castSucc).carrier × (P i).carrier) :=
  ((M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective
    (hp := inferInstance)).isoBinaryBiproduct ≪≫
    ModuleCat.biprodIsoProd _ _

/-- The section of the carrier projection chosen from projectivity of the graded piece. -/
def stepCarrierSection (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] : (P i).carrier ⟶ (M.step i.succ).carrier :=
  ((M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)).s

/-- The retraction of the carrier inclusion associated with the chosen projective splitting. -/
def stepCarrierRetraction (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] : (M.step i.succ).carrier ⟶ (M.step i.castSucc).carrier :=
  ((M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)).r

-- Use the same carrier types as the inverse product comparison so the simp rules match.
/-- The projection recovers a point lifted by the chosen splitting section. -/
@[simp↓] theorem proj_apply_stepCarrierSection (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] (y : (P i).carrier) :
    (show (M.step i.succ).carrier ⟶ (P i).carrier from (M.proj i).hom.f)
      (M.stepCarrierSection i y) = y := by
  let sp := (M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)
  -- The projection of the forgotten short complex is the underlying carrier projection.
  have h : M.stepCarrierSection i ≫ (M.proj i).hom.f = 𝟙 (P i).carrier := sp.s_g
  rw [← ModuleCat.comp_apply, h, ModuleCat.id_apply]

/-- The chosen retraction recovers a point in the previous filtration step. -/
@[simp↓] theorem stepCarrierRetraction_apply_incl (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] (x : (M.step i.castSucc).carrier) :
    M.stepCarrierRetraction i
      ((show (M.step i.castSucc).carrier ⟶ (M.step i.succ).carrier from (M.incl i).hom.f) x) =
        x := by
  let sp := (M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)
  -- The inclusion of the forgotten short complex is the underlying carrier inclusion.
  have h : (M.incl i).hom.f ≫ M.stepCarrierRetraction i = 𝟙 (M.step i.castSucc).carrier := sp.f_r
  rw [← ModuleCat.comp_apply, h, ModuleCat.id_apply]

/-- The chosen retraction vanishes on points in the image of the splitting section. -/
@[simp↓] theorem stepCarrierRetraction_apply_stepCarrierSection (M : MarkedFilteredModule P)
    (i : Fin n) [Module.Projective R (P i).carrier] (y : (P i).carrier) :
    M.stepCarrierRetraction i (M.stepCarrierSection i y) = 0 := by
  let sp := (M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)
  have h : M.stepCarrierSection i ≫ M.stepCarrierRetraction i = 0 := sp.s_r
  rw [← ModuleCat.comp_apply, h]
  -- Use the underlying linear map of the zero carrier morphism.
  change (0 : (P i).carrier ⟶ (M.step i.castSucc).carrier).hom y = 0
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]

-- Match applications before simp descends into the dependent morphism coercions.
/-- The inverse product comparison adds the filtration inclusion and the splitting section. -/
@[simp↓] theorem stepCarrierIsoProd_inv_apply (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] (x : (M.step i.castSucc).carrier) (y : (P i).carrier) :
    (stepCarrierIsoProd M i).inv (x, y) = (M.incl i).hom.f x + M.stepCarrierSection i y := by
  let sp := (M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)
  let s := M.stepCarrierSection i
  let e := ModuleCat.biprodIsoProd (M.step i.castSucc).carrier (P i).carrier
  -- The comparison is the splitting isomorphism followed by `e`. Its section is `sp.s`,
  -- and the first map of the forgotten short complex is `(M.incl i).hom.f`.
  have hinv : (stepCarrierIsoProd M i).inv = e.inv ≫ biprod.desc (M.incl i).hom.f s :=
    (Iso.trans_inv sp.isoBinaryBiproduct e).trans
      (congrArg (e.inv ≫ ·) sp.isoBinaryBiproduct_inv)
  have hdesc : e.hom ≫ ModuleCat.ofHom ((M.incl i).hom.f.hom.coprod s.hom) =
      biprod.desc (M.incl i).hom.f s := ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod _ _
  rw [hinv, ← hdesc, Iso.inv_hom_id_assoc]
  rw [ModuleCat.ofHom_apply, LinearMap.coprod_apply]

/-- The product comparison pairs the splitting retraction with the filtration projection. -/
theorem stepCarrierIsoProd_hom_apply (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] (z : (M.step i.succ).carrier) :
    (stepCarrierIsoProd M i).hom z =
      (M.stepCarrierRetraction i z, (M.proj i).hom.f z) := by
  let sp := (M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)
  let r := M.stepCarrierRetraction i
  let e := ModuleCat.biprodIsoProd (M.step i.castSucc).carrier (P i).carrier
  -- The comparison is the splitting isomorphism followed by `e`. Its retraction is `sp.r`,
  -- and the second map of the forgotten short complex is `(M.proj i).hom.f`.
  have hhom : (stepCarrierIsoProd M i).hom = biprod.lift r (M.proj i).hom.f ≫ e.hom :=
    (Iso.trans_hom sp.isoBinaryBiproduct e).trans
      (congrArg (· ≫ e.hom) sp.isoBinaryBiproduct_hom)
  have hpair : biprod.lift r (M.proj i).hom.f ≫ e.hom =
      ModuleCat.ofHom (r.hom.prod (M.proj i).hom.f.hom) :=
    ModuleCat.biprod_lift_comp_biprodIsoProd_hom r (M.proj i).hom.f
  rw [hhom, hpair, ModuleCat.ofHom_apply, LinearMap.prod_apply, Function.prod_apply]

/-- The first coordinate of the product comparison is the chosen splitting retraction. -/
@[simp↓] theorem stepCarrierIsoProd_hom_apply_fst (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] (z : (M.step i.succ).carrier) :
    ((stepCarrierIsoProd M i).hom z).1 =
      M.stepCarrierRetraction i z :=
  congrArg Prod.fst (stepCarrierIsoProd_hom_apply M i z)

/-- The second coordinate of the product comparison is the filtration projection. -/
@[simp↓] theorem stepCarrierIsoProd_hom_apply_snd (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] (z : (M.step i.succ).carrier) :
    ((stepCarrierIsoProd M i).hom z).2 = (M.proj i).hom.f z :=
  congrArg Prod.snd (stepCarrierIsoProd_hom_apply M i z)

/-- The inverse product comparison sends the first factor to the filtration inclusion. -/
theorem stepCarrierIsoProd_inv_apply_mk_zero (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective R (P i).carrier] (x : (M.step i.castSucc).carrier) :
    (stepCarrierIsoProd M i).inv (x, 0) = (M.incl i).hom.f x := by
  rw [stepCarrierIsoProd_inv_apply, map_zero, add_zero]

/-- Projectivity of all graded pieces propagates to every filtration step. -/
instance projective_step (M : MarkedFilteredModule P) [∀ i, Module.Projective R (P i).carrier] :
    ∀ k : Fin (n + 1), Module.Projective R (M.step k).carrier :=
  Fin.induction
    (by
      have := M.subsingleton_step_zero
      infer_instance)
    (fun i ih ↦ by
      have := ih
      exact Module.Projective.of_equiv (stepCarrierIsoProd M i).toLinearEquiv.symm)

/-! ### Base change along commuting ring homomorphisms -/

section BaseChange

variable {S T : Type u} [CommRing S] [CommRing T] {τ : S →+* S} {υ : T →+* T}
  [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
  [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} υ)]

/-- Base change of a marked filtered module with projective graded pieces along a commuting ring
homomorphism `f : R →+* S`. -/
-- Expose the step objects for the extension-of-scalars projection formulas.
@[expose]
def extendScalars (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] :
    MarkedFilteredModule P ⥤
      MarkedFilteredModule (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i)) where
  obj M :=
    { step := fun k ↦ (FrobeniusModuleCat.extendScalars f hf).obj (M.step k)
      isZero_zero := (FrobeniusModuleCat.extendScalars f hf).map_isZero M.isZero_zero
      incl := fun i ↦ (FrobeniusModuleCat.extendScalars f hf).map (M.incl i)
      proj := fun i ↦ (FrobeniusModuleCat.extendScalars f hf).map (M.proj i)
      incl_proj := fun i ↦ by rw [← Functor.map_comp, M.incl_proj, Functor.map_zero]
      shortExact := fun i ↦
        shortExact_map_extendScalars_of_projective (S₀ := M.stepComplex i) f hf (M.shortExact i) }
  map φ :=
    { stepMap := fun k ↦ (FrobeniusModuleCat.extendScalars f hf).map (φ.stepMap k)
      comm_incl := fun i ↦ by rw [← Functor.map_comp, φ.comm_incl, Functor.map_comp]
      comm_proj := fun i ↦ by rw [← Functor.map_comp, φ.comm_proj] }
  map_id M := hom_ext fun k ↦ (FrobeniusModuleCat.extendScalars f hf).map_id (M.step k)
  map_comp φ ψ := hom_ext fun k ↦ (FrobeniusModuleCat.extendScalars f hf).map_comp _ _

@[simp] theorem extendScalars_obj_step (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P) (k : Fin (n + 1)) :
    ((extendScalars f hf).obj M).step k =
      (FrobeniusModuleCat.extendScalars f hf).obj (M.step k) := (rfl)
@[simp] theorem extendScalars_obj_incl (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P) (i : Fin n) :
    ((extendScalars f hf).obj M).incl i =
      (FrobeniusModuleCat.extendScalars f hf).map (M.incl i) := (rfl)
@[simp] theorem extendScalars_obj_proj (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P) (i : Fin n) :
    ((extendScalars f hf).obj M).proj i =
      (FrobeniusModuleCat.extendScalars f hf).map (M.proj i) := (rfl)

@[simp] theorem extendScalars_map_stepMap (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] {M N : MarkedFilteredModule P} (φ : M ⟶ N)
    (k : Fin (n + 1)) :
    ((extendScalars f hf).map φ).stepMap k =
      (FrobeniusModuleCat.extendScalars f hf).map (φ.stepMap k) := (rfl)

/-- Base change preserves the split marked filtered module up to canonical isomorphism. -/
def extendScalarsSplitIso (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] :
    (extendScalars f hf).obj (split P) ≅
      split (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i)) :=
  isoMk (fun k ↦ extendScalarsSplitStepIso f hf k.val (Nat.le_of_lt_succ k.isLt))
    (fun i ↦ extendScalarsSplitStepIso_incl f hf i.val i.isLt)
    (fun i ↦ extendScalarsSplitStepIso_proj f hf i.val i.isLt)

@[simp] theorem extendScalarsSplitIso_hom_stepMap
    (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier]
    (k : Fin (n + 1)) :
    (extendScalarsSplitIso (P := P) f hf).hom.stepMap k =
      (extendScalarsSplitStepIso (P := P) f hf k.val (Nat.le_of_lt_succ k.isLt)).hom := by
  rfl

@[simp] theorem extendScalarsSplitIso_inv_stepMap
    (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier]
    (k : Fin (n + 1)) :
    (extendScalarsSplitIso (P := P) f hf).inv.stepMap k =
      (extendScalarsSplitStepIso (P := P) f hf k.val (Nat.le_of_lt_succ k.isLt)).inv := by
  rfl

/-- Base change commutes with transporting graded identifications. -/
def extendScalarsMapGradingIso (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] [∀ i, Module.Projective R (Q i).carrier]
    (e : ∀ i, P i ≅ Q i) (M : MarkedFilteredModule P) :
    (extendScalars f hf).obj ((mapGrading e).obj M) ≅
      (mapGrading fun i ↦ (FrobeniusModuleCat.extendScalars f hf).mapIso (e i)).obj
        ((extendScalars f hf).obj M) :=
  isoMk (fun k ↦ Iso.refl ((FrobeniusModuleCat.extendScalars f hf).obj (M.step k)))
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun i ↦ (Category.id_comp _).trans
      ((FrobeniusModuleCat.extendScalars f hf).map_comp (M.proj i) (e i).hom).symm)

@[simp] theorem extendScalarsMapGradingIso_hom_stepMap
    (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] [∀ i, Module.Projective R (Q i).carrier]
    (e : ∀ i, P i ≅ Q i) (M : MarkedFilteredModule P)
    (k : Fin (n + 1)) :
    (extendScalarsMapGradingIso f hf e M).hom.stepMap k =
      𝟙 _ := by
  rfl

@[simp] theorem extendScalarsMapGradingIso_inv_stepMap
    (f : R →+* S) (hf : f.comp σ = τ.comp f)
    [∀ i, Module.Projective R (P i).carrier] [∀ i, Module.Projective R (Q i).carrier]
    (e : ∀ i, P i ≅ Q i) (M : MarkedFilteredModule P)
    (k : Fin (n + 1)) :
    (extendScalarsMapGradingIso f hf e M).inv.stepMap k =
      𝟙 _ := by
  rfl

/-- Base change of `M` along the identity ring homomorphism is isomorphic to `M`
after identifying the graded pieces via `extendScalarsId`. -/
def extendScalarsIdIso (h : (RingHom.id R).comp σ = σ.comp (RingHom.id R))
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P) :
    (mapGrading fun i ↦ (extendScalarsId h).app (P i)).obj
      ((extendScalars (RingHom.id R) h).obj M) ≅ M :=
  isoMk (fun k ↦ (extendScalarsId h).app (M.step k))
    (fun i ↦ (extendScalarsId h).hom.naturality (M.incl i))
    (fun i ↦ by
      rw [mapGrading_obj_proj, extendScalars_obj_proj, Iso.app_hom, Iso.app_hom]
      exact ((extendScalarsId h).hom.naturality (M.proj i)).symm)

@[simp] theorem extendScalarsIdIso_hom_stepMap
    (h : (RingHom.id R).comp σ = σ.comp (RingHom.id R))
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P)
    (k : Fin (n + 1)) :
    (extendScalarsIdIso h M).hom.stepMap k =
      ((extendScalarsId h).app (M.step k)).hom := by
  rfl

@[simp] theorem extendScalarsIdIso_inv_stepMap
    (h : (RingHom.id R).comp σ = σ.comp (RingHom.id R))
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P)
    (k : Fin (n + 1)) :
    (extendScalarsIdIso h M).inv.stepMap k =
      ((extendScalarsId h).app (M.step k)).inv := by
  rfl

/-- Iterated base change of `M` is isomorphic to base change along the composite ring
homomorphism after identifying the graded pieces via `extendScalarsComp`. -/
def extendScalarsCompIso (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g)
    (hfg : (g.comp f).comp σ = υ.comp (g.comp f))
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P) :
    (mapGrading fun i ↦ (extendScalarsComp f hf g hg hfg).app (P i)).obj
      ((extendScalars (g.comp f) hfg).obj M) ≅
      (extendScalars g hg).obj ((extendScalars f hf).obj M) :=
  isoMk (fun k ↦ (extendScalarsComp f hf g hg hfg).app (M.step k))
    (fun i ↦ (extendScalarsComp f hf g hg hfg).hom.naturality (M.incl i))
    (fun i ↦ by
      rw [mapGrading_obj_proj, extendScalars_obj_proj, extendScalars_obj_proj,
        Iso.app_hom, Iso.app_hom]
      exact ((extendScalarsComp f hf g hg hfg).hom.naturality (M.proj i)).symm)

@[simp] theorem extendScalarsCompIso_hom_stepMap
    (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g)
    (hfg : (g.comp f).comp σ = υ.comp (g.comp f))
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P)
    (k : Fin (n + 1)) :
    (extendScalarsCompIso f hf g hg hfg M).hom.stepMap k =
      ((extendScalarsComp f hf g hg hfg).app (M.step k)).hom := by
  rfl

@[simp] theorem extendScalarsCompIso_inv_stepMap
    (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g)
    (hfg : (g.comp f).comp σ = υ.comp (g.comp f))
    [∀ i, Module.Projective R (P i).carrier] (M : MarkedFilteredModule P)
    (k : Fin (n + 1)) :
    (extendScalarsCompIso f hf g hg hfg M).inv.stepMap k =
      ((extendScalarsComp f hf g hg hfg).app (M.step k)).inv := by
  rfl

end BaseChange

/-! ### Fixed-carrier model and smallness of isomorphism classes -/

private structure FixedCarrierMarked (P : Fin n → FrobeniusModuleCat σ) : Type u where
  linearization (k : Fin (n + 1)) :
    (ModuleCat.extendScalars σ).obj ((splitStepAux P k.val (Nat.le_of_lt_succ k.isLt)).carrier) ≅
      (splitStepAux P k.val (Nat.le_of_lt_succ k.isLt)).carrier
  incl (i : Fin n) :
    (⟨(splitStepAux P i.castSucc.val (Nat.le_of_lt_succ i.castSucc.isLt)).carrier,
      linearization i.castSucc⟩ : FrobeniusModuleCat σ) ⟶
    ⟨(splitStepAux P i.succ.val (Nat.le_of_lt_succ i.succ.isLt)).carrier, linearization i.succ⟩
  proj (i : Fin n) :
    (⟨(splitStepAux P i.succ.val (Nat.le_of_lt_succ i.succ.isLt)).carrier,
      linearization i.succ⟩ : FrobeniusModuleCat σ) ⟶ P i
  incl_proj (i : Fin n) : incl i ≫ proj i = 0
  shortExact (i : Fin n) : (ShortComplex.mk (incl i) (proj i) (incl_proj i)).ShortExact

private def FixedCarrierMarked.toMarkedFilteredModule (x : FixedCarrierMarked P) :
    MarkedFilteredModule P where
  step k := ⟨(splitStepAux P k.val (Nat.le_of_lt_succ k.isLt)).carrier, x.linearization k⟩
  isZero_zero :=
    (forget σ).isZero_of_isZero_obj
      -- Forgetting the linearization leaves precisely the carrier of split step zero.
      (show IsZero ((forget σ).obj ((split P).step 0)) from
        (forget σ).map_isZero (split P).isZero_zero)
  incl := x.incl
  proj := x.proj
  incl_proj := x.incl_proj
  shortExact := x.shortExact

private theorem exists_iso_splitStepCarrier (M : MarkedFilteredModule P)
    [∀ i, Module.Projective R (P i).carrier] :
    ∀ (k : ℕ) (hk : k ≤ n),
      Nonempty ((M.step ⟨k, Nat.lt_succ_of_le hk⟩).carrier ≅ (splitStepAux P k hk).carrier)
  | 0, _ =>
    ⟨((forget σ).map_isZero M.isZero_zero).iso
      ((forget σ).map_isZero (split P).isZero_zero)⟩
  | k + 1, hk => by
    obtain ⟨ek⟩ := exists_iso_splitStepCarrier M k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    exact ⟨stepCarrierIsoProd M i ≪≫
      (ek.toLinearEquiv.prodCongr (LinearEquiv.refl R (P i).carrier)).toModuleIso ≪≫
      (stepCarrierIsoProd (split P) i).symm⟩

private theorem exists_fixedCarrierMarked_iso (M : MarkedFilteredModule P)
    [∀ i, Module.Projective R (P i).carrier] :
    ∃ x : FixedCarrierMarked P, Nonempty (x.toMarkedFilteredModule ≅ M) := by
  let e (k : Fin (n + 1)) :=
    (exists_iso_splitStepCarrier M k.val (Nat.le_of_lt_succ k.isLt)).some
  let lin (k : Fin (n + 1)) :=
    (ModuleCat.extendScalars σ).mapIso (e k).symm ≪≫ (M.step k).linearization ≪≫ e k
  let step' (k : Fin (n + 1)) : FrobeniusModuleCat σ :=
    ⟨(splitStepAux P k.val (Nat.le_of_lt_succ k.isLt)).carrier, lin k⟩
  let φ (k : Fin (n + 1)) : step' k ≅ M.step k :=
    FrobeniusModuleCat.isoMk (e k).symm (by
      simp only [step', lin, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        CategoryTheory.Functor.mapIso_hom, Iso.symm_hom])
  let x : FixedCarrierMarked P :=
    { linearization := lin
      incl := fun i ↦ (φ i.castSucc).hom ≫ M.incl i ≫ (φ i.succ).inv
      proj := fun i ↦ (φ i.succ).hom ≫ M.proj i
      incl_proj := fun i ↦ by
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, M.incl_proj, comp_zero]
      shortExact := fun i ↦
        ShortComplex.shortExact_of_iso
          (ShortComplex.isoMk (φ i.castSucc).symm (φ i.succ).symm (Iso.refl _)
            (by simp) (by simp) :
            M.stepComplex i ≅
              ShortComplex.mk ((φ i.castSucc).hom ≫ M.incl i ≫ (φ i.succ).inv)
                ((φ i.succ).hom ≫ M.proj i)
                (by rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
                  M.incl_proj, comp_zero]))
          (M.shortExact i) }
  exact ⟨x, ⟨isoMk φ (fun i ↦ by simp [x, FixedCarrierMarked.toMarkedFilteredModule])
    (fun i ↦ by simp [x, FixedCarrierMarked.toMarkedFilteredModule])⟩⟩

/-- The projective graded pieces give a small skeleton via the split filtration carriers. -/
instance essentiallySmall [∀ i, Module.Projective R (P i).carrier] :
    EssentiallySmall.{u} (MarkedFilteredModule P) := by
  refine (essentiallySmall_iff _).mpr ⟨?_, inferInstance⟩
  refine small_of_surjective
    (f := fun x : FixedCarrierMarked P ↦ toSkeleton x.toMarkedFilteredModule) ?_
  intro y
  obtain ⟨x, hx⟩ := exists_fixedCarrierMarked_iso ((fromSkeleton _).obj y)
  exact ⟨x, toSkeleton_eq_iff.mpr hx⟩

end AbelianBase

end MarkedFilteredModule

/-- The `u`-small type of isomorphism classes of marked filtered modules with graded pieces `P`. -/
def MarkedFormalTypeClasses (P : Fin n → FrobeniusModuleCat σ)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [∀ i, Module.Projective R (P i).carrier] : Type u :=
  TauCeti.ObjectCode.{u} (MarkedFilteredModule P)

namespace MarkedFormalTypeClasses

variable [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
  {P Q W : Fin n → FrobeniusModuleCat σ}
  [∀ i, Module.Projective R (P i).carrier]
  [∀ i, Module.Projective R (Q i).carrier]
  [∀ i, Module.Projective R (W i).carrier]

/-- The isomorphism class of a marked filtered module. -/
def mk (M : MarkedFilteredModule P) : MarkedFormalTypeClasses P :=
  TauCeti.objectCode M

/-- Two marked filtered modules have the same class iff they are isomorphic. -/
@[simp]
theorem mk_eq_mk_iff {M N : MarkedFilteredModule P} :
    mk M = mk N ↔ Nonempty (M ≅ N) :=
  TauCeti.objectCode_eq_objectCode_iff

/-- Since `MarkedFilteredModule P` is a groupoid, two modules have the same class iff there is a
marked morphism between them. -/
theorem mk_eq_mk_iff_nonempty_hom {M N : MarkedFilteredModule P} :
    mk M = mk N ↔ Nonempty (M ⟶ N) :=
  mk_eq_mk_iff.trans Groupoid.isIsomorphic_iff_nonempty_hom

theorem mk_surjective : Function.Surjective (mk (P := P)) :=
  TauCeti.objectCode_surjective

/-- Induction principle for `MarkedFormalTypeClasses`. -/
@[elab_as_elim]
theorem induction {motive : MarkedFormalTypeClasses P → Prop}
    (h : ∀ M : MarkedFilteredModule P, motive (mk M)) (x : MarkedFormalTypeClasses P) :
    motive x := by
  obtain ⟨M, rfl⟩ := mk_surjective x
  exact h M

/-- The distinguished basepoint given by the split marked filtered module. -/
def basepoint (P : Fin n → FrobeniusModuleCat σ) [∀ i, Module.Projective R (P i).carrier] :
    MarkedFormalTypeClasses P :=
  mk (MarkedFilteredModule.split P)

@[simp] theorem mk_split : mk (MarkedFilteredModule.split P) = basepoint P := (rfl)

@[simp] theorem mk_eq_basepoint_iff (M : MarkedFilteredModule P) :
    mk M = basepoint P ↔ Nonempty (M ≅ MarkedFilteredModule.split P) :=
  mk_eq_mk_iff

/-- The action of a functor between marked filtrations on their small class types. -/
def map {S : Type u} [CommRing S] {τ : S →+* S}
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    {m : ℕ} {U : Fin m → FrobeniusModuleCat τ} [∀ i, Module.Projective S (U i).carrier]
    (F : MarkedFilteredModule P ⥤ MarkedFilteredModule U) :
    MarkedFormalTypeClasses P → MarkedFormalTypeClasses U :=
  TauCeti.ObjectCode.map F

@[simp] theorem map_mk {S : Type u} [CommRing S] {τ : S →+* S}
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    {m : ℕ} {U : Fin m → FrobeniusModuleCat τ} [∀ i, Module.Projective S (U i).carrier]
    (F : MarkedFilteredModule P ⥤ MarkedFilteredModule U) (M : MarkedFilteredModule P) :
    map F (mk M) = mk (F.obj M) :=
  TauCeti.ObjectCode.map_objectCode F M

/-- Transport isomorphism classes along graded isomorphisms `e i : P i ≅ Q i`. -/
def mapGrading (e : ∀ i, P i ≅ Q i) :
    MarkedFormalTypeClasses P → MarkedFormalTypeClasses Q :=
  map (MarkedFilteredModule.mapGrading e)

@[simp] theorem mapGrading_mk (e : ∀ i, P i ≅ Q i) (M : MarkedFilteredModule P) :
    mapGrading e (mk M) = mk ((MarkedFilteredModule.mapGrading e).obj M) := map_mk _ M

@[simp] theorem mapGrading_basepoint (e : ∀ i, P i ≅ Q i) :
    mapGrading e (basepoint P) = basepoint Q := by
  rw [basepoint, basepoint, mapGrading_mk, mk_eq_mk_iff]
  exact ⟨MarkedFilteredModule.mapGradingSplitIso e⟩

@[simp] theorem mapGrading_refl (x : MarkedFormalTypeClasses P) :
    mapGrading (fun i ↦ Iso.refl (P i)) x = x := by
  unfold mapGrading map
  rw [TauCeti.ObjectCode.map_congr (G := 𝟭 _)
    (fun M ↦ ⟨eqToIso (MarkedFilteredModule.mapGrading_refl_obj M)⟩)]
  exact TauCeti.ObjectCode.map_id x

theorem mapGrading_trans (e₁ : ∀ i, P i ≅ Q i) (e₂ : ∀ i, Q i ≅ W i)
    (x : MarkedFormalTypeClasses P) :
    mapGrading (fun i ↦ e₁ i ≪≫ e₂ i) x = mapGrading e₂ (mapGrading e₁ x) := by
  unfold mapGrading map
  exact (congrFun (TauCeti.ObjectCode.map_congr
    (F := MarkedFilteredModule.mapGrading (fun i ↦ e₁ i ≪≫ e₂ i))
    (G := MarkedFilteredModule.mapGrading e₁ ⋙ MarkedFilteredModule.mapGrading e₂)
    fun M ↦ ⟨eqToIso (MarkedFilteredModule.mapGrading_trans_obj e₁ e₂ M)⟩) x).trans
    (TauCeti.ObjectCode.map_comp _ _ x)

/-- Change of marking acts on isomorphism classes of marked filtered modules. -/
instance : SMul ((i : Fin n) → Aut (P i)) (MarkedFormalTypeClasses P) where
  smul h := mapGrading fun i ↦ (h i).asIso

theorem smul_def (h : (i : Fin n) → Aut (P i)) (x : MarkedFormalTypeClasses P) :
    h • x = mapGrading (fun i ↦ (h i).asIso) x := (rfl)

@[simp] theorem smul_mk (h : (i : Fin n) → Aut (P i)) (M : MarkedFilteredModule P) :
    h • mk M = mk (h • M) := mapGrading_mk _ M


instance : MulAction ((i : Fin n) → Aut (P i)) (MarkedFormalTypeClasses P) :=
  mk_surjective.mulAction mk fun h M ↦ (smul_mk h M).symm

/-- Every change of marking fixes the split basepoint. -/
@[simp] theorem smul_basepoint (h : (i : Fin n) → Aut (P i)) :
    h • basepoint P = basepoint P := mapGrading_basepoint _

section BaseChange

variable {S : Type u} [CommRing S] {τ : S →+* S}
  [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]

/-- Base change of isomorphism classes along a commuting ring homomorphism `f : R →+* S`. -/
def extendScalars (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    MarkedFormalTypeClasses P →
      MarkedFormalTypeClasses (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i)) :=
  map (MarkedFilteredModule.extendScalars f hf)

@[simp] theorem extendScalars_mk (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (M : MarkedFilteredModule P) :
    extendScalars f hf (mk M) = mk ((MarkedFilteredModule.extendScalars f hf).obj M) :=
  map_mk _ M

@[simp] theorem extendScalars_basepoint (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    extendScalars f hf (basepoint P) =
      basepoint (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).obj (P i)) := by
  rw [basepoint, basepoint, extendScalars_mk, mk_eq_mk_iff]
  exact ⟨MarkedFilteredModule.extendScalarsSplitIso f hf⟩

theorem extendScalars_mapGrading (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (e : ∀ i, P i ≅ Q i) (x : MarkedFormalTypeClasses P) :
    extendScalars f hf (mapGrading e x) =
      mapGrading (fun i ↦ (FrobeniusModuleCat.extendScalars f hf).mapIso (e i))
        (extendScalars f hf x) := by
  induction x using induction with
  | h M =>
    rw [mapGrading_mk, extendScalars_mk, extendScalars_mk, mapGrading_mk, mk_eq_mk_iff]
    exact ⟨MarkedFilteredModule.extendScalarsMapGradingIso f hf e M⟩

/-- Base change is equivariant with respect to the change-of-marking action. -/
theorem extendScalars_smul (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (h : (i : Fin n) → Aut (P i)) (x : MarkedFormalTypeClasses P) :
    extendScalars f hf (h • x) =
      (fun i ↦ Aut.of ((FrobeniusModuleCat.extendScalars f hf).mapIso (h i).asIso)) •
        extendScalars f hf x :=
  extendScalars_mapGrading f hf (fun i ↦ (h i).asIso) x

/-- Base change along the identity ring homomorphism acts as the identity on classes after
identifying the graded pieces via `extendScalarsId`. -/
theorem extendScalars_id (h : (RingHom.id R).comp σ = σ.comp (RingHom.id R))
    (x : MarkedFormalTypeClasses P) :
    mapGrading (Q := P) (fun i ↦ (extendScalarsId h).app (P i))
      (extendScalars (RingHom.id R) h x) = x := by
  induction x using induction with
  | h M =>
    rw [extendScalars_mk, mapGrading_mk, mk_eq_mk_iff]
    exact ⟨MarkedFilteredModule.extendScalarsIdIso h M⟩

/-- Iterated base change agrees on classes with base change along the composite ring homomorphism
after identifying the graded pieces via `extendScalarsComp`. -/
theorem extendScalars_comp {T : Type u} [CommRing T] {υ : T →+* T}
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} υ)]
    (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g)
    (hfg : (g.comp f).comp σ = υ.comp (g.comp f))
    (x : MarkedFormalTypeClasses P) :
    mapGrading (Q := fun i ↦ (FrobeniusModuleCat.extendScalars g hg).obj
        ((FrobeniusModuleCat.extendScalars f hf).obj (P i)))
      (fun i ↦ (extendScalarsComp f hf g hg hfg).app (P i))
      (extendScalars (g.comp f) hfg x) =
      extendScalars g hg (extendScalars f hf x) := by
  induction x using induction with
  | h M =>
    rw [extendScalars_mk, mapGrading_mk, extendScalars_mk, extendScalars_mk, mk_eq_mk_iff]
    exact ⟨MarkedFilteredModule.extendScalarsCompIso f hf g hg hfg M⟩

end BaseChange

end MarkedFormalTypeClasses

end MarkedFilteredModule

/-! ### Two-step cocycle witness -/

instance projective_pair {R : Type u} [CommRing R] {σ : R →+* R}
    (P₀ P₁ : FrobeniusModuleCat σ)
    [Module.Projective R P₀.carrier] [Module.Projective R P₁.carrier] :
    ∀ i, Module.Projective R (![P₀, P₁] i).carrier :=
  Fin.forall_fin_two.mpr ⟨inferInstanceAs (Module.Projective R P₀.carrier),
    inferInstanceAs (Module.Projective R P₁.carrier)⟩

namespace MarkedFilteredModule

section ShortExact

variable {R : Type u} [CommRing R] {σ : R →+* R}
  {P₀ P₁ E : FrobeniusModuleCat σ} {i : P₀ ⟶ E} {p : E ⟶ P₁} {w : i ≫ p = 0}

/-- A short exact sequence gives the marked filtration with steps `0`, `P₀` and `E`. -/
@[expose]
def ofShortExact (h : (ShortComplex.mk i p w).ShortExact) :
    MarkedFilteredModule ![P₀, P₁] where
  step := ![0, P₀, E]
  isZero_zero := Limits.isZero_zero _
  incl
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => i
  proj
    | ⟨0, _⟩ => 𝟙 P₀
    | ⟨1, _⟩ => p
  incl_proj
    | ⟨0, _⟩ => Limits.zero_comp
    | ⟨1, _⟩ => w
  shortExact
    | ⟨0, _⟩ => (ShortComplex.Splitting.ofIsZeroOfIsIso _ (Limits.isZero_zero _)
        (IsIso.id P₀)).shortExact
    | ⟨1, _⟩ => h

@[simp] theorem ofShortExact_step_zero (h : (ShortComplex.mk i p w).ShortExact) :
    (ofShortExact h).step 0 = 0 := (rfl)

@[simp] theorem ofShortExact_step_one (h : (ShortComplex.mk i p w).ShortExact) :
    (ofShortExact h).step 1 = P₀ := (rfl)

@[simp] theorem ofShortExact_step_two (h : (ShortComplex.mk i p w).ShortExact) :
    (ofShortExact h).step 2 = E := (rfl)

@[simp] theorem ofShortExact_incl_zero (h : (ShortComplex.mk i p w).ShortExact) :
    (ofShortExact h).incl 0 = 0 := (rfl)

@[simp] theorem ofShortExact_incl_one (h : (ShortComplex.mk i p w).ShortExact) :
    (ofShortExact h).incl 1 = i := (rfl)

@[simp] theorem ofShortExact_proj_zero (h : (ShortComplex.mk i p w).ShortExact) :
    (ofShortExact h).proj 0 = 𝟙 P₀ := (rfl)

@[simp] theorem ofShortExact_proj_one (h : (ShortComplex.mk i p w).ShortExact) :
    (ofShortExact h).proj 1 = p := (rfl)

/-- A section of a short exact sequence splits its marked filtration. -/
def splitIsoOfShortExactSection [Balanced (FrobeniusModuleCat σ)]
    (h : (ShortComplex.mk i p w).ShortExact) (s : P₁ ⟶ E) (hs : s ≫ p = 𝟙 P₁) :
    split ![P₀, P₁] ≅ ofShortExact h :=
  have hdesc (L : FrobeniusModuleCat σ) :
      biprod.desc ((biprod.snd : L ⊞ P₀ ⟶ P₀) ≫
      i) s ≫ p = biprod.snd := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.assoc, w, comp_zero, biprod.inl_snd]
    · rw [biprod.inr_desc_assoc, hs, biprod.inr_snd]
  let f : split ![P₀, P₁] ⟶ ofShortExact h :=
    { stepMap := fun k ↦ match k with
        | ⟨0, _⟩ => 𝟙 0
        | ⟨1, _⟩ => biprod.snd
        | ⟨2, _⟩ => biprod.desc (biprod.snd ≫ i) s
      comm_incl := fun j ↦ by
        fin_cases j
        -- At j = 0 the source is zero. At j = 1 the inclusion is inl and step two is desc.
        · exact (Limits.isZero_zero _).eq_of_src _ _
        · exact biprod.inl_desc _ _
      comm_proj := fun j ↦ by
        fin_cases j
        -- The projections at 0 and 1 reduce to the identity and p respectively.
        -- The split middle step is 0 ⊞ P₀, so the first summand in hdesc is zero.
        · exact Category.comp_id _
        · exact hdesc 0 }
  asIso f

@[simp] theorem splitIsoOfShortExactSection_hom_stepMap_one [Balanced (FrobeniusModuleCat σ)]
    (h : (ShortComplex.mk i p w).ShortExact) (s : P₁ ⟶ E) (hs : s ≫ p = 𝟙 P₁) :
    (splitIsoOfShortExactSection h s hs).hom.stepMap 1 = biprod.snd := (rfl)

@[simp] theorem splitIsoOfShortExactSection_hom_stepMap_two [Balanced (FrobeniusModuleCat σ)]
    (h : (ShortComplex.mk i p w).ShortExact) (s : P₁ ⟶ E) (hs : s ≫ p = 𝟙 P₁) :
    (splitIsoOfShortExactSection h s hs).hom.stepMap 2 = biprod.desc (biprod.snd ≫ i) s := (rfl)

/-- Marked isomorphisms correspond to isomorphisms fixing both endpoints. -/
theorem nonempty_iso_ofShortExact_iff {E' : FrobeniusModuleCat σ}
    {i' : P₀ ⟶ E'} {p' : E' ⟶ P₁} {w' : i' ≫ p' = 0}
    (h : (ShortComplex.mk i p w).ShortExact) (h' : (ShortComplex.mk i' p' w').ShortExact) :
    Nonempty (ofShortExact h ≅ ofShortExact h') ↔
      ∃ e : ShortComplex.mk i p w ≅ ShortComplex.mk i' p' w',
        e.hom.τ₁ = 𝟙 P₀ ∧ e.hom.τ₃ = 𝟙 P₁ := by
  constructor
  · rintro ⟨e⟩
    -- At index zero, succ is 1 and both ofShortExact projections are identities.
    have h₁ : e.hom.stepMap 1 = 𝟙 P₀ :=
      (Category.comp_id _).symm.trans
        (e.hom.comm_proj 0)
    -- At index one, castSucc and succ select steps 1 and 2, with maps i and p.
    exact ⟨ShortComplex.isoMk (Iso.refl P₀)
      (MarkedFilteredModule.stepIso e 2)
      (Iso.refl P₁)
      (by rw [Iso.refl_hom, ← h₁]
          exact (e.hom.comm_incl 1).symm)
      (e.hom.comm_proj 1), rfl, rfl⟩
  · rintro ⟨e, h₁, h₃⟩
    refine ⟨MarkedFilteredModule.isoMk
      (fun k ↦ match k with
        | ⟨0, _⟩ => Iso.refl 0
        | ⟨1, _⟩ => Iso.refl P₀
        | ⟨2, _⟩ => ShortComplex.π₂.mapIso e) ?_ ?_⟩
    -- The two inclusions reduce to the map from zero and i (respectively i′).
    -- At step two the hom of the mapped iso is e.hom.τ₂.
    · intro j; fin_cases j
      · exact (Limits.isZero_zero _).eq_of_src _ _
      · have hi := e.hom.comm₁₂.symm
        rw [h₁] at hi
        exact hi
    -- Step one is the identity. At step two the projections reduce to p and p′.
    · intro j; fin_cases j
      · exact Category.id_comp _
      · have hp := e.hom.comm₂₃
        rw [h₃, Category.comp_id] at hp
        exact hp

end ShortExact

end MarkedFilteredModule

section TwoStep

variable {R : Type u} [CommRing R] {σ : R ≃+* R}
  (P₀ P₁ : FrobeniusModuleCat (σ : R →+* R))

/-- The two-step marked filtered module `0 → P₀ → cocycleExtension P₀ P₁ c → P₁ → 0` built from
a splitting cocycle `c : P₁ →ₗ[R] P₀`. -/
-- Expose the step objects since the inclusion and projection formulas depend on their types.
@[expose]
def MarkedFilteredModule.ofCocycle (c : P₁.carrier →ₗ[R] P₀.carrier) :
    MarkedFilteredModule ![P₀, P₁] :=
  MarkedFilteredModule.ofShortExact (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

namespace MarkedFilteredModule

@[simp] theorem ofCocycle_step_zero (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).step 0 = 0 :=
  ofShortExact_step_zero (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

@[simp] theorem ofCocycle_step_one (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).step 1 = P₀ :=
  ofShortExact_step_one (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

@[simp] theorem ofCocycle_step_two (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).step 2 = cocycleExtension P₀ P₁ c :=
  ofShortExact_step_two (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

@[simp] theorem ofCocycle_incl_zero (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).incl 0 = 0 :=
  ofShortExact_incl_zero (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

@[simp] theorem ofCocycle_top (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).top = cocycleExtension P₀ P₁ c := (rfl)

@[simp] theorem ofCocycle_incl_one (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).incl 1 = cocycleExtensionInl P₀ P₁ c :=
  ofShortExact_incl_one (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

@[simp] theorem ofCocycle_proj_zero (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).proj 0 = 𝟙 P₀ :=
  ofShortExact_proj_zero (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

@[simp] theorem ofCocycle_proj_one (c : P₁.carrier →ₗ[R] P₀.carrier) :
    (ofCocycle P₀ P₁ c).proj 1 = cocycleExtensionSnd P₀ P₁ c :=
  ofShortExact_proj_one (cocycleExtensionShortComplex_shortExact P₀ P₁ c)

/-- The zero cocycle represents the split marked filtration. -/
theorem nonempty_ofCocycle_zero_iso_split :
    Nonempty (ofCocycle P₀ P₁ 0 ≅ split ![P₀, P₁]) := by
  have h := mk_splittingCocycle_eq_zero_iff
    (cocycleExtensionShortComplex_shortExact P₀ P₁ 0) _
    (cocycleExtensionShortComplex_g_comp_inr P₀ P₁ 0)
  rw [splittingCocycle_cocycleExtension] at h
  obtain ⟨s, hs⟩ := h.mp (Submodule.Quotient.mk_zero _)
  exact ⟨(splitIsoOfShortExactSection (cocycleExtensionShortComplex_shortExact P₀ P₁ 0) s hs).symm⟩

end MarkedFilteredModule

/-- Two cocycle-extension marked filtered modules are isomorphic iff their cocycles differ by a
coboundary `homFrobeniusSubOne P₁ P₀`. -/
@[simp] theorem MarkedFilteredModule.nonempty_iso_ofCocycle_iff
    (c₁ c₂ : P₁.carrier →ₗ[R] P₀.carrier) :
    Nonempty (MarkedFilteredModule.ofCocycle P₀ P₁ c₁ ≅
        MarkedFilteredModule.ofCocycle P₀ P₁ c₂) ↔
      c₁ - c₂ ∈ LinearMap.range (homFrobeniusSubOne P₁ P₀) := by
  rw [← exists_iso_cocycleExtension_iff P₀ P₁ c₁ c₂]
  exact MarkedFilteredModule.nonempty_iso_ofShortExact_iff
    (cocycleExtensionShortComplex_shortExact P₀ P₁ c₁)
    (cocycleExtensionShortComplex_shortExact P₀ P₁ c₂)

/-- Two cocycle-extension marked classes coincide iff their cocycles differ by a coboundary
`homFrobeniusSubOne P₁ P₀`. -/
theorem MarkedFormalTypeClasses.mk_ofCocycle_eq_iff
    [Module.Projective R P₀.carrier] [Module.Projective R P₁.carrier]
    (c₁ c₂ : P₁.carrier →ₗ[R] P₀.carrier) :
    MarkedFormalTypeClasses.mk (MarkedFilteredModule.ofCocycle P₀ P₁ c₁) =
        MarkedFormalTypeClasses.mk (MarkedFilteredModule.ofCocycle P₀ P₁ c₂) ↔
      c₁ - c₂ ∈ LinearMap.range (homFrobeniusSubOne P₁ P₀) :=
  MarkedFormalTypeClasses.mk_eq_mk_iff.trans
    (MarkedFilteredModule.nonempty_iso_ofCocycle_iff P₀ P₁ c₁ c₂)

/-- A cocycle represents the distinguished split class precisely when it is a coboundary. -/
@[simp↓] theorem MarkedFormalTypeClasses.mk_ofCocycle_eq_basepoint_iff
    [Module.Projective R P₀.carrier] [Module.Projective R P₁.carrier]
    (c : P₁.carrier →ₗ[R] P₀.carrier) :
    MarkedFormalTypeClasses.mk (MarkedFilteredModule.ofCocycle P₀ P₁ c) =
        MarkedFormalTypeClasses.basepoint ![P₀, P₁] ↔
      c ∈ LinearMap.range (homFrobeniusSubOne P₁ P₀) := by
  have h := MarkedFormalTypeClasses.mk_eq_mk_iff.mpr
    (MarkedFilteredModule.nonempty_ofCocycle_zero_iso_split P₀ P₁)
  rw [MarkedFormalTypeClasses.basepoint, ← h, MarkedFormalTypeClasses.mk_ofCocycle_eq_iff,
    sub_zero]

end TwoStep

end TauCeti.FrobeniusModuleCat
