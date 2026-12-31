/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Pro-zero diagrams and pro-isomorphisms

A diagram `F : J ⥤ C` in a category with zero morphisms is *pro-zero* if every object `F j` is
killed by some map of the diagram: for every `j` there is `f : i ⟶ j` with `F.map f = 0`. For an
inverse system `A₀ ← A₁ ← A₂ ← ⋯` this says that for every `n` some composite transition
`Aₘ → Aₙ` with `m ≥ n` is zero; for a cofiltered `J` it says that `F` is the zero pro-object.
Being pro-zero is a condition on the transition maps, not on the limit: the tower
`ℤ ← ℤ ← ⋯` with transitions multiplication by a prime `p` has zero limit but is not pro-zero.

In an abelian category, pro-zero diagrams form a Serre class of the functor category. The
*pro-isomorphisms* are the morphisms of diagrams whose kernel and cokernel are pro-zero; this is
Mathlib's `ObjectProperty.isoModSerre` for that Serre class, so pro-isomorphisms are stable under
composition and retracts and satisfy two-out-of-three. Pro-zero diagrams, and pro-isomorphisms, are
the error terms that derived limits of towers cannot see.

## Main declarations

* `CategoryTheory.Functor.IsProZero`: pro-zero diagrams.
* `CategoryTheory.Functor.isProZero_iff_forall_exists_le`: the form of the condition for inverse
  systems indexed by a preorder.
* `CategoryTheory.Functor.IsProZero.isZero_of_isLimit`: a limit of a pro-zero diagram is zero;
  dually, `CategoryTheory.Functor.isZero_of_isColimit_of_forall_exists`: a colimit of a diagram
  whose every term is killed by a map out of it is zero.
* `CategoryTheory.Functor.IsProZero.of_mono`, `CategoryTheory.Functor.IsProZero.of_epi`: closure
  of pro-zero diagrams under componentwise subobjects and quotients.
* `CategoryTheory.MorphismProperty.forall_exists_iff_forall_exists_le` and
  `CategoryTheory.MorphismProperty.forall_exists_map_iff_of_initial`: the preorder form and the
  cofinal reindexing of the condition that every object is the target of a morphism with a given
  property, shared by pro-zero and pro-`r`-torsion diagrams.
* `CategoryTheory.Functor.isProZero_comp_iff`: being pro-zero is invariant under reindexing along an
  initial functor out of a cofiltered category; `CategoryTheory.Functor.isProZero_monotone_comp_iff`
  is the case of a cofinal monotone reindexing of inverse systems.
* `CategoryTheory.Functor.IsProTorsionBy`: in an `R`-linear category, the diagrams that `r : R`
  kills as pro-objects, with the same reindexing lemmas, closure of the killing scalars under
  addition and multiplication on either side (`CategoryTheory.Functor.IsProTorsionBy.add`,
  `CategoryTheory.Functor.IsProTorsionBy.mul_left`,
  `CategoryTheory.Functor.IsProTorsionBy.mul_right`), the case `r = 1`
  (`CategoryTheory.Functor.isProTorsionBy_one_iff`), closure under componentwise subobjects and
  quotients (`CategoryTheory.Functor.IsProTorsionBy.of_mono`,
  `CategoryTheory.Functor.IsProTorsionBy.of_epi`) and, in an abelian category, under extensions
  (`CategoryTheory.Functor.IsProTorsionBy.of_shortExact`).
* `CategoryTheory.Functor.IsProZero.comp`, `CategoryTheory.Functor.IsProTorsionBy.comp`: applying a
  functor that preserves zero morphisms, respectively an `R`-linear functor, termwise preserves
  pro-zero, respectively pro-`r`-torsion, diagrams; the functor need not be exact.
* `CategoryTheory.Functor.isSerreClass_isProZero`: in an abelian category, pro-zero diagrams form a
  Serre class.
* `CategoryTheory.Functor.proIsomorphisms`: the pro-isomorphisms of diagrams.
* `CategoryTheory.Functor.proIsomorphisms_kernel_ι_smul_id_iff`: in an `R`-linear abelian
  category, the inclusion of the kernel of `r • 𝟙 F` (for a tower of modules, the subtower of
  `r`-torsion) is a pro-isomorphism exactly when `F` is pro-`r`-torsion.
* `CategoryTheory.Functor.HasScaledProInverse`: `f : X ⟶ Y` has an `r`-scaled pro-inverse,
  morphisms `g : Y i ⟶ X j` with `f i ≫ g = r • X.map u` and `g ≫ f j = r • Y.map u`.
  `CategoryTheory.Functor.hasScaledProInverse_of_isProTorsionBy`: if the kernel of `f` is
  pro-`b`-torsion and its cokernel pro-`a`-torsion, then `f` has an `(a * b)`-scaled pro-inverse;
  conversely an `r`-scaled pro-inverse makes the kernel and the cokernel pro-`r`-torsion
  (`CategoryTheory.Functor.HasScaledProInverse.isProTorsionBy_kernel`,
  `CategoryTheory.Functor.HasScaledProInverse.isProTorsionBy_cokernel`), and `R`-linear functors
  preserve scaled pro-inverses (`CategoryTheory.Functor.HasScaledProInverse.whiskerRight`).
* `CategoryTheory.Functor.proIsomorphisms_whiskerRight`: applying any functor between abelian
  categories termwise preserves pro-isomorphisms.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  §3 (pro-zero towers, in their almost form).
-/

public section

namespace CategoryTheory

open Limits ZeroObject

universe w v₁ v₂ v₃ u₁ u₂ u₃ u₄

namespace MorphismProperty

/-- Over the opposite of a preorder, every object is the target of a morphism satisfying `P`
exactly when every `i` has some `j ≥ i` whose transition `j ⟶ i` satisfies `P`. -/
lemma forall_exists_iff_forall_exists_le {ι : Type u₃} [Preorder ι] (P : MorphismProperty ιᵒᵖ) :
    (∀ j, ∃ (i : ιᵒᵖ) (f : i ⟶ j), P f) ↔ ∀ i, ∃ (j : ι) (h : i ≤ j), P (homOfLE h).op := by
  refine ⟨fun hP i ↦ ?_, fun hP i ↦ ?_⟩
  · obtain ⟨j, f, hf⟩ := hP (Opposite.op i)
    exact ⟨j.unop, leOfHom f.unop, by rwa [Subsingleton.elim (homOfLE _).op f]⟩
  · obtain ⟨j, h, hj⟩ := hP i.unop
    exact ⟨Opposite.op j, (homOfLE h).op, hj⟩

/-- **Cofinal reindexing.** Let `P` be a property of morphisms of `J` that is stable under
precomposition and postcomposition with arbitrary morphisms (`P.RespectsLeft ⊤` and
`P.RespectsRight ⊤`). For an initial functor `G : I ⥤ J` out
of a cofiltered category, every object of `J` is the target of a morphism satisfying `P` exactly
when every object of `I` is the target of a morphism whose image under `G` satisfies `P`. -/
theorem forall_exists_map_iff_of_initial {J : Type u₁} [Category.{v₁} J] (P : MorphismProperty J)
    [P.RespectsLeft ⊤] [P.RespectsRight ⊤]
    {I : Type u₃} [Category.{v₃} I] [IsCofilteredOrEmpty I] (G : I ⥤ J) [G.Initial] :
    (∀ i, ∃ (c : I) (f : c ⟶ i), P (G.map f)) ↔ ∀ j, ∃ (i : J) (f : i ⟶ j), P f := by
  have hG := ((Functor.initial_iff_of_isCofiltered G).1 inferInstance).1
  refine ⟨fun hP j ↦ ?_, fun hP i ↦ ?_⟩
  · obtain ⟨c, ⟨u⟩⟩ := hG j
    obtain ⟨i, g, hg⟩ := hP c
    exact ⟨G.obj i, G.map g ≫ u, RespectsRight.postcomp (Q := ⊤) _ trivial _ hg⟩
  · -- Find `f : j ⟶ G i` satisfying `P`, reach `j` from some `G c`, and compare the resulting
    -- map `G c ⟶ G i` with a map in the image of `G` over a common lower bound of `c` and `i`.
    obtain ⟨j, f, hf⟩ := hP (G.obj i)
    obtain ⟨c, ⟨u⟩⟩ := hG j
    obtain ⟨c', t, ht⟩ := Functor.Initial.exists_eq G
      (G.map (IsCofiltered.minToLeft c i) ≫ u ≫ f) (G.map (IsCofiltered.minToRight c i))
    refine ⟨c', t ≫ IsCofiltered.minToRight c i, ?_⟩
    rw [G.map_comp, ← ht, ← Category.assoc, ← Category.assoc]
    exact RespectsLeft.precomp (Q := ⊤) _ trivial _ hf

end MorphismProperty

namespace Functor

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C]

/-- A diagram `F : J ⥤ C` is *pro-zero* if every object `F j` is killed by some map of the diagram:
for every `j` there is `f : i ⟶ j` with `F.map f = 0`. For towers `ℕᵒᵖ ⥤ C` this says that every
term is killed by some later composite transition (`isProZero_iff_forall_exists_le`). -/
def IsProZero (F : J ⥤ C) : Prop :=
  ∀ j, ∃ (i : J) (f : i ⟶ j), F.map f = 0

lemma isProZero_iff (F : J ⥤ C) : F.IsProZero ↔ ∀ j, ∃ (i : J) (f : i ⟶ j), F.map f = 0 :=
  Iff.rfl

/-- A zero diagram is pro-zero. -/
lemma isProZero_of_isZero {F : J ⥤ C} (hF : IsZero F) : F.IsProZero :=
  fun j ↦ ⟨j, 𝟙 j, by simpa using congr_app (hF.eq_of_src (𝟙 F) 0) j⟩

@[simp]
lemma isProZero_zero [HasZeroObject C] : (0 : J ⥤ C).IsProZero :=
  isProZero_of_isZero (isZero_zero _)

/-- A diagram indexed by the opposite of a preorder is pro-zero exactly when every term is killed by
the transition from some later term. -/
lemma isProZero_iff_forall_exists_le {ι : Type u₃} [Preorder ι] (F : ιᵒᵖ ⥤ C) :
    F.IsProZero ↔ ∀ i, ∃ (j : ι) (h : i ≤ j), F.map (homOfLE h).op = 0 :=
  MorphismProperty.forall_exists_iff_forall_exists_le fun _ _ f ↦ F.map f = 0

/-- The limit of a pro-zero diagram is a zero object. -/
lemma IsProZero.isZero_of_isLimit {F : J ⥤ C} (hF : F.IsProZero) {c : Cone F} (hc : IsLimit c) :
    IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun j ↦ ?_
  obtain ⟨i, f, hf⟩ := hF j
  rw [← c.w f, hf]
  simp

/-- Dually, the colimit of a diagram is a zero object when every term is killed by some map of the
diagram out of it, that is, when the opposite diagram is pro-zero. -/
lemma isZero_of_isColimit_of_forall_exists {F : J ⥤ C}
    (hF : ∀ j, ∃ (i : J) (f : j ⟶ i), F.map f = 0) {c : Cocone F} (hc : IsColimit c) :
    IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun j ↦ ?_
  obtain ⟨i, f, hf⟩ := hF j
  rw [← c.w f, hf]
  simp

/-- A subdiagram of a pro-zero diagram is pro-zero. It suffices that `f` is a monomorphism in each
component, which holds for every monomorphism of diagrams when `C` has pullbacks, e.g. when `C` is
abelian. -/
lemma IsProZero.of_mono {X Y : J ⥤ C} (f : X ⟶ Y) [∀ j, Mono (f.app j)] (hY : Y.IsProZero) :
    X.IsProZero := fun j ↦
  have ⟨i, g, hg⟩ := hY j
  ⟨i, g, zero_of_comp_mono (f.app j) (by rw [f.naturality, hg, comp_zero])⟩

/-- A quotient of a pro-zero diagram is pro-zero. It suffices that `f` is an epimorphism in each
component, which holds for every epimorphism of diagrams when `C` has pushouts, e.g. when `C` is
abelian. -/
lemma IsProZero.of_epi {X Y : J ⥤ C} (f : X ⟶ Y) [∀ j, Epi (f.app j)] (hX : X.IsProZero) :
    Y.IsProZero := fun j ↦
  have ⟨i, g, hg⟩ := hX j
  ⟨i, g, zero_of_epi_comp (f.app i) (by rw [← f.naturality, hg, zero_comp])⟩

/-- Applying a functor that preserves zero morphisms termwise to a pro-zero diagram gives a pro-zero
diagram. -/
lemma IsProZero.comp {D : Type u₃} [Category.{v₃} D] [HasZeroMorphisms D] {F : J ⥤ C}
    (hF : F.IsProZero) (G : C ⥤ D) [G.PreservesZeroMorphisms] : (F ⋙ G).IsProZero := fun j ↦
  have ⟨i, f, hf⟩ := hF j
  ⟨i, f, by rw [comp_map, hf, G.map_zero]⟩

/-- **Cofinal reindexing.** For an initial functor `G : I ⥤ J` out of a cofiltered category, a
diagram `F : J ⥤ C` is pro-zero exactly when `G ⋙ F` is. -/
theorem isProZero_comp_iff {I : Type u₃} [Category.{v₃} I] [IsCofilteredOrEmpty I]
    (G : I ⥤ J) [G.Initial] (F : J ⥤ C) : (G ⋙ F).IsProZero ↔ F.IsProZero :=
  have : MorphismProperty.RespectsLeft (fun _ _ f ↦ F.map f = 0 : MorphismProperty J) ⊤ :=
    ⟨fun _ _ _ h ↦ by rw [F.map_comp, h, comp_zero]⟩
  have : MorphismProperty.RespectsRight (fun _ _ f ↦ F.map f = 0 : MorphismProperty J) ⊤ :=
    ⟨fun _ _ _ h ↦ by rw [F.map_comp, h, zero_comp]⟩
  MorphismProperty.forall_exists_map_iff_of_initial (fun _ _ f ↦ F.map f = 0) G

/-- **Cofinal monotone reindexing of inverse systems.** If `φ : ι → κ` is monotone and cofinal and
`ι` is directed, then an inverse system `F` indexed by `κ` is pro-zero exactly when its
reindexing along `φ` is. -/
theorem isProZero_monotone_comp_iff {ι : Type u₃} {κ : Type u₄} [Preorder ι] [IsDirectedOrder ι]
    [Preorder κ] {φ : ι → κ} (hφ : Monotone φ) (hcof : ∀ k, ∃ i, k ≤ φ i) (F : κᵒᵖ ⥤ C) :
    (hφ.functor.op ⋙ F).IsProZero ↔ F.IsProZero :=
  have := (hφ.final_functor_iff).2 hcof
  isProZero_comp_iff _ F

end HasZeroMorphisms

section Linear

variable [Preadditive C] {R : Type w} [Semiring R] [CategoryTheory.Linear R C]

/-- A diagram `F : J ⥤ C` in an `R`-linear category is *pro-`r`-torsion* if `r` kills, for every
`j`, some map `F.map f : F i ⟶ F j` of the diagram. For a cofiltered `J` this says that `r` kills
`F` as a pro-object. -/
def IsProTorsionBy (F : J ⥤ C) (r : R) : Prop :=
  ∀ j, ∃ (i : J) (f : i ⟶ j), r • F.map f = 0

lemma isProTorsionBy_iff (F : J ⥤ C) (r : R) :
    F.IsProTorsionBy r ↔ ∀ j, ∃ (i : J) (f : i ⟶ j), r • F.map f = 0 :=
  Iff.rfl

/-- A pro-zero diagram is pro-`r`-torsion for every `r`. -/
lemma IsProZero.isProTorsionBy {F : J ⥤ C} (hF : F.IsProZero) (r : R) : F.IsProTorsionBy r :=
  fun j ↦
    have ⟨i, f, hf⟩ := hF j
    ⟨i, f, by rw [hf, smul_zero]⟩

/-- Every diagram is pro-`0`-torsion. -/
@[simp]
lemma isProTorsionBy_zero (F : J ⥤ C) : F.IsProTorsionBy (0 : R) :=
  fun j ↦ ⟨j, 𝟙 j, zero_smul R _⟩

/-- A diagram is pro-`1`-torsion exactly when it is pro-zero. -/
@[simp]
lemma isProTorsionBy_one_iff {F : J ⥤ C} : F.IsProTorsionBy (1 : R) ↔ F.IsProZero := by
  simp only [isProTorsionBy_iff, isProZero_iff, one_smul]

/-- If `r` kills a diagram as a pro-object, then so does every left multiple `s * r`. -/
lemma IsProTorsionBy.mul_left {F : J ⥤ C} {r : R} (s : R) (h : F.IsProTorsionBy r) :
    F.IsProTorsionBy (s * r) := fun j ↦
  have ⟨i, f, hf⟩ := h j
  ⟨i, f, by rw [mul_smul, hf, smul_zero]⟩

/-- If `r` kills a diagram as a pro-object, then so does every right multiple `r * s`. The scalars
need not commute: `r • s • g = (r • g) ≫ (s • 𝟙 _)` in an `R`-linear category. -/
lemma IsProTorsionBy.mul_right {F : J ⥤ C} {r : R} (s : R) (h : F.IsProTorsionBy r) :
    F.IsProTorsionBy (r * s) := fun j ↦
  have ⟨i, f, hf⟩ := h j
  ⟨i, f, calc
    (r * s) • F.map f = (r • F.map f) ≫ (s • 𝟙 (F.obj j)) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, mul_smul]
    _ = 0 := by rw [hf, zero_comp]⟩

/-- Applying an `R`-linear functor termwise to a pro-`r`-torsion diagram gives a pro-`r`-torsion
diagram: if `r • F.map f = 0` then `r • G.map (F.map f) = G.map (r • F.map f) = 0`. The functor
need not be exact. -/
lemma IsProTorsionBy.comp {D : Type u₃} [Category.{v₃} D] [Preadditive D]
    [CategoryTheory.Linear R D] {F : J ⥤ C} {r : R} (hF : F.IsProTorsionBy r) (G : C ⥤ D)
    [G.Linear R] : (F ⋙ G).IsProTorsionBy r := fun j ↦
  have ⟨i, f, hf⟩ := hF j
  -- `G` is not assumed additive; it sends `0 = 0 • 0` to `0 • G.map 0 = 0` by linearity.
  ⟨i, f, by rw [comp_map, ← G.map_smul, hf, ← zero_smul R (0 : F.obj i ⟶ F.obj j), G.map_smul,
    zero_smul]⟩

/-- A diagram indexed by the opposite of a preorder is pro-`r`-torsion exactly when `r` kills, for
every `i`, the transition into `F i` from some later term. -/
lemma isProTorsionBy_iff_forall_exists_le {ι : Type u₃} [Preorder ι] (F : ιᵒᵖ ⥤ C) (r : R) :
    F.IsProTorsionBy r ↔ ∀ i, ∃ (j : ι) (h : i ≤ j), r • F.map (homOfLE h).op = 0 :=
  MorphismProperty.forall_exists_iff_forall_exists_le fun _ _ f ↦ r • F.map f = 0

/-- Over a cofiltered index category, the scalars `r` for which a diagram is pro-`r`-torsion are
closed under addition. -/
lemma IsProTorsionBy.add [IsCofilteredOrEmpty J] {F : J ⥤ C} {r s : R} (hr : F.IsProTorsionBy r)
    (hs : F.IsProTorsionBy s) : F.IsProTorsionBy (r + s) := fun j ↦ by
  obtain ⟨i₁, f₁, h₁⟩ := hr j
  obtain ⟨i₂, f₂, h₂⟩ := hs j
  obtain ⟨k, g₁, g₂, hg⟩ := IsCofiltered.cospan f₁ f₂
  refine ⟨k, g₁ ≫ f₁, ?_⟩
  rw [add_smul]
  nth_rw 2 [hg]
  simp only [F.map_comp, ← Linear.comp_smul, h₁, h₂, comp_zero, add_zero]

/-- **Cofinal reindexing.** For an initial functor `G : I ⥤ J` out of a cofiltered category, a
diagram `F : J ⥤ C` is pro-`r`-torsion exactly when `G ⋙ F` is. -/
theorem isProTorsionBy_comp_iff {I : Type u₃} [Category.{v₃} I] [IsCofilteredOrEmpty I]
    (G : I ⥤ J) [G.Initial] (F : J ⥤ C) (r : R) :
    (G ⋙ F).IsProTorsionBy r ↔ F.IsProTorsionBy r :=
  have : MorphismProperty.RespectsLeft (fun _ _ f ↦ r • F.map f = 0 : MorphismProperty J) ⊤ :=
    ⟨fun _ _ _ h ↦ by rw [F.map_comp, ← Linear.comp_smul, h, comp_zero]⟩
  have : MorphismProperty.RespectsRight (fun _ _ f ↦ r • F.map f = 0 : MorphismProperty J) ⊤ :=
    ⟨fun _ _ _ h ↦ by rw [F.map_comp, ← Linear.smul_comp, h, zero_comp]⟩
  MorphismProperty.forall_exists_map_iff_of_initial (fun _ _ f ↦ r • F.map f = 0) G

/-- **Cofinal monotone reindexing of inverse systems.** If `φ : ι → κ` is monotone and cofinal and
`ι` is directed, then an inverse system `F` indexed by `κ` is pro-`r`-torsion exactly when its
reindexing along `φ` is. -/
theorem isProTorsionBy_monotone_comp_iff {ι : Type u₃} {κ : Type u₄} [Preorder ι]
    [IsDirectedOrder ι] [Preorder κ] {φ : ι → κ} (hφ : Monotone φ) (hcof : ∀ k, ∃ i, k ≤ φ i)
    (F : κᵒᵖ ⥤ C) (r : R) : (hφ.functor.op ⋙ F).IsProTorsionBy r ↔ F.IsProTorsionBy r :=
  have := (hφ.final_functor_iff).2 hcof
  isProTorsionBy_comp_iff _ F r

/-- A subdiagram of a pro-`r`-torsion diagram is pro-`r`-torsion. It suffices that `f` is a
monomorphism in each component, which holds for every monomorphism of diagrams when `C` has
pullbacks, e.g. when `C` is abelian. -/
lemma IsProTorsionBy.of_mono {r : R} {X Y : J ⥤ C} (f : X ⟶ Y) [∀ j, Mono (f.app j)]
    (hY : Y.IsProTorsionBy r) : X.IsProTorsionBy r := fun j ↦ by
  obtain ⟨i, g, hg⟩ := hY j
  refine ⟨i, g, zero_of_comp_mono (f.app j) ?_⟩
  rw [Linear.smul_comp, f.naturality, ← Linear.comp_smul, hg, comp_zero]

/-- A quotient of a pro-`r`-torsion diagram is pro-`r`-torsion. It suffices that `f` is an
epimorphism in each component, which holds for every epimorphism of diagrams when `C` has
pushouts, e.g. when `C` is abelian. -/
lemma IsProTorsionBy.of_epi {r : R} {X Y : J ⥤ C} (f : X ⟶ Y) [∀ j, Epi (f.app j)]
    (hX : X.IsProTorsionBy r) : Y.IsProTorsionBy r := fun j ↦ by
  obtain ⟨i, g, hg⟩ := hX j
  refine ⟨i, g, zero_of_epi_comp (f.app i) ?_⟩
  rw [Linear.comp_smul, ← f.naturality, ← Linear.smul_comp, hg, zero_comp]

end Linear

section Abelian

variable [Abelian C]

section Linear

variable {R : Type w} [Semiring R] [CategoryTheory.Linear R C]

/-- In a short exact sequence of diagrams, if `b` kills the subdiagram and `a` kills the quotient
as pro-objects, then `a * b` kills the middle term as a pro-object. -/
lemma IsProTorsionBy.of_shortExact {T : ShortComplex (J ⥤ C)} (hT : T.ShortExact) {a b : R}
    (h₁ : T.X₁.IsProTorsionBy b) (h₃ : T.X₃.IsProTorsionBy a) : T.X₂.IsProTorsionBy (a * b) := by
  intro j
  -- Let `b` kill `T.X₁.map α` for some `α : i ⟶ j` and `a` kill `T.X₃.map β` for some
  -- `β : k ⟶ i`. Then `a • T.X₂.map β` factors through `T.X₁ i` by exactness at `i`, and
  -- `(a * b) • T.X₂.map (β ≫ α)` factors through `b • T.X₁.map α = 0`.
  obtain ⟨i, α, hα⟩ := h₁ j
  obtain ⟨k, β, hβ⟩ := h₃ i
  have hTi := hT.map_of_exact ((evaluation J C).obj i)
  have := hTi.mono_f
  have hk : (a • T.X₂.map β) ≫ T.g.app i = 0 := by
    rw [Linear.smul_comp, T.g.naturality, ← Linear.comp_smul, hβ, comp_zero]
  refine ⟨k, β ≫ α, ?_⟩
  rw [T.X₂.map_comp, mul_smul, ← Linear.comp_smul, ← Linear.smul_comp,
    ← hTi.exact.lift_f _ hk]
  dsimp
  rw [Category.assoc, Linear.comp_smul, ← T.f.naturality, ← Linear.smul_comp, hα]
  simp

end Linear

/-- In an abelian category, pro-zero diagrams form a Serre class of the functor category: they
contain zero and are closed under subobjects, quotients and extensions. Closure under extensions
is the case `r = 1` of `IsProTorsionBy.of_shortExact`, for the `ℕ`-linear structure. -/
instance isSerreClass_isProZero : ObjectProperty.IsSerreClass (IsProZero (J := J) (C := C)) where
  exists_zero := ⟨0, isZero_zero _, isProZero_zero⟩
  prop_of_mono f _ hY := hY.of_mono f
  prop_of_epi f _ hX := hX.of_epi f
  prop_X₂_of_shortExact hS h₁ h₃ := by
    simpa using
      ((isProTorsionBy_one_iff (R := ℕ)).mpr h₁).of_shortExact hS (isProTorsionBy_one_iff.mpr h₃)

/-- The *pro-isomorphisms* of diagrams `J ⥤ C`: the morphisms whose kernel and cokernel are
pro-zero (`proIsomorphisms_iff`). This is Mathlib's class `ObjectProperty.isoModSerre` of
isomorphisms modulo the Serre class of pro-zero diagrams, so pro-isomorphisms are stable under
composition and retracts and satisfy two-out-of-three. -/
abbrev proIsomorphisms (J : Type u₁) [Category.{v₁} J] (C : Type u₂) [Category.{v₂} C]
    [Abelian C] : MorphismProperty (J ⥤ C) :=
  ObjectProperty.isoModSerre (IsProZero (J := J) (C := C))

lemma proIsomorphisms_iff {F G : J ⥤ C} (f : F ⟶ G) :
    proIsomorphisms J C f ↔ (Limits.kernel f).IsProZero ∧ (Limits.cokernel f).IsProZero :=
  Iff.rfl

example : (proIsomorphisms J C).IsMultiplicative := inferInstance

example : (proIsomorphisms J C).HasTwoOutOfThreeProperty := inferInstance

section Linear

variable {R : Type w} [Semiring R] [CategoryTheory.Linear R C]

/-- **Torsion subdiagrams.** In an `R`-linear abelian category, the inclusion of the kernel of
`r • 𝟙 F` (for a tower of modules, the subtower of `r`-torsion elements) is a pro-isomorphism
exactly when `F` is pro-`r`-torsion: `r` kills, for every `j`, some map `F.map f : F i ⟶ F j` of
the diagram. -/
theorem proIsomorphisms_kernel_ι_smul_id_iff (r : R) (F : J ⥤ C) :
    proIsomorphisms J C (kernel.ι (r • 𝟙 F)) ↔ F.IsProTorsionBy r := by
  -- The inclusion is a monomorphism, so it is a pro-isomorphism iff its cokernel, the coimage of
  -- `r • 𝟙 F`, is pro-zero. The coimage sits between the epimorphism `coimage.π` out of `F` and
  -- the monomorphism `factorThruCoimage` into `F`, whose composite is `r • 𝟙 F`.
  set g := r • 𝟙 F
  have key : ∀ {i j : J} (f : i ⟶ j),
      (Abelian.coimage g).map f = 0 ↔ r • F.map f = 0 := fun {i j} f ↦ by
    -- Flanked by `coimage.π` and `factorThruCoimage`, the transition of the coimage becomes
    -- `g.app i ≫ F.map f = r • F.map f`, by naturality and `coimage.π g ≫ factorThruCoimage g = g`.
    have h : (Abelian.coimage.π g).app i ≫ (Abelian.coimage g).map f ≫
        (Abelian.factorThruCoimage g).app j = r • F.map f := by
      rw [← NatTrans.naturality_assoc, ← NatTrans.comp_app, Abelian.coimage.fac]
      simp [g]
    rw [← comp_eq_zero_iff_of_epi ((Abelian.coimage.π g).app i),
      ← comp_eq_zero_iff_of_mono ((Abelian.factorThruCoimage g).app j), Category.assoc, h]
  refine (ObjectProperty.isoModSerre_iff_of_mono (P := IsProZero) (kernel.ι g)).trans ?_
  exact forall_congr' fun j ↦ exists_congr fun i ↦ exists_congr fun f ↦ key f

end Linear

end Abelian

/-! ### Scaled pro-inverses

A morphism of diagrams `f : X ⟶ Y` has an `r`-scaled pro-inverse if for every `j` there are
`u : i ⟶ j` and `g : Y i ⟶ X j` with `f i ≫ g = r • X.map u` and `g ≫ f j = r • Y.map u`. Such
data kill the kernel and the cokernel of `f` as pro-objects, are produced by kernels and cokernels
that are killed as pro-objects, and are preserved by every `R`-linear functor applied termwise,
whether or not it is exact. For a single linear map of modules this is `LinearMap.scaledInverse`. -/

section Linear

variable [Preadditive C] {R : Type w} [Semiring R] [CategoryTheory.Linear R C]

/-- A morphism of diagrams `f : X ⟶ Y` in an `R`-linear category *has an `r`-scaled pro-inverse*
if for every `j` there are `u : i ⟶ j` and `g : Y i ⟶ X j` with `f i ≫ g = r • X.map u` and
`g ≫ f j = r • Y.map u`. -/
def HasScaledProInverse {X Y : J ⥤ C} (f : X ⟶ Y) (r : R) : Prop :=
  ∀ j, ∃ (i : J) (u : i ⟶ j) (g : Y.obj i ⟶ X.obj j),
    f.app i ≫ g = r • X.map u ∧ g ≫ f.app j = r • Y.map u

lemma hasScaledProInverse_iff {X Y : J ⥤ C} (f : X ⟶ Y) (r : R) :
    HasScaledProInverse f r ↔ ∀ j, ∃ (i : J) (u : i ⟶ j) (g : Y.obj i ⟶ X.obj j),
      f.app i ≫ g = r • X.map u ∧ g ≫ f.app j = r • Y.map u :=
  Iff.rfl

/-- A functor carrying multiplication by `r` to multiplication by `s` sends a scaled inverse
at a given transition `u` to one at the same transition. -/
lemma _root_.CategoryTheory.NatTrans.whiskerRight_scaledInverse_of_map_smul
    {D : Type u₃} [Category.{v₃} D] [Preadditive D] {S : Type*} [Semiring S]
    [CategoryTheory.Linear S D] {X Y : J ⥤ C} (f : X ⟶ Y) {i j : J} (u : i ⟶ j)
    {g : Y.obj i ⟶ X.obj j} {r : R} (h₁ : f.app i ≫ g = r • X.map u)
    (h₂ : g ≫ f.app j = r • Y.map u) (G : C ⥤ D) {s : S}
    (hG : ∀ {P Q : C} (φ : P ⟶ Q), G.map (r • φ) = s • G.map φ) :
    (whiskerRight f G).app i ≫ G.map g = s • (X ⋙ G).map u ∧
      G.map g ≫ (whiskerRight f G).app j = s • (Y ⋙ G).map u := by
  constructor
  · rw [whiskerRight_app, ← G.map_comp, h₁, hG, comp_map]
  · rw [whiskerRight_app, ← G.map_comp, h₂, hG, comp_map]

/-- A scaled left inverse at `u` makes `r` kill the kernel transition at `u`. -/
lemma _root_.CategoryTheory.NatTrans.smul_kernel_map_eq_zero_of_app_comp
    {X Y : J ⥤ C} (f : X ⟶ Y) [HasKernel f] {i j : J} (u : i ⟶ j)
    [Mono ((Limits.kernel.ι f).app j)] {g : Y.obj i ⟶ X.obj j} {r : R}
    (h : f.app i ≫ g = r • X.map u) : r • (Limits.kernel f).map u = 0 := by
  have hι : (Limits.kernel.ι f).app i ≫ f.app i = 0 := by simp [← NatTrans.comp_app]
  apply (cancel_mono ((Limits.kernel.ι f).app j)).mp
  simpa [reassoc_of% hι] using congrArg ((Limits.kernel.ι f).app i ≫ ·) h.symm

/-- A scaled right inverse at `u` makes `r` kill the cokernel transition at `u`. -/
lemma _root_.CategoryTheory.NatTrans.smul_cokernel_map_eq_zero_of_comp_app
    {X Y : J ⥤ C} (f : X ⟶ Y) [HasCokernel f] {i j : J} (u : i ⟶ j)
    [Epi ((Limits.cokernel.π f).app i)] {g : Y.obj i ⟶ X.obj j} {r : R}
    (h : g ≫ f.app j = r • Y.map u) : r • (Limits.cokernel f).map u = 0 := by
  have hπ : f.app j ≫ (Limits.cokernel.π f).app j = 0 := by simp [← NatTrans.comp_app]
  apply (cancel_epi ((Limits.cokernel.π f).app i)).mp
  simpa [hπ] using congrArg (· ≫ (Limits.cokernel.π f).app j) h.symm

/-- A functor `G` with `G.map (r • φ) = s • G.map φ` for all morphisms `φ` carries an `r`-scaled
pro-inverse of `f` to an `s`-scaled pro-inverse of `whiskerRight f G`. This covers `R`-linear
functors (`CategoryTheory.Functor.HasScaledProInverse.whiskerRight`) and, with `r = s = 1`,
arbitrary functors. -/
lemma HasScaledProInverse.whiskerRight_of_map_smul {D : Type u₃} [Category.{v₃} D]
    [Preadditive D] {S : Type*} [Semiring S] [CategoryTheory.Linear S D] {X Y : J ⥤ C}
    {f : X ⟶ Y} {r : R} (h : HasScaledProInverse f r) (G : C ⥤ D) {s : S}
    (hG : ∀ {P Q : C} (φ : P ⟶ Q), G.map (r • φ) = s • G.map φ) :
    HasScaledProInverse (Functor.whiskerRight f G) s := fun j ↦ by
  obtain ⟨i, u, g, h₁, h₂⟩ := h j
  exact ⟨i, u, G.map g, f.whiskerRight_scaledInverse_of_map_smul u h₁ h₂ G hG⟩

/-- An `R`-linear functor `G` carries an `r`-scaled pro-inverse of `f` to one of
`whiskerRight f G`, whether or not `G` is exact. -/
lemma HasScaledProInverse.whiskerRight {D : Type u₃} [Category.{v₃} D] [Preadditive D]
    [CategoryTheory.Linear R D] {X Y : J ⥤ C} {f : X ⟶ Y} {r : R} (h : HasScaledProInverse f r)
    (G : C ⥤ D) [G.Linear R] : HasScaledProInverse (Functor.whiskerRight f G) r :=
  h.whiskerRight_of_map_smul G fun φ ↦ G.map_smul r φ

end Linear

section Abelian

variable [Abelian C]

section Linear

variable {R : Type w} [Semiring R] [CategoryTheory.Linear R C]

/-- If `f : X ⟶ Y` has an `r`-scaled pro-inverse, its kernel is pro-`r`-torsion. Only the left
inverse half of the condition, `f i ≫ g = r • X.map u`, is used. -/
lemma HasScaledProInverse.isProTorsionBy_kernel {X Y : J ⥤ C} {f : X ⟶ Y} {r : R}
    (h : HasScaledProInverse f r) : (Limits.kernel f).IsProTorsionBy r := fun j ↦ by
  obtain ⟨i, u, g, h₁, -⟩ := h j
  exact ⟨i, u, f.smul_kernel_map_eq_zero_of_app_comp u h₁⟩

/-- If `f : X ⟶ Y` has an `r`-scaled pro-inverse, its cokernel is pro-`r`-torsion. Only the right
inverse half of the condition, `g ≫ f j = r • Y.map u`, is used. -/
lemma HasScaledProInverse.isProTorsionBy_cokernel {X Y : J ⥤ C} {f : X ⟶ Y} {r : R}
    (h : HasScaledProInverse f r) : (Limits.cokernel f).IsProTorsionBy r := fun j ↦ by
  obtain ⟨i, u, g, -, h₂⟩ := h j
  exact ⟨i, u, f.smul_cokernel_map_eq_zero_of_comp_app u h₂⟩

end Linear

section CommSemiring

variable {R : Type w} [CommSemiring R] [CategoryTheory.Linear R C]

/-- If the kernel of `f : X ⟶ Y` is pro-`b`-torsion and its cokernel is pro-`a`-torsion, then `f`
has an `(a * b)`-scaled pro-inverse: for every `j` there are `u : i ⟶ j` and `g : Y i ⟶ X j` with
`f i ≫ g = (a * b) • X.map u` and `g ≫ f j = (a * b) • Y.map u`. -/
lemma hasScaledProInverse_of_isProTorsionBy {X Y : J ⥤ C} (f : X ⟶ Y) {a b : R}
    (hK : (Limits.kernel f).IsProTorsionBy b) (hQ : (Limits.cokernel f).IsProTorsionBy a) :
    HasScaledProInverse f (a * b) := fun j ↦ by
  -- Choose `u₁ : i₁ ⟶ j` with `b • (kernel f).map u₁ = 0` and `u₂ : i₂ ⟶ i₁` with
  -- `a • (cokernel f).map u₂ = 0`, and write `φ = f.app i₁`. Then `b • X.map u₁` descends to the
  -- coimage of `φ`, `a • Y.map u₂` lifts to the image of `φ`, and `g` is the composite of the lift,
  -- the inverse of the comparison from coimage to image, and the descent.
  obtain ⟨i₁, u₁, hu₁⟩ := hK j
  obtain ⟨i₂, u₂, hu₂⟩ := hQ i₁
  set φ := f.app i₁
  -- Evaluation at `i₁` preserves kernels and cokernels; `dsimp` rewrites its image of `f` as `φ`.
  have eK := PreservesKernel.iso_inv_ι ((evaluation J C).obj i₁) f
  have eQ := PreservesCokernel.π_iso_hom ((evaluation J C).obj i₁) f
  dsimp only [evaluation_obj_obj, evaluation_obj_map] at eK eQ
  have hk : kernel.ι φ ≫ (b • X.map u₁) = 0 := by
    rw [← eK, Category.assoc, Preadditive.IsIso.comp_left_eq_zero]
    simp [← NatTrans.naturality, ← Linear.smul_comp, hu₁]
  have hc : (a • Y.map u₂) ≫ cokernel.π φ = 0 := by
    rw [← eQ]
    simp [← Category.assoc, ← Linear.comp_smul, hu₂]
  let D : Abelian.coimage φ ⟶ X.obj j := cokernel.desc _ _ hk
  let L : Y.obj i₂ ⟶ Abelian.image φ := kernel.lift _ _ hc
  refine ⟨i₂, u₂ ≫ u₁, L ≫ CategoryTheory.inv (Abelian.coimageImageComparison φ) ≫ D, ?_, ?_⟩
  · -- Both sides of `hL` agree after the monomorphism `image.ι φ`, by naturality of `f` and the
    -- factorisation of `φ` through its coimage and image.
    have hL : f.app i₂ ≫ L =
        (a • X.map u₂) ≫ Abelian.coimage.π φ ≫ Abelian.coimageImageComparison φ := by
      refine (cancel_mono (Abelian.image.ι φ)).mp ?_
      simp only [Category.assoc, Abelian.coimage_image_factorisation, L, Abelian.image.ι,
        kernel.lift_ι, Linear.comp_smul, Linear.smul_comp, φ, NatTrans.naturality]
    simp [reassoc_of% hL, D, smul_smul, mul_comm b a]
  · -- Both sides of `hD` agree after the epimorphism `coimage.π φ`, by naturality of `f` and the
    -- factorisation of `φ` through its coimage and image.
    have hD : D ≫ f.app j =
        Abelian.coimageImageComparison φ ≫ Abelian.image.ι φ ≫ (b • Y.map u₁) := by
      refine (cancel_epi (Abelian.coimage.π φ)).mp ?_
      simp [D, φ, Abelian.coimage_image_factorisation_assoc]
    simp [hD, L, Abelian.image.ι, smul_smul, mul_comm a b]

end CommSemiring

/-- **Functors preserve pro-isomorphisms.** If `f` is a pro-isomorphism of diagrams in an abelian
category, then so is the morphism obtained by applying any functor `G` to an abelian category
termwise, whether or not `G` is additive or exact: `f` has a `1`-scaled pro-inverse, and `G`
carries it to one of `whiskerRight f G`. -/
theorem proIsomorphisms_whiskerRight {D : Type u₃} [Category.{v₃} D] [Abelian D] {X Y : J ⥤ C}
    {f : X ⟶ Y} (hf : proIsomorphisms J C f) (G : C ⥤ D) :
    proIsomorphisms J D (Functor.whiskerRight f G) := by
  have h := hasScaledProInverse_of_isProTorsionBy f
    ((isProTorsionBy_one_iff (R := ℕ)).mpr hf.1) ((isProTorsionBy_one_iff (R := ℕ)).mpr hf.2)
  rw [mul_one] at h
  have hG := h.whiskerRight_of_map_smul G (s := (1 : ℕ)) fun φ ↦ by rw [one_smul, one_smul]
  exact ⟨isProTorsionBy_one_iff.mp hG.isProTorsionBy_kernel,
    isProTorsionBy_one_iff.mp hG.isProTorsionBy_cokernel⟩

end Abelian

end Functor

end CategoryTheory
