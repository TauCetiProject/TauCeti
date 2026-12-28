/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
import TauCeti.AlgebraicTopology.SimplicialSet.GraphFactorization

/-!
# Kan fibrations which are weak homotopy equivalences

Let `p : X ⟶ Y` be a Kan fibration whose source `X` is a Kan complex. We prove that `p` is a
trivial fibration, that is, has the right lifting property with respect to all monomorphisms,
exactly when it is a simplicial homotopy equivalence
(`SSet.rlp_monomorphisms_iff_exists_homotopy_inverse`). Given a homotopy inverse `g`, lifting
the homotopy from `g ≫ p` to `𝟙 Y` along `p` deforms `g` into a section `s` of `p`, and `p ≫ s`
is still homotopic to `𝟙 X`. Such a section extends to a shrinking of `p`
(`SSet.Shrinking.ofHomotopy`), and a shrinkable Kan fibration is a trivial fibration.

When `Y` is a Kan complex, the simplicial homotopy equivalences between Kan complexes are the weak
homotopy equivalences of `SSet.IsWeakHomotopyEquivalence`, so a Kan fibration with target a Kan
complex is a trivial fibration exactly when it is a weak homotopy equivalence
(`SSet.rlp_monomorphisms_iff_isWeakHomotopyEquivalence`).

By the retract argument, a monomorphism `i : A ⟶ B` into a Kan complex is then anodyne exactly
when it is a weak homotopy equivalence (`SSet.anodyneExtensions_iff_isWeakHomotopyEquivalence`):
factor `i` as an anodyne extension `j : A ⟶ Z` followed by a Kan fibration `q : Z ⟶ B`. Then `Z`
is a Kan complex and `q` is a weak homotopy equivalence by two out of three, hence a trivial
fibration, and `i` is a retract of `j`. The anodyne extensions are the trivial cofibrations of
the Kan–Quillen model structure, and this identifies them among the monomorphisms into Kan
complexes with the maps which are weak homotopy equivalences.

## Main declarations

* `SSet.rlp_monomorphisms_of_homotopy_inverse`: a Kan fibration with source a Kan complex which
  is a simplicial homotopy equivalence is a trivial fibration.
* `SSet.rlp_monomorphisms_iff_exists_homotopy_inverse`: the corresponding characterization.
* `SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms`: a trivial fibration is a weak homotopy
  equivalence.
* `SSet.isWeakHomotopyEquivalence_overPullbackMap_of_rlp_monomorphisms` compares maps
  over a base after arbitrary base change by cancelling trivial fibrations.
* `SSet.rlp_monomorphisms_iff_isWeakHomotopyEquivalence`: a Kan fibration with target a Kan
  complex is a trivial fibration exactly when it is a weak homotopy equivalence.
* `SSet.rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp`: if a weak homotopy equivalence into a
  Kan complex factors as a weak homotopy equivalence, such as an anodyne extension, followed by a
  Kan fibration, then the latter is a trivial fibration.
* `SSet.rlp_monomorphisms_of_anodyneExtensions_section`: a Kan fibration with an anodyne section
  is a trivial fibration, over any base.
* `SSet.exists_graph_factorization`: factoring the graph of a map over a base between Kan
  fibrations gives a common replacement whose first projection is a trivial fibration with an
  anodyne section.
* `SSet.anodyneExtensions_iff_isWeakHomotopyEquivalence`: a monomorphism into a Kan complex is
  anodyne exactly when it is a weak homotopy equivalence.
* `SSet.isWeakHomotopyEquivalence_fiber_map_of_section`: a section of a trivial fibration followed
  by a trivial fibration, over a base, induces weak homotopy equivalences on the fibres.

## References

* J. Lurie, *Kerodon*, Proposition 3.2.7.2 (Tag 00X1).
* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. 78 (1963).
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MorphismProperty
  HomotopicalAlgebra

open scoped Simplicial

namespace SSet

open modelCategoryQuillen

variable {X Y : SSet.{u}}

/-- A Kan fibration whose source is a Kan complex and which is a simplicial homotopy equivalence
has the right lifting property with respect to all monomorphisms: it is a trivial fibration. -/
theorem rlp_monomorphisms_of_homotopy_inverse (p : X ⟶ Y) [Fibration p] [KanComplex X]
    (g : Y ⟶ X) (H₁ : Homotopy (p ≫ g) (𝟙 X)) (H₂ : Homotopy (g ≫ p) (𝟙 Y)) :
    (monomorphisms SSet.{u}).rlp p := by
  -- Lift `H₂` along `p`, starting at `g`: its other end is a section `s` of `p`, homotopic to `g`.
  have := (anodyneExtensions.horn_ι (n := 1) 0).whiskerLeft Y p (mem_fibrations p)
  have sq : CommSq (fst Y _ ≫ g) (Y ◁ Λ[1, 0].ι) p H₂.h :=
    ⟨by
      rw [whiskerLeft_horn_one_ι _ 0, lift_const_zero_eq_comp_ι₀, Category.id_comp]
      simp only [Category.assoc]
      rw [H₂.h₀]⟩
  let s : Y ⟶ X := ι₁ ≫ sq.lift
  have hs : s ≫ p = 𝟙 Y := by rw [Category.assoc, sq.fac_right, H₂.h₁]
  -- The end `ι₀` of the cylinder factors through `Y ⊗ Λ[1, 0]`, by way of its vertex.
  have e : horn.ι 0 1 (by decide) ≫ Λ[1, 0].ι = stdSimplex.{u}.δ 1 := horn.ι_ι _ _ _
  have L : Homotopy g s := .mk' sq.lift (by
    rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← e,
      MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_left]
    simp) rfl
  -- Since `X` is a Kan complex, `p ≫ s` is homotopic to `p ≫ g`, hence to `𝟙 X`.
  obtain ⟨K⟩ := (L.precomp p).nonempty_symm
  obtain ⟨K⟩ := K.nonempty_trans H₁
  exact (Shrinking.ofHomotopy s hs K).rlp_monomorphisms

/-- A Kan fibration whose source is a Kan complex has the right lifting property with respect to
all monomorphisms (it is a trivial fibration) exactly when it is a simplicial homotopy
equivalence. -/
theorem rlp_monomorphisms_iff_exists_homotopy_inverse (p : X ⟶ Y) [Fibration p] [KanComplex X] :
    (monomorphisms SSet.{u}).rlp p ↔
      ∃ g : Y ⟶ X, Nonempty (Homotopy (p ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ p) (𝟙 Y)) := by
  exact ⟨exists_homotopy_inverse_of_rlp_monomorphisms,
    fun ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ ↦ rlp_monomorphisms_of_homotopy_inverse p g H₁ H₂⟩

/-- A morphism with the right lifting property with respect to all monomorphisms (a trivial
fibration) is a weak homotopy equivalence: a section of it, together with a homotopy from the
composite of the morphism and the section to the identity, is a homotopy inverse. -/
theorem isWeakHomotopyEquivalence_of_rlp_monomorphisms {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) : IsWeakHomotopyEquivalence p := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopy_inverse_of_rlp_monomorphisms hp
  exact .of_homotopy p H₁ H₂

/-- A product of trivial fibrations is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_piMap_of_rlp_monomorphisms {ι : Type*} {A B : ι → SSet.{u}}
    [HasProduct A] [HasProduct B] {f : ∀ i, A i ⟶ B i}
    (hf : ∀ i, (monomorphisms SSet.{u}).rlp (f i)) :
    IsWeakHomotopyEquivalence (Limits.Pi.map f) :=
  isWeakHomotopyEquivalence_of_rlp_monomorphisms fun _ _ j hj ↦ by
    have (i : ι) : HasLiftingProperty j (f i) := hf i j hj
    infer_instance

/-- A Kan fibration whose target is a Kan complex has the right lifting property with respect to
all monomorphisms (it is a trivial fibration) exactly when it is a weak homotopy equivalence. -/
theorem rlp_monomorphisms_iff_isWeakHomotopyEquivalence (p : X ⟶ Y) [Fibration p]
    [KanComplex Y] : (monomorphisms SSet.{u}).rlp p ↔ IsWeakHomotopyEquivalence p := by
  have : KanComplex X := isFibrant_of_fibration p
  rw [rlp_monomorphisms_iff_exists_homotopy_inverse,
    isWeakHomotopyEquivalence_iff_exists_homotopy_inverse]

/-- If a weak homotopy equivalence `f` into a Kan complex factors as a weak homotopy
equivalence `i`, such as an anodyne extension, followed by a Kan fibration `p`, then `p` has the
right lifting property with respect to all monomorphisms: it is a trivial fibration. -/
theorem rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp {A : SSet.{u}} {i : A ⟶ X} {p : X ⟶ Y}
    {f : A ⟶ Y} [Fibration p] [KanComplex Y] [IsWeakHomotopyEquivalence f]
    (hi : IsWeakHomotopyEquivalence i) (fac : i ≫ p = f) : (monomorphisms SSet.{u}).rlp p := by
  have : IsWeakHomotopyEquivalence (i ≫ p) := by rwa [fac]
  exact (rlp_monomorphisms_iff_isWeakHomotopyEquivalence p).2 (.of_precomp i p)

/-- A Kan fibration admitting an anodyne section is a trivial fibration, without any Kan complex
assumptions on its source or target. This is the analogue for Kan fibrations of
`SSet.LeftFibration.rlp_monomorphisms_of_leftAnodyneExtensions_section`. -/
theorem rlp_monomorphisms_of_anodyneExtensions_section (p : X ⟶ Y) [Fibration p] (i : Y ⟶ X)
    (hi : anodyneExtensions i) (h : i ≫ p = 𝟙 Y) : (monomorphisms SSet.{u}).rlp p := by
  let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp_pullbackObjObjπ P
    (rlp_monomorphisms_pullbackObjObjπ hi P) (p ≫ i) (𝟙 X)
    (by rw [← Category.assoc, h, Category.id_comp, Category.comp_id]) (by simp [h])
  exact (Shrinking.mk i h H (by simpa [h] using hH)).rlp_monomorphisms

/-- Factoring the graph of a map over `S` between Kan fibrations gives a common replacement. The
first projection is a trivial fibration, with an anodyne section recovering `f`, and the second
projection is a Kan fibration. -/
theorem exists_graph_factorization {S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}
    [Fibration p] [Fibration q] (hf : f ≫ q = p) :
    ∃ (T : SSet.{u}) (i : X ⟶ T) (a : T ⟶ X) (b : T ⟶ Y),
      i ≫ a = 𝟙 X ∧ i ≫ b = f ∧ b ≫ q = a ≫ p ∧
        (monomorphisms SSet.{u}).rlp a ∧ anodyneExtensions i ∧ Fibration b := by
  obtain ⟨T, i, a, b, hia, hib, w, ha, hi, hb⟩ :=
    hasGraphFactorization_iff.1 <|
      hasGraphFactorization_of_hasFactorization anodyneExtensions (fibrations SSet.{u})
        (mem_fibrations p) (mem_fibrations q) hf
        fun a ha ↦ @rlp_monomorphisms_of_anodyneExtensions_section _ _ a ⟨ha⟩
  exact ⟨T, i, a, b, hia, hib, w, ha, hi, ⟨hb⟩⟩

/-- A monomorphism into a Kan complex is an anodyne extension exactly when it is a weak homotopy
equivalence. -/
theorem anodyneExtensions_iff_isWeakHomotopyEquivalence {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    [KanComplex B] : anodyneExtensions i ↔ IsWeakHomotopyEquivalence i := by
  refine ⟨fun hi ↦ hi.isWeakHomotopyEquivalence, fun _ ↦ ?_⟩
  -- Factor `i` as an anodyne extension `j` followed by a Kan fibration `q`.
  let h := factorizationData anodyneExtensions (fibrations SSet.{u}) i
  have : Fibration h.p := (fibration_iff _).2 h.hp
  -- Then `q` is a trivial fibration, so `i` is a retract of `j`.
  have := rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp h.hi.isWeakHomotopyEquivalence h.fac i
    (monomorphisms.infer_property i)
  exact MorphismProperty.of_retract (P := (fibrations SSet.{u}).llp)
    (RetractArrow.ofLeftLiftingProperty h.fac) h.hi

/-- Suppose a map `f` over `S` lifts to a map `g` between trivial fibrations over its source
and target. If `g` commutes with trivial fibrations to a common object over `S`, then `f`
is a weak homotopy equivalence after any base change along `u`. -/
theorem isWeakHomotopyEquivalence_overPullbackMap_of_rlp_monomorphisms
    {S K : SSet.{u}} {A B T U V : Over S} (f : U ⟶ V)
    (a : A ⟶ U) (b : B ⟶ V) (g : A ⟶ B) (k : B ⟶ T) (hg : g ≫ b = a ≫ f)
    (ha : (monomorphisms SSet.{u}).rlp a.left)
    (hb : (monomorphisms SSet.{u}).rlp b.left)
    (hk : (monomorphisms SSet.{u}).rlp k.left)
    (hgk : (monomorphisms SSet.{u}).rlp (g ≫ k).left) (u : K ⟶ S) :
    IsWeakHomotopyEquivalence ((Over.pullback u).map f).left := by
  let F := Over.pullback u ⋙ Over.forget K
  have preserve {C D : Over S} (h : C ⟶ D) (hh : (monomorphisms SSet.{u}).rlp h.left) :
      IsWeakHomotopyEquivalence (F.map h) := by
    simpa only [F, Functor.comp_map, Over.forget_map] using
      isWeakHomotopyEquivalence_of_rlp_monomorphisms
        ((monomorphisms SSet.{u}).rlp.overPullbackMap u h hh)
  have := preserve k hk
  have : IsWeakHomotopyEquivalence (F.map g ≫ F.map k) := by
    rw [← F.map_comp]
    exact preserve _ hgk
  have := IsWeakHomotopyEquivalence.of_postcomp (F.map g) (F.map k)
  have := preserve b hb
  have := preserve a ha
  have : IsWeakHomotopyEquivalence (F.map a ≫ F.map f) := by
    rw [← F.map_comp, ← hg, F.map_comp]
    infer_instance
  simpa only [F, Functor.comp_map, Over.forget_map] using
    IsWeakHomotopyEquivalence.of_precomp (F.map a) (F.map f)

/-- Compare a commuting square of simplicial maps using trivial fibrations from its
two upper corners to a common object. The comparison survives arbitrary base change. -/
theorem isWeakHomotopyEquivalence_overPullbackMap_of_comparison
    {S A B D K : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} (hf : f ≫ q = p)
    (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ S) (g : A ⟶ B) (k : B ⟶ D)
    (hg : g ≫ b = a ≫ f) (hk : k ≫ d = b ≫ q)
    (ha : (monomorphisms SSet.{u}).rlp a) (hb : (monomorphisms SSet.{u}).rlp b)
    (h₁ : (monomorphisms SSet.{u}).rlp k) (h₂ : (monomorphisms SSet.{u}).rlp (g ≫ k))
    (u : K ⟶ S) : IsWeakHomotopyEquivalence ((Over.pullback u).map
      (Over.homMk f hf : Over.mk p ⟶ Over.mk q)).left := by
  exact isWeakHomotopyEquivalence_overPullbackMap_of_rlp_monomorphisms
    (Over.homMk f hf : Over.mk p ⟶ Over.mk q)
    (Over.homMk a rfl : Over.mk (a ≫ p) ⟶ Over.mk p)
    (Over.homMk b rfl : Over.mk (b ≫ q) ⟶ Over.mk q)
    (Over.homMk g (by
      dsimp only [CategoryTheory.Over.mk_hom]
      rw [← Category.assoc, hg, Category.assoc, hf]))
    (Over.homMk k hk : Over.mk (b ≫ q) ⟶ Over.mk d)
    (Over.OverMorphism.ext (by simpa only [Over.comp_left, Over.homMk_left] using hg))
    (by simpa only [Over.homMk_left] using ha)
    (by simpa only [Over.homMk_left] using hb)
    (by simpa only [Over.homMk_left] using h₁)
    (by simpa only [Over.comp_left, Over.homMk_left] using h₂) u

/-- Let `m` be a section of a trivial fibration `b` and `a` a trivial fibration, over `C`. Then
`m ≫ a` induces weak homotopy equivalences on the fibres over the vertices of `C`. -/
theorem isWeakHomotopyEquivalence_fiber_map_of_section {C D E E' : SSet.{u}} {π : E ⟶ C}
    {π' : E' ⟶ C} {m : E ⟶ D} {b : D ⟶ E} {a : D ⟶ E'} {g : E ⟶ E'}
    (hb : (monomorphisms SSet.{u}).rlp b) (ha : (monomorphisms SSet.{u}).rlp a) (hmb : m ≫ b = 𝟙 _)
    (hma : m ≫ a = g) (hba : b ≫ π = a ≫ π') (hg : g ≫ π' = π) (y : C _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map g hg y) := by
  subst hma
  have hm : m ≫ a ≫ π' = π := by rw [← hba, reassoc_of% hmb]
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map b hba y) hb)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map a (rfl : a ≫ π' = _) y) ha)
  have : IsWeakHomotopyEquivalence (fiber.map m hm y ≫ fiber.map b hba y) := by
    rw [← fiber.map_comp]
    simp only [hmb, fiber.map_id]
    infer_instance
  have := IsWeakHomotopyEquivalence.of_postcomp (fiber.map m hm y) (fiber.map b hba y)
  rw [fiber.map_comp m hm a rfl]
  infer_instance

end SSet
