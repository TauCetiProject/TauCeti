/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Constructions

/-!
# Weak homotopy equivalences of simplicial sets

A map `f : X ⟶ Y` of simplicial sets is a *weak homotopy equivalence*
(`SSet.IsWeakHomotopyEquivalence`) when, for every Kan complex `Z`, precomposition with `f` induces
a bijection `π₀ Fun(Y, Z) → π₀ Fun(X, Z)` on the connected components of the simplicial sets of
maps. This is the definition of Kerodon, which tests `f` against Kan complexes rather than through
geometric realization; it does not use the realization-based weak equivalences of
`TauCeti/AlgebraicTopology/SimplicialSet/WeakEquivalence.lean`.

The vertices of `Fun(X, Z) = (ihom X).obj Z` are the maps `X ⟶ Z` (`SSet.ihomObj₀Equiv`) and its
edges between two such vertices are the simplicial homotopies between them
(`SSet.ihomEdgeEquiv`), see `TauCeti/AlgebraicTopology/SimplicialSet/Homotopy/Basic.lean`.
When `Z` is a Kan complex, two maps lie in the same connected component of `Fun(X, Z)` exactly when
they are homotopic (`SSet.π₀_mk_ihomObj₀Equiv_symm_eq_iff`), so that `f` is a weak homotopy
equivalence exactly when it induces a bijection on homotopy classes of maps into every Kan complex
(`SSet.isWeakHomotopyEquivalence_iff_homotopy`).

Weak homotopy equivalences contain the isomorphisms, are stable under composition and satisfy
two out of three and two out of six. Every simplicial homotopy equivalence is a weak homotopy
equivalence, and between Kan complexes the converse holds. A simplicial set `K` is weakly
contractible in the sense of `SSet.IsWeaklyContractible` exactly when its map to `Δ[0]` is a weak
homotopy equivalence, which is Kerodon's definition of weak contractibility.

## Main declarations

* `SSet.IsWeakHomotopyEquivalence`: weak homotopy equivalences of simplicial sets.
* `SSet.isWeakHomotopyEquivalence_iff_homotopy`: the characterization through homotopy classes.
* `SSet.IsWeakHomotopyEquivalence.of_homotopy`: homotopy equivalences are weak homotopy
  equivalences, and `SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse`: between Kan
  complexes, weak homotopy equivalences are homotopy equivalences.
* `SSet.IsWeakHomotopyEquivalence.of_precomp`, `SSet.IsWeakHomotopyEquivalence.of_postcomp`:
  two out of three, and `SSet.IsWeakHomotopyEquivalence.of_comp_of_comp`: two out of six.
* `SSet.IsWeakHomotopyEquivalence.bijective_mapπ₀`: weak homotopy equivalences induce bijections on
  connected components.
* `SSet.isWeakHomotopyEquivalence_pre_app`: restriction `Fun(Y, Z) ⟶ Fun(X, Z)` along a weak
  homotopy equivalence, for a Kan complex `Z`, is a weak homotopy equivalence, and not merely a
  bijection on connected components.
* `SSet.isWeaklyContractible_op_iff`: opposite preserves and reflects weak contractibility.
* `SSet.isWeaklyContractible_iff_isWeakHomotopyEquivalence`: `K` is weakly contractible exactly
  when `K ⟶ Δ[0]` is a weak homotopy equivalence.
* `SSet.isWeaklyContractible_iff_of_isWeakHomotopyEquivalence`: weak homotopy equivalences
  preserve and reflect weak contractibility.

## References

* J. Lurie, *Kerodon*, Definition 3.1.7.12 (Tag 00UA), Proposition 3.1.7.13 (Tag 00UB) and
  Definition 3.2.4.16 (Tag 04GW).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits

open scoped Simplicial

universe u

namespace SSet

variable {X Y Z : SSet.{u}}

/-- A map `f : X ⟶ Y` of simplicial sets is a *weak homotopy equivalence* if, for every Kan complex
`Z` in the same universe, precomposition with `f` induces a bijection
`π₀ Fun(Y, Z) → π₀ Fun(X, Z)` on connected components of the simplicial sets of maps. -/
class IsWeakHomotopyEquivalence (f : X ⟶ Y) : Prop where
  bijective_mapπ₀_pre_app (Z : SSet.{u}) [KanComplex Z] :
    Function.Bijective (mapπ₀ ((pre f).app Z))

/-- A map is a weak homotopy equivalence exactly when it induces a bijection on homotopy classes of
maps into every Kan complex `Z`: every map `X ⟶ Z` is homotopic to one factoring through `f`, and
two maps `Y ⟶ Z` are homotopic as soon as their composites with `f` are. -/
lemma isWeakHomotopyEquivalence_iff_homotopy (f : X ⟶ Y) :
    IsWeakHomotopyEquivalence f ↔ ∀ (Z : SSet.{u}) [KanComplex Z],
      (∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, Nonempty (Homotopy (f ≫ h) g)) ∧
        ∀ h h' : Y ⟶ Z, Nonempty (Homotopy (f ≫ h) (f ≫ h')) → Nonempty (Homotopy h h') := by
  refine ⟨fun hf Z _ ↦ ⟨fun g ↦ ?_, fun h h' H ↦ ?_⟩, fun H ↦ ⟨fun Z _ ↦ ⟨?_, ?_⟩⟩⟩
  · obtain ⟨c, hc⟩ := (hf.bijective_mapπ₀_pre_app Z).2 (π₀.mk ((ihomObj₀Equiv X Z).symm g))
    obtain ⟨h, rfl⟩ := π₀_mk_ihomObj₀Equiv_symm_surjective Y Z c
    rw [mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm, π₀_mk_ihomObj₀Equiv_symm_eq_iff] at hc
    exact ⟨h, hc⟩
  · rw [← π₀_mk_ihomObj₀Equiv_symm_eq_iff]
    apply (hf.bijective_mapπ₀_pre_app Z).1
    rwa [mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm, mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm,
      π₀_mk_ihomObj₀Equiv_symm_eq_iff]
  · intro c c' hcc'
    obtain ⟨h, rfl⟩ := π₀_mk_ihomObj₀Equiv_symm_surjective Y Z c
    obtain ⟨h', rfl⟩ := π₀_mk_ihomObj₀Equiv_symm_surjective Y Z c'
    rw [mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm, mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm,
      π₀_mk_ihomObj₀Equiv_symm_eq_iff] at hcc'
    exact (π₀_mk_ihomObj₀Equiv_symm_eq_iff _ _).2 ((H Z).2 h h' hcc')
  · intro c
    obtain ⟨g, rfl⟩ := π₀_mk_ihomObj₀Equiv_symm_surjective X Z c
    obtain ⟨h, hh⟩ := (H Z).1 g
    exact ⟨π₀.mk ((ihomObj₀Equiv Y Z).symm h), by
      rwa [mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm, π₀_mk_ihomObj₀Equiv_symm_eq_iff]⟩

namespace IsWeakHomotopyEquivalence

variable (f : X ⟶ Y)

/-- If `f : X ⟶ Y` is a weak homotopy equivalence, every map from `X` to a Kan complex is homotopic
to the composite of `f` with a map from `Y`. -/
lemma exists_homotopy [IsWeakHomotopyEquivalence f] [KanComplex Z] (g : X ⟶ Z) :
    ∃ h : Y ⟶ Z, Nonempty (Homotopy (f ≫ h) g) :=
  (((isWeakHomotopyEquivalence_iff_homotopy f).1 ‹_› Z).1 g)

/-- If `f : X ⟶ Y` is a weak homotopy equivalence, two maps from `Y` to a Kan complex are homotopic
as soon as their composites with `f` are. -/
lemma nonempty_homotopy [IsWeakHomotopyEquivalence f] [KanComplex Z] {h h' : Y ⟶ Z}
    (H : Nonempty (Homotopy (f ≫ h) (f ≫ h'))) : Nonempty (Homotopy h h') :=
  (((isWeakHomotopyEquivalence_iff_homotopy f).1 ‹_› Z).2 h h' H)

/-- Every isomorphism of simplicial sets is a weak homotopy equivalence. -/
instance of_isIso [IsIso f] : IsWeakHomotopyEquivalence f where
  bijective_mapπ₀_pre_app Z _ := by
    refine Function.bijective_iff_has_inverse.2
      ⟨mapπ₀ ((pre (inv f)).app Z), fun c ↦ ?_, fun c ↦ ?_⟩
    · rw [← Function.comp_apply (f := mapπ₀ _), ← mapπ₀_pre_app_comp, IsIso.inv_hom_id, pre_id,
        NatTrans.id_app, mapπ₀_id_apply]
    · rw [← Function.comp_apply (f := mapπ₀ _), ← mapπ₀_pre_app_comp, IsIso.hom_inv_id, pre_id,
        NatTrans.id_app, mapπ₀_id_apply]

/-- A composite of weak homotopy equivalences is a weak homotopy equivalence. -/
instance comp (g : Y ⟶ Z) [IsWeakHomotopyEquivalence f] [IsWeakHomotopyEquivalence g] :
    IsWeakHomotopyEquivalence (f ≫ g) where
  bijective_mapπ₀_pre_app W _ := by
    rw [mapπ₀_pre_app_comp]
    exact (bijective_mapπ₀_pre_app (f := f) W).comp (bijective_mapπ₀_pre_app W)

/-- If `f` and `f ≫ g` are weak homotopy equivalences, then so is `g`. -/
lemma of_precomp (g : Y ⟶ Z) [IsWeakHomotopyEquivalence f]
    [IsWeakHomotopyEquivalence (f ≫ g)] : IsWeakHomotopyEquivalence g where
  bijective_mapπ₀_pre_app W _ := by
    have h := bijective_mapπ₀_pre_app (f := f ≫ g) W
    rwa [mapπ₀_pre_app_comp, Function.Bijective.of_comp_iff' (bijective_mapπ₀_pre_app W)] at h

/-- If `g` and `f ≫ g` are weak homotopy equivalences, then so is `f`. -/
lemma of_postcomp (g : Y ⟶ Z) [IsWeakHomotopyEquivalence g]
    [IsWeakHomotopyEquivalence (f ≫ g)] : IsWeakHomotopyEquivalence f where
  bijective_mapπ₀_pre_app W _ := by
    have h := bijective_mapπ₀_pre_app (f := f ≫ g) W
    rwa [mapπ₀_pre_app_comp, Function.Bijective.of_comp_iff _ (bijective_mapπ₀_pre_app W)] at h

/-- **Two out of six**: if `f ≫ g` and `g ≫ h` are weak homotopy equivalences, then so is `g`.
On homotopy classes of maps into a Kan complex, the first composite makes precomposition with `g`
injective and the second makes it surjective. -/
lemma of_comp_of_comp {W : SSet.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    [IsWeakHomotopyEquivalence (f ≫ g)] [IsWeakHomotopyEquivalence (g ≫ h)] :
    IsWeakHomotopyEquivalence g where
  bijective_mapπ₀_pre_app V _ := by
    have h₁ := bijective_mapπ₀_pre_app (f := f ≫ g) V
    have h₂ := bijective_mapπ₀_pre_app (f := g ≫ h) V
    rw [mapπ₀_pre_app_comp] at h₁ h₂
    exact ⟨h₁.injective.of_comp, h₂.surjective.of_comp⟩

/-- A simplicial homotopy equivalence is a weak homotopy equivalence. -/
lemma of_homotopy {g : Y ⟶ X} (H₁ : Homotopy (f ≫ g) (𝟙 X)) (H₂ : Homotopy (g ≫ f) (𝟙 Y)) :
    IsWeakHomotopyEquivalence f := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  refine fun Z _ ↦ ⟨fun φ ↦ ⟨g ≫ φ, ?_⟩, fun h h' ⟨K⟩ ↦ ?_⟩
  · have H := H₁.postcomp φ
    rw [Category.assoc, Category.id_comp] at H
    exact ⟨H⟩
  · have H := H₂.postcomp h
    have H' := H₂.postcomp h'
    rw [Category.assoc, Category.id_comp] at H H'
    obtain ⟨H⟩ := H.nonempty_symm
    obtain ⟨H⟩ := H.nonempty_trans (K.precomp g)
    exact H.nonempty_trans H'

/-- A weak homotopy equivalence with nonempty target has nonempty source, as maps into the empty
Kan complex detect. -/
lemma nonempty [IsWeakHomotopyEquivalence f] [Y.Nonempty] : X.Nonempty := by
  by_contra hX
  obtain ⟨h, -⟩ := exists_homotopy f
    ((isInitialOfNotNonempty hX).to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty))
  obtain ⟨y⟩ := ‹Y.Nonempty›
  exact (h.app _ y).elim

/-- A weak homotopy equivalence induces a bijection on connected components, as maps into a discrete
simplicial set detect. -/
lemma bijective_mapπ₀ [IsWeakHomotopyEquivalence f] : Function.Bijective (mapπ₀ f) := by
  -- Maps from `K` to the discrete simplicial set on `ι` are functions `π₀ K → ι`, compatibly with
  -- precomposition, and homotopic maps give the same function.
  let ι := ULift.{u} Bool
  have hcomp (h : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι) :
      homConstEquiv ι X (f ≫ h) = homConstEquiv ι Y h ∘ mapπ₀ f :=
    funext (π₀.rec fun x ↦ by simp [mapπ₀_mk])
  have hhom {K : SSet.{u}} {g g' : K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι}
      (H : Nonempty (Homotopy g g')) : homConstEquiv ι K g = homConstEquiv ι K g' :=
    funext (π₀.rec fun x ↦ by
      simpa [mapπ₀_mk] using
        congrArg (constπ₀Equiv ι) (congrFun H.some.mapπ₀_eq (π₀.mk x)))
  refine ⟨(Function.surjective_comp_right_iff_injective (γ := ι)).1 fun s ↦ ?_,
    (Function.injective_comp_right_iff_surjective (γ := ι)).1 fun s s' h ↦ ?_⟩
  · obtain ⟨h, H⟩ := exists_homotopy f ((homConstEquiv ι X).symm s)
    exact ⟨homConstEquiv ι Y h, by simpa only [hcomp, Equiv.apply_symm_apply] using hhom H⟩
  · obtain ⟨g, rfl⟩ := (homConstEquiv ι Y).surjective s
    obtain ⟨g', rfl⟩ := (homConstEquiv ι Y).surjective s'
    refine hhom (nonempty_homotopy f ⟨.ofEq (congrArg _ ((homConstEquiv ι X).injective ?_))⟩)
    rw [hcomp, hcomp]
    exact h

end IsWeakHomotopyEquivalence

/-- For a weak homotopy equivalence `f : X ⟶ Y` and a Kan complex `Z`, two maps to `Fun(Y, Z)` are
homotopic as soon as their composites with `Fun(Y, Z) ⟶ Fun(X, Z)` are. -/
private lemma nonempty_homotopy_of_comp_pre_app (f : X ⟶ Y) [IsWeakHomotopyEquivalence f]
    {K : SSet.{u}} [KanComplex Z] {g h : K ⟶ (ihom Y).obj Z}
    (H : Homotopy (g ≫ (pre f).app Z) (h ≫ (pre f).app Z)) : Nonempty (Homotopy g h) := by
  have H' := H.ihomSwap
  rw [ihomSwapEquiv_comp_pre_app, ihomSwapEquiv_comp_pre_app] at H'
  obtain ⟨H'⟩ := IsWeakHomotopyEquivalence.nonempty_homotopy f ⟨H'⟩
  simpa only [← ihomSwapEquiv_symm Y K Z, Equiv.symm_apply_apply] using
    Nonempty.intro H'.ihomSwap

/-- For a weak homotopy equivalence `f : X ⟶ Y` and a Kan complex `Z`, every map to `Fun(X, Z)`
lifts along `Fun(Y, Z) ⟶ Fun(X, Z)` up to homotopy. -/
private lemma exists_homotopy_comp_pre_app (f : X ⟶ Y) [IsWeakHomotopyEquivalence f]
    {K : SSet.{u}} [KanComplex Z] (k : K ⟶ (ihom X).obj Z) :
    ∃ g : K ⟶ (ihom Y).obj Z, Nonempty (Homotopy (g ≫ (pre f).app Z) k) := by
  obtain ⟨h, ⟨H⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy f (ihomSwapEquiv X K Z k)
  obtain ⟨g, rfl⟩ := (ihomSwapEquiv Y K Z).surjective h
  refine ⟨g, ?_⟩
  rw [← ihomSwapEquiv_comp_pre_app] at H
  simpa only [← ihomSwapEquiv_symm X K Z, Equiv.symm_apply_apply] using
    Nonempty.intro H.ihomSwap

/-- Restriction `Fun(Y, Z) ⟶ Fun(X, Z)` along a weak homotopy equivalence `f : X ⟶ Y`, for a Kan
complex `Z`, is a weak homotopy equivalence. -/
instance isWeakHomotopyEquivalence_pre_app (f : X ⟶ Y) [IsWeakHomotopyEquivalence f] (Z : SSet.{u})
    [KanComplex Z] : IsWeakHomotopyEquivalence ((pre f).app Z) := by
  obtain ⟨g, ⟨H⟩⟩ := exists_homotopy_comp_pre_app f (𝟙 ((ihom X).obj Z))
  have H' := H.precomp ((pre f).app Z)
  rw [← Category.assoc, Category.comp_id, ← Category.id_comp ((pre f).app Z)] at H'
  obtain ⟨K⟩ := nonempty_homotopy_of_comp_pre_app f H'
  exact .of_homotopy _ K H

/-- The morphism property detected by mapping into Kan complexes. -/
def weakHomotopyEquivalences : MorphismProperty SSet.{u} :=
  fun _ _ g ↦ IsWeakHomotopyEquivalence g

@[simp]
lemma weakHomotopyEquivalences_iff (g : X ⟶ Y) :
    weakHomotopyEquivalences g ↔ IsWeakHomotopyEquivalence g := Iff.rfl

instance : weakHomotopyEquivalences.{u}.IsMultiplicative where
  id_mem X := by rw [weakHomotopyEquivalences_iff]; infer_instance
  comp_mem f g hf hg := by
    rw [weakHomotopyEquivalences_iff] at hf hg ⊢
    exact IsWeakHomotopyEquivalence.comp f g

instance : weakHomotopyEquivalences.{u}.HasTwoOutOfThreeProperty where
  of_precomp f g hf hfg := by
    rw [weakHomotopyEquivalences_iff] at hf hfg ⊢
    exact IsWeakHomotopyEquivalence.of_precomp f g
  of_postcomp f g hg hfg := by
    rw [weakHomotopyEquivalences_iff] at hg hfg ⊢
    exact IsWeakHomotopyEquivalence.of_postcomp f g

instance : weakHomotopyEquivalences.{u}.RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun i g hg ↦ by
      rw [weakHomotopyEquivalences_iff] at hg ⊢
      exact IsWeakHomotopyEquivalence.comp i.hom g)
    (fun i g hg ↦ by
      rw [weakHomotopyEquivalences_iff] at hg ⊢
      exact IsWeakHomotopyEquivalence.comp g i.hom)

/-- The fibre map is a weak homotopy equivalence exactly when the pullback of the
map over the base along the corresponding vertex is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_fiber_map_iff_overPullbackMap
    {S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} (hf : f ≫ q = p) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f hf s) ↔
      IsWeakHomotopyEquivalence ((Over.pullback (const s : Δ[0] ⟶ S)).map
        (Over.homMk f hf : Over.mk p ⟶ Over.mk q)).left :=
  fiber.map_iff_overPullbackMap weakHomotopyEquivalences hf s

/-- A section of a weak homotopy equivalence can be cancelled when testing whether a
composite with an arbitrary target map is a weak homotopy equivalence. -/
lemma isWeakHomotopyEquivalence_section_comp_iff {A B D : SSet.{u}} {s : A ⟶ B}
    [IsWeakHomotopyEquivalence s] (t : A ⟶ D) (σ : B ⟶ A) (hσ : σ ≫ s = 𝟙 B) :
    IsWeakHomotopyEquivalence (σ ≫ t) ↔ IsWeakHomotopyEquivalence t := by
  have : IsWeakHomotopyEquivalence (σ ≫ s) := by
    rw [hσ]
    infer_instance
  have := IsWeakHomotopyEquivalence.of_postcomp σ s
  exact ⟨fun _ ↦ IsWeakHomotopyEquivalence.of_precomp σ t, fun _ ↦ inferInstance⟩

/-- A map between Kan complexes is a weak homotopy equivalence exactly when it is a simplicial
homotopy equivalence. -/
lemma isWeakHomotopyEquivalence_iff_exists_homotopy_inverse [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) : IsWeakHomotopyEquivalence f ↔
      ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y)) := by
  refine ⟨fun _ ↦ ?_, fun ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ ↦ .of_homotopy f H₁ H₂⟩
  obtain ⟨g, ⟨H⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy f (𝟙 X)
  refine ⟨g, ⟨H⟩, IsWeakHomotopyEquivalence.nonempty_homotopy f ?_⟩
  have H' := H.postcomp f
  rw [Category.assoc, Category.id_comp, ← Category.comp_id f] at H'
  exact ⟨H'⟩

/-- A simplicial set `K` is weakly contractible exactly when its map to `Δ[0]` is a weak homotopy
equivalence. -/
lemma isWeaklyContractible_iff_isWeakHomotopyEquivalence {K : SSet.{u}} (p : K ⟶ Δ[0]) :
    IsWeaklyContractible K ↔ IsWeakHomotopyEquivalence p := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨fun Z _ ↦ ?_⟩⟩
  · rw [isWeakHomotopyEquivalence_iff_homotopy]
    refine fun Z _ ↦ ⟨fun g ↦ ?_, fun h h' ⟨H⟩ ↦ ?_⟩
    · obtain ⟨z, H⟩ := IsWeaklyContractible.exists_homotopy_const g
      exact ⟨const z, by rwa [comp_const]⟩
    · obtain ⟨x⟩ := IsWeaklyContractible.nonempty (K := K)
      have hx : (const x : Δ[0] ⟶ K) ≫ p = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      have H' := H.precomp (const x : Δ[0] ⟶ K)
      rw [← Category.assoc, ← Category.assoc, hx, Category.id_comp, Category.id_comp] at H'
      exact ⟨H'⟩
  · obtain ⟨x⟩ := IsWeakHomotopyEquivalence.nonempty p
    refine ⟨evalAt x Z, ⟨.ofEq (congrArg _ (constMaps_evalAt K x Z))⟩, ?_⟩
    -- Write `M = Fun(K, Z)`. Both `evalAt x Z ≫ constMaps K Z` and `𝟙 M` are adjoint to maps
    -- `K ⟶ Fun(M, Z)`: the evaluation map `E` and its precomposite with the constant map at `x`.
    let M := (ihom K).obj Z
    let E : K ⟶ (ihom M).obj Z := curry ((β_ M K).hom ≫ (ihom.ev K).app Z)
    -- Since `p` is a weak homotopy equivalence, `E` is homotopic to a map through `Δ[0]`, which
    -- is unchanged by precomposition with the constant map at `x`.
    obtain ⟨H⟩ : Nonempty (Homotopy (const x ≫ E) E) := by
      obtain ⟨h, ⟨H⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy p E
      have hc : (const x : K ⟶ K) ≫ p = p := stdSimplex.isTerminalObj₀.hom_ext _ _
      have H' := H.precomp (const x : K ⟶ K)
      rw [← Category.assoc, hc] at H'
      obtain ⟨H'⟩ := H'.nonempty_symm
      exact H'.nonempty_trans H
    -- Transposing this homotopy across the braiding `K ⊗ M ≅ M ⊗ K` gives the required homotopy.
    have H' := (H.uncurry.precomp (β_ K M).hom).curry
    have h₁ : curry ((β_ K M).hom ≫ uncurry E) = 𝟙 M := by
      rw [uncurry_curry, SymmetricCategory.symmetry_assoc, ← uncurry_id_eq_ev, curry_uncurry]
    have h₂ : curry ((β_ K M).hom ≫ uncurry (const x ≫ E)) = evalAt x Z ≫ constMaps K Z := by
      have hs : (β_ K M).hom ≫ M ◁ const x ≫ (β_ M K).hom = snd K M ≫ lift (const x) (𝟙 M) := by
        ext : 1 <;> simp
      rw [evalAt_constMaps, uncurry_natural_left, uncurry_curry, evalAt_eq, reassoc_of% hs]
    rw [h₁, h₂] at H'
    exact ⟨H'⟩

/-- The map from a weakly contractible simplicial set to `Δ[0]` is a weak homotopy equivalence. -/
instance {K : SSet.{u}} [IsWeaklyContractible K] (p : K ⟶ Δ[0]) :
    IsWeakHomotopyEquivalence p :=
  (isWeaklyContractible_iff_isWeakHomotopyEquivalence p).1 ‹_›

/-- Weakly contractible simplicial sets are preserved and reflected by weak homotopy
equivalences. -/
lemma isWeaklyContractible_iff_of_isWeakHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] : IsWeaklyContractible X ↔ IsWeaklyContractible Y := by
  let q := stdSimplex.isTerminalObj₀.from Y
  rw [isWeaklyContractible_iff_isWeakHomotopyEquivalence (f ≫ q),
    isWeaklyContractible_iff_isWeakHomotopyEquivalence q]
  exact ⟨fun _ ↦ IsWeakHomotopyEquivalence.of_precomp f q, fun _ ↦ inferInstance⟩

/-- Opposite preserves weak contractibility, by testing homotopy classes of maps into Kan
complexes and reversing their homotopies. -/
instance IsWeaklyContractible.op (K : SSet.{u}) [IsWeaklyContractible K] :
    IsWeaklyContractible K.op := by
  let p := stdSimplex.isTerminalObj₀.from K.op
  apply (isWeaklyContractible_iff_isWeakHomotopyEquivalence p).2
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  intro Z _
  obtain ⟨x⟩ := IsWeaklyContractible.nonempty (K := K)
  refine ⟨fun g ↦ ?_, fun h h' ⟨H⟩ ↦ ?_⟩
  · let ε := opFunctorCompOpFunctorIso
    obtain ⟨z, ⟨H⟩⟩ := IsWeaklyContractible.exists_homotopy_const (K := K)
      (ε.inv.app K ≫ opFunctor.map g)
    have H' := H.op.postcomp (ε.hom.app Z)
    have h₀ : opFunctor.map (ε.inv.app K ≫ opFunctor.map g) ≫ ε.hom.app Z = g := by
      ext m y
      simp [ε, opFunctor_map]
    have h₁ : opFunctor.map (const z : K ⟶ Z.op) ≫ ε.hom.app Z =
        const (opObjEquiv z) := by
      simp [ε]
    rw [h₀, h₁] at H'
    obtain ⟨H'⟩ := Homotopy.nonempty_symm (Z := Z) H'
    exact ⟨const (opObjEquiv z), by simpa only [comp_const] using Nonempty.intro H'⟩
  · have hx : (const (opObjEquiv.symm x) : Δ[0] ⟶ K.op) ≫ p = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have H' := H.precomp (const (opObjEquiv.symm x) : Δ[0] ⟶ K.op)
    rw [← Category.assoc, ← Category.assoc, hx, Category.id_comp, Category.id_comp] at H'
    exact ⟨H'⟩

/-- A simplicial set is weakly contractible exactly when its opposite is. -/
theorem isWeaklyContractible_op_iff (K : SSet.{u}) :
    IsWeaklyContractible K.op ↔ IsWeaklyContractible K := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  exact IsWeaklyContractible.of_iso (K := K.op.op) (L := K)
    (opFunctorCompOpFunctorIso.app K)

end SSet
