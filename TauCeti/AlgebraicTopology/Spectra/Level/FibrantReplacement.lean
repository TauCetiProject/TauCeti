/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.OmegaSpectrum
public import TauCeti.AlgebraicTopology.Spectra.PullbackHom
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Projective cells, level fibrant replacement and Ω-spectra

The left classes in the two level weak factorization systems have the expected underlying
maps. Projective cofibrations are levelwise monomorphisms, and maps with the left lifting
property against level fibrations are levelwise anodyne extensions. The proof transfers
lifting properties through the shuffle coproduct for Day convolution, then through the
small object argument.

Consequently `levelFibrantReplacement` is equipped with a level equivalence from the identity.
A graph factorization argument shows that `Map(X, -)`, for projectively cofibrant `X`, preserves
levelwise simplicial weak homotopy equivalences between level fibrant spectra. The Ω-spectrum
test on level fibrant replacements is independent of the chosen factorizations.

We distinguish the Kan-complex test `SSet.IsWeakHomotopyEquivalence` from the realization
test `WeakEquivalence`. Only the implication from the former to the latter is used.

## References

* Hovey, Shipley and Smith, *Symmetric spectra*, §5.1.
* M. Hovey, *Model Categories*, Lemma 1.1.12 (Ken Brown’s lemma).
-/

public section

open CategoryTheory MonoidalCategory Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial DayFunctor

namespace TauCeti.SymmetricSpectrum

/-! ### Functorial level fibrant replacement -/

/-- Functorial level fibrant replacement. Factor the natural map from the identity to the
constant terminal spectrum pointwise by the level-fibration factorization. The left leg
is the replacement comparison and `levelFibrantReplacement.Z` is the replacement functor. -/
noncomputable def levelFibrantReplacement :
    MapFactorizationData (levelFibrations.llp.functorCategory SymmetricSpectrum)
      (levelFibrations.functorCategory SymmetricSpectrum)
      (show 𝟭 SymmetricSpectrum ⟶ (Functor.const _).obj (⊤_ SymmetricSpectrum) from
        { app := fun X ↦ terminal.from X
          naturality := fun _ _ _ ↦ terminalIsTerminal.hom_ext _ _ }) :=
  factorizationData _ _ _

/-- The terminal map of a functorial level fibrant replacement is a level fibration. -/
lemma levelFibrations_terminal_from_levelFibrantReplacement (X : SymmetricSpectrum) :
    levelFibrations (terminal.from (levelFibrantReplacement.Z.obj X)) := by
  rw [terminalIsTerminal.hom_ext (terminal.from _) (levelFibrantReplacement.p.app X)]
  exact levelFibrantReplacement.hp X

/-- The levels of a level fibrant replacement are Kan complexes. -/
instance kanComplex_levelFibrantReplacement (X : SymmetricSpectrum) (n : ℕ) :
    SSet.KanComplex ((evaluation n).obj (levelFibrantReplacement.Z.obj X)).right :=
  (levelFibrations_terminal_from_iff _).1
    (levelFibrations_terminal_from_levelFibrantReplacement X) n

/-- The level fibrant replacement comparison is a level equivalence. -/
lemma levelEquivalences_levelFibrantReplacement (X : SymmetricSpectrum) :
    levelEquivalences (levelFibrantReplacement.i.app X) :=
  llp_levelFibrations_le_levelEquivalences _ (levelFibrantReplacement.hi X)

/-- Level fibrant replacement both preserves and reflects level equivalences. -/
@[simp↓]
lemma levelEquivalences_levelFibrantReplacement_map_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    levelEquivalences (levelFibrantReplacement.Z.map f) ↔ levelEquivalences f := by
  rw [← levelEquivalences.precomp_iff _ _ (levelEquivalences_levelFibrantReplacement X),
    ← levelFibrantReplacement.i.naturality f]
  exact levelEquivalences.postcomp_iff _ _ (levelEquivalences_levelFibrantReplacement Y)

/-! ### Invariance in a level fibrant target -/

/-- The based mapping space out of a projectively cofibrant spectrum preserves levelwise
simplicial weak homotopy equivalences between level fibrant spectra. This is the graph
factorization argument of Ken Brown’s lemma. -/
theorem isWeakHomotopyEquivalence_mappingSpace_map
    {X E F : SymmetricSpectrum} (hX : projectiveCofibrations (initial.to X))
    (hE : levelFibrations (terminal.from E)) (hF : levelFibrations (terminal.from F))
    {f : E ⟶ F} (hf : ∀ n, SSet.IsWeakHomotopyEquivalence ((evaluation n).map f).right) :
    SSet.IsWeakHomotopyEquivalence ((mappingSpace X).map f).right := by
  let D := factorizationData levelFibrations.llp levelFibrations (prod.lift (𝟙 E) f)
  have h (B : SymmetricSpectrum) (hb : levelFibrations (terminal.from B)) (p : D.Z ⟶ B)
      (hp : levelFibrations p) (hcomp : ∀ n, SSet.IsWeakHomotopyEquivalence
        ((evaluation n).map (D.i ≫ p)).right) :
      SSet.IsWeakHomotopyEquivalence ((mappingSpace X).map p).right := by
    refine SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_mappingSpace_map hX ?_)
    rw [levelTrivialFibrations_iff]
    intro n
    have := (levelFibrations_terminal_from_iff _).1 hb n
    have := (levelFibrations_iff _).1 hp n
    rw [SSet.rlp_monomorphisms_iff_isWeakHomotopyEquivalence]
    have := isWeakHomotopyEquivalence_level_of_llp_levelFibrations D.hi n
    have hn := hcomp n
    rw [Functor.map_comp, Under.comp_right] at hn
    exact SSet.IsWeakHomotopyEquivalence.of_precomp ((evaluation n).map D.i).right _
  have hx : D.i ≫ D.p ≫ prod.fst = 𝟙 E := by rw [← Category.assoc, D.fac, prod.lift_fst]
  have hy : D.i ≫ D.p ≫ prod.snd = f := by rw [← Category.assoc, D.fac, prod.lift_snd]
  have sq := IsPullback.of_hasBinaryProduct' E F
  have := h E hE (D.p ≫ prod.fst) (levelFibrations.comp_mem _ _ D.hp
    (levelFibrations.of_isPullback sq.flip hF)) (by
      rw [hx]
      intro n
      rw [CategoryTheory.Functor.map_id, Under.id_right]
      infer_instance)
  have ht := h F hF (D.p ≫ prod.snd) (levelFibrations.comp_mem _ _ D.hp
    (levelFibrations.of_isPullback sq hE)) (by rwa [hy])
  rw [← hy]
  simp only [Functor.map_comp, Under.comp_right] at ht ⊢
  refine (SSet.isWeakHomotopyEquivalence_section_comp_iff (s := ((mappingSpace X).map
    (D.p ≫ prod.fst)).right) _ _ ?_).2 ht
  have section_eq := congrArg (mappingSpace X).map hx
  rw [CategoryTheory.Functor.map_id] at section_eq
  simpa only [Functor.map_comp, Under.comp_right, Under.id_right] using
    congrArg Under.Hom.right section_eq

/-- For any map between projectively cofibrant spectra, its mapping-space test is invariant
under levelwise simplicial weak homotopy equivalences between level fibrant targets. -/
theorem weakEquivalence_mappingSpaceBifunctor_map_app_iff
    {X Y E F : SymmetricSpectrum} {f : E ⟶ F} (g : X ⟶ Y)
    (hX : projectiveCofibrations (initial.to X)) (hY : projectiveCofibrations (initial.to Y))
    (hE : levelFibrations (terminal.from E)) (hF : levelFibrations (terminal.from F))
    (hf : ∀ n, SSet.IsWeakHomotopyEquivalence ((evaluation n).map f).right) :
    WeakEquivalence ((mappingSpaceBifunctor.map g.op).app E).right ↔
      WeakEquivalence ((mappingSpaceBifunctor.map g.op).app F).right := by
  have h (A : SymmetricSpectrum) (hA : projectiveCofibrations (initial.to A)) :
      WeakEquivalence ((mappingSpaceBifunctor.obj (Opposite.op A)).map f).right := by
    have := isWeakHomotopyEquivalence_mappingSpace_map hA hE hF hf
    exact weakEquivalence_of_isWeakHomotopyEquivalence ((mappingSpace A).map f).right
  have := h X hX
  have := h Y hY
  -- Both vertical maps of the naturality square are weak equivalences.
  have square := congrArg Under.Hom.right ((mappingSpaceBifunctor.map g.op).naturality f)
  simp only [Under.comp_right] at square
  rw [← weakEquivalence_postcomp_iff _
      ((mappingSpaceBifunctor.obj (Opposite.op X)).map f).right,
    ← square, weakEquivalence_precomp_iff]

/-- The Ω-spectrum condition is invariant under levelwise simplicial weak homotopy
equivalences between level fibrant spectra. -/
theorem isOmegaSpectrum_iff_of_levelwise_isWeakHomotopyEquivalence
    {E F : SymmetricSpectrum} (hE : levelFibrations (terminal.from E))
    (hF : levelFibrations (terminal.from F)) {f : E ⟶ F}
    (hf : ∀ n, SSet.IsWeakHomotopyEquivalence ((evaluation n).map f).right) :
    IsOmegaSpectrum E ↔ IsOmegaSpectrum F := by
  rw [isOmegaSpectrum_iff_levelFibrations_and_mappingSpace,
    isOmegaSpectrum_iff_levelFibrations_and_mappingSpace, and_iff_right hE, and_iff_right hF]
  exact forall_congr' fun n ↦ weakEquivalence_mappingSpaceBifunctor_map_app_iff
    (freeStabilizationMap n (𝟙_ _)) (projectiveCofibrations_initial_to_free _ _)
    (projectiveCofibrations_initial_to_free _ _) hE hF hf

/-- The Ω-spectrum test on level fibrant replacements depends only on the levelwise
simplicial weak homotopy type. This works for arbitrary choices of the two factorizations. -/
theorem isOmegaSpectrum_mapFactorizationData_Z_iff
    {E F : SymmetricSpectrum} {f : E ⟶ F}
    (hf : ∀ n, SSet.IsWeakHomotopyEquivalence ((evaluation n).map f).right)
    (D : MapFactorizationData levelFibrations.llp levelFibrations (terminal.from E))
    (D' : MapFactorizationData levelFibrations.llp levelFibrations (terminal.from F)) :
    IsOmegaSpectrum D.Z ↔ IsOmegaSpectrum D'.Z := by
  have := D.hi _ D'.hp
  have sq : CommSq (f ≫ D'.i) D.i D'.p (terminal.from D.Z) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  apply isOmegaSpectrum_iff_of_levelwise_isWeakHomotopyEquivalence
    (levelFibrations_terminal_from_Z D) (levelFibrations_terminal_from_Z D') (f := sq.lift)
  intro n
  have := isWeakHomotopyEquivalence_level_of_llp_levelFibrations D.hi n
  have := isWeakHomotopyEquivalence_level_of_llp_levelFibrations D'.hi n
  have := hf n
  have : SSet.IsWeakHomotopyEquivalence (((evaluation n).map D.i).right ≫
      ((evaluation n).map sq.lift).right) := by
    -- The composite functor maps each arrow to the right component of its level map.
    have fac : ((evaluation n).map D.i).right ≫ ((evaluation n).map sq.lift).right =
        ((evaluation n).map f).right ≫ ((evaluation n).map D'.i).right :=
      ((CommSq.mk sq.fac_left).map (evaluation n ⋙ PointedSSet.forgetBasepoint)).w
    rw [fac]
    infer_instance
  exact SSet.IsWeakHomotopyEquivalence.of_precomp ((evaluation n).map D.i).right _

end TauCeti.SymmetricSpectrum
