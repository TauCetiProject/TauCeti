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
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial DayFunctor

namespace CategoryTheory.MorphismProperty

/-- The left lifting property against a class pulled back to an undercategory can be checked
after forgetting the structure maps. In a lifting problem in the base category, the two
horizontal maps induce the missing structure maps on the right. -/
lemma llp_inverseImage_under_forget {C : Type*} [Category* C] (W : MorphismProperty C)
    (A : C) : (W.inverseImage (CategoryTheory.Under.forget A)).llp =
      W.llp.inverseImage (CategoryTheory.Under.forget A) := by
  ext X Y i
  constructor
  · intro hi B D p hp
    refine ⟨fun {a b} sq ↦ ?_⟩
    change CommSq a i.right p b at sq
    let j : CategoryTheory.Under.mk (X.hom ≫ a) ⟶ CategoryTheory.Under.mk (Y.hom ≫ b) :=
      CategoryTheory.Under.homMk p (by
        change (X.hom ≫ a) ≫ p = Y.hom ≫ b
        rw [Category.assoc, sq.w, CategoryTheory.Under.w_assoc])
    have := hi j hp
    have sq' : CommSq (CategoryTheory.Under.homMk a rfl : X ⟶ CategoryTheory.Under.mk (X.hom ≫ a))
        i j (CategoryTheory.Under.homMk b rfl) := ⟨CategoryTheory.Under.UnderMorphism.ext sq.w⟩
    exact ⟨⟨{ l := sq'.lift.right
              fac_left := congrArg (CategoryTheory.Under.forget A).map sq'.fac_left
              fac_right := congrArg (CategoryTheory.Under.forget A).map sq'.fac_right }⟩⟩
  · intro hi B D p hp
    have : HasLiftingProperty i.right p.right := hi _ hp
    exact HasLiftingProperty.under i p

end CategoryTheory.MorphismProperty

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-- A left lifting property of pointed maps passes to the individual levels of the free
symmetric sequence: each is a coproduct indexed by the bijections between the two levels. -/
lemma llp_free_sequence_level {W : MorphismProperty PointedSSet.{0}}
    {K L : PointedSSet.{0}} {i : K ⟶ L} (hi : W.llp i) (n m : ℕ) :
    W.llp (((SymmetricSequence.free n).map i).natTrans.app (FiniteBijection.mk m)) := by
  let e := Arrow.isoMk' (((SymmetricSequence.free n).map i).natTrans.app
      (FiniteBijection.mk m))
    (Limits.Sigma.map (fun _ : FiniteBijection.mk n ⟶ FiniteBijection.mk m ↦ i))
    (SymmetricSequence.freeLevelIso n m K) (SymmetricSequence.freeLevelIso n m L)
    (SymmetricSequence.freeLevelIso_hom_naturality n m i).symm
  rw [W.llp.arrow_mk_iso_iff e]
  exact MorphismProperty.colimMap _ (fun _ ↦ hi)

/-- Convolution with a fixed symmetric sequence preserves a left lifting property levelwise
if cotensoring by its levels preserves the class of right maps. -/
lemma llp_whiskerLeft_level {W : MorphismProperty PointedSSet.{0}}
    (X : SymmetricSequence.{0})
    (hX : ∀ (n : ℕ) ⦃E B : PointedSSet.{0}⦄ (p : E ⟶ B), W p →
      W ((PointedSSet.ihom (X.functor.obj (FiniteBijection.mk n))).map p))
    {Y Z : SymmetricSequence.{0}} {i : Y ⟶ Z}
    (hi : ∀ n : ℕ, W.llp (i.natTrans.app (FiniteBijection.mk n))) (m : ℕ) :
    W.llp ((X ◁ i).natTrans.app (FiniteBijection.mk m)) := by
  let M := FiniteBijection.mk m
  have hs (S : Finset (Fin m)) :
      W.llp (X.functor.obj (FiniteBijection.mk S.card) ◁
        i.natTrans.app (FiniteBijection.mk Sᶜ.card)) := by
    intro E B p hp
    exact ((CategoryTheory.ihom.adjunction _).hasLiftingProperty_iff _ _).2
      (hi _ _ (hX _ _ hp))
  refine IsStableUnderColimitsOfShape.condition (W := W.llp) _ _ _ _
    (DayFunctor.isColimitShuffleCofan X Y M) (DayFunctor.isColimitShuffleCofan X Z M)
    (Discrete.natTrans fun S ↦ X.functor.obj (FiniteBijection.mk S.as.card) ◁
      i.natTrans.app (FiniteBijection.mk S.asᶜ.card)) (fun S ↦ hs S.as) _ ?_
  rintro ⟨S⟩
  change (DayFunctor.shuffleCofan X Y M).inj S ≫ _ =
    _ ≫ (DayFunctor.shuffleCofan X Z M).inj S
  erw [DayFunctor.shuffleCofan_inj, DayFunctor.shuffleCofan_inj, Category.assoc,
    NatTrans.naturality, DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc]
  rfl

/-- Cell complexes on `Fₙ(i₊)`, and their retracts, have the prescribed lifting property
levelwise if the generating simplicial maps do and based mapping objects out of spheres
preserve the right class. -/
theorem retracts_freeCells_le_levelwise_llp {T W : MorphismProperty SSet.{0}}
    (hT : T ≤ W.llp)
    (hW : ∀ (n : ℕ) ⦃E B : PointedSSet.{0}⦄ (p : E ⟶ B), W p.right →
      W ((PointedSSet.ihom (circle.smashPow (Fin n))).map p).right) :
    (transfiniteCompositions.{0} (coproducts.{0} (freeCells T)).pushouts).retracts ≤
      levelwise W.llp := by
  intro X Y f hf
  rw [levelwise_iff]
  intro m
  let P := W.inverseImage forgetBasepoint
  have he : P.llp = W.llp.inverseImage forgetBasepoint :=
    llp_inverseImage_under_forget W _
  let Q := P.llp.inverseImage (evaluation m)
  have hc : Q.IsStableUnderCobaseChange :=
    ⟨fun sq h ↦ P.llp.of_isPushout (sq.map (evaluation m)) h⟩
  have ht : IsStableUnderTransfiniteComposition.{0} Q := by
    constructor
    intro J _ _ _ _
    have : PreservesWellOrderContinuousOfShape J (evaluation m) :=
      ⟨fun _ _ ↦ inferInstance⟩
    dsimp only [Q]
    infer_instance
  have h : (transfiniteCompositions.{0} (coproducts.{0} (freeCells T)).pushouts).retracts ≤
      Q := by
    rw [retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
    intro A B g hg
    obtain ⟨n, @⟨U, V, i, hi⟩⟩ := (freeCells_iff _).1 hg
    have hP : P.llp (addBasepoint.map i) := by
      rw [he]
      exact addBasepoint_map_right_mem W.llp (hT _ hi)
    exact llp_whiskerLeft_level (W := P) SymmetricSequence.sphere hW
      (llp_free_sequence_level hP n) m
  have hfm : P.llp ((evaluation m).map f) := h _ hf
  rw [he] at hfm
  exact hfm

/-- A projective cofibration is a monomorphism at each level of underlying simplicial sets. -/
theorem projectiveCofibrations_le_levelwise_monomorphisms :
    projectiveCofibrations ≤ levelwise (monomorphisms SSet.{0}) := by
  rw [projectiveCofibrations_eq_retracts_transfiniteCompositions, ← llp_rlp_I]
  refine retracts_freeCells_le_levelwise_llp (le_llp_rlp _) ?_
  rw [← SSet.rlp_monomorphisms]
  exact fun n _ _ p hp ↦ rlp_monomorphisms_ihom_map _ p hp

/-- Any map lifting against all level fibrations is an anodyne extension at each level. -/
theorem llp_levelFibrations_le_levelwise_anodyneExtensions :
    levelFibrations.llp ≤ levelwise SSet.anodyneExtensions := by
  rw [llp_levelFibrations_eq_retracts_transfiniteCompositions,
    SSet.anodyneExtensions_eq_llp_rlp]
  refine retracts_freeCells_le_levelwise_llp (le_llp_rlp _) ?_
  intro n E B p hp
  have : Fibration p.right := (SSet.modelCategoryQuillen.fibration_iff _).2 hp
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_ihom_map _ p)

/-- The levels of a map in the left class satisfy the simplicial Kan-complex test for
weak homotopy equivalences. -/
lemma isWeakHomotopyEquivalence_level_of_llp_levelFibrations
    {X Y : SymmetricSpectrum} {i : X ⟶ Y} (hi : levelFibrations.llp i) (n : ℕ) :
    SSet.IsWeakHomotopyEquivalence ((evaluation n).map i).right :=
  SSet.anodyneExtensions.isWeakHomotopyEquivalence
    ((levelwise_iff _ _).1 (llp_levelFibrations_le_levelwise_anodyneExtensions _ hi) n)

/-- The left class of the level-fibration factorization consists of level equivalences. -/
theorem llp_levelFibrations_le_levelEquivalences :
    levelFibrations.llp ≤ levelEquivalences := by
  intro X Y i hi
  rw [levelEquivalences_iff]
  intro n
  have := isWeakHomotopyEquivalence_level_of_llp_levelFibrations hi n
  exact weakEquivalence_of_isWeakHomotopyEquivalence _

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

/-- The levels of a level fibrant replacement are Kan complexes. -/
instance kanComplex_levelFibrantReplacement (X : SymmetricSpectrum) (n : ℕ) :
    SSet.KanComplex ((evaluation n).obj (levelFibrantReplacement.Z.obj X)).right := by
  apply (levelFibrations_terminal_from_iff _).1 _ n
  rw [terminalIsTerminal.hom_ext (terminal.from _) (levelFibrantReplacement.p.app X)]
  exact levelFibrantReplacement.hp X

/-- The level fibrant replacement comparison is a level equivalence. -/
lemma levelEquivalences_levelFibrantReplacement (X : SymmetricSpectrum) :
    levelEquivalences (levelFibrantReplacement.i.app X) :=
  llp_levelFibrations_le_levelEquivalences _ (levelFibrantReplacement.hi X)

/-- Level fibrant replacement both preserves and reflects level equivalences. -/
lemma levelEquivalences_levelFibrantReplacement_map_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    levelEquivalences (levelFibrantReplacement.Z.map f) ↔ levelEquivalences f := by
  rw [← levelEquivalences.precomp_iff _ _ (levelEquivalences_levelFibrantReplacement X),
    ← levelFibrantReplacement.i.naturality f]
  exact levelEquivalences.postcomp_iff _ _ (levelEquivalences_levelFibrantReplacement Y)

/-! ### Invariance in a level fibrant target -/

/-- The based mapping space out of a projectively cofibrant spectrum preserves levelwise
simplicial weak homotopy equivalences between level fibrant spectra. Factor the graph using
the level-fibration factorization, so that both projections are level trivial fibrations. -/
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
  rw [← hy, Functor.map_comp, Under.comp_right]
  refine (SSet.isWeakHomotopyEquivalence_section_comp_iff (s := ((mappingSpace X).map
    (D.p ≫ prod.fst)).right) _ _ ?_).2 ht
  rw [← Under.comp_right, ← Functor.map_comp, hx, CategoryTheory.Functor.map_id, Under.id_right]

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
  rw [← weakEquivalence_postcomp_iff _
      ((mappingSpaceBifunctor.obj (Opposite.op X)).map f).right,
    ← Under.comp_right, ← NatTrans.naturality, Under.comp_right, weakEquivalence_precomp_iff]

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
theorem isOmegaSpectrum_levelFibrantReplacement_iff
    {E F : SymmetricSpectrum} {f : E ⟶ F}
    (hf : ∀ n, SSet.IsWeakHomotopyEquivalence ((evaluation n).map f).right)
    (D : MapFactorizationData levelFibrations.llp levelFibrations (terminal.from E))
    (D' : MapFactorizationData levelFibrations.llp levelFibrations (terminal.from F)) :
    IsOmegaSpectrum D.Z ↔ IsOmegaSpectrum D'.Z := by
  have := D.hi _ D'.hp
  have sq : CommSq (f ≫ D'.i) D.i D'.p (terminal.from D.Z) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hD : levelFibrations (terminal.from D.Z) := by
    rw [terminalIsTerminal.hom_ext (terminal.from _) D.p]
    exact D.hp
  have hD' : levelFibrations (terminal.from D'.Z) := by
    rw [terminalIsTerminal.hom_ext (terminal.from _) D'.p]
    exact D'.hp
  apply isOmegaSpectrum_iff_of_levelwise_isWeakHomotopyEquivalence hD hD' (f := sq.lift)
  intro n
  have := isWeakHomotopyEquivalence_level_of_llp_levelFibrations D.hi n
  have := isWeakHomotopyEquivalence_level_of_llp_levelFibrations D'.hi n
  have := hf n
  have : SSet.IsWeakHomotopyEquivalence (((evaluation n).map D.i).right ≫
      ((evaluation n).map sq.lift).right) := by
    rw [← Under.comp_right, ← Functor.map_comp, sq.fac_left, Functor.map_comp, Under.comp_right]
    infer_instance
  exact SSet.IsWeakHomotopyEquivalence.of_precomp ((evaluation n).map D.i).right _

end TauCeti.SymmetricSpectrum
