/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.IsSmall
public import TauCeti.AlgebraicTopology.Spectra.OmegaSpectrum
public import TauCeti.AlgebraicTopology.Spectra.PullbackHom
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Stabilization cells and functorial Ω-spectra

We factor the free stabilization maps as projective cofibrations followed by projections
admitting sections in the left class against level fibrations. Adjoining the pushout-products
of these cofibrations with the boundary inclusions to the free horns gives
`localizationCells`. Their right lifting property is equivalent to level fibration together
with trivial fibration lifting on the mapping-space corners.

The small object argument gives a functorial projective cofibration from each spectrum
to an Ω-spectrum, `omegaReplacement.i`. The right lifting property for terminal maps is
characterized exactly using the simplicial Kan-complex test for weak homotopy equivalences.
This implies the realization-based Ω-spectrum condition. We do not assume the converse
or claim that this already constructs a stable model structure.

## References

* Hovey, Shipley and Smith, *Symmetric spectra*, §§3.4 and 5.1.
-/

public section

open CategoryTheory MonoidalCategory MorphismProperty HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen
open scoped Simplicial

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-- The projective mapping cylinder of the free stabilization map at level `n`. -/
noncomputable abbrev stabilizationCylinder (n : ℕ) :=
  projectiveMappingCylinder (freeStabilizationMap n (𝟙_ _))
    (projectiveCofibrations_initial_to_free _ _) (projectiveCofibrations_initial_to_free _ _)

/-- Boundary pushout-products with the cofibration legs of the stabilization cylinders. -/
def stabilizationCells : MorphismProperty SymmetricSpectrum :=
  ofHoms fun i : ℕ × ℕ ↦
    (Functor.PushoutObjObj.ofHasPushout simplicialTensor (SSet.boundary i.1).ι
      (stabilizationCylinder i.2).i).ι

/-- Adjoin the stabilization cells to the free horn inclusions. -/
def localizationCells : MorphismProperty SymmetricSpectrum :=
  freeCells J.{0} ⊔ stabilizationCells

lemma stabilizationCells_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    stabilizationCells f ↔ ∃ m n : ℕ,
      CategoryTheory.Arrow.mk f = CategoryTheory.Arrow.mk
      (Functor.PushoutObjObj.ofHasPushout simplicialTensor (SSet.boundary m).ι
        (stabilizationCylinder n).i).ι := by
  rw [stabilizationCells, ofHoms_iff, Prod.exists]

lemma map_mem_stabilizationCells (m n : ℕ) :
    stabilizationCells (Functor.PushoutObjObj.ofHasPushout simplicialTensor
      (SSet.boundary m).ι (stabilizationCylinder n).i).ι :=
  (stabilizationCells_iff _).2 ⟨m, n, rfl⟩

lemma localizationCells_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    localizationCells f ↔ freeCells J.{0} f ∨ stabilizationCells f := Iff.rfl

instance : IsSmall.{0} stabilizationCells := by
  unfold stabilizationCells
  infer_instance

instance : IsSmall.{0} localizationCells := by
  unfold localizationCells
  infer_instance

/-- The localization cells admit the small object argument: since symmetric spectra are locally
presentable, the domains of this small family are `κ`-presentable for a common regular cardinal
`κ`. -/
instance hasSmallObjectArgument_localizationCells :
    HasSmallObjectArgument.{0} localizationCells := by
  obtain ⟨κ, _, h⟩ := ObjectProperty.le_isCardinalPresentable.{0}
    (.ofObj fun i : localizationCells.toSet ↦ i.val.left)
  have : Nonempty κ.ord.ToType :=
    Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { preservesColimit {A _ _ _} i hi _ _ := by
        have : IsCardinalPresentable A κ := (isCardinalPresentable_iff κ A).1
          (h A (ObjectProperty.ofObj_apply _ (⟨Arrow.mk i, hi⟩ : localizationCells.toSet)))
        have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
        infer_instance }⟩

/-- Every localization cell, free horn or stabilization cell, is a projective cofibration. -/
theorem localizationCells_le_projectiveCofibrations :
    localizationCells ≤ projectiveCofibrations := by
  intro X Y f hf
  rcases (localizationCells_iff f).1 hf with h | h
  · exact ((le_llp_rlp (freeCells J.{0})).trans
      ((congrArg MorphismProperty.llp rlp_freeCells_J).le.trans
        llp_levelFibrations_le_projectiveCofibrations)) f h
  · obtain ⟨m, n, e⟩ := (stabilizationCells_iff f).1 h
    cases e
    exact projectiveCofibrations_simplicialTensor_pushoutObjObjι
      (stabilizationCylinder n).hi
      (Functor.PushoutObjObj.ofHasPushout simplicialTensor (SSet.boundary m).ι _)

/-- The localization factorization has a projective cofibration as its left leg. -/
theorem llp_rlp_localizationCells_le_projectiveCofibrations :
    localizationCells.rlp.llp ≤ projectiveCofibrations := by
  have h : levelTrivialFibrations ≤ localizationCells.rlp := by
    intro X Y p hp A B i hi
    exact (projectiveCofibrations_iff _).1 (localizationCells_le_projectiveCofibrations _ hi) p hp
  exact fun _ _ i hi ↦ (projectiveCofibrations_iff _).2 (antitone_llp h i hi)

/-- Lifting against the localization cells is detected by the level condition and trivial
fibration lifting for one mapping-space corner per level. -/
theorem rlp_localizationCells_iff {E F : SymmetricSpectrum} (p : E ⟶ F)
    (P : ∀ n : ℕ, simplicialMappingSpace.PullbackObjObj (stabilizationCylinder n).i p) :
    localizationCells.rlp p ↔ levelFibrations p ∧
      ∀ n, (monomorphisms SSet.{0}).rlp (P n).π := by
  conv_rhs =>
    lhs
    rw [← rlp_freeCells_J]
  rw [SSet.rlp_monomorphisms]
  have corner (m n : ℕ) :
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout simplicialTensor
        (SSet.boundary m).ι (stabilizationCylinder n).i).ι p ↔
      HasLiftingProperty (SSet.boundary m).ι (P n).π :=
    simplicialTensorMappingSpaceAdjunction₂.hasLiftingProperty_iff
      (Functor.PushoutObjObj.ofHasPushout simplicialTensor (SSet.boundary m).ι
        (stabilizationCylinder n).i).flip (P n)
  constructor
  · intro hp
    refine ⟨fun _ _ i hi ↦ hp i ((localizationCells_iff i).2 (Or.inl hi)), ?_⟩
    rintro n _ _ _ ⟨m⟩
    exact (corner m n).1
      (hp _ ((localizationCells_iff _).2 (Or.inr (map_mem_stabilizationCells m n))))
  · rintro ⟨hp, h⟩ A B i hi
    rcases (localizationCells_iff i).1 hi with hi | hi
    · exact hp i hi
    obtain ⟨m, n, e⟩ := (stabilizationCells_iff i).1 hi
    cases e
    exact (corner m n).2 (h n (SSet.boundary m).ι ⟨m⟩)

/-- The terminal map lifts against the localization cells precisely for Kan levels on which
the stabilization maps induce simplicial weak homotopy equivalences. -/
theorem rlp_localizationCells_terminal_from_iff (E : SymmetricSpectrum) :
    localizationCells.rlp (terminal.from E) ↔
      levelFibrations (terminal.from E) ∧ ∀ n, SSet.IsWeakHomotopyEquivalence
        ((mappingSpaceBifunctor.map (freeStabilizationMap n (𝟙_ _)).op).app E).right := by
  let P (n : ℕ) := Functor.PullbackObjObj.ofIsTerminal simplicialMappingSpace
    (stabilizationCylinder n).i (terminal.from E) terminalIsTerminal
  rw [rlp_localizationCells_iff _ P]
  refine and_congr_right fun hE ↦ forall_congr' fun n ↦ ?_
  have := (levelFibrations_terminal_from_iff E).1 hE
  let D := stabilizationCylinder n
  let G := simplicialMappingSpace.flip.obj E
  obtain ⟨s, hs, hls⟩ := D.hp
  have hw : SSet.IsWeakHomotopyEquivalence (G.map s.op) :=
    SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_mappingSpaceBifunctor_map_app hls)
  have he : G.map D.p.op ≫ G.map s.op = 𝟙 _ := by
    rw [← G.map_comp, ← op_comp, hs, op_id, G.map_id]
  have : Fibration (P n).π :=
    fibration_simplicialMappingSpace_pullbackObjObjπ D.hi hE (P n)
  have : SSet.KanComplex (P n).pt :=
    kanComplex_mappingSpace (projectiveCofibrations_initial_to_free _ _)
  rw [SSet.rlp_monomorphisms_iff_isWeakHomotopyEquivalence]
  -- The terminal corner is restriction along D.i. Both sides use the same mapping
  -- space functor, written on the right as the underlying simplicial set of based maps.
  change SSet.IsWeakHomotopyEquivalence (G.map D.i.op) ↔
    SSet.IsWeakHomotopyEquivalence (G.map (freeStabilizationMap n (𝟙_ _)).op)
  conv_rhs => rw [← D.fac, op_comp, G.map_comp]
  exact (SSet.isWeakHomotopyEquivalence_section_comp_iff _ _ he).symm

/-- A spectrum whose terminal map has the right lifting property against the localization cells
is an Ω-spectrum. -/
theorem isOmegaSpectrum_of_rlp_localizationCells {E : SymmetricSpectrum}
    (hE : localizationCells.rlp (terminal.from E)) : IsOmegaSpectrum E := by
  rw [isOmegaSpectrum_iff_levelFibrations_and_mappingSpace]
  obtain ⟨h, hf⟩ := (rlp_localizationCells_terminal_from_iff E).1 hE
  refine ⟨h, fun n ↦ ?_⟩
  have := hf n
  exact weakEquivalence_of_isWeakHomotopyEquivalence _

/-- Functorial replacement into the right class generated by the free horns and the
stabilization cells. Its underlying functor is `omegaReplacement.Z`. -/
noncomputable def omegaReplacement :
    MapFactorizationData (localizationCells.rlp.llp.functorCategory SymmetricSpectrum)
      (localizationCells.rlp.functorCategory SymmetricSpectrum)
      (show 𝟭 SymmetricSpectrum ⟶ (Functor.const _).obj (⊤_ SymmetricSpectrum) from
        { app := fun X ↦ terminal.from X
          naturality := fun _ _ _ ↦ terminalIsTerminal.hom_ext _ _ }) :=
  factorizationData _ _ _

/-- The comparison to the replacement is a projective cofibration. -/
theorem projectiveCofibrations_omegaReplacement (X : SymmetricSpectrum) :
    projectiveCofibrations (omegaReplacement.i.app X) :=
  llp_rlp_localizationCells_le_projectiveCofibrations _ (omegaReplacement.hi X)

/-- The replacement of any symmetric spectrum is an Ω-spectrum. -/
theorem isOmegaSpectrum_omegaReplacement (X : SymmetricSpectrum) :
    IsOmegaSpectrum (omegaReplacement.Z.obj X) := by
  apply isOmegaSpectrum_of_rlp_localizationCells
  rw [terminalIsTerminal.hom_ext (terminal.from _) (omegaReplacement.p.app X)]
  exact omegaReplacement.hp X

end TauCeti.SymmetricSpectrum
