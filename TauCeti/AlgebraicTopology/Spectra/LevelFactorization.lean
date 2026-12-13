/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.Spectra.Colimits
public import TauCeti.AlgebraicTopology.Spectra.Limits
public import TauCeti.AlgebraicTopology.Spectra.Suspension
public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.LiftingProperties.Over
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# The level projective weak factorization systems of symmetric spectra

The free-cell and level tests are defined for modules over any symmetric sequence monoid
from an arbitrary lower degree. Cutoff zero at the sphere recovers all levels of spectra.

A map of symmetric spectra is a *level fibration* when its underlying map of simplicial sets in
every level is a Kan fibration, and a *level trivial fibration* when every level has the right
lifting property against all monomorphisms. The *projective cofibrations* are the maps with the
left lifting property against the level trivial fibrations.

Both right classes are detected by free cells. Write `F_n` for the free symmetric spectrum on a
pointed simplicial set in level `n` and `K₊` for `K` with a disjoint basepoint. The functor
`K ↦ F_n (K₊)` is left adjoint to the underlying simplicial set of level `n`, so a map has the
right lifting property against `F_n (i₊)` exactly when its level `n` has the right lifting
property against `i` (`SymmetricSpectrum.rlp_freeCells`). Taking for `i` the boundary inclusions
`∂Δ[m] ⟶ Δ[m]`, respectively the horn inclusions `Λ[m, k] ⟶ Δ[m]`, recovers the level trivial
fibrations, respectively the level fibrations. The domains of these free cells are finitely
presentable, since `F_n (K₊)` is the image of a finite simplicial set under a left adjoint whose
right adjoint preserves filtered colimits, so both families admit the small object argument. This
gives the two weak factorization systems of the level projective model structure of Hovey,
Shipley and Smith:

* projective cofibrations and level trivial fibrations;
* the maps lifting against level fibrations, and level fibrations.

The left classes are retracts of relative cell complexes built from free cells. Every level
trivial fibration is a level fibration and a *level equivalence*, a map whose levels are weak
equivalences of simplicial sets. The converse, and the identification of the second left class
with the projective cofibrations that are level equivalences, rest on the Kan–Quillen model
structure on simplicial sets and are not proved here.

The constructions reuse Mathlib's small object argument by Joël Riou, together with its
transfer of presentability along adjunctions, and follow the corresponding weak factorization
systems on simplicial sets.

## Main definitions

* `SymmetricSpectrum.levelwise W`: the maps whose underlying levels lie in `W`.
* `SymmetricSpectrum.freeCells T`: the free cells `F_n (i₊)` on the maps `i` of `T`.
* `SymmetricSpectrum.levelFibrations`, `SymmetricSpectrum.levelTrivialFibrations`,
  `SymmetricSpectrum.levelEquivalences` and `SymmetricSpectrum.projectiveCofibrations`.

## Main statements

* `SymmetricSpectrum.rlp_freeCells`: lifting against free cells is detected levelwise.
* `SymmetricSpectrum.isWeakFactorizationSystem_projectiveCofibrations` and
  `SymmetricSpectrum.isWeakFactorizationSystem_levelFibrations`: the two weak factorization
  systems, with functorial factorizations.
* `SymmetricSpectrum.levelTrivialFibrations_le_levelFibrations` and
  `SymmetricSpectrum.levelTrivialFibrations_le_levelEquivalences`: level trivial fibrations are
  level fibrations and level equivalences.
* `SymmetricSpectrum.levelFibrations_terminal_from_iff` and
  `SymmetricSpectrum.levelFibrations_terminal_from`: `E ⟶ ⊤` is a level fibration precisely when
  every level of `E` is a Kan complex.
* `SymmetricSpectrum.free_map_mem_projectiveCofibrations`,
  `SymmetricSpectrum.free_map_mem_llp_levelFibrations`,
  `SymmetricSpectrum.projectiveCofibrations_initial_to_free`, and
  `SymmetricSpectrum.projectiveCofibrations_initial_to_unit`: free maps on based monomorphisms and
  anodyne maps, and projective cofibrancy of all free spectra `F_n K` and the sphere spectrum.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Section 5.1.
* M. Hovey, *Model categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 2.1.
-/

public section

open CategoryTheory MonoidalCategory MorphismProperty HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen
open scoped Simplicial

open scoped DayFunctor

namespace TauCeti.SymmetricSequence

open PointedSSet

/-- Test the class `W` on the simplicial sets in all levels starting at `d`.
The cutoff `1` is the positive level test. -/
def levelsFrom (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ) (W : MorphismProperty SSet.{0}) :
    MorphismProperty (Mod SymmetricSequence.{0} R) :=
  ⨅ n : Set.Ici d, W.inverseImage (moduleLevel R n.val ⋙ forgetBasepoint)

/-- The free cells over `R` starting at `d`. -/
def cellsFrom (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ) (T : MorphismProperty SSet.{0}) :
    MorphismProperty (Mod SymmetricSequence.{0} R) :=
  ⨆ n : Set.Ici d, T.strictMap (addBasepoint ⋙ free n.val ⋙ freeMod R)

variable {R : SymmetricSequence.{0}} [MonObj R]

/-- Evaluation criterion for the level tests. -/
@[simp]
lemma levelsFrom_iff {d : ℕ} {W : MorphismProperty SSet.{0}}
    {X Y : Mod SymmetricSequence.{0} R} (f : X ⟶ Y) :
    levelsFrom R d W f ↔ ∀ n : ℕ, d ≤ n → W (forgetBasepoint.map ((moduleLevel R n).map f)) := by
  simp [levelsFrom]

/-- Raising the cutoff weakens the level test. -/
lemma levelsFrom_mono (W : MorphismProperty SSet.{0}) {d e : ℕ} (h : d ≤ e) :
    levelsFrom R d W ≤ levelsFrom R e W :=
  fun _ _ f hf ↦ (levelsFrom_iff f).2 fun n hn ↦ (levelsFrom_iff _).1 hf n (h.trans hn)

instance (d : ℕ) (W : MorphismProperty SSet.{0}) [W.RespectsIso] :
    (levelsFrom R d W).RespectsIso := by
  rw [levelsFrom]
  infer_instance

instance (d : ℕ) (W : MorphismProperty SSet.{0}) [W.IsMultiplicative] :
    (levelsFrom R d W).IsMultiplicative := by
  rw [levelsFrom]
  infer_instance

instance (d : ℕ) (W : MorphismProperty SSet.{0}) [W.HasTwoOutOfThreeProperty] :
    (levelsFrom R d W).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    simp only [levelsFrom, iInf_iff] at hf hg ⊢
    exact fun n ↦ (W.inverseImage _).comp_mem f g (hf n) (hg n)
  of_postcomp f g hg hfg := by
    simp only [levelsFrom, iInf_iff] at hg hfg ⊢
    exact fun n ↦ (W.inverseImage _).of_postcomp f g (hg n) (hfg n)
  of_precomp f g hf hfg := by
    simp only [levelsFrom, iInf_iff] at hf hfg ⊢
    exact fun n ↦ (W.inverseImage _).of_precomp f g (hf n) (hfg n)

instance (d : ℕ) (W : MorphismProperty SSet.{0}) [W.IsStableUnderRetracts] :
    (levelsFrom R d W).IsStableUnderRetracts where
  of_retract h hg := by
    simp only [levelsFrom, iInf_iff] at hg ⊢
    exact fun n ↦ (W.inverseImage _).of_retract h (hg n)

/-- A generating cell from degree `d` is free on a generator in some degree `n ≥ d`. -/
lemma cellsFrom_iff {T : MorphismProperty SSet.{0}} {d : ℕ}
    {X Y : Mod SymmetricSequence.{0} R} (f : X ⟶ Y) :
    cellsFrom R d T f ↔ ∃ n : ℕ, d ≤ n ∧ T.strictMap (addBasepoint ⋙ free n ⋙ freeMod R) f := by
  simp [cellsFrom, Subtype.exists]

/-- A free module cell generated in degree `n ≥ d` belongs to the cutoff family. -/
lemma map_mem_cellsFrom {T : MorphismProperty SSet.{0}} {d n : ℕ} (hn : d ≤ n)
    {A B : SSet.{0}} {i : A ⟶ B} (hi : T i) :
    cellsFrom R d T ((freeMod R).map ((free n).map (addBasepoint.map i))) :=
  (cellsFrom_iff _).2 ⟨n, hn, ⟨hi⟩⟩

instance (d : ℕ) (T : MorphismProperty SSet.{0}) [IsSmall.{0} T] :
    IsSmall.{0} (cellsFrom R d T) := by
  rw [cellsFrom]
  infer_instance

/-- Right lifting against free cells is detected in the specified levels. -/
lemma rlp_cellsFrom (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ)
    (T : MorphismProperty SSet.{0}) :
    (cellsFrom R d T).rlp = levelsFrom R d T.rlp := by
  rw [cellsFrom, levelsFrom, rlp_iSup]
  refine iInf_congr fun n ↦ ?_
  exact (addBasepointForgetAdjunction.comp
    ((freeEvaluationAdjunction n.val).comp (freeModAdjunction R))).rlp_strictMap _

section SmallObject

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- Countable cell attachments suffice when the generating domains are finitely presentable.
This works for any symmetric sequence monoid, in particular all higher sphere monoids. -/
theorem isCardinalForSmallObjectArgument_cellsFrom
    (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ) (T : MorphismProperty SSet.{0})
    [IsSmall.{0} T] (hT : ∀ ⦃A B⦄ (i : A ⟶ B), T i → IsFinitelyPresentable.{0} A) :
    IsCardinalForSmallObjectArgument (cellsFrom R d T) Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{0} A := by
      obtain ⟨n, _, @⟨U, V, j, hj⟩⟩ := (cellsFrom_iff _).1 hi
      have := hT j hj
      exact isFinitelyPresentable_freeMod_obj_free_obj_addBasepoint R n U
    infer_instance

/-- Cutoff free cells on a small family with finitely presentable domains admit the
small object argument. -/
lemma hasSmallObjectArgument_cellsFrom (T : MorphismProperty SSet.{0}) [IsSmall.{0} T]
    (hT : ∀ ⦃A B⦄ (i : A ⟶ B), T i → IsFinitelyPresentable.{0} A) (d : ℕ) :
    HasSmallObjectArgument.{0} (cellsFrom R d T) :=
  have := isCardinalForSmallObjectArgument_cellsFrom R d T hT
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance hasSmallObjectArgument_cellsFrom_simplexIsoTests (d : ℕ) :
    HasSmallObjectArgument.{0} (cellsFrom R d simplexIsoTests) :=
  hasSmallObjectArgument_cellsFrom _ (fun _ _ _ h ↦ isFinitelyPresentable_simplexIsoTests h) d

instance hasSmallObjectArgument_cellsFrom_I (d : ℕ) :
    HasSmallObjectArgument.{0} (cellsFrom R d I.{0}) :=
  hasSmallObjectArgument_cellsFrom _ (by
    rintro _ _ _ ⟨m⟩
    infer_instance) d

instance hasSmallObjectArgument_cellsFrom_J (d : ℕ) :
    HasSmallObjectArgument.{0} (cellsFrom R d J.{0}) :=
  hasSmallObjectArgument_cellsFrom _ (by
    intro X Y i hi
    rw [J, iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    infer_instance) d

end SmallObject

/-! ### Level and positive level factorizations -/

instance hasFunctorialFactorization_levelsFrom_rlp_monomorphisms (d : ℕ) :
    HasFunctorialFactorization (levelsFrom R d (monomorphisms SSet.{0}).rlp).llp
      (levelsFrom R d (monomorphisms SSet.{0}).rlp) := by
  rw [SSet.rlp_monomorphisms, ← rlp_cellsFrom]
  infer_instance

instance hasFunctorialFactorization_levelsFrom_fibrations (d : ℕ) :
    HasFunctorialFactorization (levelsFrom R d (fibrations SSet.{0})).llp
      (levelsFrom R d (fibrations SSet.{0})) := by
  rw [fibrations_eq, ← rlp_cellsFrom]
  infer_instance

instance isWeakFactorizationSystem_levelsFrom_rlp_monomorphisms (d : ℕ) :
    IsWeakFactorizationSystem (levelsFrom R d (monomorphisms SSet.{0}).rlp).llp
      (levelsFrom R d (monomorphisms SSet.{0}).rlp) where
  rlp := by rw [← rlp_cellsFrom, rlp_llp_rlp]
  llp := rfl

instance isWeakFactorizationSystem_levelsFrom_fibrations (d : ℕ) :
    IsWeakFactorizationSystem (levelsFrom R d (fibrations SSet.{0})).llp
      (levelsFrom R d (fibrations SSet.{0})) where
  rlp := by rw [fibrations_eq, ← rlp_cellsFrom, rlp_llp_rlp]
  llp := rfl

end TauCeti.SymmetricSequence

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-- The maps of symmetric spectra whose underlying map of simplicial sets lies in `W` in every
level. -/
abbrev levelwise (W : MorphismProperty SSet.{0}) : MorphismProperty SymmetricSpectrum :=
  SymmetricSequence.levelsFrom SymmetricSequence.sphere 0 W

@[simp]
lemma levelwise_iff (W : MorphismProperty SSet.{0}) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelwise W f ↔ ∀ n, W ((evaluation n).map f).right := by
  rw [levelwise, SymmetricSequence.levelsFrom_iff]
  exact ⟨fun h n ↦ h n (Nat.zero_le n), fun h n _ ↦ h n⟩

/-- `levelwise` is monotone in the class of maps of simplicial sets. -/
lemma levelwise_monotone : Monotone levelwise :=
  fun _ _ h _ _ f hf ↦ (levelwise_iff _ f).2 fun n ↦ h _ ((levelwise_iff _ f).1 hf n)

/-- The free cells `F_n (i₊) : F_n (A₊) ⟶ F_n (B₊)` on the maps `i : A ⟶ B` of `T`, in all
levels `n`. -/
abbrev freeCells (T : MorphismProperty SSet.{0}) : MorphismProperty SymmetricSpectrum :=
  SymmetricSequence.cellsFrom SymmetricSequence.sphere 0 T

/-- A map is a free cell on `T` exactly when it is the image of a map of `T` under
`K ↦ F_n (K₊)` for some level `n`. -/
lemma freeCells_iff {T : MorphismProperty SSet.{0}} {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    freeCells T f ↔ ∃ n, T.strictMap (addBasepoint ⋙ free n) f := by
  rw [freeCells, SymmetricSequence.cellsFrom_iff]
  simp only [Nat.zero_le, true_and, free]

/-- The free cell `F_n (i₊)` on a map `i` of `T`. -/
lemma map_mem_freeCells {T : MorphismProperty SSet.{0}} {A B : SSet.{0}} {i : A ⟶ B} (hi : T i)
    (n : ℕ) : freeCells T ((free n).map (addBasepoint.map i)) :=
  SymmetricSequence.map_mem_cellsFrom (Nat.zero_le n) hi

/-- A map has the right lifting property against the free cells on `T` exactly when the
underlying map of each of its levels has the right lifting property against `T`. -/
lemma rlp_freeCells (T : MorphismProperty SSet.{0}) : (freeCells T).rlp = levelwise T.rlp :=
  SymmetricSequence.rlp_cellsFrom SymmetricSequence.sphere 0 T

/-- Level fibrations: the maps whose underlying map in every level is a Kan fibration. -/
def levelFibrations : MorphismProperty SymmetricSpectrum :=
  levelwise (fibrations SSet.{0})

/-- Level trivial fibrations: the maps whose underlying map in every level has the right lifting
property against all monomorphisms of simplicial sets. -/
def levelTrivialFibrations : MorphismProperty SymmetricSpectrum :=
  levelwise (monomorphisms SSet.{0}).rlp

/-- Level equivalences: the maps whose underlying map in every level is a weak equivalence of
simplicial sets, that is, its geometric realization is a weak homotopy equivalence. -/
def levelEquivalences : MorphismProperty SymmetricSpectrum :=
  levelwise (weakEquivalences SSet.{0})

/-- Projective cofibrations: the maps with the left lifting property against all level trivial
fibrations. -/
def projectiveCofibrations : MorphismProperty SymmetricSpectrum :=
  levelTrivialFibrations.llp

/-- A map is a projective cofibration exactly when it lifts on the left against all level trivial
fibrations. -/
lemma projectiveCofibrations_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    projectiveCofibrations f ↔ levelTrivialFibrations.llp f :=
  Iff.rfl

/-- A map is a level fibration exactly when its underlying map in every level is a Kan
fibration. -/
@[simp]
lemma levelFibrations_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelFibrations f ↔ ∀ n, Fibration ((evaluation n).map f).right := by
  simp only [levelFibrations, levelwise_iff, HomotopicalAlgebra.fibration_iff]

/-- A map is a level trivial fibration exactly when its underlying map in every level lifts
against all monomorphisms. -/
@[simp]
lemma levelTrivialFibrations_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelTrivialFibrations f ↔ ∀ n, (monomorphisms SSet.{0}).rlp ((evaluation n).map f).right :=
  levelwise_iff _ f

/-- A map is a level equivalence exactly when its underlying map in every level is a weak
equivalence of simplicial sets. -/
@[simp]
lemma levelEquivalences_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelEquivalences f ↔ ∀ n, WeakEquivalence ((evaluation n).map f).right := by
  simp only [levelEquivalences, levelwise_iff, HomotopicalAlgebra.weakEquivalence_iff]

/-- The level trivial fibrations are the maps lifting against the free cells on the boundary
inclusions. -/
lemma rlp_freeCells_I : (freeCells I.{0}).rlp = levelTrivialFibrations := by
  rw [rlp_freeCells, levelTrivialFibrations, SSet.rlp_monomorphisms]

/-- The level fibrations are the maps lifting against the free cells on the horn inclusions. -/
lemma rlp_freeCells_J : (freeCells J.{0}).rlp = levelFibrations := by
  rw [rlp_freeCells, levelFibrations, fibrations_eq]

/-- The projective cofibrations are generated by the free cells on the boundary inclusions. -/
lemma llp_rlp_freeCells_I : (freeCells I.{0}).rlp.llp = projectiveCofibrations := by
  rw [rlp_freeCells_I, projectiveCofibrations]

instance : levelFibrations.IsMultiplicative := by
  rw [← rlp_freeCells_J]
  infer_instance

instance : levelFibrations.IsStableUnderRetracts := by
  rw [← rlp_freeCells_J]
  infer_instance

instance : levelFibrations.IsStableUnderBaseChange := by
  rw [← rlp_freeCells_J]
  infer_instance

instance : levelTrivialFibrations.IsMultiplicative := by
  rw [← rlp_freeCells_I]
  infer_instance

instance : levelTrivialFibrations.IsStableUnderRetracts := by
  rw [← rlp_freeCells_I]
  infer_instance

instance : levelTrivialFibrations.IsStableUnderBaseChange := by
  rw [← rlp_freeCells_I]
  infer_instance

instance : levelEquivalences.RespectsIso := by
  rw [levelEquivalences]
  infer_instance

instance : levelEquivalences.IsMultiplicative := by
  rw [levelEquivalences]
  infer_instance

instance : levelEquivalences.HasTwoOutOfThreeProperty := by
  rw [levelEquivalences]
  infer_instance

instance : levelEquivalences.IsStableUnderRetracts := by
  rw [levelEquivalences]
  infer_instance

instance : projectiveCofibrations.IsMultiplicative := by
  rw [projectiveCofibrations]
  infer_instance

instance : projectiveCofibrations.IsStableUnderRetracts := by
  rw [projectiveCofibrations]
  infer_instance

instance : projectiveCofibrations.IsStableUnderCobaseChange := by
  rw [projectiveCofibrations]
  infer_instance

/-- Projective cofibrations are the retracts of relative cell complexes built from free cells on
the boundary inclusions. -/
lemma projectiveCofibrations_eq_retracts_transfiniteCompositions :
    projectiveCofibrations =
      (transfiniteCompositions.{0} (coproducts.{0} (freeCells I.{0})).pushouts).retracts := by
  rw [← llp_rlp_freeCells_I, llp_rlp_of_hasSmallObjectArgument]

/-- The maps lifting against level fibrations are the retracts of relative cell complexes built
from free cells on the horn inclusions. -/
lemma llp_levelFibrations_eq_retracts_transfiniteCompositions :
    levelFibrations.llp =
      (transfiniteCompositions.{0} (coproducts.{0} (freeCells J.{0})).pushouts).retracts := by
  rw [← rlp_freeCells_J, llp_rlp_of_hasSmallObjectArgument]

/-- Every map of symmetric spectra factors functorially as a projective cofibration followed by
a level trivial fibration. -/
instance hasFunctorialFactorization_projectiveCofibrations :
    HasFunctorialFactorization projectiveCofibrations levelTrivialFibrations :=
  SymmetricSequence.hasFunctorialFactorization_levelsFrom_rlp_monomorphisms 0

/-- Projective cofibrations and level trivial fibrations form a weak factorization system. -/
instance isWeakFactorizationSystem_projectiveCofibrations :
    IsWeakFactorizationSystem projectiveCofibrations levelTrivialFibrations :=
  SymmetricSequence.isWeakFactorizationSystem_levelsFrom_rlp_monomorphisms 0

/-- Every map of symmetric spectra factors functorially as a map lifting against all level
fibrations followed by a level fibration. -/
instance hasFunctorialFactorization_levelFibrations :
    HasFunctorialFactorization levelFibrations.llp levelFibrations :=
  SymmetricSequence.hasFunctorialFactorization_levelsFrom_fibrations 0

/-- The maps lifting against level fibrations and the level fibrations form a weak factorization
system. -/
instance isWeakFactorizationSystem_levelFibrations :
    IsWeakFactorizationSystem levelFibrations.llp levelFibrations :=
  SymmetricSequence.isWeakFactorizationSystem_levelsFrom_fibrations 0

/-- Level trivial fibrations are level fibrations. -/
lemma levelTrivialFibrations_le_levelFibrations : levelTrivialFibrations ≤ levelFibrations := by
  rw [levelTrivialFibrations, levelFibrations, fibrations_eq]
  exact levelwise_monotone (antitone_rlp J_le_monomorphisms)

/-- Level trivial fibrations are level equivalences. -/
lemma levelTrivialFibrations_le_levelEquivalences : levelTrivialFibrations ≤ levelEquivalences :=
  levelwise_monotone fun _ _ _ hp ↦
    have := weakEquivalence_of_rlp_monomorphisms hp
    mem_weakEquivalences _

/-- The maps lifting against level fibrations are projective cofibrations. -/
lemma llp_levelFibrations_le_projectiveCofibrations :
    levelFibrations.llp ≤ projectiveCofibrations :=
  antitone_llp levelTrivialFibrations_le_levelFibrations

/-- A symmetric spectrum `E` has `E ⟶ ⊤` in `levelFibrations` if and only if every level `E_n` is
a Kan complex. -/
lemma levelFibrations_terminal_from_iff (E : SymmetricSpectrum) :
    levelFibrations (terminal.from E) ↔
      ∀ n, SSet.KanComplex ((evaluation n).obj E).right := by
  rw [levelFibrations_iff]
  refine forall_congr' fun n ↦ ?_
  have hT := terminalIsTerminal.isTerminalObj (evaluation n ⋙ forgetBasepoint)
    (⊤_ SymmetricSpectrum)
  exact (isFibrant_iff_of_isTerminal ((evaluation n).map (terminal.from E)).right hT).symm

/-- If every level of a symmetric spectrum `E` is a Kan complex, then `E ⟶ ⊤` is a level
fibration. -/
lemma levelFibrations_terminal_from (E : SymmetricSpectrum)
    [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    levelFibrations (terminal.from E) :=
  (levelFibrations_terminal_from_iff E).2 inferInstance

/-- For every based map `j : K ⟶ L` of pointed simplicial sets whose underlying map is a
monomorphism, the free spectrum map `F_n j` is a projective cofibration. -/
lemma free_map_mem_projectiveCofibrations {K L : PointedSSet.{0}} (j : K ⟶ L) [Mono j.right]
    (n : ℕ) : projectiveCofibrations ((free n).map j) := by
  rw [projectiveCofibrations_iff]
  intro E F p hp
  rw [(freeEvaluationAdjunction n).hasLiftingProperty_iff]
  have : HasLiftingProperty j.right ((evaluation n).map p).right :=
    (levelTrivialFibrations_iff p).1 hp n j.right (.infer_property j.right)
  exact HasLiftingProperty.under j ((evaluation n).map p)

/-- For every based map `j : K ⟶ L` of pointed simplicial sets whose underlying map is an anodyne
extension, the free spectrum map `F_n j` lifts against all level fibrations. -/
lemma free_map_mem_llp_levelFibrations {K L : PointedSSet.{0}} {j : K ⟶ L}
    (hj : SSet.anodyneExtensions j.right) (n : ℕ) :
    levelFibrations.llp ((free n).map j) := by
  intro E F p hp
  rw [(freeEvaluationAdjunction n).hasLiftingProperty_iff]
  have : HasLiftingProperty j.right ((evaluation n).map p).right :=
    hj _ ((levelFibrations_iff p).1 hp n).mem
  exact HasLiftingProperty.under j ((evaluation n).map p)

/-- Every free symmetric spectrum `F_n K` on a pointed simplicial set `K` is projectively
cofibrant. -/
lemma projectiveCofibrations_initial_to_free (K : PointedSSet.{0}) (n : ℕ) :
    projectiveCofibrations (initial.to ((free n).obj K)) := by
  let hI := initialIsInitial.isInitialObj (free n) (⊥_ PointedSSet.{0})
  have he : (hI.uniqueUpToIso initialIsInitial).inv ≫ (free n).map (initial.to K) =
      initial.to ((free n).obj K) :=
    initialIsInitial.hom_ext _ _
  rw [← he, projectiveCofibrations.cancel_left_of_respectsIso]
  exact free_map_mem_projectiveCofibrations (initial.to K) n

/-- The sphere spectrum `𝟙_ SymmetricSpectrum` is projectively cofibrant. -/
lemma projectiveCofibrations_initial_to_unit :
    projectiveCofibrations (initial.to (𝟙_ SymmetricSpectrum)) := by
  have he : initial.to ((free 0).obj (𝟙_ PointedSSet.{0})) ≫ suspensionUnitIso.hom =
      initial.to (𝟙_ SymmetricSpectrum) :=
    initialIsInitial.hom_ext _ _
  rw [← he, projectiveCofibrations.cancel_right_of_respectsIso]
  exact projectiveCofibrations_initial_to_free (𝟙_ PointedSSet.{0}) 0

end TauCeti.SymmetricSpectrum
