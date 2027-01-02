/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.TrivialFibration
public import TauCeti.AlgebraicTopology.Spectra.LevelFactorization
public import TauCeti.AlgebraicTopology.Spectra.Tensor
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Pushout-products and pullback-hom lifting for symmetric spectra

For the level projective weak factorization systems on `SymmetricSpectrum`
(`projectiveCofibrations` against `levelTrivialFibrations`, and `levelFibrations.llp` against
`levelFibrations`), the point-set simplicial tensors, cotensors, and mapping spaces satisfy all
relative lifting axioms:

* **Cotensor pullback-hom corners**: for a pointed or unpointed simplicial map `j` and a spectrum
  map `p`, each level `n` of the cotensor corner inherits Kan-fibration and trivial-fibration
  lifting from level `n` of `p`; globally, the cotensor corner is
  - a level fibration when `j` is a monomorphism and `p` is a level fibration;
  - a level trivial fibration (hence a level fibration and a level equivalence) when `j` is
    anodyne and `p` is a level fibration, or when `j` is a monomorphism and `p` is a level
    trivial fibration.
* **Smash and simplicial-tensor pushout-products**: for a spectrum map `i` and a pointed or
  unpointed simplicial map `j`, the pushout-product lies in
  - `projectiveCofibrations` when `i ∈ projectiveCofibrations` and `j` is a monomorphism;
  - `levelFibrations.llp` when `i ∈ projectiveCofibrations` and `j` is anodyne, or when
    `i ∈ levelFibrations.llp` and `j` is a monomorphism.
* **Mapping-space pullback-hom corners**: for spectrum maps `i : A ⟶ B` and `p : E ⟶ F`, the
  mapping-space corner `Map(B, E) ⟶ Map(A, E) ×[Map(A, F)] Map(B, F)` is
  - a Kan fibration when `i ∈ projectiveCofibrations` and `p ∈ levelFibrations`;
  - a map lifting against all monomorphisms (hence a Kan fibration and a weak equivalence of
    simplicial sets) when `i ∈ projectiveCofibrations` and `p ∈ levelTrivialFibrations`, or when
    `i ∈ levelFibrations.llp` and `p ∈ levelFibrations`.

Specializing to initial and terminal objects shows in particular that cotensoring preserves
per-level Kan complexes, that smashing with a pointed simplicial set preserves projective
cofibrations and maps in `levelFibrations.llp`, and that `Map(X, E)` is a Kan complex whenever `X`
is projectively cofibrant and every level of `E` is a Kan complex. The class
`mappingEquivalences E` tests precomposition into a fixed target `E`. For targets with Kan
levels, two lifts through a level trivial fibration from a projectively cofibrant source pass
this test together, and a level trivial fibration between projectively cofibrant spectra
passes the test.

No identification of arbitrary weak equivalences with anodyne extensions and no full model-category
structure is assumed here: every statement is proved directly from the levelwise pointed
pullback-hom theorems, using Mathlib's `PullbackObjObj` and `PushoutObjObj` corner-map calculus by
Joël Riou and Jack McKoen and `ParametrizedAdjunction.hasLiftingProperty_iff` by Joël Riou.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Proposition 5.1.4 and Lemma 5.1.5.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty HomotopicalAlgebra
open Opposite SSet.modelCategoryQuillen
open scoped Simplicial

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-! ### Pullback-hom corners for cotensors -/

/-- Conjugating the level-`n` evaluation of a composite `a ≫ b = c` by level isomorphisms `e₁` and
`e₂` reduces to `d` once `(evaluation n).map c` intertwines `e₁.hom` and `e₂.hom` with `d`. -/
private lemma evaluation_inv_comp_map_comp {X Y Z : SymmetricSpectrum}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (hab : a ≫ b = c) (n : ℕ)
    {X' Z' : PointedSSet.{0}} (e₁ : (evaluation n).obj X ≅ X') (e₂ : (evaluation n).obj Z ≅ Z')
    {d : X' ⟶ Z'} (hnat : (evaluation n).map c ≫ e₂.hom = e₁.hom ≫ d) :
    (e₁.inv ≫ (evaluation n).map a) ≫ ((evaluation n).map b ≫ e₂.hom) = d := by
  rw [Category.assoc, Iso.inv_comp_eq, ← Category.assoc, ← (evaluation n).map_comp, hab, hnat]

/-- Evaluating a spectral cotensor pullback-hom corner at level `n` yields a pointed simplicial
pullback-hom corner whose comparison map differs from `(evaluation n).map P.π` by the isomorphism
`(cotensorLevelIso L E n).inv`. -/
private noncomputable def cotensorPullbackObjObjLevel
    {K L : PointedSSet.{0}} {j : K ⟶ L} {E F : SymmetricSpectrum} {p : E ⟶ F}
    (P : cotensorBifunctor.PullbackObjObj j p) (n : ℕ) :
    MonoidalClosed.internalHom.PullbackObjObj j ((evaluation n).map p) where
  pt := (evaluation n).obj P.pt
  fst := (evaluation n).map P.fst ≫ (cotensorLevelIso K E n).hom
  snd := (evaluation n).map P.snd ≫ (cotensorLevelIso L F n).hom
  isPullback :=
    (P.isPullback.map (evaluation n)).of_iso
      (Iso.refl _) (cotensorLevelIso K E n) (cotensorLevelIso L F n)
      (cotensorLevelIso K F n)
      (Category.id_comp _).symm
      (Category.id_comp _).symm
      (cotensorLevelIso_hom_naturality K p n)
      (cotensorLevelIso_hom_naturality_left j F n)
  π := (cotensorLevelIso L E n).inv ≫ (evaluation n).map P.π
  π_fst :=
    -- `cotensorBifunctor` unfolds on objects to `cotensor` and on left maps to `MonoidalClosed.pre`
    -- along `free 0`, and `MonoidalClosed.internalHom.map j.op` unfolds to `MonoidalClosed.pre j`.
    evaluation_inv_comp_map_comp P.π_fst n (cotensorLevelIso L E n) (cotensorLevelIso K E n)
      (cotensorLevelIso_hom_naturality_left j E n)
  π_snd :=
    -- `cotensorBifunctor.obj (op L)` unfolds to `cotensor L`, and `MonoidalClosed.internalHom.obj`
    -- unfolds to `CategoryTheory.ihom`.
    evaluation_inv_comp_map_comp P.π_snd n (cotensorLevelIso L E n) (cotensorLevelIso L F n)
      (cotensorLevelIso_hom_naturality L p n)

/-- Since `(cotensorPullbackObjObjLevel P n).π` differs from `(evaluation n).map P.π` by the
isomorphism `(cotensorLevelIso L E n).inv`, their underlying simplicial maps belong to the same
isomorphism-invariant morphism properties. -/
private lemma cotensorPullbackObjObjLevel_π_right_mem_iff
    (W : MorphismProperty SSet.{0}) [W.RespectsIso]
    {K L : PointedSSet.{0}} {j : K ⟶ L} {E F : SymmetricSpectrum} {p : E ⟶ F}
    (P : cotensorBifunctor.PullbackObjObj j p) (n : ℕ) :
    W ((evaluation n).map P.π).right ↔ W (cotensorPullbackObjObjLevel P n).π.right := by
  have : IsIso ((cotensorLevelIso L E n).inv).right :=
    inferInstanceAs (IsIso (forgetBasepoint.map (cotensorLevelIso L E n).inv))
  exact (W.cancel_left_of_respectsIso
    ((cotensorLevelIso L E n).inv).right (((evaluation n).map P.π).right)).symm

/-- Level `n` of the cotensor pullback-hom corner of a based monomorphism and a spectrum map whose
level `n` is a Kan fibration is a Kan fibration. -/
lemma fibration_cotensorBifunctor_pullbackObjObjπ_level
    {K L : PointedSSet.{0}} {j : K ⟶ L} [Mono j.right]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (n : ℕ) [Fibration ((evaluation n).map p).right]
    (P : cotensorBifunctor.PullbackObjObj j p) :
    Fibration ((evaluation n).map P.π).right := by
  rw [HomotopicalAlgebra.fibration_iff,
    cotensorPullbackObjObjLevel_π_right_mem_iff (fibrations SSet.{0}) P n,
    ← HomotopicalAlgebra.fibration_iff]
  exact PointedSSet.fibration_pullbackObjObjπ j ((evaluation n).map p)
    (cotensorPullbackObjObjLevel P n)

/-- Level `n` of the cotensor pullback-hom corner of an anodyne based map and a spectrum map whose
level `n` is a Kan fibration lifts against all monomorphisms of simplicial sets. -/
lemma rlp_monomorphisms_cotensorBifunctor_pullbackObjObjπ_level_of_anodyne
    {K L : PointedSSet.{0}} {j : K ⟶ L} (hj : SSet.anodyneExtensions j.right)
    {E F : SymmetricSpectrum} {p : E ⟶ F} (n : ℕ) [Fibration ((evaluation n).map p).right]
    (P : cotensorBifunctor.PullbackObjObj j p) :
    (monomorphisms SSet.{0}).rlp ((evaluation n).map P.π).right :=
  (cotensorPullbackObjObjLevel_π_right_mem_iff (monomorphisms SSet.{0}).rlp P n).2
    (PointedSSet.rlp_monomorphisms_pullbackObjObjπ j ((evaluation n).map p) hj
      (cotensorPullbackObjObjLevel P n))

/-- Level `n` of the cotensor pullback-hom corner of a based monomorphism and a spectrum map whose
level `n` lifts against all monomorphisms also lifts against all monomorphisms of simplicial
sets. -/
lemma rlp_monomorphisms_cotensorBifunctor_pullbackObjObjπ_level_of_rlp
    {K L : PointedSSet.{0}} {j : K ⟶ L} [Mono j.right]
    {E F : SymmetricSpectrum} {p : E ⟶ F} {n : ℕ}
    (hp : (monomorphisms SSet.{0}).rlp ((evaluation n).map p).right)
    (P : cotensorBifunctor.PullbackObjObj j p) :
    (monomorphisms SSet.{0}).rlp ((evaluation n).map P.π).right :=
  (cotensorPullbackObjObjLevel_π_right_mem_iff (monomorphisms SSet.{0}).rlp P n).2
    (PointedSSet.rlp_monomorphisms_pullbackObjObjπ_of_rlp j ((evaluation n).map p) hp
      (cotensorPullbackObjObjLevel P n))

/-- The cotensor pullback-hom corner of a based monomorphism and a level fibration is a level
fibration. -/
lemma levelFibrations_cotensorBifunctor_pullbackObjObjπ
    {K L : PointedSSet.{0}} {j : K ⟶ L} [Mono j.right]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelFibrations p)
    (P : cotensorBifunctor.PullbackObjObj j p) :
    levelFibrations P.π :=
  (levelFibrations_iff P.π).2 fun n ↦
    have : Fibration ((evaluation n).map p).right := (levelFibrations_iff p).1 hp n
    fibration_cotensorBifunctor_pullbackObjObjπ_level n P

/-- The cotensor pullback-hom corner of an anodyne based map and a level fibration is a level
trivial fibration. -/
lemma levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_anodyne
    {K L : PointedSSet.{0}} {j : K ⟶ L} (hj : SSet.anodyneExtensions j.right)
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelFibrations p)
    (P : cotensorBifunctor.PullbackObjObj j p) :
    levelTrivialFibrations P.π :=
  (levelTrivialFibrations_iff P.π).2 fun n ↦
    have : Fibration ((evaluation n).map p).right := (levelFibrations_iff p).1 hp n
    rlp_monomorphisms_cotensorBifunctor_pullbackObjObjπ_level_of_anodyne hj n P

/-- The cotensor pullback-hom corner of a based monomorphism and a level trivial fibration is a
level trivial fibration. -/
lemma levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_levelTrivialFibrations
    {K L : PointedSSet.{0}} {j : K ⟶ L} [Mono j.right]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelTrivialFibrations p)
    (P : cotensorBifunctor.PullbackObjObj j p) :
    levelTrivialFibrations P.π :=
  (levelTrivialFibrations_iff P.π).2 fun n ↦
    rlp_monomorphisms_cotensorBifunctor_pullbackObjObjπ_level_of_rlp
      ((levelTrivialFibrations_iff p).1 hp n) P

/-- An unpointed simplicial cotensor pullback-hom corner is a pointed cotensor pullback-hom corner
for the induced map `g₊`. -/
private noncomputable def simplicialCotensorPullbackObjObjToPointed
    {K L : SSet.{0}} {g : K ⟶ L} {E F : SymmetricSpectrum} {p : E ⟶ F}
    (P : simplicialCotensor.PullbackObjObj g p) :
    cotensorBifunctor.PullbackObjObj (addBasepoint.map g) p where
  -- `simplicialCotensor` unfolds to `addBasepoint.op ⋙ cotensorBifunctor`, so each corner field
  -- for `g` and `p` has the exact type of the corresponding `cotensorBifunctor` field for `g₊`.
  pt := P.pt
  fst := P.fst
  snd := P.snd
  isPullback := P.isPullback
  π := P.π
  π_fst := P.π_fst
  π_snd := P.π_snd

/-- The simplicial cotensor pullback-hom corner of a simplicial monomorphism and a level fibration
is a level fibration. -/
lemma levelFibrations_simplicialCotensor_pullbackObjObjπ
    {K L : SSet.{0}} {g : K ⟶ L} [Mono g]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelFibrations p)
    (P : simplicialCotensor.PullbackObjObj g p) :
    levelFibrations P.π :=
  levelFibrations_cotensorBifunctor_pullbackObjObjπ hp
    (simplicialCotensorPullbackObjObjToPointed P)

/-- The simplicial cotensor pullback-hom corner of an anodyne extension and a level fibration is a
level trivial fibration. -/
lemma levelTrivialFibrations_simplicialCotensor_pullbackObjObjπ_of_anodyne
    {K L : SSet.{0}} {g : K ⟶ L} (hg : SSet.anodyneExtensions g)
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelFibrations p)
    (P : simplicialCotensor.PullbackObjObj g p) :
    levelTrivialFibrations P.π :=
  levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_anodyne
    (addBasepoint_map_right_mem SSet.anodyneExtensions hg) hp
    (simplicialCotensorPullbackObjObjToPointed P)

/-- The simplicial cotensor pullback-hom corner of a simplicial monomorphism and a level trivial
fibration is a level trivial fibration. -/
lemma levelTrivialFibrations_simplicialCotensor_pullbackObjObjπ_of_levelTrivialFibrations
    {K L : SSet.{0}} {g : K ⟶ L} [Mono g]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelTrivialFibrations p)
    (P : simplicialCotensor.PullbackObjObj g p) :
    levelTrivialFibrations P.π :=
  levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_levelTrivialFibrations hp
    (simplicialCotensorPullbackObjObjToPointed P)

/-- Point-set cotensoring by any pointed simplicial set preserves level fibrations. -/
lemma levelFibrations_cotensor_map (K : PointedSSet.{0}) {E F : SymmetricSpectrum} {p : E ⟶ F}
    (hp : levelFibrations p) : levelFibrations ((cotensor K).map p) :=
  levelFibrations_cotensorBifunctor_pullbackObjObjπ hp
    (Functor.PullbackObjObj.ofIsInitial cotensorBifunctor (initial.to K) p initialIsInitial)

/-- Point-set cotensoring by any pointed simplicial set preserves level trivial fibrations. -/
lemma levelTrivialFibrations_cotensor_map (K : PointedSSet.{0}) {E F : SymmetricSpectrum}
    {p : E ⟶ F} (hp : levelTrivialFibrations p) :
    levelTrivialFibrations ((cotensor K).map p) :=
  levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_levelTrivialFibrations hp
    (Functor.PullbackObjObj.ofIsInitial cotensorBifunctor (initial.to K) p initialIsInitial)

/-- Precomposing a cotensor `E^L ⟶ E^K` along a based monomorphism `j : K ⟶ L` gives a level
fibration whenever every level of `E` is a Kan complex. -/
lemma levelFibrations_cotensorBifunctor_map_app {K L : PointedSSet.{0}} (j : K ⟶ L) [Mono j.right]
    (E : SymmetricSpectrum) [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    levelFibrations ((cotensorBifunctor.map j.op).app E) :=
  levelFibrations_cotensorBifunctor_pullbackObjObjπ (levelFibrations_terminal_from E)
    (Functor.PullbackObjObj.ofIsTerminal cotensorBifunctor j (terminal.from E) terminalIsTerminal)

/-- Precomposing a cotensor `E^L ⟶ E^K` along an anodyne based map `j : K ⟶ L` gives a level
trivial fibration whenever every level of `E` is a Kan complex. -/
lemma levelTrivialFibrations_cotensorBifunctor_map_app {K L : PointedSSet.{0}} {j : K ⟶ L}
    (hj : SSet.anodyneExtensions j.right) (E : SymmetricSpectrum)
    [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    levelTrivialFibrations ((cotensorBifunctor.map j.op).app E) :=
  levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_anodyne hj
    (levelFibrations_terminal_from E)
    (Functor.PullbackObjObj.ofIsTerminal cotensorBifunctor j (terminal.from E) terminalIsTerminal)

/-- Level `n` of the cotensor `E^K` is a Kan complex whenever level `n` of `E` is a Kan
complex. -/
instance kanComplex_cotensor_level (K : PointedSSet.{0}) (E : SymmetricSpectrum) (n : ℕ)
    [SSet.KanComplex ((evaluation n).obj E).right] :
    SSet.KanComplex ((evaluation n).obj ((cotensor K).obj E)).right := by
  let e : ((evaluation n).obj ((cotensor K).obj E)).right ≅
      ((PointedSSet.ihom K).obj ((evaluation n).obj E)).right :=
    forgetBasepoint.mapIso (cotensorLevelIso K E n)
  have : Fibration e.hom :=
    (HomotopicalAlgebra.fibration_iff _).2 ((fibrations SSet.{0}).of_isIso e.hom)
  exact isFibrant_of_fibration e.hom

/-! ### Pushout-products for levelwise smash and simplicial tensors -/

/-- The pushout-product of a projective cofibration of symmetric spectra with a based monomorphism
of pointed simplicial sets is a projective cofibration. -/
lemma projectiveCofibrations_levelSmashBifunctor_pushoutObjObjι
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : projectiveCofibrations i)
    {K L : PointedSSet.{0}} {j : K ⟶ L} [Mono j.right]
    (Q : levelSmashBifunctor.PushoutObjObj i j) :
    projectiveCofibrations Q.ι := by
  rw [projectiveCofibrations_iff]
  intro E F p hp
  let P := Functor.PullbackObjObj.ofHasPullback cotensorBifunctor j p
  exact (levelSmashCotensorAdjunction₂.hasLiftingProperty_iff Q.flip P).2
    ((projectiveCofibrations_iff i).1 hi P.π
      (levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_levelTrivialFibrations hp P))

/-- The pushout-product of a projective cofibration of symmetric spectra with an anodyne based map
lifts against all level fibrations. -/
lemma llp_levelFibrations_levelSmashBifunctor_pushoutObjObjι_of_anodyne
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : projectiveCofibrations i)
    {K L : PointedSSet.{0}} {j : K ⟶ L} (hj : SSet.anodyneExtensions j.right)
    (Q : levelSmashBifunctor.PushoutObjObj i j) :
    levelFibrations.llp Q.ι := by
  intro E F p hp
  let P := Functor.PullbackObjObj.ofHasPullback cotensorBifunctor j p
  exact (levelSmashCotensorAdjunction₂.hasLiftingProperty_iff Q.flip P).2
    ((projectiveCofibrations_iff i).1 hi P.π
      (levelTrivialFibrations_cotensorBifunctor_pullbackObjObjπ_of_anodyne hj hp P))

/-- The pushout-product of a spectrum map lifting against level fibrations with a based
monomorphism also lifts against all level fibrations. -/
lemma llp_levelFibrations_levelSmashBifunctor_pushoutObjObjι_of_llp
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : levelFibrations.llp i)
    {K L : PointedSSet.{0}} {j : K ⟶ L} [Mono j.right]
    (Q : levelSmashBifunctor.PushoutObjObj i j) :
    levelFibrations.llp Q.ι := by
  intro E F p hp
  let P := Functor.PullbackObjObj.ofHasPullback cotensorBifunctor j p
  exact (levelSmashCotensorAdjunction₂.hasLiftingProperty_iff Q.flip P).2
    (hi P.π (levelFibrations_cotensorBifunctor_pullbackObjObjπ hp P))

/-- An unpointed simplicial-tensor pushout-product is a pointed `levelSmashBifunctor`
pushout-product for `i` and the induced map `g₊`. -/
private noncomputable def simplicialTensorPushoutObjObjToPointed
    {K L : SSet.{0}} {g : K ⟶ L} {A B : SymmetricSpectrum} {i : A ⟶ B}
    (Q : simplicialTensor.PushoutObjObj g i) :
    levelSmashBifunctor.PushoutObjObj i (addBasepoint.map g) where
  -- `simplicialTensor` unfolds to `addBasepoint ⋙ levelSmashBifunctor.flip`, so flipping the
  -- pushout-product legs gives a `levelSmashBifunctor` pushout-product for `i` and `g₊`.
  pt := Q.pt
  inl := Q.inr
  inr := Q.inl
  isPushout := Q.isPushout.flip
  ι := Q.ι
  inl_ι := Q.inr_ι
  inr_ι := Q.inl_ι

/-- The pushout-product of a simplicial monomorphism and a projective cofibration of symmetric
spectra is a projective cofibration. -/
lemma projectiveCofibrations_simplicialTensor_pushoutObjObjι
    {K L : SSet.{0}} {g : K ⟶ L} [Mono g]
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : projectiveCofibrations i)
    (Q : simplicialTensor.PushoutObjObj g i) :
    projectiveCofibrations Q.ι :=
  projectiveCofibrations_levelSmashBifunctor_pushoutObjObjι hi
    (simplicialTensorPushoutObjObjToPointed Q)

/-- The pushout-product of an anodyne extension and a projective cofibration of symmetric spectra
lifts against all level fibrations. -/
lemma llp_levelFibrations_simplicialTensor_pushoutObjObjι_of_anodyne
    {K L : SSet.{0}} {g : K ⟶ L} (hg : SSet.anodyneExtensions g)
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : projectiveCofibrations i)
    (Q : simplicialTensor.PushoutObjObj g i) :
    levelFibrations.llp Q.ι :=
  llp_levelFibrations_levelSmashBifunctor_pushoutObjObjι_of_anodyne hi
    (addBasepoint_map_right_mem SSet.anodyneExtensions hg)
    (simplicialTensorPushoutObjObjToPointed Q)

/-- The pushout-product of a simplicial monomorphism and a spectrum map lifting against level
fibrations also lifts against all level fibrations. -/
lemma llp_levelFibrations_simplicialTensor_pushoutObjObjι_of_llp
    {K L : SSet.{0}} {g : K ⟶ L} [Mono g]
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : levelFibrations.llp i)
    (Q : simplicialTensor.PushoutObjObj g i) :
    levelFibrations.llp Q.ι :=
  llp_levelFibrations_levelSmashBifunctor_pushoutObjObjι_of_llp hi
    (simplicialTensorPushoutObjObjToPointed Q)

/-- Smashing with any pointed simplicial set preserves projective cofibrations of symmetric
spectra. -/
lemma projectiveCofibrations_levelSmashRight_map (K : PointedSSet.{0})
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : projectiveCofibrations i) :
    projectiveCofibrations ((levelSmashRight K).map i) :=
  projectiveCofibrations_levelSmashBifunctor_pushoutObjObjι hi
    (Functor.PushoutObjObj.ofIsInitialRight levelSmashBifunctor i (initial.to K) initialIsInitial)

/-- Smashing with any pointed simplicial set preserves spectrum maps that lift against level
fibrations. -/
lemma llp_levelFibrations_levelSmashRight_map (K : PointedSSet.{0})
    {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : levelFibrations.llp i) :
    levelFibrations.llp ((levelSmashRight K).map i) :=
  llp_levelFibrations_levelSmashBifunctor_pushoutObjObjι_of_llp hi
    (Functor.PushoutObjObj.ofIsInitialRight levelSmashBifunctor i (initial.to K) initialIsInitial)

/-- Smashing a projectively cofibrant spectrum `X` with a based monomorphism gives a projective
cofibration. -/
lemma projectiveCofibrations_levelSmash_map {X : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) {K L : PointedSSet.{0}} (j : K ⟶ L)
    [Mono j.right] : projectiveCofibrations ((levelSmash X).map j) :=
  projectiveCofibrations_levelSmashBifunctor_pushoutObjObjι hX
    (Functor.PushoutObjObj.ofIsInitialLeft levelSmashBifunctor (initial.to X) j initialIsInitial)

/-- Smashing a projectively cofibrant spectrum `X` with an anodyne based map gives a map lifting
against all level fibrations. -/
lemma llp_levelFibrations_levelSmash_map_of_anodyne {X : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) {K L : PointedSSet.{0}} {j : K ⟶ L}
    (hj : SSet.anodyneExtensions j.right) :
    levelFibrations.llp ((levelSmash X).map j) :=
  llp_levelFibrations_levelSmashBifunctor_pushoutObjObjι_of_anodyne hX hj
    (Functor.PushoutObjObj.ofIsInitialLeft levelSmashBifunctor (initial.to X) j initialIsInitial)

/-! ### Pullback-hom corners for mapping spaces -/

/-- The unpointed mapping-space pullback-hom corner `Map(B, E) ⟶ Map(A, E) ×[Map(A, F)] Map(B, F)`
of a projective cofibration `i : A ⟶ B` and a level fibration `p : E ⟶ F` is a Kan fibration. -/
lemma fibration_simplicialMappingSpace_pullbackObjObjπ
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : projectiveCofibrations i) (hp : levelFibrations p)
    (P : simplicialMappingSpace.PullbackObjObj i p) :
    Fibration P.π := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L g hg
  have hga : SSet.anodyneExtensions g := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact le_llp_rlp _ _ hg
  let Q := Functor.PushoutObjObj.ofHasPushout simplicialTensor g i
  rw [← simplicialTensorMappingSpaceAdjunction₂.hasLiftingProperty_iff Q.flip P]
  exact llp_levelFibrations_simplicialTensor_pushoutObjObjι_of_anodyne hga hi Q p hp

/-- The unpointed mapping-space pullback-hom corner of a projective cofibration and a level
trivial fibration lifts against all monomorphisms of simplicial sets. -/
lemma rlp_monomorphisms_simplicialMappingSpace_pullbackObjObjπ_of_levelTrivialFibrations
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : projectiveCofibrations i) (hp : levelTrivialFibrations p)
    (P : simplicialMappingSpace.PullbackObjObj i p) :
    (monomorphisms SSet.{0}).rlp P.π := by
  intro K L g (_ : Mono g)
  let Q := Functor.PushoutObjObj.ofHasPushout simplicialTensor g i
  rw [← simplicialTensorMappingSpaceAdjunction₂.hasLiftingProperty_iff Q.flip P]
  exact (projectiveCofibrations_iff Q.ι).1
    (projectiveCofibrations_simplicialTensor_pushoutObjObjι hi Q) p hp

/-- The unpointed mapping-space pullback-hom corner of a spectrum map lifting against level
fibrations and a level fibration lifts against all monomorphisms of simplicial sets. -/
lemma rlp_monomorphisms_simplicialMappingSpace_pullbackObjObjπ_of_llp
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : levelFibrations.llp i) (hp : levelFibrations p)
    (P : simplicialMappingSpace.PullbackObjObj i p) :
    (monomorphisms SSet.{0}).rlp P.π := by
  intro K L g (_ : Mono g)
  let Q := Functor.PushoutObjObj.ofHasPushout simplicialTensor g i
  rw [← simplicialTensorMappingSpaceAdjunction₂.hasLiftingProperty_iff Q.flip P]
  exact llp_levelFibrations_simplicialTensor_pushoutObjObjι_of_llp hi Q p hp

/-- The unpointed mapping-space pullback-hom corner of a projective cofibration and a level
trivial fibration is a weak equivalence of simplicial sets. -/
lemma weakEquivalence_simplicialMappingSpace_pullbackObjObjπ_of_levelTrivialFibrations
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : projectiveCofibrations i) (hp : levelTrivialFibrations p)
    (P : simplicialMappingSpace.PullbackObjObj i p) :
    WeakEquivalence P.π :=
  weakEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_simplicialMappingSpace_pullbackObjObjπ_of_levelTrivialFibrations hi hp P)

/-- The unpointed mapping-space pullback-hom corner of a spectrum map lifting against level
fibrations and a level fibration is a weak equivalence of simplicial sets. -/
lemma weakEquivalence_simplicialMappingSpace_pullbackObjObjπ_of_llp
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : levelFibrations.llp i) (hp : levelFibrations p)
    (P : simplicialMappingSpace.PullbackObjObj i p) :
    WeakEquivalence P.π :=
  weakEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_simplicialMappingSpace_pullbackObjObjπ_of_llp hi hp P)

/-- Forgetting the basepoint sends a pointed mapping-space pullback-hom corner to an unpointed
mapping-space pullback-hom corner with the same underlying comparison map `P.π.right`. -/
private noncomputable def mappingSpacePullbackObjObjForget
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (P : mappingSpaceBifunctor.PullbackObjObj i p) :
    simplicialMappingSpace.PullbackObjObj i p where
  -- `simplicialMappingSpace` unfolds to `mappingSpaceBifunctor` postcomposed with whiskering by
  -- `forgetBasepoint`, so its objects and maps are `.right` of those of `mappingSpaceBifunctor`.
  pt := P.pt.right
  fst := P.fst.right
  snd := P.snd.right
  isPullback := P.isPullback.map forgetBasepoint.{0}
  π := P.π.right
  π_fst := congrArg Under.Hom.right P.π_fst
  π_snd := congrArg Under.Hom.right P.π_snd

/-- The pointed mapping-space pullback-hom corner of a projective cofibration and a level
fibration is a Kan fibration on underlying simplicial sets. -/
lemma fibration_mappingSpaceBifunctor_pullbackObjObjπ
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : projectiveCofibrations i) (hp : levelFibrations p)
    (P : mappingSpaceBifunctor.PullbackObjObj i p) :
    Fibration P.π.right :=
  fibration_simplicialMappingSpace_pullbackObjObjπ hi hp (mappingSpacePullbackObjObjForget P)

/-- The pointed mapping-space pullback-hom corner of a projective cofibration and a level trivial
fibration lifts against all monomorphisms on underlying simplicial sets. -/
lemma rlp_monomorphisms_mappingSpaceBifunctor_pullbackObjObjπ_of_levelTrivialFibrations
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : projectiveCofibrations i) (hp : levelTrivialFibrations p)
    (P : mappingSpaceBifunctor.PullbackObjObj i p) :
    (monomorphisms SSet.{0}).rlp P.π.right :=
  rlp_monomorphisms_simplicialMappingSpace_pullbackObjObjπ_of_levelTrivialFibrations hi hp
    (mappingSpacePullbackObjObjForget P)

/-- The pointed mapping-space pullback-hom corner of a spectrum map lifting against level
fibrations and a level fibration lifts against all monomorphisms on underlying simplicial sets. -/
lemma rlp_monomorphisms_mappingSpaceBifunctor_pullbackObjObjπ_of_llp
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : levelFibrations.llp i) (hp : levelFibrations p)
    (P : mappingSpaceBifunctor.PullbackObjObj i p) :
    (monomorphisms SSet.{0}).rlp P.π.right :=
  rlp_monomorphisms_simplicialMappingSpace_pullbackObjObjπ_of_llp hi hp
    (mappingSpacePullbackObjObjForget P)

/-- The pointed mapping-space pullback-hom corner of a projective cofibration and a level trivial
fibration is a weak equivalence on underlying simplicial sets. -/
lemma weakEquivalence_mappingSpaceBifunctor_pullbackObjObjπ_of_levelTrivialFibrations
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : projectiveCofibrations i) (hp : levelTrivialFibrations p)
    (P : mappingSpaceBifunctor.PullbackObjObj i p) :
    WeakEquivalence P.π.right :=
  weakEquivalence_simplicialMappingSpace_pullbackObjObjπ_of_levelTrivialFibrations hi hp
    (mappingSpacePullbackObjObjForget P)

/-- The pointed mapping-space pullback-hom corner of a spectrum map lifting against level
fibrations and a level fibration is a weak equivalence on underlying simplicial sets. -/
lemma weakEquivalence_mappingSpaceBifunctor_pullbackObjObjπ_of_llp
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : levelFibrations.llp i) (hp : levelFibrations p)
    (P : mappingSpaceBifunctor.PullbackObjObj i p) :
    WeakEquivalence P.π.right :=
  weakEquivalence_simplicialMappingSpace_pullbackObjObjπ_of_llp hi hp
    (mappingSpacePullbackObjObjForget P)

/-! ### Mapping spaces out of projectively cofibrant spectra and into Kan-level spectra -/

/-- For a projectively cofibrant spectrum `X`, postcomposition on `Map(X, -)` sends level
fibrations to Kan fibrations. -/
lemma fibration_mappingSpace_map {X E F : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) {p : E ⟶ F} (hp : levelFibrations p) :
    Fibration ((mappingSpace X).map p).right :=
  fibration_mappingSpaceBifunctor_pullbackObjObjπ hX hp
    (Functor.PullbackObjObj.ofIsInitial mappingSpaceBifunctor (initial.to X) p initialIsInitial)

/-- For a projectively cofibrant spectrum `X`, postcomposition on `Map(X, -)` sends level trivial
fibrations to maps lifting against all monomorphisms of simplicial sets. -/
lemma rlp_monomorphisms_mappingSpace_map {X E F : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) {p : E ⟶ F} (hp : levelTrivialFibrations p) :
    (monomorphisms SSet.{0}).rlp ((mappingSpace X).map p).right :=
  rlp_monomorphisms_mappingSpaceBifunctor_pullbackObjObjπ_of_levelTrivialFibrations hX hp
    (Functor.PullbackObjObj.ofIsInitial mappingSpaceBifunctor (initial.to X) p initialIsInitial)

/-- For a projectively cofibrant spectrum `X`, postcomposition on `Map(X, -)` sends level trivial
fibrations to weak equivalences of simplicial sets. -/
lemma weakEquivalence_mappingSpace_map {X E F : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) {p : E ⟶ F} (hp : levelTrivialFibrations p) :
    WeakEquivalence ((mappingSpace X).map p).right :=
  weakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_mappingSpace_map hX hp)

/-- Whenever `X` is projectively cofibrant and every level of `E` is a Kan complex (in particular,
whenever `E` is an Ω-spectrum), the mapping space `Map(X, E)` is a Kan complex. -/
lemma kanComplex_mappingSpace {X E : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X))
    [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    SSet.KanComplex ((mappingSpace X).obj E).right := by
  have : Fibration ((simplicialMappingSpace.obj (op X)).map (terminal.from E)) := by
    rw [simplicialMappingSpace_obj_map]
    exact fibration_mappingSpace_map hX (levelFibrations_terminal_from E)
  let hT := terminalIsTerminal.isTerminalObj (simplicialMappingSpace.obj (op X))
    (⊤_ SymmetricSpectrum)
  simpa only [simplicialMappingSpace_obj_obj] using (isFibrant_iff_of_isTerminal
    ((simplicialMappingSpace.obj (op X)).map (terminal.from E)) hT).2 inferInstance

/-- Precomposition `Map(B, E) ⟶ Map(A, E)` along a projective cofibration `i : A ⟶ B` is a Kan
fibration whenever every level of `E` is a Kan complex. -/
lemma fibration_mappingSpaceBifunctor_map_app {A B E : SymmetricSpectrum} {i : A ⟶ B}
    (hi : projectiveCofibrations i)
    [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    Fibration ((mappingSpaceBifunctor.map i.op).app E).right :=
  fibration_mappingSpaceBifunctor_pullbackObjObjπ hi (levelFibrations_terminal_from E)
    (Functor.PullbackObjObj.ofIsTerminal mappingSpaceBifunctor i (terminal.from E)
      terminalIsTerminal)

/-- Precomposition `Map(B, E) ⟶ Map(A, E)` along a map `i : A ⟶ B` lifting against level
fibrations lifts against all monomorphisms whenever every level of `E` is a Kan complex. -/
lemma rlp_monomorphisms_mappingSpaceBifunctor_map_app {A B E : SymmetricSpectrum} {i : A ⟶ B}
    (hi : levelFibrations.llp i)
    [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map i.op).app E).right :=
  rlp_monomorphisms_mappingSpaceBifunctor_pullbackObjObjπ_of_llp hi
    (levelFibrations_terminal_from E)
    (Functor.PullbackObjObj.ofIsTerminal mappingSpaceBifunctor i (terminal.from E)
      terminalIsTerminal)

/-- Precomposition `Map(B, E) ⟶ Map(A, E)` along a map `i : A ⟶ B` lifting against level
fibrations is a weak equivalence of simplicial sets whenever every level of `E` is a Kan
complex. -/
lemma weakEquivalence_mappingSpaceBifunctor_map_app {A B E : SymmetricSpectrum} {i : A ⟶ B}
    (hi : levelFibrations.llp i)
    [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    WeakEquivalence ((mappingSpaceBifunctor.map i.op).app E).right :=
  weakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_mappingSpaceBifunctor_map_app hi)

/-- The maps inducing weak equivalences on mapping spaces into a fixed spectrum. -/
abbrev mappingEquivalences (E : SymmetricSpectrum) : MorphismProperty SymmetricSpectrum :=
  ((weakEquivalences SSet.{0}).inverseImage (simplicialMappingSpace.flip.obj E)).unop

lemma mappingEquivalences_iff (E : SymmetricSpectrum) {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    mappingEquivalences E f ↔ WeakEquivalence ((mappingSpaceBifunctor.map f.op).app E).right := by
  simp only [mappingEquivalences, MorphismProperty.unop, inverseImage_iff, Functor.flip_obj_map,
    simplicialMappingSpace_map_app, mappingSpaceBifunctor_map_app,
    HomotopicalAlgebra.weakEquivalence_iff]
  -- Both precomposition maps now evaluate the same spectrum map at level zero.
  exact Iff.rfl

/-- Two lifts from a projectively cofibrant source through a level trivial fibration give
equivalent mapping-space tests into each level-fibrant spectrum. -/
lemma weakEquivalence_mappingSpaceBifunctor_map_app_iff_of_comp_eq {X Y Z : SymmetricSpectrum}
    (E : SymmetricSpectrum) [∀ n, SSet.KanComplex ((evaluation n).obj E).right]
    (hX : projectiveCofibrations (initial.to X)) {p : Y ⟶ Z} (hp : levelTrivialFibrations p)
    {f g : X ⟶ Y} (w : f ≫ p = g ≫ p) :
    WeakEquivalence ((mappingSpaceBifunctor.map f.op).app E).right ↔
      WeakEquivalence ((mappingSpaceBifunctor.map g.op).app E).right := by
  rw [← mappingEquivalences_iff, ← mappingEquivalences_iff]
  let e : (levelSmashRight (addBasepoint.obj Δ[0])).obj X ≅ X :=
    (levelSmash X).mapIso addBasepointZeroIso ≪≫ levelSmashUnitIso X
  let F := simplicialTensorHomEquiv Δ[0] X Y
  have hw : F (e.hom ≫ f) ≫ ((mappingSpace X).map p).right =
      F (e.hom ≫ g) ≫ ((mappingSpace X).map p).right := by
    have hcomp : (e.hom ≫ f) ≫ p = (e.hom ≫ g) ≫ p := by
      simp only [Category.assoc, w]
    calc
      _ = simplicialTensorHomEquiv Δ[0] X Z ((e.hom ≫ f) ≫ p) :=
        (simplicialTensorHomEquiv_comp (e.hom ≫ f) p).symm
      _ = simplicialTensorHomEquiv Δ[0] X Z ((e.hom ≫ g) ≫ p) :=
        congrArg (simplicialTensorHomEquiv Δ[0] X Z) hcomp
      _ = _ := simplicialTensorHomEquiv_comp (e.hom ≫ g) p
  obtain ⟨H, _⟩ := SSet.exists_homotopy_of_rlp_monomorphisms
    (rlp_monomorphisms_mappingSpace_map hX hp) _ _ hw
  -- Both cylinder inclusions induce weak equivalences on mapping spaces.
  let k := (simplicialTensorHomEquiv (Δ[0] ⊗ Δ[1]) X Y).symm H.h
  have he (j : Δ[0] ⟶ (Δ[0] ⊗ Δ[1] : SSet.{0})) (hj : SSet.anodyneExtensions j)
      (u : X ⟶ Y) (hu : j ≫ H.h = F (e.hom ≫ u)) :
      mappingEquivalences E u ↔ mappingEquivalences E k := by
    have hc : (levelSmash X).map (addBasepoint.map j) ≫ k = e.hom ≫ u := by
      apply F.injective
      calc
        _ = j ≫ simplicialTensorHomEquiv (Δ[0] ⊗ Δ[1]) X Y k :=
          simplicialTensorHomEquiv_naturality_simplicial j k
        _ = j ≫ H.h := congrArg (j ≫ ·) ((simplicialTensorHomEquiv _ X Y).apply_symm_apply H.h)
        _ = _ := hu
    rw [← (mappingEquivalences E).cancel_left_of_respectsIso e.hom, ← hc]
    apply (mappingEquivalences E).precomp_iff (W' := mappingEquivalences E)
    rw [mappingEquivalences_iff]
    exact weakEquivalence_mappingSpaceBifunctor_map_app
      (llp_levelFibrations_levelSmash_map_of_anodyne hX
        (addBasepoint_map_right_mem SSet.anodyneExtensions hj))
  exact (he _ (SSet.anodyneExtensions_ι₀ _) f H.h₀).trans
    (he _ (SSet.anodyneExtensions_ι₁ _) g H.h₁).symm

/-- Precomposition by a level trivial fibration between projectively cofibrant spectra
induces a weak equivalence on mapping spaces into each level-fibrant spectrum. -/
lemma weakEquivalence_mappingSpaceBifunctor_map_app_of_levelTrivialFibrations
    {X Y : SymmetricSpectrum}
    (E : SymmetricSpectrum) [∀ n, SSet.KanComplex ((evaluation n).obj E).right]
    (hX : projectiveCofibrations (initial.to X)) (hY : projectiveCofibrations (initial.to Y))
    {p : X ⟶ Y} (hp : levelTrivialFibrations p) :
    WeakEquivalence ((mappingSpaceBifunctor.map p.op).app E).right := by
  have := (projectiveCofibrations_iff _).1 hY p hp
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have w : (p ≫ sq.lift) ≫ p = 𝟙 X ≫ p := by simp
  have hr : RetractArrow p (p ≫ sq.lift) :=
    { i := Arrow.homMk (𝟙 _) sq.lift (by simp)
      r := Arrow.homMk (𝟙 _) p (by simp)
      retract := by ext <;> simp }
  rw [← mappingEquivalences_iff]
  apply of_retract hr
  rw [mappingEquivalences_iff,
    weakEquivalence_mappingSpaceBifunctor_map_app_iff_of_comp_eq E hX hp w,
    ← mappingEquivalences_iff]
  exact (mappingEquivalences E).id_mem _

end TauCeti.SymmetricSpectrum
