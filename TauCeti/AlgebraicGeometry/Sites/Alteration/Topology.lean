/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Alteration.MaximallyPFinite
public import TauCeti.AlgebraicGeometry.Sites.Etale.PDecomposed
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-!
# The topology of alterations

Following F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
§2.3 of *Travaux de Gabber* (Astérisque 363–364, 2014), we generate a topology on
`S.Alt` by decomposed étale families and single proper surjective maximally
`P`-finite maps. The latter test degrees only at component-generic points.

Use `S.alterationTopology {ℓ}ᶜ` for prime-to-ℓ alterations, `Set.univ` for the
ordinary alteration topology and `∅` for the degree-one variant. The generating
families need not be closed under composition. The universal property
`alterationTopology_le_iff` tests just these two classes, with families indexed
in the universe of scheme points. Its small-family reduction adapts the proof of
`finiteTypeHTopology_le_iff` in `TauCeti.AlgebraicGeometry.Sites.H` at
`60d20a3f9e61779462285003ca03dae654693043`.

`exists_isPNumber_of_ofArrows_mem_alterationTopology` gives a necessary generic degree
test for all covering families over a locally noetherian base in the three cases above.
For proper singleton families this gives an exact criterion
(`generate_singleton_mem_alterationTopology_iff`).
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry.Scheme

universe u v

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) (P : Set ℕ)

private def alterationPrecoverage : Precoverage S.Alt where
  coverings X := {R |
    ((∀ ⦃Y : S.Alt⦄ (f : Y ⟶ X), R f → Etale f.hom.left) ∧
      ∀ x : X.left, ∃ (Y : S.Alt) (f : Y ⟶ X), R f ∧
        ∃ y : Y.left, f.hom.left y = x ∧ IsPNumber P (f.hom.left.residueDegree y)) ∨
    ∃ (Y : S.Alt) (f : Y ⟶ X), R = Presieve.singleton f ∧ IsProper f.hom.left ∧
      Surjective f.hom.left ∧ f.hom.left.IsMaximallyPFinite P}

/-- The Grothendieck topology of alterations with allowed prime factors in `P`. -/
def alterationTopology : GrothendieckTopology S.Alt :=
  (alterationPrecoverage S P).toGrothendieck

variable {S P} {X Y : S.Alt} {ι : Type v} {U : ι → S.Alt}

/-- A decomposed étale family covers in the alteration topology. -/
theorem ofArrows_mem_alterationTopology (f : ∀ i, U i ⟶ X)
    (hf : IsPDecomposedEtaleCovering P (fun i ↦ (f i).hom.left)) :
    Sieve.ofArrows U f ∈ S.alterationTopology P X := by
  apply Precoverage.generate_mem_toGrothendieck (J := alterationPrecoverage S P)
  left
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro _ _ ⟨i⟩
    exact hf.etale i
  · obtain ⟨i, y, hy, hd⟩ := hf.exists_isPNumber x
    exact ⟨_, _, .mk i, y, hy, hd⟩

/-- A proper surjective maximally `P`-finite map is a singleton cover. -/
theorem generate_singleton_mem_alterationTopology (f : Y ⟶ X)
    [IsProper f.hom.left] [Surjective f.hom.left] (hf : f.hom.left.IsMaximallyPFinite P) :
    Sieve.generate (Presieve.singleton f) ∈ S.alterationTopology P X := by
  apply Precoverage.generate_mem_toGrothendieck (J := alterationPrecoverage S P)
  exact Or.inr ⟨_, f, rfl, inferInstance, inferInstance, hf⟩

/-- A topology contains the alteration topology exactly when it covers both kinds of
generators. It suffices to test small étale families, by choosing one lift per point. -/
theorem alterationTopology_le_iff (S : Scheme.{u}) (P : Set ℕ)
    (J : GrothendieckTopology S.Alt) :
    S.alterationTopology P ≤ J ↔
      (∀ ⦃X : S.Alt⦄ ⦃ι : Type u⦄ ⦃U : ι → S.Alt⦄ (f : ∀ i, U i ⟶ X),
        IsPDecomposedEtaleCovering P (fun i ↦ (f i).hom.left) → Sieve.ofArrows U f ∈ J X) ∧
      ∀ ⦃X Y : S.Alt⦄ (f : Y ⟶ X), IsProper f.hom.left → Surjective f.hom.left →
        f.hom.left.IsMaximallyPFinite P → Sieve.generate (Presieve.singleton f) ∈ J X := by
  constructor
  · intro h
    constructor
    · intro X ι U f hf
      exact h _ (ofArrows_mem_alterationTopology f hf)
    · intro X Y f hp hs hf
      exact h _ (generate_singleton_mem_alterationTopology f hf)
  · rintro ⟨he, hp⟩
    unfold alterationTopology
    rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro X R hR
    rw [GrothendieckTopology.mem_toPrecoverage_iff]
    rcases hR with ⟨het, hlift⟩ | ⟨Y, f, rfl, hpr, hs, hd⟩
    · choose U f hf y hy hdeg using hlift
      refine J.superset_covering (Sieve.generate_mono ?_)
        (he f ⟨fun x ↦ het _ (hf x), fun x ↦ ⟨x, y x, hy x, hdeg x⟩⟩)
      rintro _ _ ⟨x⟩
      exact hf x
    · exact hp f hpr hs hd

/-- Enlarging the allowed set of prime factors makes the topology finer. -/
theorem alterationTopology_mono (S : Scheme.{u}) {Q : Set ℕ} (h : P ⊆ Q) :
    S.alterationTopology P ≤ S.alterationTopology Q := by
  rw [alterationTopology_le_iff]
  constructor
  · intro X ι U f hf
    exact ofArrows_mem_alterationTopology f (hf.mono h)
  · intro X Y f hp hs hf
    exact generate_singleton_mem_alterationTopology f (hf.mono h)

/-- Every Nisnevich family in the alteration category covers for every degree condition. -/
theorem ofArrows_mem_alterationTopology_of_isNisnevichCovering (P : Set ℕ)
    (f : ∀ i, U i ⟶ X) (hf : IsNisnevichCovering (fun i ↦ (f i).hom.left)) :
    Sieve.ofArrows U f ∈ S.alterationTopology P X :=
  S.alterationTopology_mono (Set.empty_subset P) _
    (ofArrows_mem_alterationTopology f (isPDecomposedEtaleCovering_empty_iff.mpr hf))

/-- Jointly surjective étale families cover for the ordinary alteration topology. -/
theorem ofArrows_mem_alterationTopology_univ (f : ∀ i, U i ⟶ X)
    [∀ i, Etale (f i).hom.left] (hf : ∀ x : X.left, ∃ i, x ∈ Set.range (f i).hom.left) :
    Sieve.ofArrows U f ∈ S.alterationTopology Set.univ X :=
  ofArrows_mem_alterationTopology f
    (isPDecomposedEtaleCovering_univ_iff.mpr ⟨fun _ ↦ inferInstance, hf⟩)

/-- Every proper surjection in the alteration category covers for the ordinary topology. -/
theorem generate_singleton_mem_alterationTopology_univ (f : Y ⟶ X)
    [IsProper f.hom.left] [Surjective f.hom.left] :
    Sieve.generate (Presieve.singleton f) ∈ S.alterationTopology Set.univ X :=
  generate_singleton_mem_alterationTopology f
    ((f.hom.left.isMaximallyPFinite_iff_of_setOf_prime_subset (Set.subset_univ _)).mpr
      fun _ hx ↦ Alt.residueDegree_pos f hx)

variable [IsLocallyNoetherian S]

/-- Every covering sieve admits a lift of allowed degree at each component-generic point.
This necessity persists through saturation, even for covers that are neither étale nor proper. -/
theorem exists_isPNumber_of_mem_alterationTopology
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    {R : Sieve X} (hR : R ∈ S.alterationTopology P X) :
    ∀ x ∈ genericPoints X.left, ∃ (Y : S.Alt) (f : Y ⟶ X), R f ∧
      ∃ y ∈ genericPoints Y.left, f.hom.left y = x ∧ IsPNumber P (f.hom.left.residueDegree y) := by
  rw [alterationTopology, Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of X R h =>
    intro x hx
    rcases h with ⟨-, hlift⟩ | ⟨Y, f, rfl, -, hs, hd⟩
    · obtain ⟨Y, f, hf, y, rfl, hy⟩ := hlift x
      exact ⟨Y, f, Sieve.le_generate _ _ _ hf, y,
        (Alt.hom_isFiniteOverGenericPoints f).mem_genericPoints hx, rfl, hy⟩
    · exact ⟨Y, f, Sieve.le_generate _ _ _ (Presieve.singleton_self f),
        hd.exists_isPNumber_residueDegree x hx (f.hom.left.surjective x)⟩
  | top X =>
    intro x hx
    refine ⟨X, 𝟙 X, trivial, x, hx, rfl, ?_⟩
    rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]
    exact isPNumber_one
  | pullback X R _ Y g ih =>
    intro y hy
    have hg := g.hom.left.isMaximallyDominating_iff.mp (Alt.hom_isMaximallyDominating g) y hy
    obtain ⟨Z, f, hf, z, -, hz, hd⟩ := ih _ hg
    refine ⟨_, Alt.pullbackSnd f g, ?_,
      Alt.exists_isPNumber_residueDegree_pullbackSnd f g hP hy hz hd⟩
    exact (congrArg (fun a ↦ R a) (Alt.isPullback f g).w).mp
      (R.downward_closed hf (Alt.pullbackFst f g))
  | transitive X R T _ _ ih ih' =>
    intro x hx
    obtain ⟨Y, f, hf, y, hy, rfl, hd⟩ := ih x hx
    obtain ⟨Z, g, hg, z, hz, rfl, he⟩ := ih' hf y hy
    -- Over S, the underlying scheme map of a composite is the composite of the left maps.
    refine ⟨Z, g ≫ f, hg, z, hz, rfl, ?_⟩
    exact (Scheme.Hom.residueDegree_comp g.hom.left f.hom.left z).symm ▸ hd.mul he

/-- A covering family must already have an allowed generic lift among its own members.
In particular, a family with only even generic degrees cannot cover for ℓ = 2. -/
theorem exists_isPNumber_of_ofArrows_mem_alterationTopology
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ S.alterationTopology P X)
    (x : X.left) (hx : x ∈ genericPoints X.left) :
    ∃ i, ∃ y ∈ genericPoints (U i).left, (f i).hom.left y = x ∧
      IsPNumber P ((f i).hom.left.residueDegree y) := by
  obtain ⟨Y, g, hg, y, hy, rfl, hd⟩ := exists_isPNumber_of_mem_alterationTopology hP hf x hx
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  refine ⟨i, a.hom.left y,
    a.hom.left.isMaximallyDominating_iff.mp (Alt.hom_isMaximallyDominating a) y hy, rfl, ?_⟩
  exact hd.of_dvd ((Scheme.Hom.residueDegree_comp a.hom.left (f i).hom.left y).symm ▸
    dvd_mul_right _ _)

/-- For a proper morphism, being a singleton cover is equivalent to surjectivity and
maximal `P`-finiteness. Thus saturation adds no new proper singleton covers. -/
theorem generate_singleton_mem_alterationTopology_iff
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (f : Y ⟶ X) [IsProper f.hom.left] :
    Sieve.generate (Presieve.singleton f) ∈ S.alterationTopology P X ↔
      Surjective f.hom.left ∧ f.hom.left.IsMaximallyPFinite P := by
  constructor
  · intro hf
    have hcov : Sieve.ofArrows _ (fun _ : PUnit.{1} ↦ f) ∈ S.alterationTopology P X := by
      rwa [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    have hlift := exists_isPNumber_of_ofArrows_mem_alterationTopology hP _ hcov
    have hsub : genericPoints X.left ⊆ Set.range f.hom.left := by
      intro x hx
      obtain ⟨_, y, -, hy, -⟩ := hlift x hx
      exact ⟨y, hy⟩
    have hclosed := closure_minimal hsub f.hom.left.isClosedMap.isClosed_range
    rw [genericPoints.closure] at hclosed
    refine ⟨⟨fun x ↦ hclosed (Set.mem_univ x)⟩, (Alt.isMaximallyPFinite_iff f).mpr ?_⟩
    intro x hx _
    obtain ⟨_, hy⟩ := hlift x hx
    exact hy
  · rintro ⟨hs, hd⟩
    exact generate_singleton_mem_alterationTopology f hd

end AlgebraicGeometry.Scheme
