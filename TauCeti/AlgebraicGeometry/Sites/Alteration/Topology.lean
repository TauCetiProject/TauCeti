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
in the universe of scheme points.

`alterationTopology_induction_on` reduces a property of covering sieves to the two generators,
top, pullback and transitivity.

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
  · exact (Presieve.ofArrows_le_iff (f := f)
      (R := fun _ g ↦ Etale g.hom.left)).mpr hf.etale
  · obtain ⟨i, y, hy, hd⟩ := hf.exists_isPNumber x
    exact ⟨_, _, .mk i, y, hy, hd⟩

/-- A proper surjective maximally `P`-finite map is a singleton cover. -/
theorem generate_singleton_mem_alterationTopology (f : Y ⟶ X)
    [IsProper f.hom.left] [Surjective f.hom.left] (hf : f.hom.left.IsMaximallyPFinite P) :
    Sieve.generate (Presieve.singleton f) ∈ S.alterationTopology P X := by
  apply Precoverage.generate_mem_toGrothendieck (J := alterationPrecoverage S P)
  exact Or.inr ⟨_, f, rfl, inferInstance, inferInstance, hf⟩

-- The small-family reduction adapts the proof of finiteTypeHTopology_le_iff in
-- TauCeti.AlgebraicGeometry.Sites.H at 60d20a3f9e61779462285003ca03dae654693043.
/-- Induction on covering sieves for the alteration topology, starting from decomposed
étale families indexed in the universe of scheme points and proper
surjective maximally `P`-finite maps. -/
@[elab_as_elim]
theorem alterationTopology_induction_on {R : Sieve X} (hR : R ∈ S.alterationTopology P X)
    {motive : ∀ X : S.Alt, Sieve X → Prop}
    (etale : ∀ (X : S.Alt) {ι : Type u} {U : ι → S.Alt} (f : ∀ i, U i ⟶ X),
      IsPDecomposedEtaleCovering P (fun i ↦ (f i).hom.left) → motive X (Sieve.ofArrows U f))
    (proper : ∀ (X Y : S.Alt) (f : Y ⟶ X), IsProper f.hom.left → Surjective f.hom.left →
      f.hom.left.IsMaximallyPFinite P → motive X (Sieve.generate (Presieve.singleton f)))
    (top : ∀ X, motive X ⊤)
    (pullback : ∀ X R, R ∈ S.alterationTopology P X → ∀ (Y : S.Alt) (g : Y ⟶ X),
      motive X R → motive Y (R.pullback g))
    (transitive : ∀ X R T, R ∈ S.alterationTopology P X →
      (∀ ⦃Y : S.Alt⦄ ⦃f : Y ⟶ X⦄, R f → T.pullback f ∈ S.alterationTopology P Y) →
      motive X R → (∀ ⦃Y : S.Alt⦄ ⦃f : Y ⟶ X⦄, R f → motive Y (T.pullback f)) →
      motive X T) : motive X R := by
  rw [alterationTopology, Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of X R h =>
    rcases h with ⟨het, hlift⟩ | ⟨Y, f, rfl, hp, hs, hd⟩
    · choose U f hf y hy hdeg using hlift
      have hcov : IsPDecomposedEtaleCovering P (fun x ↦ (f x).hom.left) :=
        ⟨fun x ↦ het _ (hf x), fun x ↦ ⟨x, y x, hy x, hdeg x⟩⟩
      have hle : Sieve.ofArrows U f ≤ Sieve.generate R :=
        Sieve.generate_mono (Presieve.ofArrows_le_iff.mpr hf)
      refine transitive X _ _ (ofArrows_mem_alterationTopology f hcov) ?_ (etale X f hcov) ?_
      · intro Y g hg
        exact (S.alterationTopology P).covering_of_eq_top
          ((Sieve.generate R).pullback_eq_top_of_mem (hle g hg))
      · intro Y g hg
        rw [(Sieve.generate R).pullback_eq_top_of_mem (hle g hg)]
        exact top Y
    · exact proper X Y f hp hs hd
  | top X => exact top X
  | pullback X R h Y g ih => exact pullback X R h Y g ih
  | transitive X R T h ht ih iht => exact transitive X R T h ht ih iht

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
    intro X R hR
    exact alterationTopology_induction_on hR (motive := fun X R ↦ R ∈ J X)
      (fun _ _ _ f hf ↦ he f hf) (fun _ _ f ↦ hp f) J.top_mem
      (fun _ _ _ _ g ih ↦ J.pullback_stable g ih)
      (fun _ _ T _ _ ih iht ↦ J.transitive ih T iht)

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

/-- Suppose `S` is locally noetherian and `P` contains no primes or omits at most one.
Every covering sieve admits a lift of allowed degree at each component-generic point.
This necessity persists through saturation, even for covers that are neither étale nor proper. -/
theorem exists_isPNumber_of_mem_alterationTopology
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    {R : Sieve X} (hR : R ∈ S.alterationTopology P X) :
    ∀ x ∈ genericPoints X.left, ∃ (Y : S.Alt) (f : Y ⟶ X), R f ∧
      ∃ y ∈ genericPoints Y.left, f.hom.left y = x ∧ IsPNumber P (f.hom.left.residueDegree y) := by
  refine alterationTopology_induction_on hR ?_ ?_ ?_ ?_ ?_
  · intro X ι U f hf x hx
    obtain ⟨i, y, rfl, hy⟩ := hf.exists_isPNumber x
    exact ⟨_, f i, Sieve.le_generate _ _ _ (.mk i), y,
      (Alt.hom_isFiniteOverGenericPoints (f i)).mem_genericPoints hx, rfl, hy⟩
  · intro X Y f _ hs hd x hx
    exact ⟨Y, f, Sieve.le_generate _ _ _ (Presieve.singleton_self f),
      hd.exists_isPNumber_residueDegree x hx (f.hom.left.surjective x)⟩
  · intro X x hx
    refine ⟨X, 𝟙 X, trivial, x, hx, by simp, ?_⟩
    rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]
    exact isPNumber_one
  · intro X R _ Y g ih y hy
    have hg := g.hom.left.isMaximallyDominating_iff.mp (Alt.hom_isMaximallyDominating g) y hy
    obtain ⟨Z, f, hf, z, -, hz, hd⟩ := ih _ hg
    obtain ⟨p, hp, -, hpd⟩ := Alt.exists_isPNumber_residueDegree_pullbackSnd f g hP hy hz hd
    refine ⟨_, Alt.pullbackSnd f g, ?_, p, hp, hpd⟩
    exact (congrArg (fun a ↦ R a) (Alt.isPullback f g).w).mp
      (R.downward_closed hf (Alt.pullbackFst f g))
  · intro X R T _ _ ih ih' x hx
    obtain ⟨Y, f, hf, y, hy, rfl, hd⟩ := ih x hx
    obtain ⟨Z, g, hg, z, hz, rfl, he⟩ := ih' hf y hy
    refine ⟨Z, g ≫ f, hg, z, hz, by simp, ?_⟩
    rw [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Scheme.Hom.residueDegree_comp]
    exact hd.mul he

/-- Suppose `S` is locally noetherian and `P` contains no primes or omits at most one.
At each component-generic target point a covering family must have a generic lift
of allowed residue degree among its own members. For ℓ = 2, even residue degrees at
every such lift of a single component-generic target point obstruct covering. -/
theorem exists_isPNumber_of_ofArrows_mem_alterationTopology
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ S.alterationTopology P X)
    (x : X.left) (hx : x ∈ genericPoints X.left) :
    ∃ i, ∃ y ∈ genericPoints (U i).left, (f i).hom.left y = x ∧
      IsPNumber P ((f i).hom.left.residueDegree y) := by
  obtain ⟨Y, g, hg, y, hy, rfl, hd⟩ := exists_isPNumber_of_mem_alterationTopology hP hf x hx
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  refine ⟨i, a.hom.left y,
    a.hom.left.isMaximallyDominating_iff.mp (Alt.hom_isMaximallyDominating a) y hy, by simp, ?_⟩
  rw [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Scheme.Hom.residueDegree_comp] at hd
  exact hd.of_dvd (dvd_mul_right _ _)

/-- Suppose `S` is locally noetherian and `P` contains no primes or omits at most one.
For a proper morphism, being a singleton cover is equivalent to surjectivity and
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
