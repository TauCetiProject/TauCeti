/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Alteration.MaximallyPFinite
public import TauCeti.AlgebraicGeometry.Sites.Etale.PDecomposed
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

import TauCeti.CategoryTheory.Sites.CoverPreserving
import TauCeti.CategoryTheory.Sites.Precoverage

/-!
# The topology of alterations

Following F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
§2.1 and §2.3 of *Travaux de Gabber* (Astérisque 363–364, 2014), we generate a topology on
`S.Alt` by decomposed étale families and single proper surjective maximally
`P`-finite maps. The latter test degrees only at component-generic points.

Use `S.alterationTopology {ℓ}ᶜ` for prime-to-ℓ alterations, `Set.univ` for the
ordinary alteration topology and `∅` for the degree-one variant. The generating
families need not be closed under composition. The universal property
`alterationTopology_le_iff` tests just these two classes, with families indexed
in the universe of scheme points.

The generating families are `Alt.precoverage S P`, the join of the `P`-decomposed étale families
`Alt.decomposedEtalePrecoverage S P` and the nonempty families of proper, surjective, maximally
`P`-finite maps `Alt.properPrecoverage S P`. When `P` contains no prime, or every prime but at
most one, both are stable under base change in alt/S, where fibre products are the maximally
dominating parts `(X ×_Z Y)^md` of ordinary ones
(`Alt.isStableUnderBaseChange_precoverage`). For an étale `X ⟶ Z` the ordinary fibre product is
already reduced and maximally dominating over `S`, so nothing is discarded; for a proper
surjective `X ⟶ Z` the image of `(X ×_Z Y)^md ⟶ Y` is closed and contains every
component-generic point of `Y`, so it is everything.

`alterationTopology_induction_on` reduces a property of covering sieves to the two generators,
top, pullback and transitivity.

Over a locally noetherian base every covering sieve is surjective on points, for every `P`
(`exists_mem_range_of_mem_alterationTopology`), so that for instance `𝔾_m ⟶ 𝔸¹` is not a covering.

`exists_isPNumber_of_ofArrows_mem_alterationTopology` gives a necessary generic degree
test for all covering families over a locally noetherian base in the three cases above.
For proper singleton families this gives an exact criterion
(`generate_singleton_mem_alterationTopology_iff`).

Coverings pull back along a flat morphism `g : S' ⟶ S` (Orgogozo, Exposé II, 2.3.4). For `P` as
above, the base change functor `X ↦ (X ×_S S')_red` sends generating families on alt/S to
generating families on alt/S' (`Alt.map_baseChange_mem_precoverage`). Over a locally noetherian
`S` it is therefore cover-preserving (`Alt.coverPreserving_baseChange`), and continuous since it
also preserves finite limits (`Alt.isContinuous_baseChange`). No noetherian hypothesis on `S'` is
needed.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry.Scheme

universe u v

namespace AlgebraicGeometry.Scheme

namespace Alt

variable (S : Scheme.{u}) (P : Set ℕ)

/-- The `P`-decomposed étale families of alt/S: families of étale morphisms into `X` such that
every point of `X` is the image of a point of residue degree a `P`-number. For `P = ℓ′` these are
the `ℓ′`-decomposed étale coverings; when `P` contains every prime they are the étale coverings,
and when it contains no prime the Nisnevich coverings. -/
def decomposedEtalePrecoverage : Precoverage S.Alt where
  coverings X := {R | (∀ ⦃Y : S.Alt⦄ (f : Y ⟶ X), R f → Etale f.hom.left) ∧
    ∀ x : X.left, ∃ (Y : S.Alt) (f : Y ⟶ X), R f ∧
      ∃ y, f.hom.left y = x ∧ IsPNumber P (f.hom.left.residueDegree y)}

/-- The nonempty families of proper, surjective, maximally `P`-finite morphisms of alt/S. They
generate the same topology as single such morphisms, but unlike singletons they are stable under
arbitrary choices of fibre product squares. -/
def properPrecoverage : Precoverage S.Alt where
  coverings X := {R | (∃ (Y : S.Alt) (f : Y ⟶ X), R f) ∧ ∀ ⦃Y : S.Alt⦄ (f : Y ⟶ X), R f →
    IsProper f.hom.left ∧ Surjective f.hom.left ∧ f.hom.left.IsMaximallyPFinite P}

/-- The generating families of the topology of `P`-alterations: the `P`-decomposed étale
families and the nonempty families of proper, surjective, maximally `P`-finite morphisms. -/
def precoverage : Precoverage S.Alt :=
  decomposedEtalePrecoverage S P ⊔ properPrecoverage S P

variable {S P}

/-- The generating families are the join of the `P`-decomposed étale families and the proper
ones. -/
theorem precoverage_eq_sup :
    precoverage S P = decomposedEtalePrecoverage S P ⊔ properPrecoverage S P :=
  (rfl)

/-- Membership in the `P`-decomposed étale families. -/
theorem mem_decomposedEtalePrecoverage_iff {X : S.Alt} {R : Presieve X} :
    R ∈ decomposedEtalePrecoverage S P X ↔
      (∀ ⦃Y : S.Alt⦄ (f : Y ⟶ X), R f → Etale f.hom.left) ∧
        ∀ x : X.left, ∃ (Y : S.Alt) (f : Y ⟶ X), R f ∧
          ∃ y, f.hom.left y = x ∧ IsPNumber P (f.hom.left.residueDegree y) :=
  Iff.rfl

/-- An indexed family is a generating étale family exactly when its underlying morphisms of
schemes form a `P`-decomposed étale covering. -/
@[simp]
theorem ofArrows_mem_decomposedEtalePrecoverage_iff {X : S.Alt} {ι : Type*} {Y : ι → S.Alt}
    {f : ∀ i, Y i ⟶ X} :
    Presieve.ofArrows Y f ∈ decomposedEtalePrecoverage S P X ↔
      IsPDecomposedEtaleCovering P (fun i ↦ (f i).hom.left) := by
  rw [mem_decomposedEtalePrecoverage_iff]
  constructor
  · rintro ⟨he, hx⟩
    refine ⟨fun i ↦ he _ (Presieve.ofArrows.mk i), fun x ↦ ?_⟩
    obtain ⟨_, _, ⟨i⟩, hy⟩ := hx x
    exact ⟨i, hy⟩
  · rintro ⟨he, hx⟩
    refine ⟨fun _ _ ⟨i⟩ ↦ he i, fun x ↦ ?_⟩
    obtain ⟨i, hy⟩ := hx x
    exact ⟨_, _, Presieve.ofArrows.mk i, hy⟩

/-- Membership in the proper, surjective, maximally `P`-finite families. -/
theorem mem_properPrecoverage_iff {X : S.Alt} {R : Presieve X} :
    R ∈ properPrecoverage S P X ↔ (∃ (Y : S.Alt) (f : Y ⟶ X), R f) ∧
      ∀ ⦃Y : S.Alt⦄ (f : Y ⟶ X), R f →
        IsProper f.hom.left ∧ Surjective f.hom.left ∧ f.hom.left.IsMaximallyPFinite P :=
  Iff.rfl

/-- A single morphism forms a proper generating family exactly when it is proper, surjective and
maximally `P`-finite. -/
@[simp]
theorem singleton_mem_properPrecoverage_iff {X Y : S.Alt} (f : Y ⟶ X) :
    Presieve.singleton f ∈ properPrecoverage S P X ↔
      IsProper f.hom.left ∧ Surjective f.hom.left ∧ f.hom.left.IsMaximallyPFinite P := by
  rw [mem_properPrecoverage_iff]
  refine ⟨fun h ↦ h.2 f (Presieve.singleton_self f), fun h ↦ ⟨⟨Y, f, ⟨⟩⟩, ?_⟩⟩
  rintro _ _ ⟨⟩
  exact h

/-- A nonempty indexed family is a proper generating family exactly when its members are proper,
surjective and maximally `P`-finite. -/
@[simp]
theorem ofArrows_mem_properPrecoverage_iff {X : S.Alt} {ι : Type*} {Y : ι → S.Alt}
    {f : ∀ i, Y i ⟶ X} :
    Presieve.ofArrows Y f ∈ properPrecoverage S P X ↔
      Nonempty ι ∧ ∀ i, IsProper (f i).hom.left ∧ Surjective (f i).hom.left ∧
        (f i).hom.left.IsMaximallyPFinite P := by
  rw [mem_properPrecoverage_iff]
  constructor
  · rintro ⟨⟨_, _, ⟨i⟩⟩, hR⟩
    exact ⟨⟨i⟩, fun i ↦ hR _ (Presieve.ofArrows.mk i)⟩
  · rintro ⟨⟨i⟩, hR⟩
    exact ⟨⟨_, _, Presieve.ofArrows.mk i⟩, fun _ _ ⟨i⟩ ↦ hR i⟩

/-- Membership in the generating families of the topology of `P`-alterations. -/
@[simp]
theorem mem_precoverage_iff {X : S.Alt} {R : Presieve X} :
    R ∈ precoverage S P X ↔
      R ∈ decomposedEtalePrecoverage S P X ∨ R ∈ properPrecoverage S P X :=
  Iff.rfl

/-- The generating families grow with `P`. -/
theorem precoverage_mono {P Q : Set ℕ} (hPQ : P ⊆ Q) : precoverage S P ≤ precoverage S Q := by
  intro X R hR
  simp only [mem_precoverage_iff, mem_decomposedEtalePrecoverage_iff,
    mem_properPrecoverage_iff] at hR ⊢
  rcases hR with ⟨he, hx⟩ | ⟨hne, hR⟩
  · refine .inl ⟨he, fun x ↦ ?_⟩
    obtain ⟨Y, f, hf, y, hy, hd⟩ := hx x
    exact ⟨Y, f, hf, y, hy, hd.mono hPQ⟩
  · exact .inr ⟨hne, fun Y f hf ↦ (hR f hf).imp_right (And.imp_right (·.mono hPQ))⟩

section BaseChange

variable [IsLocallyNoetherian S]

/-- **Base change of `P`-decomposed étale families.** Suppose that `P` contains no prime, or every
prime but at most one. Then the `P`-decomposed étale families are stable under base change in
alt/S. -/
theorem isStableUnderBaseChange_decomposedEtalePrecoverage
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton) :
    (decomposedEtalePrecoverage S P).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι X'} Xs f hf Y g Ps p₁ p₂ h := by
    rw [ofArrows_mem_decomposedEtalePrecoverage_iff] at hf ⊢
    choose e he he₂ using fun i ↦ exists_isIso_comp_pullbackSnd (h i).flip
    have := hf.etale
    refine ⟨fun i ↦ ?_, fun y ↦ ?_⟩
    · rw [← he₂ i]
      infer_instance
    · obtain ⟨i, x, hx, hd⟩ := hf.exists_isPNumber (g.hom.left y)
      obtain ⟨t, -, ht, hdt⟩ :=
        exists_isPNumber_residueDegree_pullbackSnd_of_smooth (f i) g hx hP hd
      obtain ⟨s, rfl⟩ := (e i).surjective t
      refine ⟨i, s, ?_, ?_⟩
      · rw [← he₂ i, Hom.comp_apply, ht]
      · rwa [← he₂ i, Hom.residueDegree_comp,
          Hom.residueDegree_eq_one_of_surjectiveOnStalks (e i), mul_one]

/-- **Base change of proper families.** Suppose that `P` contains no prime, or every prime but at
most one. Then the nonempty families of proper, surjective, maximally `P`-finite morphisms are
stable under base change in alt/S. -/
theorem isStableUnderBaseChange_properPrecoverage
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton) :
    (properPrecoverage S P).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι X'} Xs f hf Y g Ps p₁ p₂ h := by
    rw [ofArrows_mem_properPrecoverage_iff] at hf ⊢
    refine ⟨hf.1, fun j ↦ ?_⟩
    obtain ⟨hp, hs, hm⟩ := hf.2 j
    obtain ⟨e, he, he₂⟩ := exists_isIso_comp_pullbackSnd (h j).flip
    have := hp
    have := hs
    refine ⟨?_, ?_, isMaximallyPFinite_of_isPullback (h j).flip hP hm⟩
    · rw [← he₂]
      infer_instance
    · rw [← he₂]
      infer_instance

/-- **Base change of the generating families.** Suppose that `P` contains no prime, or every prime
but at most one, as for `P = ℓ′` with `ℓ` prime, for `ℓ = 1` (every prime) and for `ℓ = ∞`
(no prime). Then the generating families of the topology of `P`-alterations are stable under
base change in alt/S. -/
theorem isStableUnderBaseChange_precoverage
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton) :
    (precoverage S P).IsStableUnderBaseChange := by
  have := isStableUnderBaseChange_decomposedEtalePrecoverage (S := S) hP
  have := isStableUnderBaseChange_properPrecoverage (S := S) hP
  rw [precoverage_eq_sup]
  infer_instance

end BaseChange

end Alt

variable (S : Scheme.{u}) (P : Set ℕ)

/-- The Grothendieck topology of alterations with allowed prime factors in `P`. -/
def alterationTopology : GrothendieckTopology S.Alt :=
  (Alt.precoverage S P).toGrothendieck

/-- The alteration topology is the topology generated by its generating families. -/
theorem alterationTopology_eq_toGrothendieck :
    S.alterationTopology P = (Alt.precoverage S P).toGrothendieck :=
  (rfl)

variable {S P} {X Y : S.Alt} {ι : Type v} {U : ι → S.Alt}

/-- The generating families cover in the alteration topology. -/
theorem generate_mem_alterationTopology {R : Presieve X} (hR : R ∈ Alt.precoverage S P X) :
    Sieve.generate R ∈ S.alterationTopology P X :=
  Precoverage.generate_mem_toGrothendieck hR

/-- A decomposed étale family covers in the alteration topology. -/
theorem ofArrows_mem_alterationTopology (f : ∀ i, U i ⟶ X)
    (hf : IsPDecomposedEtaleCovering P (fun i ↦ (f i).hom.left)) :
    Sieve.ofArrows U f ∈ S.alterationTopology P X :=
  generate_mem_alterationTopology
    (Alt.mem_precoverage_iff.mpr (.inl (Alt.ofArrows_mem_decomposedEtalePrecoverage_iff.mpr hf)))

/-- A proper surjective maximally `P`-finite map is a singleton cover. -/
theorem generate_singleton_mem_alterationTopology (f : Y ⟶ X)
    [IsProper f.hom.left] [Surjective f.hom.left] (hf : f.hom.left.IsMaximallyPFinite P) :
    Sieve.generate (Presieve.singleton f) ∈ S.alterationTopology P X :=
  generate_mem_alterationTopology (Alt.mem_precoverage_iff.mpr
    (.inr ((Alt.singleton_mem_properPrecoverage_iff f).mpr ⟨inferInstance, inferInstance, hf⟩)))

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
    -- A sieve containing a covering sieve with the property has the property.
    have mono {T : Sieve X} (hT : T ∈ S.alterationTopology P X) (hle : T ≤ Sieve.generate R)
        (hm : motive X T) : motive X (Sieve.generate R) := by
      refine transitive X _ _ hT ?_ hm ?_
      · intro Y g hg
        exact (S.alterationTopology P).covering_of_eq_top
          ((Sieve.generate R).pullback_eq_top_of_mem (hle g hg))
      · intro Y g hg
        rw [(Sieve.generate R).pullback_eq_top_of_mem (hle g hg)]
        exact top Y
    rw [Alt.mem_precoverage_iff, Alt.mem_decomposedEtalePrecoverage_iff,
      Alt.mem_properPrecoverage_iff] at h
    rcases h with ⟨het, hlift⟩ | ⟨⟨Y, f, hf⟩, hR⟩
    · choose U f hf y hy hdeg using hlift
      have hcov : IsPDecomposedEtaleCovering P (fun x ↦ (f x).hom.left) :=
        ⟨fun x ↦ het _ (hf x), fun x ↦ ⟨x, y x, hy x, hdeg x⟩⟩
      exact mono (ofArrows_mem_alterationTopology f hcov)
        (Sieve.generate_mono (Presieve.ofArrows_le_iff.mpr hf)) (etale X f hcov)
    · obtain ⟨hp, hs, hd⟩ := hR f hf
      exact mono (generate_singleton_mem_alterationTopology f hd)
        (Sieve.generate_mono ((Presieve.singleton_le_iff f).mpr hf)) (proper X Y f hp hs hd)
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
    S.alterationTopology P ≤ S.alterationTopology Q :=
  Precoverage.toGrothendieck_mono (Alt.precoverage_mono h)

/-- Every Nisnevich family in the alteration category covers for every degree condition. -/
theorem ofArrows_mem_alterationTopology_of_isNisnevichCovering (P : Set ℕ)
    (f : ∀ i, U i ⟶ X) (hf : IsNisnevichCovering (fun i ↦ (f i).hom.left)) :
    Sieve.ofArrows U f ∈ S.alterationTopology P X :=
  S.alterationTopology_mono (Set.empty_subset P) _
    (ofArrows_mem_alterationTopology f (isPDecomposedEtaleCovering_empty_iff.mpr hf))

/-- Jointly surjective étale families cover as soon as `P` contains every prime. -/
theorem ofArrows_mem_alterationTopology_of_setOf_prime_subset (hP : {q | q.Prime} ⊆ P)
    (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i).hom.left]
    (hf : ∀ x : X.left, ∃ i, x ∈ Set.range (f i).hom.left) :
    Sieve.ofArrows U f ∈ S.alterationTopology P X :=
  ofArrows_mem_alterationTopology f
    ((isPDecomposedEtaleCovering_iff_of_setOf_prime_subset hP).mpr ⟨fun _ ↦ inferInstance, hf⟩)

/-- Jointly surjective étale families cover for the ordinary alteration topology. -/
theorem ofArrows_mem_alterationTopology_univ (f : ∀ i, U i ⟶ X)
    [∀ i, Etale (f i).hom.left] (hf : ∀ x : X.left, ∃ i, x ∈ Set.range (f i).hom.left) :
    Sieve.ofArrows U f ∈ S.alterationTopology Set.univ X :=
  ofArrows_mem_alterationTopology_of_setOf_prime_subset (Set.subset_univ _) f hf

/-- Every proper surjection in the alteration category covers as soon as `P` contains every
prime: the residue field extensions at the component-generic points of its source are finite. -/
theorem generate_singleton_mem_alterationTopology_of_setOf_prime_subset
    (hP : {q | q.Prime} ⊆ P) (f : Y ⟶ X) [IsProper f.hom.left] [Surjective f.hom.left] :
    Sieve.generate (Presieve.singleton f) ∈ S.alterationTopology P X :=
  generate_singleton_mem_alterationTopology f
    ((f.hom.left.isMaximallyPFinite_iff_of_setOf_prime_subset hP).mpr
      fun _ hx ↦ Alt.residueDegree_pos f hx)

/-- Every proper surjection in the alteration category covers for the ordinary topology. -/
theorem generate_singleton_mem_alterationTopology_univ (f : Y ⟶ X)
    [IsProper f.hom.left] [Surjective f.hom.left] :
    Sieve.generate (Presieve.singleton f) ∈ S.alterationTopology Set.univ X :=
  generate_singleton_mem_alterationTopology_of_setOf_prime_subset (Set.subset_univ _) f

variable [IsLocallyNoetherian S]

/-- Every point of `Y` lies under an arrow of the pullback along `h : Y ⟶ X` of the sieve
generated by a generating family of `X`. -/
private theorem exists_mem_range_pullback_generate {X : S.Alt} {R : Presieve X}
    (hR : R ∈ Alt.precoverage S P X) {Y : S.Alt} (h : Y ⟶ X) (y : Y.left) :
    ∃ (W : S.Alt) (f : W ⟶ Y), (Sieve.generate R).pullback h f ∧ y ∈ Set.range f.hom.left := by
  rw [Alt.mem_precoverage_iff, Alt.mem_decomposedEtalePrecoverage_iff,
    Alt.mem_properPrecoverage_iff] at hR
  rcases hR with ⟨he, hx⟩ | ⟨⟨X', f, hf⟩, hR⟩
  · -- Étale families: the ordinary fibre product is its own maximally dominating part.
    obtain ⟨X', f, hf, x', hx', -⟩ := hx (h.hom.left y)
    have := he f hf
    obtain ⟨t, -, ht⟩ := Scheme.Pullback.exists_preimage_pullback x' y hx'
    obtain ⟨p, rfl⟩ :=
      (Limits.pullback.fst f.hom.left h.hom.left ≫ X'.hom).dominantPartι.surjective t
    exact ⟨_, Alt.pullbackSnd f h, ⟨_, Alt.pullbackFst f h, f, hf, (Alt.isPullback f h).w⟩, p,
      by simpa using ht⟩
  · -- Proper families: base change in alt/S of a proper surjection is surjective.
    obtain ⟨hprop, hsurj, -⟩ := hR f hf
    obtain ⟨p, hy⟩ := (Alt.pullbackSnd f h).hom.left.surjective y
    exact ⟨_, Alt.pullbackSnd f h, ⟨_, Alt.pullbackFst f h, f, hf, (Alt.isPullback f h).w⟩, p, hy⟩

/-- Every point of `Y` lies under an arrow of the pullback along `h : Y ⟶ X` of a
covering sieve of `X`. -/
private theorem exists_mem_range_pullback_of_mem_alterationTopology {X : S.Alt} {R : Sieve X}
    (hR : R ∈ S.alterationTopology P X) {Y : S.Alt} (h : Y ⟶ X) (y : Y.left) :
    ∃ (W : S.Alt) (f : W ⟶ Y), R.pullback h f ∧ y ∈ Set.range f.hom.left := by
  rw [alterationTopology_eq_toGrothendieck, Precoverage.mem_toGrothendieck_iff] at hR
  induction hR generalizing Y with
  | of X R hR => exact exists_mem_range_pullback_generate hR h y
  | top X => exact ⟨_, 𝟙 _, trivial, y, rfl⟩
  | pullback X R _ Z g ih =>
    obtain ⟨W, f, hf, hy⟩ := ih (h ≫ g) y
    exact ⟨W, f, by simpa using hf, hy⟩
  | transitive X R T _ _ ihR ihT =>
    obtain ⟨W, f, hf, w, rfl⟩ := ihR h y
    obtain ⟨V, k, hk, v, rfl⟩ := ihT hf (𝟙 W) w
    exact ⟨V, k ≫ f, by simpa using hk, v, by simp⟩

/-- **Coverings are surjective.** Every point of `X` lies under an arrow of any
covering sieve of `X`. For instance, the inclusion of `𝔾_m` into `𝔸¹` does not generate
a covering sieve of `𝔸¹`. -/
theorem exists_mem_range_of_mem_alterationTopology {X : S.Alt} {R : Sieve X}
    (hR : R ∈ S.alterationTopology P X) (x : X.left) :
    ∃ (Y : S.Alt) (f : Y ⟶ X), R f ∧ x ∈ Set.range f.hom.left := by
  obtain ⟨Y, f, hf, hx⟩ := exists_mem_range_pullback_of_mem_alterationTopology hR (𝟙 X) x
  exact ⟨Y, f, by simpa using hf, hx⟩

/-- Every covering family is jointly surjective on points. -/
theorem exists_mem_range_of_ofArrows_mem_alterationTopology {X : S.Alt} {ι : Type*} {Y : ι → S.Alt}
    {f : ∀ i, Y i ⟶ X} (h : Sieve.ofArrows Y f ∈ S.alterationTopology P X) (x : X.left) :
    ∃ i, x ∈ Set.range (f i).hom.left := by
  obtain ⟨Z, g, ⟨W, a, b, ⟨i⟩, rfl⟩, z, rfl⟩ := exists_mem_range_of_mem_alterationTopology h x
  exact ⟨i, a.hom.left z, by simp⟩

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

namespace Alt

variable {S' : Scheme.{u}} (g : S' ⟶ S) [Flat g]

omit [IsLocallyNoetherian S] in
/-- **Flat base change of the generating families.** Let `g : S' ⟶ S` be flat, and suppose that `P`
contains no prime, or every prime but at most one. Base change along `g` sends the generating
families of the topology of `P`-alterations on alt/S to generating families on alt/S'. -/
theorem map_baseChange_mem_precoverage
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    {X : S.Alt} {R : Presieve X} (hR : R ∈ precoverage S P X) :
    R.map (baseChange g) ∈ precoverage S' P ((baseChange g).obj X) := by
  rw [mem_precoverage_iff, mem_decomposedEtalePrecoverage_iff, mem_properPrecoverage_iff] at hR ⊢
  rcases hR with ⟨he, hx⟩ | ⟨⟨Y, f, hf⟩, hR⟩
  · refine .inl ⟨?_, fun x' ↦ ?_⟩
    · rintro _ _ ⟨hf⟩
      have := he _ hf
      infer_instance
    · obtain ⟨Y, f, hf, y, hy, hd⟩ := hx (baseChangeFst g X x')
      obtain ⟨y', -, hy', hd'⟩ := exists_isPNumber_residueDegree_baseChange_map g f hP hy hd
      exact ⟨_, _, Presieve.map.of hf, y', hy', hd'⟩
  · refine .inr ⟨⟨_, _, Presieve.map.of hf⟩, ?_⟩
    rintro _ _ ⟨hf⟩
    obtain ⟨hp, hs, hm⟩ := hR _ hf
    exact ⟨inferInstance, inferInstance, isMaximallyPFinite_baseChange_map g _ hP hm⟩

/-- **Flat base change of alteration coverings.** Let `S` be locally noetherian and `g : S' ⟶ S`
flat, and suppose that `P` contains no prime, or every prime but at most one. Then base change
`X ↦ (X ×_S S')_red` carries covering sieves of the topology of `P`-alterations on alt/S to
covering sieves of the topology of `P`-alterations on alt/S'. -/
theorem coverPreserving_baseChange
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton) :
    CoverPreserving (S.alterationTopology P) (S'.alterationTopology P) (baseChange g) := by
  have := isStableUnderBaseChange_precoverage (S := S) hP
  rw [alterationTopology_eq_toGrothendieck, ← Precoverage.toGrothendieck_toCoverage]
  exact Coverage.coverPreserving_of_generators _ _ _ fun hR ↦
    generate_mem_alterationTopology (map_baseChange_mem_precoverage g hP hR)

/-- Under the hypotheses of `AlgebraicGeometry.Scheme.Alt.coverPreserving_baseChange`, base change
of alterations is a continuous functor for the topologies of `P`-alterations: it preserves finite
limits and covers. -/
theorem isContinuous_baseChange
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton) :
    (baseChange g).IsContinuous (S.alterationTopology P) (S'.alterationTopology P) :=
  have := flat_of_preservesFiniteLimits (baseChange g)
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_baseChange g hP)

end Alt

end AlgebraicGeometry.Scheme
