/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Sites.MorphismProperty
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# The algebraic fpqc and fppf topologies on affine test objects

For a commutative ring `R`, the affine site is `(CommAlgCat R)ᵒᵖ`. This file defines its fpqc and
fppf topologies algebraically, without reference to schemes. A presieve on `op A` is an fpqc
covering family when all of its arrows `A → B` are flat and finitely many of them, `A → Bᵢ`, have
faithfully flat product `A → ∏ Bᵢ`. It is an fppf covering family when moreover all of its arrows
are of finite presentation. This is the algebraic affine form of the fpqc coverings of
[Stacks 022A](https://stacks.math.columbia.edu/tag/022A).

Allowing flat arrows beyond the finite faithfully flat subfamily does not change the generated
topology (`TauCeti.CommAlgCat.mem_fpqcTopology_iff`), but it makes the covering families stable
under arbitrary base change and composition in the sense of Mathlib's `Precoverage` classes.

## Main declarations

* `RingHom.faithfullyFlat_pi_iff`: a map `A → ∏ Bᵢ` into a finite product is faithfully flat iff
  every `A → Bᵢ` is flat and the maps `Spec Bᵢ → Spec A` are jointly surjective.
* `TauCeti.CommAlgCat.fpqcPrecoverage`, `TauCeti.CommAlgCat.fpqcTopology`: the fpqc covering
  families and the topology they generate.
* `TauCeti.CommAlgCat.fppfPrecoverageAlgebraic`, `TauCeti.CommAlgCat.fppfTopologyAlgebraic`: the
  fppf covering families and their topology. The name distinguishes them from Tau Ceti's
  `TauCeti.CommAlgCat.fppfTopology`, which is induced from schemes.
* Both precoverages are stable under base change (computed by tensor products) and composition,
  and contain isomorphisms.
* `TauCeti.CommAlgCat.fppfTopologyAlgebraic_le_fpqcTopology`: every fppf cover is an fpqc cover.
* `TauCeti.CommAlgCat.ofArrows_mem_fpqcPrecoverage_iff_singleton`: a finite family covers iff
  the single map to the product does.
* `TauCeti.CommAlgCat.mem_fpqcTopology_iff`: a sieve covers iff it contains a finite family of flat
  maps with faithfully flat product.
* `TauCeti.CommAlgCat.generate_faithfullyFlat_mem_fpqcTopology`: a faithfully flat map covers.
* `TauCeti.CommAlgCat.generate_int_rat_not_mem_fpqcTopology`: `ℤ → ℚ` is flat but is not an fpqc
  cover.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace RingHom

/-- A map into a finite product is flat iff each component is flat. -/
theorem flat_pi_iff {ι : Type*} [_root_.Finite ι] {A : Type*} {B : ι → Type*} [CommRing A]
    [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    (RingHom.pi f).Flat ↔ ∀ i, (f i).Flat := by
  classical
  cases nonempty_fintype ι
  let _ (i : ι) : Algebra A (B i) := (f i).toAlgebra
  change Module.Flat A (∀ i, B i) ↔ ∀ i, Module.Flat A (B i)
  rw [← Module.Flat.directSum_iff]
  exact Module.Flat.equiv_iff (DirectSum.linearEquivFunOnFintype A ι B).symm

/-- **Faithful flatness of a finite product.** A map `A → ∏ Bᵢ` into a finite product is
faithfully flat iff every component `A → Bᵢ` is flat and every prime of `A` lies under a prime
of some `Bᵢ`. -/
theorem faithfullyFlat_pi_iff {ι : Type*} [_root_.Finite ι] {A : Type*} {B : ι → Type*}
    [CommRing A] [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    (RingHom.pi f).FaithfullyFlat ↔ (∀ i, (f i).Flat) ∧
      ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i), q.comap (f i) = p := by
  rw [FaithfullyFlat.iff_flat_and_comap_surjective, flat_pi_iff, ← Set.range_eq_univ,
    ← PrimeSpectrum.iUnion_range_comap_comp_evalRingHom]
  simp only [Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_range]
  rfl

end RingHom

namespace CommAlgCat

variable (R : Type u) [CommRing R]

/-- The forgetful functor to commutative rings preserves pushouts, since it is the forgetful
functor of the equivalent category of rings under `R`. -/
instance : PreservesColimitsOfShape WalkingSpan (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) :=
  inferInstanceAs (PreservesColimitsOfShape WalkingSpan
    ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙ Under.forget _))

end CommAlgCat

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-! ### Base change in the affine site -/

/-- A property of ring maps that is stable under base change is stable under pullback in the
affine site: pullbacks in `(CommAlgCat R)ᵒᵖ` are tensor products of algebras. -/
theorem ringHom_of_isPullback
    {Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hQ : RingHom.IsStableUnderBaseChange Q) {S X Y P : (CommAlgCat.{u} R)ᵒᵖ} {p₁ : P ⟶ Y}
    {p₂ : P ⟶ X} {g : Y ⟶ S} {f : X ⟶ S} (h : IsPullback p₁ p₂ g f)
    (hf : Q f.unop.hom.toRingHom) : Q p₁.unop.hom.toRingHom := by
  let _ : Algebra S.unop Y.unop := g.unop.hom.toRingHom.toAlgebra
  let _ : Algebra S.unop X.unop := f.unop.hom.toRingHom.toAlgebra
  let _ : Algebra Y.unop P.unop := p₁.unop.hom.toRingHom.toAlgebra
  let _ : Algebra X.unop P.unop := p₂.unop.hom.toRingHom.toAlgebra
  let _ : Algebra S.unop P.unop := (p₁.unop.hom.toRingHom.comp g.unop.hom.toRingHom).toAlgebra
  have _ : IsScalarTower S.unop Y.unop P.unop := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower S.unop X.unop P.unop :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.unop.hom a) h.w
  have : Algebra.IsPushout S.unop X.unop Y.unop P.unop := by
    rw [← CommRingCat.isPushout_iff_isPushout]
    exact h.unop.map (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
  exact hQ _ _ _ _ hf

/-- Base change of a finite family with faithfully flat product: if `A → ∏ Bᵢ` is faithfully
flat and `Pᵢ = A' ⊗_A Bᵢ` are the pullbacks along `A → A'`, then `A' → ∏ Pᵢ` is faithfully
flat. -/
theorem faithfullyFlat_pi_of_isPullback {ι : Type*} [_root_.Finite ι]
    {S Y : (CommAlgCat.{u} R)ᵒᵖ} {X P : ι → (CommAlgCat.{u} R)ᵒᵖ} {f : ∀ k, X k ⟶ S} {g : Y ⟶ S}
    {p₁ : ∀ k, P k ⟶ Y} {p₂ : ∀ k, P k ⟶ X k} (h : ∀ k, IsPullback (p₁ k) (p₂ k) g (f k))
    (hf : (RingHom.pi fun k ↦ (f k).unop.hom.toRingHom).FaithfullyFlat) :
    (RingHom.pi fun k ↦ (p₁ k).unop.hom.toRingHom).FaithfullyFlat := by
  let _ : Algebra S.unop Y.unop := g.unop.hom.toRingHom.toAlgebra
  let _ (k : ι) : Algebra S.unop (X k).unop := (f k).unop.hom.toRingHom.toAlgebra
  let _ (k : ι) : Algebra Y.unop (P k).unop := (p₁ k).unop.hom.toRingHom.toAlgebra
  let _ (k : ι) : Algebra (X k).unop (P k).unop := (p₂ k).unop.hom.toRingHom.toAlgebra
  let _ (k : ι) : Algebra S.unop (P k).unop :=
    ((p₁ k).unop.hom.toRingHom.comp g.unop.hom.toRingHom).toAlgebra
  have _ (k : ι) : IsScalarTower S.unop Y.unop (P k).unop := .of_algebraMap_eq fun _ ↦ rfl
  have _ (k : ι) : IsScalarTower S.unop (X k).unop (P k).unop :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.unop.hom a) (h k).w
  have hpo (k : ι) : Algebra.IsPushout S.unop (X k).unop Y.unop (P k).unop := by
    rw [← CommRingCat.isPushout_iff_isPushout]
    exact (h k).unop.map (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
  -- Base change commutes with finite products.
  have hbc := IsBaseChange.pi (S := Y.unop)
    (fun k ↦ (IsScalarTower.toAlgHom S.unop (X k).unop (P k).unop).toLinearMap)
    fun k ↦ (hpo k).symm.out
  have : Module.FaithfullyFlat S.unop (∀ k, (X k).unop) := hf
  exact (Module.FaithfullyFlat.of_linearEquiv _ _ hbc.equiv.symm :
    Module.FaithfullyFlat Y.unop (∀ k, (P k).unop))

/-! ### The fpqc covering families -/

variable (R) in
/-- The algebraic fpqc covering families on `(CommAlgCat R)ᵒᵖ`: presieves on `op A` all of whose
arrows `A → B` are flat, and containing finitely many arrows `A → Bᵢ` with `A → ∏ Bᵢ` faithfully
flat. The algebra structures are those of the specified maps. -/
def fpqcPrecoverage : Precoverage (CommAlgCat.{u} R)ᵒᵖ where
  coverings X := {S | (∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ ⦃f : Y ⟶ X⦄, S f →
      f.unop.hom.toRingHom.Flat) ∧
    ∃ (n : ℕ) (B : Fin n → CommAlgCat.{u} R) (f : ∀ i, X.unop ⟶ B i),
      (∀ i, S (f i).op) ∧ (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat}

variable (R) in
/-- The fpqc topology on `(CommAlgCat R)ᵒᵖ`, generated by the algebraic fpqc covering families. -/
def fpqcTopology : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ :=
  (fpqcPrecoverage R).toGrothendieck

/-- An arrow of a family is, up to `eqToHom`, one of its members; on prime spectra this means
every prime pulled back along the arrow is pulled back along that member. -/
private theorem exists_comap_eq_of_ofArrows {ι : Type*} {S : (CommAlgCat.{u} R)ᵒᵖ}
    {X : ι → (CommAlgCat.{u} R)ᵒᵖ} {f : ∀ i, X i ⟶ S} {Y : (CommAlgCat.{u} R)ᵒᵖ} {g : Y ⟶ S}
    (hg : Presieve.ofArrows X f g) : ∃ i, ∀ q : PrimeSpectrum Y.unop,
      ∃ q' : PrimeSpectrum (X i).unop,
        q'.comap (f i).unop.hom.toRingHom = q.comap g.unop.hom.toRingHom := by
  obtain ⟨i⟩ := hg
  exact ⟨i, fun q ↦ ⟨q, rfl⟩⟩

/-- **Covering families of the fpqc precoverage.** A family covers iff all its maps are flat and
the maps on prime spectra of some finite subfamily are jointly surjective. -/
theorem ofArrows_mem_fpqcPrecoverage_iff {ι : Type*} {S : (CommAlgCat.{u} R)ᵒᵖ}
    {X : ι → (CommAlgCat.{u} R)ᵒᵖ} (f : ∀ i, X i ⟶ S) :
    Presieve.ofArrows X f ∈ fpqcPrecoverage R S ↔ (∀ i, (f i).unop.hom.toRingHom.Flat) ∧
      ∃ s : Finset ι, ∀ p : PrimeSpectrum S.unop, ∃ i ∈ s,
        ∃ q : PrimeSpectrum (X i).unop, q.comap (f i).unop.hom.toRingHom = p := by
  classical
  constructor
  · rintro ⟨hflat, n, B, g, hg, hff⟩
    refine ⟨fun i ↦ hflat ⟨i⟩, ?_⟩
    choose a ha using fun k ↦ exists_comap_eq_of_ofArrows (hg k)
    refine ⟨Finset.univ.image a, fun p ↦ ?_⟩
    obtain ⟨k, q, rfl⟩ := ((RingHom.faithfullyFlat_pi_iff _).mp hff).2 p
    obtain ⟨q', hq'⟩ := ha k q
    exact ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k), q', hq'⟩
  · rintro ⟨hflat, s, hs⟩
    refine ⟨fun _ _ hg ↦ by obtain ⟨i⟩ := hg; exact hflat i, s.card,
      fun k ↦ (X (s.equivFin.symm k)).unop, fun k ↦ (f (s.equivFin.symm k)).unop, fun k ↦ ⟨_⟩, ?_⟩
    refine (RingHom.faithfullyFlat_pi_iff _).mpr ⟨fun k ↦ hflat _, fun p ↦ ?_⟩
    obtain ⟨i, hi, q, hq⟩ := hs p
    have key (j : s) (hj : (j : ι) = i) :
        ∃ q : PrimeSpectrum (X j).unop, q.comap (f j).unop.hom.toRingHom = p := by
      subst hj
      exact ⟨q, hq⟩
    obtain ⟨k, hk⟩ := s.equivFin.symm.surjective ⟨i, hi⟩
    exact ⟨k, key _ (congrArg Subtype.val hk)⟩

/-- A finite family covers iff its product map is faithfully flat. -/
theorem ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat {ι : Type*} [_root_.Finite ι]
    {S : (CommAlgCat.{u} R)ᵒᵖ} {X : ι → (CommAlgCat.{u} R)ᵒᵖ} (f : ∀ i, X i ⟶ S) :
    Presieve.ofArrows X f ∈ fpqcPrecoverage R S ↔
      (RingHom.pi fun i ↦ (f i).unop.hom.toRingHom).FaithfullyFlat := by
  classical
  cases nonempty_fintype ι
  rw [ofArrows_mem_fpqcPrecoverage_iff, RingHom.faithfullyFlat_pi_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨s, hs⟩ p ↦ ?_, fun h ↦ ⟨Finset.univ, fun p ↦ ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := hs p
    exact ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := h p
    exact ⟨i, Finset.mem_univ i, hi⟩

/-- A single map covers iff it is faithfully flat. -/
theorem singleton_mem_fpqcPrecoverage_iff {S X : (CommAlgCat.{u} R)ᵒᵖ} (f : X ⟶ S) :
    Presieve.singleton f ∈ fpqcPrecoverage R S ↔ f.unop.hom.toRingHom.FaithfullyFlat := by
  rw [← Presieve.ofArrows_pUnit.{0}, ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat,
    RingHom.faithfullyFlat_pi_iff, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  simp [Function.Surjective]

/-- The algebra map `A ⟶ ∏ Bᵢ` to the product of a family of `R`-algebra maps `A ⟶ Bᵢ`. -/
noncomputable def piLift {ι : Type u} {A : CommAlgCat.{u} R} {B : ι → CommAlgCat.{u} R}
    (f : ∀ i, A ⟶ B i) : A ⟶ _root_.CommAlgCat.of R (∀ i, B i) :=
  _root_.CommAlgCat.ofHom (AlgHom.pi fun i ↦ (f i).hom)

/-- **Replacing a finite family by its product.** A finite family `A ⟶ Bᵢ` is an fpqc covering
family iff the single map `A ⟶ ∏ Bᵢ` is. -/
theorem ofArrows_mem_fpqcPrecoverage_iff_singleton {ι : Type u} [_root_.Finite ι]
    {A : CommAlgCat.{u} R} {B : ι → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i) :
    Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈ fpqcPrecoverage R (op A) ↔
      Presieve.singleton (piLift f).op ∈ fpqcPrecoverage R (op A) := by
  rw [ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat, singleton_mem_fpqcPrecoverage_iff]
  rfl

/-- An isomorphism of the affine site has bijective algebra map. -/
theorem bijective_hom_of_isIso {X Y : (CommAlgCat.{u} R)ᵒᵖ} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.unop.hom.toRingHom :=
  (_root_.CommAlgCat.algEquivOfIso (asIso f.unop)).bijective

instance : (fpqcPrecoverage R).HasIsos where
  mem_coverings_of_isIso f _ :=
    (singleton_mem_fpqcPrecoverage_iff f).mpr (.of_bijective (bijective_hom_of_isIso f))

instance : (fpqcPrecoverage R).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} S X f hf Y g P p₁ p₂ h := by
    obtain ⟨hflat, s, hs⟩ := (ofArrows_mem_fpqcPrecoverage_iff f).mp hf
    refine (ofArrows_mem_fpqcPrecoverage_iff p₁).mpr
      ⟨fun i ↦ ringHom_of_isPullback RingHom.Flat.isStableUnderBaseChange (h i) (hflat i), s,
        ?_⟩
    have hs' : (RingHom.pi fun i : s ↦ (f i).unop.hom.toRingHom).FaithfullyFlat :=
      (RingHom.faithfullyFlat_pi_iff _).mpr ⟨fun i ↦ hflat i, fun p ↦ by
        obtain ⟨i, hi, hq⟩ := hs p
        exact ⟨⟨i, hi⟩, hq⟩⟩
    intro p
    obtain ⟨i, q, hq⟩ := ((RingHom.faithfullyFlat_pi_iff _).mp
      (faithfullyFlat_pi_of_isPullback (fun i : s ↦ h i) hs')).2 p
    exact ⟨i, i.property, q, hq⟩

instance : (fpqcPrecoverage R).IsStableUnderComposition where
  comp_mem_coverings {ι} S X f hf σ Y g hg := by
    classical
    obtain ⟨hflat, s, hs⟩ := (ofArrows_mem_fpqcPrecoverage_iff f).mp hf
    choose hgflat t ht using fun i ↦ (ofArrows_mem_fpqcPrecoverage_iff (g i)).mp (hg i)
    refine (ofArrows_mem_fpqcPrecoverage_iff _).mpr
      ⟨fun p ↦ (hflat p.1).comp (hgflat p.1 p.2), s.sigma t, fun p ↦ ?_⟩
    obtain ⟨i, hi, q, rfl⟩ := hs p
    obtain ⟨j, hj, r, rfl⟩ := ht i q
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩, r, rfl⟩

/-- **Covering sieves of the fpqc topology.** A sieve on `op A` covers iff it contains a finite
family of flat maps `A ⟶ Bᵢ` with `A → ∏ Bᵢ` faithfully flat. -/
theorem mem_fpqcTopology_iff {A : CommAlgCat.{u} R} {S : Sieve (op A)} :
    S ∈ fpqcTopology R (op A) ↔ ∃ (n : ℕ) (B : Fin n → CommAlgCat.{u} R) (f : ∀ i, A ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat ∧ ∀ i, S (f i).op := by
  rw [fpqcTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  constructor
  · rintro ⟨T, ⟨-, n, B, f, hT, hff⟩, hle⟩
    exact ⟨n, B, f, hff, fun i ↦ hle _ _ (hT i)⟩
  · rintro ⟨n, B, f, hff, hS⟩
    refine ⟨Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op),
      (ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat _).mpr hff, ?_⟩
    rintro _ _ ⟨i⟩
    exact hS i

/-- A finite family of algebra maps with faithfully flat product generates an fpqc covering
sieve. -/
theorem generate_ofArrows_mem_fpqcTopology {n : ℕ} {A : CommAlgCat.{u} R}
    {B : Fin n → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i)
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat) :
    Sieve.generate (Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op)) ∈
      fpqcTopology R (op A) :=
  Precoverage.generate_mem_toGrothendieck
    ((ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat _).mpr hf)

/-- **A faithfully flat algebra map is an fpqc cover.** -/
theorem generate_faithfullyFlat_mem_fpqcTopology {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    Sieve.generate (Presieve.singleton φ.op) ∈ fpqcTopology R (op A) :=
  Precoverage.generate_mem_toGrothendieck ((singleton_mem_fpqcPrecoverage_iff φ.op).mpr hφ)

/-! ### The fppf covering families -/

variable (R) in
/-- The arrows of `(CommAlgCat R)ᵒᵖ` whose algebra map is of finite presentation. -/
def finitePresentation : MorphismProperty (CommAlgCat.{u} R)ᵒᵖ :=
  fun _ _ f ↦ f.unop.hom.toRingHom.FinitePresentation

instance : (finitePresentation R).IsStableUnderBaseChange where
  of_isPullback sq hg :=
    ringHom_of_isPullback RingHom.finitePresentation_isStableUnderBaseChange sq.flip hg

instance : (finitePresentation R).IsMultiplicative where
  id_mem _ := .of_bijective (bijective_hom_of_isIso (𝟙 _))
  comp_mem _ _ hf hg := RingHom.finitePresentation_stableUnderComposition _ _ hg hf

instance : (finitePresentation R).RespectsIso :=
  .mk _
    (fun _ _ hf ↦ (finitePresentation R).comp_mem _ _ (.of_bijective (bijective_hom_of_isIso _)) hf)
    fun _ _ hf ↦ (finitePresentation R).comp_mem _ _ hf (.of_bijective (bijective_hom_of_isIso _))

variable (R) in
/-- The algebraic fppf covering families: fpqc covering families all of whose arrows are of
finite presentation. -/
def fppfPrecoverageAlgebraic : Precoverage (CommAlgCat.{u} R)ᵒᵖ :=
  fpqcPrecoverage R ⊓ (finitePresentation R).precoverage

variable (R) in
/-- The fppf topology on `(CommAlgCat R)ᵒᵖ`, generated by the algebraic fppf covering families.
Equality with Tau Ceti's scheme-induced `TauCeti.CommAlgCat.fppfTopology` is a comparison
theorem, not part of this definition. -/
def fppfTopologyAlgebraic : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ :=
  (fppfPrecoverageAlgebraic R).toGrothendieck

instance : (fppfPrecoverageAlgebraic R).HasIsos := by
  unfold fppfPrecoverageAlgebraic; infer_instance

instance : (fppfPrecoverageAlgebraic R).IsStableUnderBaseChange := by
  unfold fppfPrecoverageAlgebraic; infer_instance

instance : (fppfPrecoverageAlgebraic R).IsStableUnderComposition := by
  unfold fppfPrecoverageAlgebraic; infer_instance

variable (R) in
/-- **Every fppf cover is an fpqc cover.** -/
theorem fppfTopologyAlgebraic_le_fpqcTopology : fppfTopologyAlgebraic R ≤ fpqcTopology R :=
  Precoverage.toGrothendieck_mono inf_le_left

/-- **A faithfully flat, finitely presented algebra map is an fppf cover.** -/
theorem generate_faithfullyFlat_mem_fppfTopologyAlgebraic {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (hφ : φ.hom.toRingHom.FaithfullyFlat) (hφ' : φ.hom.toRingHom.FinitePresentation) :
    Sieve.generate (Presieve.singleton φ.op) ∈ fppfTopologyAlgebraic R (op A) :=
  Precoverage.generate_mem_toGrothendieck
    ⟨(singleton_mem_fpqcPrecoverage_iff φ.op).mpr hφ,
      (MorphismProperty.singleton_mem_precoverage _).mpr hφ'⟩

/-! ### `ℤ → ℚ` is flat but not an fpqc cover -/

/-- The algebra map `ℤ ⟶ ℚ` in `CommAlgCat ℤ`. -/
noncomputable abbrev intToRat :
    _root_.CommAlgCat.of ℤ ℤ ⟶ _root_.CommAlgCat.of ℤ ℚ :=
  _root_.CommAlgCat.ofHom (Algebra.ofId ℤ ℚ)

/-- The map `ℤ → ℚ` is flat. -/
theorem intToRat_flat : intToRat.hom.toRingHom.Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))

/-- **`ℤ → ℚ` is not an fpqc cover.** It is flat, but no finite family of maps factoring through
it has faithfully flat product: the prime `2` becomes a unit. -/
theorem generate_int_rat_not_mem_fpqcTopology :
    Sieve.generate (Presieve.singleton intToRat.op) ∉ fpqcTopology ℤ (op (.of ℤ ℤ)) := by
  rw [mem_fpqcTopology_iff]
  rintro ⟨n, B, f, hff, hS⟩
  let p : PrimeSpectrum ℤ := ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).mpr
    Int.prime_two⟩
  obtain ⟨i, q, hq⟩ := ((RingHom.faithfullyFlat_pi_iff _).mp hff).2 p
  obtain ⟨_, h, _, ⟨⟩, hfac⟩ := hS i
  have hf : f i = intToRat ≫ h.unop := Quiver.Hom.op_inj hfac.symm
  have hunit : IsUnit (f i 2) := by
    rw [hf]
    exact (IsUnit.mk0 (2 : ℚ) two_ne_zero).map h.unop.hom
  have h2 : (2 : ℤ) ∈ p.asIdeal := Ideal.subset_span rfl
  rw [← hq] at h2
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hunit)

/-- The map `ℤ → ℚ` is not faithfully flat. -/
theorem not_intToRat_faithfullyFlat : ¬ intToRat.hom.toRingHom.FaithfullyFlat := fun h ↦
  generate_int_rat_not_mem_fpqcTopology (generate_faithfullyFlat_mem_fpqcTopology _ h)

end TauCeti.CommAlgCat
