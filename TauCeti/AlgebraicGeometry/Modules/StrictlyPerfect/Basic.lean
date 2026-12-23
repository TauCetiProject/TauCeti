/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Retract
import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Strictly perfect complexes of `𝒪_X`-modules

A cochain complex `E` of `𝒪_X`-modules on an arbitrary scheme `X` is **strictly perfect**
(`AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect`) if it is globally bounded (`E^i = 0` outside
a finite integer interval `[a, b]`) and every term `E^i` is finite locally free. This follows
Thomason–Trobaugh Definition 2.2.2; in particular, terms need only be locally direct summands of
finite free sheaves (`isStrictlyPerfect_iff_retract_free`). By contrast, Stacks Tag 08C4 uses the
stronger global notion where each term is a direct summand of a finite free `𝒪_X`-module on all
of `X`; the two notions agree locally on `X` (Stacks Tag 0BCJ).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect`: the object property on
  `CochainComplex X.Modules ℤ` of bounded complexes with finite locally free terms;
* `isStrictlyPerfect_iff`, `isStrictlyPerfect_iff_exists_bounds`, and
  `isStrictlyPerfect_iff_retract_free`: equivalent characterizations, including the
  Thomason–Trobaugh local summand formulation;
* `isStrictlyPerfect_zero`, `isStrictlyPerfect_single`, `isStrictlyPerfect_single_iff`,
  `isStrictlyPerfect_double`, and the instances `containsZero_isStrictlyPerfect`,
  `isStableUnderRetracts_isStrictlyPerfect` and `isStableUnderShift_isStrictlyPerfect`: closure
  under zero, single and two-term complexes, retracts (hence isomorphisms) and shifts, so that the
  generic `ObjectProperty` lemmas `prop_of_isZero`, `prop_of_retract`, `prop_of_iso`, `le_shift`
  and `prop_shift_iff_of_isStableUnderShift` apply;
* `isStrictlyPerfect_mappingCone`: the mapping cone of a morphism of strictly perfect complexes is
  strictly perfect (Stacks Tag 08C5);
* `isStrictlyPerfect_stupidTrunc_embeddingUpIntGE`: the brutal truncation in degrees `≥ m` of a
  bounded above complex with finite locally free terms in degrees `≥ m` is strictly perfect;
* `isStrictlyPerfect_restrict`: closure under restriction along open immersions;
* `exists_restrict_free_of_isStrictlyPerfect`: near each point, a strictly perfect complex has
  finite free terms (Stacks Tag 0BCJ);
* `CochainComplex.exists_finite_free_pullback_of_isStrictlyPerfect`: over an affine scheme,
  the neighborhood can
  be chosen to be a principal localization with all terms free of finite rank;
* `isStrictlyPerfect_tilde`: the termwise tilde of a bounded complex of finitely generated
  projective modules is strictly perfect;
* `isStrictlyPerfect_spec_iff` and `isStrictlyPerfect_spec_iff_exists_tilde`: conversely, on
  `Spec A` a strictly perfect complex is the termwise tilde of its complex of global sections
  (`AlgebraicGeometry.Scheme.Modules.tildeΓComplexIso`), which is a bounded complex of finitely
  generated projective `A`-modules;
* `isStrictlyPerfect_of_isEmpty`: every complex on an empty scheme is zero, hence strictly perfect.

## References

* [The Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [The Stacks Project, Tag 08C5](https://stacks.math.columbia.edu/tag/08C5)
* [The Stacks Project, Tag 0BCJ](https://stacks.math.columbia.edu/tag/0BCJ)
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.2.
-/

-- The definition of strict perfectness follows an earlier formalization by chrisflav in
-- [TauCeti PR #43025](https://github.com/TauCetiProject/TauCeti/pull/43025).

public section

open CategoryTheory Limits ZeroObject HomologicalComplex

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

section Definition

/-- A cochain complex of `𝒪_X`-modules is **strictly perfect** if it is globally bounded and every
term `E.X i` is a finite locally free `𝒪_X`-module (TT90 Definition 2.2.2; cf. Stacks Tag 08C4,
which requires global direct summands of finite free sheaves). -/
def isStrictlyPerfect (X : Scheme.{u}) : ObjectProperty (CochainComplex X.Modules ℤ) :=
  fun E ↦ CochainComplex.bounded X.Modules E ∧ ∀ i : ℤ, isFiniteLocallyFree X (E.X i)

/-- A cochain complex is strictly perfect if and only if it is bounded and every term is finite
locally free. -/
theorem isStrictlyPerfect_iff {X : Scheme.{u}} (E : CochainComplex X.Modules ℤ) :
    isStrictlyPerfect X E ↔
      CochainComplex.bounded X.Modules E ∧ ∀ i : ℤ, isFiniteLocallyFree X (E.X i) :=
  Iff.rfl

/-- A cochain complex is strictly perfect if and only if there exist integers `a ≤ b` outside
which all terms are zero, and every term is locally free of finite type. -/
theorem isStrictlyPerfect_iff_exists_bounds {X : Scheme.{u}} (E : CochainComplex X.Modules ℤ) :
    isStrictlyPerfect X E ↔
      (∃ a b : ℤ, a ≤ b ∧ ∀ i : ℤ, i < a ∨ b < i → IsZero (E.X i)) ∧
        ∀ i : ℤ, (E.X i).IsLocallyFree ∧ (E.X i).IsFiniteType := by
  rw [isStrictlyPerfect_iff, CochainComplex.bounded_iff]
  refine and_congr ?_
    (forall_congr' fun i ↦ isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType _)
  constructor
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨a, max a b, le_max_left a b, fun i hi ↦ ?_⟩
    rcases hi with hia | hbi
    · exact E.isZero_of_isStrictlyGE a i hia
    · exact E.isZero_of_isStrictlyLE b i (lt_of_le_of_lt (le_max_right a b) hbi)
  · rintro ⟨a, b, _, h⟩
    exact ⟨a, b,
      (E.isStrictlyGE_iff a).mpr fun i hi ↦ h i (Or.inl hi),
      (E.isStrictlyLE_iff b).mpr fun i hi ↦ h i (Or.inr hi)⟩

/-- **Thomason–Trobaugh local summand characterization** (TT90 Definition 2.2.2): a cochain complex
of `𝒪_X`-modules is strictly perfect if and only if it is bounded and every term is locally on `X`
a retract (direct summand) of a finite free `𝒪_X`-module. -/
theorem isStrictlyPerfect_iff_retract_free {X : Scheme.{u}} (E : CochainComplex X.Modules ℤ) :
    isStrictlyPerfect X E ↔
      CochainComplex.bounded X.Modules E ∧
        ∀ i : ℤ, ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
          ∃ I : Type u, Finite I ∧
            Nonempty (Retract ((E.X i).restrict U.ι) (SheafOfModules.free I)) := by
  rw [isStrictlyPerfect_iff]
  exact and_congr_right fun _ ↦
    forall_congr' fun i ↦ isFiniteLocallyFree_iff_forall_exists_retract_free (E.X i)

end Definition

section Closure

variable {X : Scheme.{u}}

/-- The zero cochain complex is strictly perfect. -/
@[simp]
theorem isStrictlyPerfect_zero (X : Scheme.{u}) :
    isStrictlyPerfect X (0 : CochainComplex X.Modules ℤ) := by
  have hX (i : ℤ) : IsZero ((0 : CochainComplex X.Modules ℤ).X i) :=
    (eval X.Modules (.up ℤ) i).map_isZero (isZero_zero _)
  exact ⟨(CochainComplex.bounded_iff_exists_finset_isZero_X X.Modules _).mpr ⟨∅, fun i _ ↦ hX i⟩,
    fun i ↦ (isFiniteLocallyFree X).prop_of_isZero (hX i)⟩

/-- Strictly perfect complexes contain the zero complex. -/
instance containsZero_isStrictlyPerfect (X : Scheme.{u}) :
    (isStrictlyPerfect X).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isStrictlyPerfect_zero X⟩

/-- Strictly perfect complexes are stable under retracts: a retract (direct summand) of a strictly
perfect complex is strictly perfect. -/
instance isStableUnderRetracts_isStrictlyPerfect (X : Scheme.{u}) :
    (isStrictlyPerfect X).IsStableUnderRetracts where
  of_retract r hF := ⟨(CochainComplex.bounded X.Modules).prop_of_retract r hF.1,
    fun i ↦ (isFiniteLocallyFree X).prop_of_retract (r.map (eval X.Modules (.up ℤ) i)) (hF.2 i)⟩

/-- A finite locally free `𝒪_X`-module placed in a single degree `n` is strictly perfect. -/
theorem isStrictlyPerfect_single (n : ℤ) {M : X.Modules} (hM : isFiniteLocallyFree X M) :
    isStrictlyPerfect X ((single X.Modules (.up ℤ) n).obj M) := by
  refine ⟨CochainComplex.bounded_single n M, fun i ↦ ?_⟩
  by_cases h : i = n
  · subst h
    exact (isFiniteLocallyFree X).prop_of_iso (singleObjXSelf (.up ℤ) i M).symm hM
  · exact (isFiniteLocallyFree X).prop_of_isZero (isZero_single_obj_X (.up ℤ) n M i h)

/-- A complex concentrated in degree `n` is strictly perfect if and only if its degree-`n` sheaf is
finite locally free. -/
@[simp]
theorem isStrictlyPerfect_single_iff (n : ℤ) (M : X.Modules) :
    isStrictlyPerfect X ((single X.Modules (.up ℤ) n).obj M) ↔ isFiniteLocallyFree X M :=
  ⟨fun h ↦ (isFiniteLocallyFree X).prop_of_iso (singleObjXSelf (.up ℤ) n M) (h.2 n),
    isStrictlyPerfect_single n⟩

/-- A two-term complex of finite locally free sheaves concentrated in adjacent degrees is strictly
perfect. -/
theorem isStrictlyPerfect_double {M N : X.Modules} (f : M ⟶ N) {i j : ℤ}
    (hij : (ComplexShape.up ℤ).Rel i j) (hM : isFiniteLocallyFree X M)
    (hN : isFiniteLocallyFree X N) :
    isStrictlyPerfect X (HomologicalComplex.double f hij) := by
  refine ⟨CochainComplex.bounded_double f hij, fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki
    exact (isFiniteLocallyFree X).prop_of_iso (HomologicalComplex.doubleXIso₀ f hij).symm hM
  · by_cases hkj : k = j
    · subst hkj
      exact (isFiniteLocallyFree X).prop_of_iso
        (HomologicalComplex.doubleXIso₁ f hij (by rintro rfl; simp at hij)).symm hN
    · exact (isFiniteLocallyFree X).prop_of_isZero
        (HomologicalComplex.isZero_double_X f hij k hki hkj)

/-- Strictly perfect complexes are stable under integer shifts: every shift of a strictly perfect
complex is strictly perfect. -/
instance isStableUnderShift_isStrictlyPerfect (X : Scheme.{u}) :
    (isStrictlyPerfect X).IsStableUnderShift ℤ where
  isStableUnderShiftBy k := ⟨fun E hE ↦ ⟨(CochainComplex.bounded X.Modules).le_shift k E hE.1,
    fun i ↦ (isFiniteLocallyFree X).prop_of_iso
      (E.shiftFunctorObjXIso k i (i + k) rfl).symm (hE.2 (i + k))⟩⟩

/-- The mapping cone of a morphism between strictly perfect complexes is strictly perfect
(Stacks Tag 08C5). -/
theorem isStrictlyPerfect_mappingCone {E F : CochainComplex X.Modules ℤ} (f : E ⟶ F)
    (hE : isStrictlyPerfect X E) (hF : isStrictlyPerfect X F) :
    isStrictlyPerfect X (CochainComplex.mappingCone f) :=
  ⟨CochainComplex.bounded_mappingCone f hE.1 hF.1, fun i ↦
    (isFiniteLocallyFree X).prop_of_iso (homotopyCofiber.XIsoBiprod f i (i + 1) rfl).symm
      ((isFiniteLocallyFree X).prop_biprod_of_isClosedUnderBinaryProducts (hE.2 (i + 1)) (hF.2 i))⟩

/-- The brutal truncation in degrees `≥ m` of a complex which vanishes in degrees `> b` and has
finite locally free terms in degrees `≥ m` is strictly perfect. -/
theorem isStrictlyPerfect_stupidTrunc_embeddingUpIntGE {E : CochainComplex X.Modules ℤ} (b : ℤ)
    [E.IsStrictlyLE b] (m : ℤ) (hE : ∀ i, m ≤ i → isFiniteLocallyFree X (E.X i)) :
    isStrictlyPerfect X (E.stupidTrunc (ComplexShape.embeddingUpIntGE m)) := by
  refine (isStrictlyPerfect_iff _).2
    ⟨(CochainComplex.bounded_iff _ _).2 ⟨m, b, inferInstance, inferInstance⟩, fun i ↦ ?_⟩
  by_cases hi : m ≤ i
  · have := E.isIso_ιStupidTrunc_embeddingUpIntGE_f m i hi
    exact (isFiniteLocallyFree X).prop_of_iso
      (asIso ((E.ιStupidTrunc (ComplexShape.embeddingUpIntGE m)).f i)).symm (hE i hi)
  · exact (isFiniteLocallyFree X).prop_of_isZero
      (E.isZero_stupidTrunc_X _ i fun k hk ↦ by dsimp at hk; omega)

end Closure

section Functoriality

/-- Restriction along an open immersion preserves strict perfectness. -/
theorem isStrictlyPerfect_restrict {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {E : CochainComplex X.Modules ℤ} (hE : isStrictlyPerfect X E) :
    isStrictlyPerfect U (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj E) :=
  ⟨(restrictFunctor j).bounded_mapHomologicalComplex hE.1,
    fun i ↦ isFiniteLocallyFree_restrict j (hE.2 i)⟩

/-- Every point has an open neighbourhood on which a strictly perfect complex has finite free
terms: the terms are locally free, and only finitely many of them are nonzero (Stacks, Lemma
20.49.3, Tag 0BCJ). -/
theorem exists_restrict_free_of_isStrictlyPerfect {X : Scheme.{u}} {E : CochainComplex X.Modules ℤ}
    (hE : isStrictlyPerfect X E) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ i : ℤ, ∃ I : Type u, Finite I ∧
      Nonempty ((((restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)).obj E).X i ≅
        SheafOfModules.free I) := by
  obtain ⟨s, hs⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X _ E).1 hE.1
  choose W hxW I hI e using fun i ↦
    (isFiniteLocallyFree_iff_forall_exists_iso_free (E.X i)).1 (hE.2 i) x
  refine ⟨s.inf W, Finset.inf_induction (p := (x ∈ ·)) trivial (fun _ h₁ _ h₂ ↦ ⟨h₁, h₂⟩)
    fun i _ ↦ hxW i,
    fun i ↦ ?_⟩
  by_cases hi : i ∈ s
  · -- On `s.inf W ≤ W i`, the term `E.X i` is the restriction of a free sheaf on `W i`.
    have hle : s.inf W ≤ W i := Finset.inf_le hi
    exact ⟨I i, hI i, ⟨((restrictFunctorCongr (X.homOfLE_ι hle)).symm ≪≫
      restrictFunctorComp (X.homOfLE hle) (W i).ι).app (E.X i) ≪≫
        (restrictFunctor (X.homOfLE hle)).mapIso (e i).some ≪≫ restrictFreeIso _ (I i)⟩⟩
  · exact ⟨PEmpty, inferInstance, ⟨((restrictFunctor _).map_isZero (hs i hi)).iso
      (TauCeti.SheafOfModules.isZero_free PEmpty)⟩⟩

end Functoriality

section Affine

variable {A : CommRingCat.{u}}

/-- A strictly perfect complex on an affine scheme becomes termwise free of finite rank on
a single principal neighborhood of each point. -/
theorem _root_.CochainComplex.exists_finite_free_pullback_of_isStrictlyPerfect
    (E : CochainComplex (Spec A).Modules ℤ) (hE : isStrictlyPerfect (Spec A) E)
    (p : PrimeSpectrum A) :
    ∃ s ∉ p.asIdeal,
      let B := CommRingCat.of (Localization.Away s)
      let f := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))
      ∀ i, ∃ n : ℕ, Nonempty ((pullback f).obj (E.X i) ≅ SheafOfModules.free
        (R := (Spec B).ringCatSheaf) (ULift.{u} (Fin n))) := by
  obtain ⟨V, hp, hfree⟩ := exists_restrict_free_of_isStrictlyPerfect hE p
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hsV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp V.is_open'
  let f := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))
  have hf : Set.range f ⊆ V := by
    have heq : f.opensRange = PrimeSpectrum.basicOpen s := Scheme.Hom.opensRange_localizationAway s
    rw [← Scheme.Hom.coe_opensRange, heq]
    exact hsV
  have hfactor : Set.range f ⊆ Set.range V.ι := by simpa using hf
  let g := IsOpenImmersion.lift V.ι f hfactor
  have hgf : g ≫ V.ι = f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨s, (PrimeSpectrum.mem_basicOpen _ _).1 hps, fun i ↦ ?_⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := hfree i
  let := Fintype.ofFinite I
  let b : I ≃ ULift.{u} (Fin (Fintype.card I)) := (Fintype.equivFin I).trans Equiv.ulift.symm
  exact ⟨Fintype.card I, ⟨(pullbackCongr hgf).symm.app (E.X i) ≪≫
    (pullbackComp g V.ι).symm.app (E.X i) ≪≫
    (pullback g).mapIso (((restrictFunctorIsoPullback V.ι).app (E.X i)).symm ≪≫ e) ≪≫
    SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I ≪≫
    SheafOfModules.freeFunctor.mapIso b.toIso⟩⟩

/-- Over an affine scheme `Spec A`, the termwise tilde of a bounded complex of finitely generated
projective `A`-modules is strictly perfect. -/
theorem isStrictlyPerfect_tilde {P : CochainComplex (ModuleCat.{u} A) ℤ}
    (hP : CochainComplex.bounded (ModuleCat.{u} A) P)
    (hfin : ∀ i : ℤ, Module.Finite A (P.X i)) (hproj : ∀ i : ℤ, Module.Projective A (P.X i)) :
    isStrictlyPerfect (Spec A) (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj P) :=
  ⟨(tilde.functor A).bounded_mapHomologicalComplex hP,
    fun i ↦ (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff (P.X i)).mpr
      ⟨hfin i, hproj i⟩⟩

/-- A complex on `Spec A` is strictly perfect if and only if its terms are quasi-coherent and its
complex of global sections is a bounded complex of finitely generated projective `A`-modules. Such
a complex is then the termwise tilde of its complex of global sections (`tildeΓComplexIso`). -/
theorem isStrictlyPerfect_spec_iff (E : CochainComplex (Spec A).Modules ℤ) :
    isStrictlyPerfect (Spec A) E ↔ (∀ i : ℤ, (E.X i).IsQuasicoherent) ∧
      CochainComplex.bounded (ModuleCat.{u} A)
        ((moduleSpecΓFunctor.mapHomologicalComplex (.up ℤ)).obj E) ∧
      ∀ i : ℤ, Module.Finite A (moduleSpecΓFunctor.obj (E.X i)) ∧
        Module.Projective A (moduleSpecΓFunctor.obj (E.X i)) := by
  constructor
  · intro h
    exact ⟨fun i ↦ (E.X i).isQuasicoherent_of_isFiniteLocallyFree (h.2 i),
      moduleSpecΓFunctor.bounded_mapHomologicalComplex h.1, fun i ↦
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ
          ⟨E.X i, h.2 i⟩⟩
  · rintro ⟨hqc, hP, hterms⟩
    exact (isStrictlyPerfect (Spec A)).prop_of_iso (tildeΓComplexIso E hqc)
      (isStrictlyPerfect_tilde hP (fun i ↦ (hterms i).1) (fun i ↦ (hterms i).2))

/-- A complex on `Spec A` is strictly perfect if and only if it is isomorphic to the termwise tilde
of a bounded complex of finitely generated projective `A`-modules. -/
theorem isStrictlyPerfect_spec_iff_exists_tilde (E : CochainComplex (Spec A).Modules ℤ) :
    isStrictlyPerfect (Spec A) E ↔ ∃ P : CochainComplex (ModuleCat.{u} A) ℤ,
      CochainComplex.bounded (ModuleCat.{u} A) P ∧
        (∀ i : ℤ, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧
          Nonempty (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj P ≅ E) := by
  constructor
  · intro h
    obtain ⟨hqc, hP, hterms⟩ := (isStrictlyPerfect_spec_iff E).mp h
    exact ⟨_, hP, hterms, ⟨tildeΓComplexIso E hqc⟩⟩
  · rintro ⟨P, hP, hterms, ⟨e⟩⟩
    exact (isStrictlyPerfect (Spec A)).prop_of_iso e
      (isStrictlyPerfect_tilde hP (fun i ↦ (hterms i).1) (fun i ↦ (hterms i).2))

end Affine

/-- Every cochain complex of `𝒪_X`-modules on an empty scheme is strictly perfect. -/
theorem isStrictlyPerfect_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (E : CochainComplex X.Modules ℤ) : isStrictlyPerfect X E :=
  (isStrictlyPerfect X).prop_of_isZero <|
    (IsZero.iff_id_eq_zero E).mpr
      (HomologicalComplex.hom_ext _ _ fun i ↦ (isZero_of_isEmpty (E.X i)).eq_of_src _ _)

end

end AlgebraicGeometry.Scheme.Modules
