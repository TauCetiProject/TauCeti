/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Retract
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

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
* `isStrictlyPerfect_of_isZero`, `isStrictlyPerfect_zero`, `isStrictlyPerfect_single`,
  `isStrictlyPerfect_single_iff`, `isStrictlyPerfect_double`, `isStrictlyPerfect_of_iso`,
  `isStrictlyPerfect_of_retract`, `isStrictlyPerfect_shift` and `isStrictlyPerfect_shift_iff`:
  closure under zero, single and two-term complexes, isomorphisms, retracts and shifts;
* `isStrictlyPerfect_mappingCone`: the mapping cone of a morphism of strictly perfect complexes is
  strictly perfect (Stacks Tag 08C5);
* `isStrictlyPerfect_restrict`: closure under restriction along open immersions;
* `isStrictlyPerfect_tilde`: the termwise tilde of a bounded complex of finitely generated
  projective modules is strictly perfect;
* `tildeΓComplexIso`, `isStrictlyPerfect_spec_iff` and `isStrictlyPerfect_spec_iff_exists_tilde`:
  conversely, on `Spec A` a strictly perfect complex is the termwise tilde of its complex of global
  sections, which is a bounded complex of finitely generated projective `A`-modules;
* `isStrictlyPerfect_of_isEmpty`: every complex on an empty scheme is zero, hence strictly perfect.

## References

* [The Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [The Stacks Project, Tag 08C5](https://stacks.math.columbia.edu/tag/08C5)
* [The Stacks Project, Tag 0BCJ](https://stacks.math.columbia.edu/tag/0BCJ)
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.2.

Takes up the definition part of the closed [#43025](https://github.com/TauCetiProject/TauCeti/pull/43025).
Credit to its author chrisflav for the earlier work.
-/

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

/-- Every zero cochain complex is strictly perfect. -/
theorem isStrictlyPerfect_of_isZero {E : CochainComplex X.Modules ℤ} (hE : IsZero E) :
    isStrictlyPerfect X E := by
  have hX (i : ℤ) : IsZero (E.X i) := (eval X.Modules (.up ℤ) i).map_isZero hE
  exact ⟨(CochainComplex.bounded_iff_exists_finset_isZero_X X.Modules E).mpr ⟨∅, fun i _ ↦ hX i⟩,
    fun i ↦ (isFiniteLocallyFree X).prop_of_isZero (hX i)⟩

/-- The zero cochain complex is strictly perfect. -/
@[simp]
theorem isStrictlyPerfect_zero (X : Scheme.{u}) :
    isStrictlyPerfect X (0 : CochainComplex X.Modules ℤ) :=
  isStrictlyPerfect_of_isZero (isZero_zero _)

/-- Strictly perfect complexes contain the zero complex. -/
instance containsZero_isStrictlyPerfect (X : Scheme.{u}) :
    (isStrictlyPerfect X).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isStrictlyPerfect_zero X⟩

/-- Strict perfectness is invariant under isomorphisms of cochain complexes. -/
theorem isStrictlyPerfect_of_iso {E F : CochainComplex X.Modules ℤ} (e : E ≅ F)
    (hE : isStrictlyPerfect X E) : isStrictlyPerfect X F :=
  ⟨(CochainComplex.bounded X.Modules).prop_of_iso e hE.1,
    fun i ↦ (isFiniteLocallyFree X).prop_of_iso ((eval X.Modules (.up ℤ) i).mapIso e) (hE.2 i)⟩

/-- Strictly perfect complexes are closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_isStrictlyPerfect (X : Scheme.{u}) :
    (isStrictlyPerfect X).IsClosedUnderIsomorphisms where
  of_iso e hE := isStrictlyPerfect_of_iso e hE

/-- A retract (direct summand) of a strictly perfect complex is strictly perfect. -/
theorem isStrictlyPerfect_of_retract {E F : CochainComplex X.Modules ℤ} (r : Retract E F)
    (hF : isStrictlyPerfect X F) : isStrictlyPerfect X E :=
  ⟨(CochainComplex.bounded X.Modules).prop_of_retract r hF.1,
    fun i ↦ isFiniteLocallyFree_of_retract (r.map (eval X.Modules (.up ℤ) i)) (hF.2 i)⟩

/-- Strictly perfect complexes are stable under retracts. -/
instance isStableUnderRetracts_isStrictlyPerfect (X : Scheme.{u}) :
    (isStrictlyPerfect X).IsStableUnderRetracts where
  of_retract r hF := isStrictlyPerfect_of_retract r hF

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

/-- Every shift of a strictly perfect complex is strictly perfect. -/
theorem isStrictlyPerfect_shift {E : CochainComplex X.Modules ℤ} (hE : isStrictlyPerfect X E)
    (k : ℤ) : isStrictlyPerfect X (E⟦k⟧) :=
  ⟨(CochainComplex.bounded X.Modules).le_shift k E hE.1,
    fun i ↦ (isFiniteLocallyFree X).prop_of_iso
      (E.shiftFunctorObjXIso k i (i + k) rfl).symm (hE.2 (i + k))⟩

/-- Strictly perfect complexes are stable under integer shifts. -/
instance isStableUnderShift_isStrictlyPerfect (X : Scheme.{u}) :
    (isStrictlyPerfect X).IsStableUnderShift ℤ where
  isStableUnderShiftBy k := ⟨fun _ hE ↦ isStrictlyPerfect_shift hE k⟩

/-- A complex is strictly perfect if and only if its shift by `k` is strictly perfect. -/
@[simp]
theorem isStrictlyPerfect_shift_iff (E : CochainComplex X.Modules ℤ) (k : ℤ) :
    isStrictlyPerfect X (E⟦k⟧) ↔ isStrictlyPerfect X E :=
  (isStrictlyPerfect X).prop_shift_iff_of_isStableUnderShift E k

/-- The mapping cone of a morphism between strictly perfect complexes is strictly perfect
(Stacks Tag 08C5). -/
theorem isStrictlyPerfect_mappingCone {E F : CochainComplex X.Modules ℤ} (f : E ⟶ F)
    (hE : isStrictlyPerfect X E) (hF : isStrictlyPerfect X F) :
    isStrictlyPerfect X (CochainComplex.mappingCone f) :=
  ⟨CochainComplex.bounded_mappingCone f hE.1 hF.1, fun i ↦
    (isFiniteLocallyFree X).prop_of_iso (homotopyCofiber.XIsoBiprod f i (i + 1) rfl).symm
      ((isFiniteLocallyFree X).prop_biprod_of_isClosedUnderBinaryProducts (hE.2 (i + 1)) (hF.2 i))⟩

end Closure

section Functoriality

/-- Restriction along an open immersion preserves strict perfectness. -/
theorem isStrictlyPerfect_restrict {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {E : CochainComplex X.Modules ℤ} (hE : isStrictlyPerfect X E) :
    isStrictlyPerfect U (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj E) :=
  ⟨(restrictFunctor j).bounded_mapHomologicalComplex hE.1,
    fun i ↦ isFiniteLocallyFree_restrict j (hE.2 i)⟩

end Functoriality

section Affine

variable {A : CommRingCat.{u}}

/-- Over an affine scheme `Spec A`, the termwise tilde of a bounded complex of finitely generated
projective `A`-modules is strictly perfect. -/
theorem isStrictlyPerfect_tilde {P : CochainComplex (ModuleCat.{u} A) ℤ}
    (hP : CochainComplex.bounded (ModuleCat.{u} A) P)
    (hfin : ∀ i : ℤ, Module.Finite A (P.X i)) (hproj : ∀ i : ℤ, Module.Projective A (P.X i)) :
    isStrictlyPerfect (Spec A) (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj P) :=
  ⟨(tilde.functor A).bounded_mapHomologicalComplex hP,
    fun i ↦ (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff (P.X i)).mpr
      ⟨hfin i, hproj i⟩⟩

/-- On `Spec A`, the termwise counit `fromTildeΓ` from the tilde of the complex of global sections
of `E` to `E` is an isomorphism of complexes when every term of `E` is quasi-coherent. -/
theorem isIso_mapHomologicalComplex_fromTildeΓNatTrans_app (E : CochainComplex (Spec A).Modules ℤ)
    (hE : ∀ i : ℤ, (E.X i).IsQuasicoherent) :
    IsIso (((fromTildeΓNatTrans (R := A)).mapHomologicalComplex (.up ℤ)).app E) := by
  have (i : ℤ) :
      IsIso ((((fromTildeΓNatTrans (R := A)).mapHomologicalComplex (.up ℤ)).app E).f i) := by
    have := hE i
    rw [NatTrans.mapHomologicalComplex_app_f]
    -- the components of `fromTildeΓNatTrans` are the morphisms `fromTildeΓ`
    exact isIso_fromTildeΓ_of_isQuasicoherent (E.X i)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- On `Spec A`, a complex `E` with quasi-coherent terms is the termwise tilde of its complex of
global sections; in each degree the isomorphism is the counit `fromTildeΓ`. -/
def tildeΓComplexIso (E : CochainComplex (Spec A).Modules ℤ)
    (hE : ∀ i : ℤ, (E.X i).IsQuasicoherent) :
    ((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj
      ((moduleSpecΓFunctor.mapHomologicalComplex (.up ℤ)).obj E) ≅ E :=
  have := isIso_mapHomologicalComplex_fromTildeΓNatTrans_app E hE
  (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).app E ≪≫
    asIso (((fromTildeΓNatTrans (R := A)).mapHomologicalComplex (.up ℤ)).app E) ≪≫
      (Functor.mapHomologicalComplexIdIso _ (.up ℤ)).app E

@[simp]
lemma tildeΓComplexIso_hom_f (E : CochainComplex (Spec A).Modules ℤ)
    (hE : ∀ i : ℤ, (E.X i).IsQuasicoherent) (i : ℤ) :
    (tildeΓComplexIso E hE).hom.f i = fromTildeΓ (E.X i) := by
  simp only [tildeΓComplexIso, Iso.trans_hom, Iso.app_hom, asIso_hom, comp_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplexCompIso_hom_app_f,
    Iso.refl_hom, NatTrans.id_app, Functor.mapHomologicalComplexIdIso_hom_app_f]
  -- The last identity is that of `(𝟭 _).obj (E.X i)`; `simp` does not see it as `𝟙 (E.X i)`.
  exact Category.comp_id (E.X i).fromTildeΓ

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
  isStrictlyPerfect_of_isZero <|
    (IsZero.iff_id_eq_zero E).mpr
      (HomologicalComplex.hom_ext _ _ fun i ↦ (isZero_of_isEmpty (E.X i)).eq_of_src _ _)

end

end AlgebraicGeometry.Scheme.Modules
