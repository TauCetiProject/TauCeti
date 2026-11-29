/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Bounded
public import TauCeti.AlgebraicGeometry.VectorBundle.Retract
import TauCeti.AlgebraicGeometry.Modules.Dual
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
* `isStrictlyPerfect_iff`, `isStrictlyPerfect_iff_exists_isStrictlyGE_isStrictlyLE`,
  `isStrictlyPerfect_iff_exists_bounds`, and `isStrictlyPerfect_iff_retract_free`: equivalent
  characterizations, including the Thomason–Trobaugh local summand formulation;
* `isStrictlyPerfect_of_isZero`, `isStrictlyPerfect_zero`, `isStrictlyPerfect_single`,
  `isStrictlyPerfect_single_iff`, `isStrictlyPerfect_double`, `isStrictlyPerfect_of_iso`,
  `isStrictlyPerfect_of_retract`, `isStrictlyPerfect_shift`, `isStrictlyPerfect_shift_iff`,
  `isStrictlyPerfect_mappingCone`, `isStrictlyPerfect_stupidTrunc_embeddingUpIntLE`: closure under
  basic homological operations (Stacks Tag 08C5);
* `isStrictlyPerfect_restrict`, `isStrictlyPerfect_pullback`, and `isStrictlyPerfect_tensorObj`:
  closure under restriction along open immersions, degreewise pullback along arbitrary scheme
  morphisms, and total tensor product of complexes (Stacks Tags 09J2 and 09U6; TT90 2.5.1);
* `isStrictlyPerfect_tilde`: over an affine scheme `Spec A`, the termwise tilde of a bounded
  complex of finitely generated projective `A`-modules is strictly perfect;
* `isKFlat_of_isStrictlyPerfect`: every strictly perfect complex is K-flat (combining
  `isRightAdjoint_tensorLeft_of_isLocallyFree` with `CochainComplex.isKFlat_of_bounded_flat`);
* `isStrictlyPerfect_of_isEmpty`: every complex on an empty scheme is zero, hence strictly perfect.

## References

* [The Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [The Stacks Project, Tag 08C5](https://stacks.math.columbia.edu/tag/08C5)
* [The Stacks Project, Tag 09J2](https://stacks.math.columbia.edu/tag/09J2)
* [The Stacks Project, Tag 09U6](https://stacks.math.columbia.edu/tag/09U6)
* [The Stacks Project, Tag 0BCJ](https://stacks.math.columbia.edu/tag/0BCJ)
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.2 and Section 2.5.1.
-/

public section

open CategoryTheory Limits ZeroObject MonoidalCategory HomologicalComplex AlgebraicGeometry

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

/-- A cochain complex is strictly perfect if and only if it is strictly bounded below and above
and every term is finite locally free. -/
theorem isStrictlyPerfect_iff_exists_isStrictlyGE_isStrictlyLE {X : Scheme.{u}}
    (E : CochainComplex X.Modules ℤ) :
    isStrictlyPerfect X E ↔
      (∃ a b : ℤ, E.IsStrictlyGE a ∧ E.IsStrictlyLE b) ∧
        ∀ i : ℤ, isFiniteLocallyFree X (E.X i) := by
  rw [isStrictlyPerfect_iff, CochainComplex.bounded_iff]

/-- A cochain complex is strictly perfect if and only if there exist integers `a ≤ b` outside
which all terms are zero, and every term is locally free of finite type. -/
theorem isStrictlyPerfect_iff_exists_bounds {X : Scheme.{u}} (E : CochainComplex X.Modules ℤ) :
    isStrictlyPerfect X E ↔
      (∃ a b : ℤ, a ≤ b ∧ ∀ i : ℤ, i < a ∨ b < i → IsZero (E.X i)) ∧
        ∀ i : ℤ, (E.X i).IsLocallyFree ∧ (E.X i).IsFiniteType := by
  rw [isStrictlyPerfect_iff_exists_isStrictlyGE_isStrictlyLE]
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
  refine ⟨(CochainComplex.bounded_iff X.Modules E).mpr
    ⟨0, 0, (E.isStrictlyGE_iff 0).mpr fun i _ ↦ (eval X.Modules (.up ℤ) i).map_isZero hE,
      (E.isStrictlyLE_iff 0).mpr fun i _ ↦ (eval X.Modules (.up ℤ) i).map_isZero hE⟩, fun i ↦ ?_⟩
  exact (isFiniteLocallyFree X).prop_of_isZero ((eval X.Modules (.up ℤ) i).map_isZero hE)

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

/-- Every shift of a strictly perfect complex is strictly perfect (Stacks Tag 08C5). -/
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
    isStrictlyPerfect X (CochainComplex.mappingCone f) := by
  refine ⟨CochainComplex.bounded_mappingCone f hE.1 hF.1, fun i ↦ ?_⟩
  have he : (CochainComplex.mappingCone f).X i ≅ E.X (i + 1) ⊞ F.X i :=
    homotopyCofiber.XIsoBiprod f i (i + 1) rfl
  have hprod : isFiniteLocallyFree X (E.X (i + 1) ⨯ F.X i) :=
    (isFiniteLocallyFree X).prop_prod (E.X (i + 1)) (F.X i) (hE.2 (i + 1)) (hF.2 i)
  exact (isFiniteLocallyFree X).prop_of_iso (he ≪≫ biprod.isoProd _ _).symm hprod

/-- The brutal truncation of a strictly perfect complex in degrees `≤ n` is strictly perfect. -/
theorem isStrictlyPerfect_stupidTrunc_embeddingUpIntLE {E : CochainComplex X.Modules ℤ}
    (hE : isStrictlyPerfect X E) (n : ℤ) :
    isStrictlyPerfect X (E.stupidTrunc (ComplexShape.embeddingUpIntLE n)) := by
  refine ⟨CochainComplex.bounded_stupidTrunc_embeddingUpIntLE hE.1 n, fun i ↦ ?_⟩
  by_cases hi : i ≤ n
  · exact (isFiniteLocallyFree X).prop_of_iso
      (E.stupidTruncXIso (ComplexShape.embeddingUpIntLE n) (i := (n - i).natAbs) (i' := i)
        (by simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hi)])).symm (hE.2 i)
  · exact (isFiniteLocallyFree X).prop_of_isZero
      (E.isZero_stupidTrunc_embeddingUpIntLE_X n (not_le.mp hi))

end Closure

section Functoriality

/-- Degreewise pullback along an arbitrary morphism of schemes preserves strict perfectness
(Stacks Tag 09U6, TT90 2.5.1). -/
theorem isStrictlyPerfect_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E : CochainComplex X.Modules ℤ} (hE : isStrictlyPerfect X E) :
    isStrictlyPerfect Y (((pullback f).mapHomologicalComplex (.up ℤ)).obj E) :=
  ⟨(pullback f).bounded_mapHomologicalComplex hE.1, fun i ↦ isFiniteLocallyFree_pullback f (hE.2 i)⟩

/-- Restriction along an open immersion preserves strict perfectness. -/
theorem isStrictlyPerfect_restrict {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {E : CochainComplex X.Modules ℤ} (hE : isStrictlyPerfect X E) :
    isStrictlyPerfect U (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj E) :=
  isStrictlyPerfect_of_iso
    ((NatIso.mapHomologicalComplex (restrictFunctorIsoPullback j) (.up ℤ)).symm.app E)
    (isStrictlyPerfect_pullback j hE)

/-- Over an affine scheme `Spec A`, the termwise tilde of a bounded complex of finitely generated
projective `A`-modules is strictly perfect. -/
theorem isStrictlyPerfect_tilde {A : CommRingCat.{u}}
    {P : CochainComplex (ModuleCat.{u} A) ℤ} (hP : CochainComplex.bounded (ModuleCat.{u} A) P)
    (hfin : ∀ i : ℤ, Module.Finite A (P.X i)) (hproj : ∀ i : ℤ, Module.Projective A (P.X i)) :
    isStrictlyPerfect (Spec A) (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj P) :=
  ⟨(tilde.functor A).bounded_mapHomologicalComplex hP,
    fun i ↦ (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff (P.X i)).mpr
      ⟨hfin i, hproj i⟩⟩

end Functoriality

section TensorAndKFlat

/-- The total tensor product of two strictly perfect complexes is strictly perfect
(Stacks Tag 09J2, TT90 2.5.1). -/
theorem isStrictlyPerfect_tensorObj {X : Scheme.{u}} {E F : CochainComplex X.Modules ℤ}
    (hE : isStrictlyPerfect X E) (hF : isStrictlyPerfect X F) :
    isStrictlyPerfect X (HomologicalComplex.tensorObj E F) := by
  refine ⟨CochainComplex.bounded_tensorObj hE.1 hF.1, fun n ↦ ?_⟩
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := (CochainComplex.bounded_iff _ E).mp hE.1
  let f : Finset.Icc a₁ b₁ → X.Modules := fun p ↦ E.X p.val ⊗ F.X (n - p.val)
  have : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasBiproductsOfShape (Finset.Icc a₁ b₁) X.Modules := hasBiproductsOfShape_finite X.Modules
  let e : (HomologicalComplex.tensorObj E F).X n ≅ ∏ᶜ f :=
    CochainComplex.tensorObjXIsoCoproduct E F a₁ b₁ n ≪≫ (biproduct.isoCoproduct f).symm ≪≫
      biproduct.isoProduct f
  refine (isFiniteLocallyFree X).prop_of_iso e.symm ?_
  exact (isFiniteLocallyFree X).prop_pi f fun p ↦
    (isFiniteLocallyFree X).prop_tensor (hE.2 p.val) (hF.2 (n - p.val))

/-- Every strictly perfect complex of `𝒪_X`-modules is K-flat: its terms are finite locally free,
hence flat (`isRightAdjoint_tensorLeft_of_isLocallyFree`), and it is bounded. -/
theorem isKFlat_of_isStrictlyPerfect {X : Scheme.{u}} {E : CochainComplex X.Modules ℤ}
    (hE : isStrictlyPerfect X E) : E.IsKFlat := by
  obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff _ E).mp hE.1
  have (i : ℤ) : PreservesFiniteLimits (tensorLeft (E.X i)) := by
    have ⟨_, _⟩ := (isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType (E.X i)).mp (hE.2 i)
    infer_instance
  exact CochainComplex.isKFlat_of_bounded_flat E a b

end TensorAndKFlat

/-- Every cochain complex of `𝒪_X`-modules on an empty scheme is strictly perfect. -/
theorem isStrictlyPerfect_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (E : CochainComplex X.Modules ℤ) : isStrictlyPerfect X E :=
  isStrictlyPerfect_of_isZero <|
    (IsZero.iff_id_eq_zero E).mpr
      (HomologicalComplex.hom_ext _ _ fun i ↦ (isZero_of_isEmpty (E.X i)).eq_of_src _ _)

end

end AlgebraicGeometry.Scheme.Modules
