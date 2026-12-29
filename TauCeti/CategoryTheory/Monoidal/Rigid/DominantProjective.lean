/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Basic.Real.Basic
public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Exact
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
public import TauCeti.CategoryTheory.Preadditive.Projective.FiniteProducts

/-!
# Dominant tensor functors preserve projective objects

This file develops the projectivity-defect argument in EGNO, Theorem 6.1.16.  A positive
multiplicative character on the native exact Grothendieck ring supplies the dimension.  The
defect is then the sum of the dimensions of the nonprojective terms in an actual finite
Krull--Schmidt decomposition.

The minimum-ratio argument is stated independently of a matrix norm: applying its lower bound
to the tensor square of a minimizing source projective gives `r ≤ r²`; the strict inequality
`0 ≤ r < 1` forces `r = 0`.  The categorical lemmas below also record the two splitting steps
used in the proof: lifting a projective-injective subquotient, and propagating one nonzero
projective image to every projective by the dual evaluation pairing.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, Theorem 6.1.16.
* Ibid., Propositions 4.2.12, 4.5.4 and 6.1.3.

Author: jcguu95@gmail.com; aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

universe w v u

namespace TauCeti.DominantProjective

section Dimension

variable {D : Type u} [Category.{v} D] [Abelian D]
  [HasFiniteBiproducts D] [MonoidalCategory D]

/-- A positive dimension character on the native exact Grothendieck ring.

For a finite tensor category this is ordinary Frobenius--Perron dimension.  Keeping the ring
homomorphism as data exposes exact-sequence additivity and multiplicativity without imposing a
semisimplicity hypothesis. -/
structure PositiveExactDimension where
  /-- Dimension of an object. -/
  obj : D → ℝ
  /-- Dimension is invariant under isomorphism. -/
  obj_iso {X Y : D} (e : X ≅ Y) : obj X = obj Y
  /-- The zero object has dimension zero. -/
  obj_zero (X : D) : IsZero X → obj X = 0
  /-- Dimension is additive on short exact sequences.  This is exactly the relation defining the
  induced additive character on native exact `K₀`. -/
  obj_shortExact {S : ShortComplex D} (hS : S.ShortExact) :
    obj S.X₂ = obj S.X₁ + obj S.X₃
  /-- Dimension is additive on finite biproducts. -/
  obj_biproduct {ι : Type} [Fintype ι] (X : ι → D) [HasBiproduct X] :
    obj (⨁ X) = ∑ i, obj (X i)
  /-- Dimension is multiplicative under tensor product. -/
  obj_tensor (X Y : D) : obj (X ⊗ Y) = obj X * obj Y
  /-- Every nonzero object has strictly positive dimension. -/
  positive_of_not_isZero (X : D) : ¬ IsZero X → 0 < obj X

namespace PositiveExactDimension

/-- Build the dimension character from a homomorphism out of the native exact Grothendieck group
of an abelian category. Multiplicativity and positivity are precisely the extra properties not
contained in the additive universal property of `ExactK0`. -/
noncomputable def ofExactK0 [EssentiallySmall.{w} D]
    (φ : ExactK0 (ExactStructure.abelian D) →+ ℝ)
    (map_tensor : ∀ X Y : D,
      φ (ExactK0.of (X ⊗ Y)) = φ (ExactK0.of X) * φ (ExactK0.of Y))
    (positive : ∀ X : D, ¬ IsZero X → 0 < φ (ExactK0.of X)) :
    PositiveExactDimension (D := D) where
  obj X := φ (ExactK0.of X)
  obj_iso e := congrArg φ (ExactK0.of_congr e)
  obj_zero _ hX := by rw [ExactK0.of_eq_zero_of_isZero hX, map_zero]
  obj_shortExact hS := by
    rw [← map_add, ← ExactK0.of_conflation
      ((ExactStructure.abelian_conflation _).mpr hS)]
  obj_biproduct X := by
    intro
    rw [← map_sum, ← ExactK0.of_biproduct]
  obj_tensor := map_tensor
  positive_of_not_isZero := positive

/-- Build the dimension directly from a positive character of the native exact Grothendieck
ring.  Multiplicativity is inherited from `ExactK0.of_mul_of`, so no separate tensor equation is
required from the caller. -/
noncomputable def ofExactK0Ring [MonoidalPreadditive D] [EssentiallySmall.{w} D]
    [(ExactStructure.abelian D).IsMonoidal]
    (φ : ExactK0 (ExactStructure.abelian D) →+* ℝ)
    (positive : ∀ X : D, ¬ IsZero X → 0 < φ (ExactK0.of X)) :
    PositiveExactDimension (D := D) :=
  ofExactK0 φ.toAddMonoidHom (fun X Y ↦
    (congrArg φ (ExactK0.of_mul_of X Y).symm).trans (φ.map_mul _ _)) positive

omit [HasFiniteBiproducts D] in
/-- Dimension is invariant under isomorphism. -/
theorem obj_iso_apply (d : PositiveExactDimension (D := D)) {X Y : D} (e : X ≅ Y) :
    d.obj X = d.obj Y :=
  d.obj_iso e

omit [HasFiniteBiproducts D] in
/-- A zero object has dimension zero. -/
@[simp]
theorem obj_eq_zero_of_isZero (d : PositiveExactDimension (D := D)) {X : D} (hX : IsZero X) :
    d.obj X = 0 :=
  d.obj_zero X hX

omit [HasFiniteBiproducts D] in
/-- Dimension is nonnegative on every object. -/
theorem obj_nonneg (d : PositiveExactDimension (D := D)) (X : D) : 0 ≤ d.obj X := by
  by_cases hX : IsZero X
  · rw [d.obj_eq_zero_of_isZero hX]
  · exact (d.positive_of_not_isZero X hX).le

omit [HasFiniteBiproducts D] in
/-- Dimension vanishes exactly on zero objects. -/
theorem obj_eq_zero_iff (d : PositiveExactDimension (D := D)) (X : D) :
    d.obj X = 0 ↔ IsZero X := by
  constructor
  · intro h
    by_contra hX
    exact (d.positive_of_not_isZero X hX).ne' h
  · exact d.obj_eq_zero_of_isZero

end PositiveExactDimension

end Dimension

section Defect

variable {D : Type u} [Category.{v} D] [Abelian D]
  [HasFiniteBiproducts D] [MonoidalCategory D]

/-- The projective-object predicate, kept out of typeclass position when used as a decidable
condition in the defect sum. -/
structure IsProjectiveObject (X : D) : Prop where
  projective : Projective X

/-- An actual finite Krull--Schmidt decomposition of an object. -/
structure Decomposition (X : D) where
  /-- Number of indecomposable summands. -/
  n : ℕ
  /-- The summands. -/
  summand : Fin n → D
  /-- Each summand has local endomorphism ring. -/
  isLocalEnd (i : Fin n) : IsLocalRing (End (summand i))
  /-- Identification of the object with the displayed biproduct. -/
  iso : X ≅ ⨁ summand

/-- Transport a displayed decomposition backwards along an object isomorphism. -/
def Decomposition.ofIso {X Y : D} (K : Decomposition X) (e : Y ≅ X) : Decomposition Y where
  n := K.n
  summand := K.summand
  isLocalEnd := K.isLocalEnd
  iso := e ≪≫ K.iso

/-- Contribution of one indecomposable summand to the projectivity defect. -/
noncomputable def defectTerm (d : PositiveExactDimension (D := D)) (X : D) : ℝ := by
  classical
  exact if IsProjectiveObject X then 0 else d.obj X

omit [HasFiniteBiproducts D] in
@[simp]
theorem defectTerm_eq_zero_of_projective (d : PositiveExactDimension (D := D)) {X : D}
    (h : IsProjectiveObject X) : defectTerm d X = 0 := by
  classical
  unfold defectTerm
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

omit [HasFiniteBiproducts D] in
theorem defectTerm_eq_obj_of_not_projective (d : PositiveExactDimension (D := D)) {X : D}
    (h : ¬ IsProjectiveObject X) : defectTerm d X = d.obj X := by
  classical
  unfold defectTerm
  exact ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-- The projectivity defect attached to a displayed decomposition: only nonprojective summands
contribute. -/
noncomputable def defect (d : PositiveExactDimension (D := D)) {X : D}
    (K : Decomposition X) : ℝ := by
  exact ∑ i, defectTerm d (K.summand i)

/-- The displayed defect is nonnegative. -/
theorem defect_nonneg (d : PositiveExactDimension (D := D)) {X : D} (K : Decomposition X) :
    0 ≤ defect d K := by
  classical
  rw [defect]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases h : IsProjectiveObject (K.summand i)
  · rw [defectTerm_eq_zero_of_projective d h]
  · rw [defectTerm_eq_obj_of_not_projective d h]
    exact d.obj_nonneg _

/-- The defect is independent of the chosen finite Krull--Schmidt decomposition. -/
theorem defect_eq_of_decomposition (d : PositiveExactDimension (D := D)) {X : D}
    (K L : Decomposition X) : defect d K = defect d L := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    K.summand L.summand K.isLocalEnd L.isLocalEnd (K.iso.symm ≪≫ L.iso)
  unfold defect
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  obtain ⟨e⟩ := hσ i
  have hp : IsProjectiveObject (K.summand i) ↔ IsProjectiveObject (L.summand (σ i)) :=
    ⟨fun h ↦ ⟨(Projective.iso_iff e).mp h.projective⟩,
      fun h ↦ ⟨(Projective.iso_iff e).mpr h.projective⟩⟩
  by_cases h : IsProjectiveObject (K.summand i)
  · rw [defectTerm_eq_zero_of_projective d h,
      defectTerm_eq_zero_of_projective d (hp.mp h)]
  · have h' : ¬ IsProjectiveObject (L.summand (σ i)) := fun h' ↦ h (hp.mpr h')
    rw [defectTerm_eq_obj_of_not_projective d h,
      defectTerm_eq_obj_of_not_projective d h']
    exact d.obj_iso e

/-- The displayed defect vanishes exactly when the represented object is projective. -/
theorem defect_eq_zero_iff_projective (d : PositiveExactDimension (D := D)) {X : D}
    (K : Decomposition X) : defect d K = 0 ↔ Projective X := by
  classical
  constructor
  · intro h
    have hterm (i : Fin K.n) :
        defectTerm d (K.summand i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun j ↦ defectTerm d (K.summand j)) (fun j _ ↦ by
        by_cases hj : IsProjectiveObject (K.summand j)
        · rw [defectTerm_eq_zero_of_projective d hj]
        · rw [defectTerm_eq_obj_of_not_projective d hj]
          exact d.obj_nonneg _)).mp (by simpa only [defect] using h)
        i (Finset.mem_univ i)
    have hsummand (i : Fin K.n) : Projective (K.summand i) := by
      by_cases hi : IsProjectiveObject (K.summand i)
      · exact hi.projective
      · have hi0 := hterm i
        rw [defectTerm_eq_obj_of_not_projective d hi] at hi0
        exact ((d.obj_eq_zero_iff (K.summand i)).mp hi0).projective
    have hsum : Projective (⨁ K.summand) := by
      constructor
      intro A B f e he
      exact ⟨biproduct.desc fun i ↦
        @Projective.factorThru _ _ _ _ _ (hsummand i)
          (biproduct.ι K.summand i ≫ f) e he, by cat_disch⟩
    exact Projective.of_iso K.iso.symm hsum
  · intro hX
    have hsum : Projective (⨁ K.summand) := Projective.of_iso K.iso hX
    have hsummand (i : Fin K.n) : Projective (K.summand i) :=
      (biproduct.bicone K.summand).retract i |>.projective (p := hsum)
    rw [defect]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi : IsProjectiveObject (K.summand i) := ⟨hsummand i⟩
      exact defectTerm_eq_zero_of_projective d hi

/-- The defect is bounded above by the dimension of the represented object. -/
theorem defect_le_obj (d : PositiveExactDimension (D := D)) {X : D} (K : Decomposition X) :
    defect d K ≤ d.obj X := by
  classical
  calc
    defect d K ≤ ∑ i, d.obj (K.summand i) := by
      rw [defect]
      exact Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : IsProjectiveObject (K.summand i)
        · rw [defectTerm_eq_zero_of_projective d hi]
          exact d.obj_nonneg _
        · rw [defectTerm_eq_obj_of_not_projective d hi]
    _ = d.obj (⨁ K.summand) := (d.obj_biproduct (ι := Fin K.n) K.summand).symm
    _ = d.obj X := (d.obj_iso K.iso).symm

/-- A displayed nonzero projective summand makes the defect bound strict. -/
theorem defect_lt_obj_of_projective_summand (d : PositiveExactDimension (D := D)) {X : D}
    (K : Decomposition X) (i : Fin K.n) (hi : IsProjectiveObject (K.summand i))
    (hne : ¬ IsZero (K.summand i)) : defect d K < d.obj X := by
  classical
  calc
    defect d K = ∑ j, defectTerm d (K.summand j) := rfl
    _ < ∑ j, d.obj (K.summand j) := Finset.sum_lt_sum (fun j _ ↦ by
        by_cases hj : IsProjectiveObject (K.summand j)
        · rw [defectTerm_eq_zero_of_projective d hj]
          exact d.obj_nonneg _
        · rw [defectTerm_eq_obj_of_not_projective d hj])
      ⟨i, Finset.mem_univ i, by
        rw [defectTerm_eq_zero_of_projective d hi]
        exact d.positive_of_not_isZero _ hne⟩
    _ = d.obj (⨁ K.summand) := (d.obj_biproduct (ι := Fin K.n) K.summand).symm
    _ = d.obj X := (d.obj_iso K.iso).symm

/-- A nonzero projective retract forces strict projectivity defect.  Krull--Schmidt uniqueness
identifies the retract with a nonempty biproduct of distinct displayed summands, so any selected
summand is itself a nonzero projective object. -/
theorem defect_lt_obj_of_nonzero_projective_retract
    (d : PositiveExactDimension (D := D)) {Q X : D} [Projective Q]
    (hQ : ¬ IsZero Q) (K : Decomposition X) (r : Retract Q X) :
    defect d K < d.obj X := by
  let r' : Retract Q (⨁ K.summand) := r.trans (Retract.ofIso K.iso)
  obtain ⟨n, σ, -, ⟨e⟩⟩ :=
    exists_iso_biproduct_comp_of_retract K.summand K.isLocalEnd r'
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
      exact absurd ((isZero_biproduct_of_isEmpty fun i : Fin n ↦ K.summand (σ i)).of_iso e) hQ
  | inr h =>
      obtain ⟨i⟩ := h
      let s : Retract (K.summand (σ i)) Q :=
        ((biproduct.bicone fun j : Fin n ↦ K.summand (σ j)).retract i).trans
          (Retract.ofIso e.symm)
      have hp : Projective (K.summand (σ i)) := s.projective
      have hlocal : IsLocalRing (End (K.summand (σ i))) := K.isLocalEnd (σ i)
      have hne : ¬ IsZero (K.summand (σ i)) := by
        exact (@indecomposable_of_isLocalRing_end D _ _ _ _ hlocal).1
      exact defect_lt_obj_of_projective_summand d K (σ i) ⟨hp⟩ hne

/-- Defect is submultiplicative once the distributed tensor-product decomposition is displayed.
The bookkeeping equality `hdistribute` only identifies the two actual decompositions; the bound
uses the projective tensor ideal on mixed terms and `defect_le_obj` on the remaining terms. -/
theorem defect_tensor_le [RigidCategory D]
    (d : PositiveExactDimension (D := D)) {X Y : D}
    (K : Decomposition X) (L : Decomposition Y)
    (N : ∀ i : Fin K.n, ∀ j : Fin L.n,
      Decomposition (K.summand i ⊗ L.summand j))
    (M : Decomposition (X ⊗ Y))
    (hdistribute : defect d M = ∑ i, ∑ j, defect d (N i j)) :
    defect d M ≤ defect d K * defect d L := by
  rw [hdistribute]
  calc
    (∑ i, ∑ j, defect d (N i j)) ≤
        ∑ i, ∑ j, defectTerm d (K.summand i) * defectTerm d (L.summand j) := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        by_cases hi : IsProjectiveObject (K.summand i)
        · have hp : Projective (K.summand i ⊗ L.summand j) :=
            @TauCeti.projective_tensorObj_left D _ _ _ _ hi.projective _ _
          rw [(defect_eq_zero_iff_projective d (N i j)).mpr hp,
            defectTerm_eq_zero_of_projective d hi, zero_mul]
        · by_cases hj : IsProjectiveObject (L.summand j)
          · have hp : Projective (K.summand i ⊗ L.summand j) :=
              @TauCeti.projective_tensorObj_right D _ _ _ _ hj.projective _ _
            rw [(defect_eq_zero_iff_projective d (N i j)).mpr hp,
              defectTerm_eq_zero_of_projective d hj, mul_zero]
          · calc
              defect d (N i j) ≤ d.obj (K.summand i ⊗ L.summand j) :=
                defect_le_obj d (N i j)
              _ = d.obj (K.summand i) * d.obj (L.summand j) :=
                d.obj_tensor _ _
              _ = defectTerm d (K.summand i) * defectTerm d (L.summand j) := by
                rw [defectTerm_eq_obj_of_not_projective d hi,
                  defectTerm_eq_obj_of_not_projective d hj]
    _ = (∑ i, defectTerm d (K.summand i)) *
        ∑ j, defectTerm d (L.summand j) := by rw [Finset.sum_mul_sum]
    _ = defect d K * defect d L := rfl

end Defect

section MinimumRatio

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The tensor-square minimum-ratio argument in the projectivity-defect proof. -/
theorem exists_zero_of_minimum_ratio {ι : Type*} [Finite ι] [Nonempty ι]
    (p d : ι → R) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (hbetter : ∃ i, p i < d i)
    (square : ∀ i, (∀ j, (p i / d i) * d j ≤ p j) →
      (p i / d i) * (d i * d i) ≤ p i * p i) :
    ∃ i, p i = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ :=
    Set.exists_min_image (Set.univ : Set ι) (fun j ↦ p j / d j)
      Set.finite_univ Set.univ_nonempty
  have hmin : ∀ j, p i / d i ≤ p j / d j := fun j ↦ hi j (Set.mem_univ _)
  have hmin' : ∀ j, (p i / d i) * d j ≤ p j :=
    fun j ↦ (le_div_iff₀ (hd j)).mp (hmin j)
  obtain ⟨j, hj⟩ := hbetter
  have hr₁ : p i / d i < 1 :=
    (hmin j).trans_lt ((div_lt_iff₀ (hd j)).mpr (by simpa only [one_mul] using hj))
  have hr₀ : 0 ≤ p i / d i := div_nonneg (hp i) (hd i).le
  have hdi : d i ≠ 0 := ne_of_gt (hd i)
  have hs : p i / d i ≤ (p i / d i) * (p i / d i) := by
    have hdiv := (le_div_iff₀ (mul_pos (hd i) (hd i))).2 (square i hmin')
    simpa only [div_mul_div_comm] using hdiv
  have hz : p i / d i = 0 := by
    by_contra hn
    have hpos : 0 < p i / d i := lt_of_le_of_ne hr₀ (Ne.symm hn)
    have hlt : (p i / d i) * (p i / d i) < (p i / d i) * 1 :=
      mul_lt_mul_of_pos_left hr₁ hpos
    exact (not_lt_of_ge hs) (by simpa only [mul_one] using hlt)
  exact ⟨i, (div_eq_zero_iff.mp hz).resolve_right hdi⟩

/-- A lower bound on finitely many generators extends to a finite sum with natural
multiplicities. This is the numerical content of expanding a projective tensor square in a finite
family of indecomposable projectives. -/
theorem weighted_lower_bound {ι : Type} [Fintype ι]
    (r : ℝ) (d p : ι → ℝ) (m : ι → ℕ) (h : ∀ i, r * d i ≤ p i) :
    r * (∑ i, (m i : ℝ) * d i) ≤ ∑ i, (m i : ℝ) * p i := by
  calc
    r * (∑ i, (m i : ℝ) * d i) = ∑ i, (m i : ℝ) * (r * d i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, (m i : ℝ) * p i := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

end MinimumRatio

section Splittings

variable {C : Type u} [Category.{v} C]

/-- A projective-injective subquotient lifted along an epimorphism is an actual retract. -/
def retractOfLiftedProjectiveInjective {P X Z Q : C}
    (e : P ⟶ X) [Epi e] (i : Z ⟶ X) [Mono i] (q : Z ⟶ Q) [Epi q]
    [Projective Q] [Injective Q] : Retract Q P := by
  let j : Q ⟶ X := Projective.factorThru (𝟙 Q) q ≫ i
  haveI : IsSplitMono (Projective.factorThru (𝟙 Q) q) :=
    IsSplitMono.mk' ⟨q, Projective.factorThru_comp _ _⟩
  haveI : Mono j := mono_comp _ _
  let lift : Q ⟶ P := Projective.factorThru j e
  haveI : Mono (lift ≫ e) := by
    change Mono (Projective.factorThru j e ≫ e)
    rw [Projective.factorThru_comp]
    infer_instance
  letI : Mono lift := mono_of_mono lift e
  exact ⟨lift, Injective.factorThru (𝟙 Q) lift, Injective.comp_factorThru _ _⟩

/-- A source projective together with a displayed retraction of a target object from its image. -/
structure ProjectiveRetractWitness
    {D : Type w} [Category.{v} D] (F : C ⥤ D) (Q : D) where
  P : C
  projective : Projective P
  retract : Retract Q (F.obj P)

/-- Corrected dominance (every target object is an actual subquotient of an image), together
with source projective covers and preservation of epimorphisms, realizes any projective-injective
target object as a retract of the image of an actual source projective object. -/
def projectiveRetractOfDominance
    {D : Type w} [Category.{v} D] [Abelian D] [EnoughProjectives C]
    (F : C ⥤ D) [F.PreservesEpimorphisms]
    (dominant : ∀ Y : D, Σ X : C, TauCeti.SubquotientPresentation (F.obj X) Y)
    (Q : D) [Projective Q] [Injective Q] :
    ProjectiveRetractWitness F Q := by
  let W := dominant Q
  let X := W.1
  let S := W.2
  refine ⟨Projective.over X, inferInstance, ?_⟩
  exact retractOfLiftedProjectiveInjective
    (F.map (Projective.π X)) S.Z.arrow S.π

/-- A nonzero projective actor propagates projectivity: every projective `Q` is a retract of
`(Q ⊗ Pᘁ) ⊗ P` through the right-dual evaluation. -/
def retractTensorNonzeroProjective
    [MonoidalCategory C] [RigidCategory C] [HasZeroMorphisms C]
    [HasEqualizers C] [HasImages C] [Simple (𝟙_ C)]
    (P Q : C) (hP : ¬ IsZero P) [Projective Q] : Retract Q ((Q ⊗ Pᘁ) ⊗ P) := by
  haveI : Epi (ε_ P Pᘁ) := epi_of_ne_zero_to_simple (TauCeti.evaluation_ne_zero hP)
  haveI : Epi (Q ◁ ε_ P Pᘁ) := Functor.map_epi (tensorLeft Q) (ε_ P Pᘁ)
  let f : (Q ⊗ Pᘁ) ⊗ P ⟶ Q :=
    (α_ Q Pᘁ P).hom ≫ (Q ◁ ε_ P Pᘁ) ≫ (ρ_ Q).hom
  haveI : Epi f := by
    dsimp [f]
    infer_instance
  exact ⟨Projective.factorThru (𝟙 Q) f, f, Projective.factorThru_comp _ _⟩

end Splittings

section Preservation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [HasZeroMorphisms C] [HasEqualizers C] [HasImages C] [Simple (𝟙_ C)]
variable {D : Type w} [Category.{v} D] [MonoidalCategory D] [RigidCategory D]

/-- Once one nonzero source object has projective image, the dual-evaluation retract propagates
projectivity to the image of every source projective object. -/
theorem preservesProjectiveObjects_of_projective_image (F : C ⥤ D) [F.Monoidal]
    (P : C) (hP : ¬ IsZero P) (hFP : Projective (F.obj P)) :
    F.PreservesProjectiveObjects := by
  constructor
  intro K hK
  let r := @retractTensorNonzeroProjective C _ _ _ _ _ _ _ P K hP hK
  have htensor : Projective (F.obj (K ⊗ Pᘁ) ⊗ F.obj P) :=
    @TauCeti.projective_tensorObj_right D _ _ _ _ hFP _ _
  have himage : Projective (F.obj ((K ⊗ Pᘁ) ⊗ P)) :=
    Projective.of_iso (Functor.Monoidal.μIso F (K ⊗ Pᘁ) P) htensor
  exact (r.map F).projective (p := himage)

/-- The finite-family form of the EGNO minimum-ratio argument. The hypotheses expose the two
categorical estimates separately: the projective-family lower bound on the tensor square and the
defect submultiplicativity upper bound. The defect values themselves come from actual displayed
Krull--Schmidt decompositions. -/
theorem preservesProjectiveObjects_of_finite_family
    [Abelian D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Monoidal] (d : PositiveExactDimension (D := D))
    {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → C)
    (hPprojective : ∀ i, Projective (P i)) (hPnonzero : ∀ i, ¬ IsZero (P i))
    (hFnonzero : ∀ i, ¬ IsZero (F.obj (P i)))
    (K : ∀ i, Decomposition (F.obj (P i)))
    (Ksq : ∀ i, Decomposition (F.obj (P i ⊗ P i)))
    (N : ∀ i, ∀ a b : Fin (K i).n,
      Decomposition ((K i).summand a ⊗ (K i).summand b))
    (distribute : ∀ i,
      defect d ((Ksq i).ofIso (Functor.Monoidal.μIso F (P i) (P i))) =
        ∑ a, ∑ b, defect d (N i a b))
    (hbetter : ∃ i, defect d (K i) < d.obj (F.obj (P i)))
    (multiplicity : ι → ι → ℕ)
    (dimension_square : ∀ i,
      d.obj (F.obj (P i)) * d.obj (F.obj (P i)) =
        ∑ j, (multiplicity i j : ℝ) * d.obj (F.obj (P j)))
    (defect_square : ∀ i, defect d (Ksq i) =
      ∑ j, (multiplicity i j : ℝ) * defect d (K j))
    : F.PreservesProjectiveObjects := by
  have _hPi (i : ι) : Projective (P i) := hPprojective i
  have upper_square (i : ι) :
      defect d (Ksq i) ≤ defect d (K i) * defect d (K i) :=
    defect_tensor_le d (K i) (K i) (N i)
      ((Ksq i).ofIso (Functor.Monoidal.μIso F (P i) (P i))) (distribute i)
  obtain ⟨i, hi⟩ := exists_zero_of_minimum_ratio
    (fun j ↦ defect d (K j)) (fun j ↦ d.obj (F.obj (P j)))
    (fun j ↦ defect_nonneg d (K j))
    (fun j ↦ d.positive_of_not_isZero _ (hFnonzero j)) hbetter
    (fun j hj ↦ by
      have hlower :
          (defect d (K j) / d.obj (F.obj (P j))) *
              (d.obj (F.obj (P j)) * d.obj (F.obj (P j))) ≤ defect d (Ksq j) := by
        rw [dimension_square j, defect_square j]
        exact weighted_lower_bound _ _ _ (multiplicity j) hj
      exact hlower.trans (upper_square j))
  have hFP : Projective (F.obj (P i)) :=
    (defect_eq_zero_iff_projective d (K i)).mp hi
  exact preservesProjectiveObjects_of_projective_image F (P i) (hPnonzero i) hFP

/-- Dominance supplies the strict inequality used by the finite-family minimum-ratio theorem.
The selected projective cover may be included as one member of the finite projective family;
its image contains the chosen nonzero projective-injective target object as an actual retract. -/
theorem preservesProjectiveObjects_of_dominance_finite_family
    [EnoughProjectives C] [Abelian D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Monoidal] [F.PreservesEpimorphisms]
    (dominant : ∀ Y : D, Σ X : C, TauCeti.SubquotientPresentation (F.obj X) Y)
    (Q : D) [Projective Q] [Injective Q] (hQ : ¬ IsZero Q)
    (d : PositiveExactDimension (D := D))
    {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → C)
    (hPprojective : ∀ i, Projective (P i)) (hPnonzero : ∀ i, ¬ IsZero (P i))
    (hFnonzero : ∀ i, ¬ IsZero (F.obj (P i)))
    (K : ∀ i, Decomposition (F.obj (P i)))
    (Ksq : ∀ i, Decomposition (F.obj (P i ⊗ P i)))
    (N : ∀ i, ∀ a b : Fin (K i).n,
      Decomposition ((K i).summand a ⊗ (K i).summand b))
    (distribute : ∀ i,
      defect d ((Ksq i).ofIso (Functor.Monoidal.μIso F (P i) (P i))) =
        ∑ a, ∑ b, defect d (N i a b))
    (witnessIndex : ι)
    (witnessIso : P witnessIndex ≅ (projectiveRetractOfDominance F dominant Q).P)
    (multiplicity : ι → ι → ℕ)
    (dimension_square : ∀ i,
      d.obj (F.obj (P i)) * d.obj (F.obj (P i)) =
        ∑ j, (multiplicity i j : ℝ) * d.obj (F.obj (P j)))
    (defect_square : ∀ i, defect d (Ksq i) =
      ∑ j, (multiplicity i j : ℝ) * defect d (K j)) :
    F.PreservesProjectiveObjects := by
  let W := projectiveRetractOfDominance F dominant Q
  let r : Retract Q (F.obj (P witnessIndex)) :=
    W.retract.trans (Retract.ofIso (F.mapIso witnessIso.symm))
  have hbetter : ∃ i, defect d (K i) < d.obj (F.obj (P i)) :=
    ⟨witnessIndex, defect_lt_obj_of_nonzero_projective_retract d hQ (K witnessIndex) r⟩
  exact preservesProjectiveObjects_of_finite_family F d P hPprojective hPnonzero hFnonzero K Ksq
    N distribute hbetter multiplicity dimension_square defect_square

end Preservation

end TauCeti.DominantProjective
