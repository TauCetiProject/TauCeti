/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.HomologicalFunctor
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Small
public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift

/-!
# `K₀` of a bounded heart

Let `t` be a t-structure on an essentially small triangulated category `C`, with heart `A`. A
short exact sequence of the abelian category `A` is a distinguished triangle of `C`
(`CategoryTheory.Triangulated.TStructure.shortExact_iff_exists_distTriang`), so the inclusion of
the heart induces a homomorphism `TauCeti.AbelianK0 A →+ TauCeti.TriangulatedK0 C`.

When `t` is bounded, this homomorphism is an isomorphism (Bridgeland, *Stability conditions on
triangulated categories*, proof of Proposition 5.3). Its inverse sends the class of an object `E`
to the alternating sum `∑ᵢ (-1)ⁱ [Hⁱ(E)]` of the classes of its heart-valued cohomology objects
`Hⁱ(E) = (t.homologyZero.shift i).obj E`. That sum is additive on distinguished triangles by the
long exact cohomology sequence (`TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang`). It
is a left inverse because an object of the heart has its only cohomology in degree zero, and a right
inverse because the homomorphism sends the alternating sum for a bounded object `E` back to `[E]`:
a bounded object is an iterated extension of shifted objects of the heart, through the truncation
triangles of `t`. That last identity holds for every bounded object, whether or not `t` is bounded.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.heartToTriangulatedK0`: the homomorphism
  `AbelianK0 A →+ TriangulatedK0 C` induced by the inclusion of the heart.
* `CategoryTheory.Triangulated.TStructure.heartK0Equiv`: for a bounded t-structure, the
  isomorphism `AbelianK0 A ≃+ TriangulatedK0 C`.

## Main results

* `CategoryTheory.Triangulated.TStructure.heartToTriangulatedK0_sum_negOnePow`: the homomorphism
  sends the alternating sum of the classes of the cohomology objects of a bounded object to its
  class.
* `CategoryTheory.Triangulated.TStructure.of_eq_sum_homologyZero_shift`: in triangulated `K₀`, the
  class of a bounded object is the alternating sum of the classes of its cohomology objects.
* `CategoryTheory.Triangulated.TStructure.heartK0Equiv_symm_of`: the inverse isomorphism sends the
  class of an object to the alternating sum of the classes of its cohomology objects.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  proof of Proposition 5.3.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated TauCeti

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  [IsTriangulated C] [EssentiallySmall.{w} C]

/-- In triangulated `K₀`, the class of the middle object of a short exact sequence of the heart is
the sum of the classes of its outer objects, as for a distinguished triangle of `C`. -/
lemma triangulatedK0_of_eq_add_of_shortExact {S : ShortComplex t.heart.FullSubcategory}
    (hS : S.ShortExact) :
    TriangulatedK0.of S.X₂.obj = TriangulatedK0.of S.X₁.obj + TriangulatedK0.of S.X₃.obj := by
  let := t.hasHeartFullSubcategory
  obtain ⟨δ, hT⟩ := (t.shortExact_iff_exists_distTriang S).1 hS
  exact TriangulatedK0.of_distTriang hT

/-- The homomorphism from abelian `K₀` of the heart to triangulated `K₀`, induced by the inclusion
of the heart. -/
noncomputable def heartToTriangulatedK0 : AbelianK0 t.heart.FullSubcategory →+ TriangulatedK0 C :=
  AbelianK0.lift ⟨fun X ↦ TriangulatedK0.of X.obj, fun _ ↦ t.triangulatedK0_of_eq_add_of_shortExact⟩

/-- `CategoryTheory.Triangulated.TStructure.heartToTriangulatedK0` is the lift of the
short-exact-additive class `X ↦ [X]` in triangulated `K₀`. -/
lemma heartToTriangulatedK0_def :
    t.heartToTriangulatedK0 =
      AbelianK0.lift
        ⟨fun X ↦ TriangulatedK0.of X.obj, fun _ ↦ t.triangulatedK0_of_eq_add_of_shortExact⟩ :=
  (rfl)

/-- `CategoryTheory.Triangulated.TStructure.heartToTriangulatedK0` sends the class of an
object of the heart to its class in triangulated `K₀`. -/
@[simp]
lemma heartToTriangulatedK0_of (X : t.heart.FullSubcategory) :
    t.heartToTriangulatedK0 (AbelianK0.of X) = TriangulatedK0.of X.obj := by
  rw [heartToTriangulatedK0_def, AbelianK0.lift_of]

omit [IsTriangulated C] [EssentiallySmall.{w} C] in
/-- An object of the heart has the class of its cohomology in degree zero, by
`CategoryTheory.Triangulated.TStructure.heartιCompHomologyZeroIso`. -/
private lemma abelianK0_of_homologyZero_obj [Abelian t.heart.FullSubcategory]
    [EssentiallySmall.{w} t.heart.FullSubcategory] (X : t.heart.FullSubcategory) :
    AbelianK0.of (t.homologyZero.obj X.obj) = AbelianK0.of X := by
  have e := AbelianK0.of_congr (t.heartιCompHomologyZeroIso.app X)
  rwa [Functor.comp_obj, ObjectProperty.ι_obj, Functor.id_obj] at e

/-- For an object `X` which is both `≤ n` and `≥ n`, the inclusion of the heart sends the
alternating class of its cohomology to `[X]`: its only cohomology object is `Hⁿ(X) ≅ X⟦n⟧`, in
degree `n`, and `[X] = (-1)ⁿ [X⟦n⟧]`. -/
private lemma heartToTriangulatedK0_sum_negOnePow_of_isLE_of_isGE (X : C) (n : ℤ) [t.IsLE X n]
    [t.IsGE X n] {s : Finset ℤ} (hs : ∀ m ∉ s, IsZero ((t.homologyZero.shift m).obj X)) :
    t.heartToTriangulatedK0
        (∑ m ∈ s, (m.negOnePow : ℤ) • AbelianK0.of ((t.homologyZero.shift m).obj X)) =
      TriangulatedK0.of X := by
  have hX : t.heart (X⟦n⟧) :=
    (t.mem_heart_iff _).2 ⟨t.isLE_shift X n n 0 (add_zero n), t.isGE_shift X n n 0 (add_zero n)⟩
  have h : AbelianK0.of ((t.homologyZero.shift n).obj X) = AbelianK0.of ⟨X⟦n⟧, hX⟩ := by
    rw [AbelianK0.of_congr ((t.homologyZero.isoShift n).app X).symm, Functor.comp_obj]
    exact t.abelianK0_of_homologyZero_obj ⟨X⟦n⟧, hX⟩
  rw [AbelianK0.sum_negOnePow_of_shift_obj_eq_of_isZero _ X hs (t := {n}) fun m hm ↦
      t.isZero_homologyZero_shift_obj_of_ne X n m (Finset.notMem_singleton.1 hm),
    Finset.sum_singleton, h]
  simp [smul_smul, ← Units.val_mul]

/-- **The alternating class of the cohomology of a bounded object.** For an object `X` with
`t.bounded X`, the inclusion of the heart sends `∑ₙ (-1)ⁿ [Hⁿ(X)]`, summed over any finite set of
degrees outside which the cohomology vanishes, to the class `[X]` in triangulated `K₀`. The
t-structure need not be bounded. -/
theorem heartToTriangulatedK0_sum_negOnePow (X : C) (hX : t.bounded X) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.homologyZero.shift n).obj X)) :
    t.heartToTriangulatedK0
        (∑ n ∈ s, (n.negOnePow : ℤ) • AbelianK0.of ((t.homologyZero.shift n).obj X)) =
      TriangulatedK0.of X := by
  -- Induction on the length `k` of an interval `[a, a + k]` of t-bounds of `X`, splitting off the
  -- top cohomology of `X` by a truncation triangle `A → X → B → A⟦1⟧`.
  obtain ⟨⟨a, hXa⟩, ⟨b, hb⟩⟩ := hX
  obtain ⟨k, hXk⟩ : ∃ k : ℕ, t.IsLE X (a + k) := ⟨(b - a).toNat, t.isLE_of_le X b _ (by omega)⟩
  clear hb
  induction k generalizing X s with
  | zero =>
    have : t.IsLE X a := t.isLE_of_le X (a + (0 : ℕ)) a (by simp)
    exact t.heartToTriangulatedK0_sum_negOnePow_of_isLE_of_isGE X a hs
  | succ k ih =>
    obtain ⟨A, B, hA, hB, f, g, δ, hT⟩ := t.exists_triangle X (a + k) (a + k + 1) rfl
    rw [t.le_iff_isLE] at hA
    rw [t.ge_iff_isGE] at hB
    have hA₁ : t.IsLE (A⟦(1 : ℤ)⟧) (a + k + 1) :=
      have := t.isLE_shift A (a + k) 1 (a + k - 1)
      t.isLE_of_le _ (a + k - 1) _
    have hX₁ : t.IsLE X (a + k + 1) := t.isLE_of_le X (a + (k + 1 : ℕ)) _ (by push_cast; omega)
    have : t.IsLE B (a + k + 1) := t.isLE₂ _ (rot_of_distTriang _ hT) _ hX₁ hA₁
    have hAa : t.IsGE A a := t.isGE₁ _ hT a hXa (t.isGE_of_ge B (a - 1) (a + k + 1))
    obtain ⟨sA, hsA⟩ := t.exists_finset_isZero_homologyZero_shift_obj A ⟨⟨a, hAa⟩, ⟨_, hA⟩⟩
    obtain ⟨sB, hsB⟩ := t.exists_finset_isZero_homologyZero_shift_obj B ⟨⟨_, hB⟩, ⟨_, this⟩⟩
    have hsum := AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang t.homologyZero hT hsA hs hsB
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at hsum
    rw [hsum, map_add, ih A (hXa := hAa) (hs := hsA) (hXk := hA),
      t.heartToTriangulatedK0_sum_negOnePow_of_isLE_of_isGE B (a + k + 1) hsB,
      TriangulatedK0.of_eq_add_of_distTriang hT]

/-- **The class of a bounded object** in triangulated `K₀` is the alternating sum of the classes of
its cohomology objects, summed over any finite set of degrees outside which the cohomology
vanishes. The t-structure need not be bounded. -/
theorem of_eq_sum_homologyZero_shift (X : C) (hX : t.bounded X) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.homologyZero.shift n).obj X)) :
    TriangulatedK0.of X =
      ∑ n ∈ s, (n.negOnePow : ℤ) • TriangulatedK0.of ((t.homologyZero.shift n).obj X).obj := by
  rw [← t.heartToTriangulatedK0_sum_negOnePow X hX hs]
  simp only [map_sum, map_zsmul, heartToTriangulatedK0_of]

variable {t} in
/-- The alternating class of the heart-valued cohomology, as a triangle-additive invariant of a
bounded t-structure. -/
private noncomputable def heartEulerChar (ht : ∀ X, t.bounded X) :
    TriangulatedK0.AdditiveInvariant C (AbelianK0 t.heart.FullSubcategory) where
  obj X := ∑ n ∈ (t.exists_finset_isZero_homologyZero_shift_obj X (ht X)).choose,
    (n.negOnePow : ℤ) • AbelianK0.of ((t.homologyZero.shift n).obj X)
  map_distTriang _ hT := AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang _ hT
    (t.exists_finset_isZero_homologyZero_shift_obj _ (ht _)).choose_spec
    (t.exists_finset_isZero_homologyZero_shift_obj _ (ht _)).choose_spec
    (t.exists_finset_isZero_homologyZero_shift_obj _ (ht _)).choose_spec

/-- The invariant may be computed over any finite set of degrees containing the support of the
cohomology. -/
private lemma heartEulerChar_obj (ht : ∀ X, t.bounded X) (X : C) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.homologyZero.shift n).obj X)) :
    (heartEulerChar ht).obj X =
      ∑ n ∈ s, (n.negOnePow : ℤ) • AbelianK0.of ((t.homologyZero.shift n).obj X) :=
  AbelianK0.sum_negOnePow_of_shift_obj_eq_of_isZero _ X
    (t.exists_finset_isZero_homologyZero_shift_obj X (ht X)).choose_spec hs

/-- The alternating class of the cohomology is a left inverse of the inclusion: an object of the
heart has its only cohomology in degree zero, where it is the object itself. -/
private lemma lift_heartEulerChar_comp_heartToTriangulatedK0 (ht : ∀ X, t.bounded X) :
    (TriangulatedK0.lift (heartEulerChar ht)).comp t.heartToTriangulatedK0 = AddMonoidHom.id _ :=
  AbelianK0.hom_ext fun X ↦ by
    have := ((t.mem_heart_iff X.obj).1 X.property).1
    have := ((t.mem_heart_iff X.obj).1 X.property).2
    rw [AddMonoidHom.comp_apply, heartToTriangulatedK0_of, TriangulatedK0.lift_of,
      heartEulerChar_obj t ht _ (s := {0}) fun n hn ↦
        t.isZero_homologyZero_shift_obj_of_ne X.obj 0 n (Finset.notMem_singleton.1 hn)]
    simpa [AbelianK0.of_congr ((t.homologyZero.isoShiftZero ℤ).app X.obj)] using
      t.abelianK0_of_homologyZero_obj X

/-- The alternating class of the cohomology is a right inverse of the inclusion, by
`CategoryTheory.Triangulated.TStructure.heartToTriangulatedK0_sum_negOnePow`. -/
private lemma heartToTriangulatedK0_comp_lift_heartEulerChar (ht : ∀ X, t.bounded X) :
    t.heartToTriangulatedK0.comp (TriangulatedK0.lift (heartEulerChar ht)) = AddMonoidHom.id _ :=
  TriangulatedK0.hom_ext fun X ↦ by
    have hs := (t.exists_finset_isZero_homologyZero_shift_obj X (ht X)).choose_spec
    rw [AddMonoidHom.comp_apply, TriangulatedK0.lift_of, heartEulerChar_obj t ht X hs,
      t.heartToTriangulatedK0_sum_negOnePow X (ht X) hs, AddMonoidHom.id_apply]

/-- **`K₀` of a bounded heart** (Bridgeland, proof of Proposition 5.3). For a bounded t-structure
`t` on an essentially small triangulated category `C`, the inclusion of the heart induces an
isomorphism from abelian `K₀` of the heart to triangulated `K₀` of `C`. Its inverse sends the class
of an object to the alternating sum of the classes of its cohomology objects
(`CategoryTheory.Triangulated.TStructure.heartK0Equiv_symm_of`). -/
noncomputable def heartK0Equiv (ht : ∀ X, t.bounded X) :
    AbelianK0 t.heart.FullSubcategory ≃+ TriangulatedK0 C where
  toFun := t.heartToTriangulatedK0
  invFun := TriangulatedK0.lift (heartEulerChar ht)
  left_inv := DFunLike.congr_fun (t.lift_heartEulerChar_comp_heartToTriangulatedK0 ht)
  right_inv := DFunLike.congr_fun (t.heartToTriangulatedK0_comp_lift_heartEulerChar ht)
  map_add' := map_add _

/-- The forward map of `CategoryTheory.Triangulated.TStructure.heartK0Equiv` is
`CategoryTheory.Triangulated.TStructure.heartToTriangulatedK0`. -/
@[simp]
lemma heartK0Equiv_apply (ht : ∀ X, t.bounded X) (x : AbelianK0 t.heart.FullSubcategory) :
    t.heartK0Equiv ht x = t.heartToTriangulatedK0 x :=
  (rfl)

/-- The inverse of `CategoryTheory.Triangulated.TStructure.heartK0Equiv` sends the class of an
object of the heart to its class in abelian `K₀` of the heart. -/
@[simp]
lemma heartK0Equiv_symm_of_obj (ht : ∀ X, t.bounded X) (X : t.heart.FullSubcategory) :
    (t.heartK0Equiv ht).symm (TriangulatedK0.of X.obj) = AbelianK0.of X :=
  (t.heartK0Equiv ht).injective (by simp)

/-- The inverse of `CategoryTheory.Triangulated.TStructure.heartK0Equiv` sends the class of an
object to the alternating sum of the classes of its cohomology objects, summed over any finite set
of degrees outside which the cohomology vanishes. -/
theorem heartK0Equiv_symm_of (ht : ∀ X, t.bounded X) (X : C) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.homologyZero.shift n).obj X)) :
    (t.heartK0Equiv ht).symm (TriangulatedK0.of X) =
      ∑ n ∈ s, (n.negOnePow : ℤ) • AbelianK0.of ((t.homologyZero.shift n).obj X) := by
  rw [AddEquiv.symm_apply_eq, heartK0Equiv_apply, t.heartToTriangulatedK0_sum_negOnePow X (ht X) hs]

end CategoryTheory.Triangulated.TStructure
