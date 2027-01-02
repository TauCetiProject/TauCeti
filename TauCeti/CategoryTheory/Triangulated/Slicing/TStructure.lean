/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.CategoryTheory.Triangulated.Slicing.Interval
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic
public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Triangulated.TStructure.Comparison
import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift

/-!
# The t-structures of a slicing

Let `s` be a slicing of a triangulated category `C` and let `a` be a real number. The interval
subcategories `D^{≤ n} = P((a - n, ∞))` and `D^{≥ n} = P((-∞, a + 1 - n])` form a bounded
t-structure `s.tStructure a`, with `D^{≤ 0} = P((a, ∞))` and `D^{≥ 0} = P((-∞, a + 1])`, whose
heart is `P((a, a + 1])` (Bridgeland, the paragraph after Lemma 3.4; boundedness, at `a = 0`, is
in §5, proof of Proposition 5.3).
Each slice `P(φ)` with `a < φ ≤ a + 1` lies in the heart. There it is closed under extensions,
since it is closed under extensions in distinguished triangles
(`CategoryTheory.Triangulated.TStructure.isClosedUnderExtensions_inverseImage_heart_ι`). The top
slice `P(a + 1)` is also closed under quotients in the heart.

The truncation triangle `τ_{≤ n} E ⟶ E ⟶ τ_{≥ n + 1} E ⟶ …` of `s.tStructure a` cuts the phases
of `E` at `a - n`, and every distinguished triangle doing so is isomorphic to it by an isomorphism
which is the identity of `E`. So the truncation triangles of
`TauCeti.Slicing.extensionProduct_interval_Ioi_Iic` can be chosen functorially in `E`, as Mathlib's
`CategoryTheory.Triangulated.TStructure.truncLE` and
`CategoryTheory.Triangulated.TStructure.truncGE`.

## Main definitions

* `TauCeti.Slicing.tStructure`: the t-structure of a slicing at `a : ℝ`.

## Main results

* `TauCeti.Slicing.tStructure_le`, `TauCeti.Slicing.tStructure_ge`: the aisles and coaisles.
* `TauCeti.Slicing.isZero_homologyZero_obj_of_interval_Iic`,
  `TauCeti.Slicing.isZero_homologyZero_obj_of_interval_Ioi`: the cohomology in degree zero vanishes
  on `P((-∞, a])` and on `P((a + 1, ∞))`.
* `TauCeti.Slicing.heart_tStructure`: the heart is `P((a, a + 1])`.
* `TauCeti.Slicing.isLE_tStructure_iff_lt_phiMinus`,
  `TauCeti.Slicing.isGE_tStructure_iff_phiPlus_le`: the degrees of a nonzero object through its
  phases; `TauCeti.Slicing.bounded_tStructure`: the t-structure is bounded.
* `TauCeti.Slicing.tStructure_add_one_le`, `TauCeti.Slicing.tStructure_add_one_ge`: moving `a`
  to `a + 1` moves the aisles and coaisles by one degree; `TauCeti.Slicing.tStructure_shift`
  relates moving `a` to moving the phases of `s`.
* `TauCeti.Slicing.P_le_heart_tStructure`: each slice `P(φ)` with `a < φ ≤ a + 1` lies in the
  heart; `TauCeti.Slicing.P_le_heart_tStructure_sub_one`: `P(φ)` is the top slice of the heart
  `P((φ - 1, φ])`.
* `TauCeti.Slicing.isClosedUnderQuotients_inverseImage_heart_ι`: the top slice `P(φ)` of the
  heart `P((φ - 1, φ])` is closed under quotients there (Bridgeland, proof of Lemma 5.2).
* `TauCeti.Slicing.interval_Ioi_truncLE_obj`, `TauCeti.Slicing.interval_Iic_truncGE_obj`,
  `TauCeti.Slicing.exists_iso_triangleLEGE`: the truncations `τ_{≤ n}` and `τ_{≥ n + 1}` of
  `s.tStructure a` have phases above `a - n` and at most `a - n`, and every distinguished triangle
  with such vertices around `E` is isomorphic to the truncation triangle of `E`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraph after Lemma 3.4; §5, proof of Proposition 5.3, which shows that
  `P((0, ∞))` gives a bounded t-structure; and §5, proof of Lemma 5.2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `PhaseTruncation.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Foundation/Slicing/`
  (MIT licence), for `Slicing.toTStructure`, `toTStructure_heart_iff` and `toTStructure_bounded`;
  the statements and proofs here are redone on Tau Ceti's interval subcategories.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (s : Slicing C) (a : ℝ)

/-- The t-structure of a slicing `s` at `a : ℝ` (Bridgeland, the paragraph after Lemma 3.4):
`D^{≤ n} = P((a - n, ∞))` and `D^{≥ n} = P((-∞, a + 1 - n])`, so that `D^{≤ 0} = P((a, ∞))` and
`D^{≥ 0} = P((-∞, a + 1])`. -/
def tStructure : TStructure C where
  le n := s.interval (Ioi (a - n))
  ge n := s.interval (Iic (a + 1 - n))
  le_isClosedUnderIsomorphisms _ := inferInstance
  ge_isClosedUnderIsomorphisms _ := inferInstance
  le_shift n k n' h X hX := by
    have e : a - n' - k = a - n := by rw [← h]; push_cast; ring
    rwa [s.interval_shift_iff, preimage_add_const_Ioi, e]
  ge_shift n k n' h X hX := by
    have e : a + 1 - n' - k = a + 1 - n := by rw [← h]; push_cast; ring
    rwa [s.interval_shift_iff, preimage_add_const_Iic, e]
  zero' _ _ f hX hY := s.hom_eq_zero_of_interval (fun x hx y hy ↦ by
    simp only [Int.cast_zero, Int.cast_one, sub_zero, add_sub_cancel_right, mem_Ioi, mem_Iic]
      at hx hy
    exact hy.trans_lt hx) hX hY f
  le_zero_le := s.interval_mono (Ioi_subset_Ioi (by simp))
  ge_one_le := s.interval_mono (Iic_subset_Iic.2 (by simp))
  exists_triangle_zero_one E := by
    obtain ⟨X, Y, f, g, h, hT, hX, hY⟩ :=
      (extensionProduct_iff (s.interval (Ioi a)) (s.interval (Iic a)) E).1
        (by simp [s.extensionProduct_interval_Ioi_Iic a])
    exact ⟨X, Y, by simpa using hX, by simpa using hY, f, g, h, hT⟩

/-- The aisles of `s.tStructure a`: `D^{≤ n} = P((a - n, ∞))`. -/
@[simp]
lemma tStructure_le (n : ℤ) : (s.tStructure a).le n = s.interval (Ioi (a - n)) :=
  (rfl)

/-- The coaisles of `s.tStructure a`: `D^{≥ n} = P((-∞, a + 1 - n])`. -/
@[simp]
lemma tStructure_ge (n : ℤ) : (s.tStructure a).ge n = s.interval (Iic (a + 1 - n)) :=
  (rfl)

/-- An object is `≤ n` for `s.tStructure a` exactly when its phases are above `a - n`. -/
@[simp]
lemma isLE_tStructure_iff (X : C) (n : ℤ) :
    (s.tStructure a).IsLE X n ↔ s.interval (Ioi (a - n)) X := by
  rw [← TStructure.le_iff_isLE, tStructure_le]

/-- An object is `≥ n` for `s.tStructure a` exactly when its phases are at most `a + 1 - n`. -/
@[simp]
lemma isGE_tStructure_iff (X : C) (n : ℤ) :
    (s.tStructure a).IsGE X n ↔ s.interval (Iic (a + 1 - n)) X := by
  rw [← TStructure.ge_iff_isGE, tStructure_ge]

/-- An object with all its phases at most `a` has no cohomology in degree zero for
`s.tStructure a`, whose heart is `P((a, a + 1])`. -/
lemma isZero_homologyZero_obj_of_interval_Iic {E : C} (hE : s.interval (Iic a) E) :
    IsZero ((s.tStructure a).homologyZero.obj E) :=
  have := (s.isGE_tStructure_iff a E 1).2 (by simpa using hE)
  ((s.tStructure a).isZero_homologyZero_shift_obj_of_isGE E 1 0 one_pos).of_iso
    (((s.tStructure a).homologyZero.isoShiftZero ℤ).app E).symm

/-- An object with all its phases above `a + 1` has no cohomology in degree zero for
`s.tStructure a`, whose heart is `P((a, a + 1])`. -/
lemma isZero_homologyZero_obj_of_interval_Ioi {E : C} (hE : s.interval (Ioi (a + 1)) E) :
    IsZero ((s.tStructure a).homologyZero.obj E) :=
  have := (s.isLE_tStructure_iff a E (-1)).2 (by simpa using hE)
  ((s.tStructure a).isZero_homologyZero_shift_obj_of_isLE E (-1) 0 neg_one_lt_zero).of_iso
    (((s.tStructure a).homologyZero.isoShiftZero ℤ).app E).symm

/-- The heart of `s.tStructure a` is `P((a, a + 1])` (Bridgeland, the paragraph after
Lemma 3.4). -/
@[simp]
theorem heart_tStructure : (s.tStructure a).heart = s.interval (Ioc a (a + 1)) := by
  ext X
  simp [TStructure.mem_heart_iff, ← Ioi_inter_Iic]

/-- The objects of the heart of `s.tStructure a` lie in `P((a, a + 1])`. -/
lemma interval_Ioc_obj {a : ℝ} (X : (s.tStructure a).heart.FullSubcategory) :
    s.interval (Ioc a (a + 1)) X.obj := by
  simpa using X.property

/-- A nonzero object is `≤ n` for `s.tStructure a` exactly when `a - n < φ⁻(E)`. -/
theorem isLE_tStructure_iff_lt_phiMinus {E : C} (hE : ¬ IsZero E) (n : ℤ) :
    (s.tStructure a).IsLE E n ↔ a - n < s.phiMinus E := by
  rw [isLE_tStructure_iff, s.interval_iff_of_ordConnected hE, mem_Ioi, mem_Ioi]
  exact and_iff_left_of_imp fun h ↦ h.trans_le (s.phiMinus_le_phiPlus E)

/-- A nonzero object is `≥ n` for `s.tStructure a` exactly when `φ⁺(E) ≤ a + 1 - n`. -/
theorem isGE_tStructure_iff_phiPlus_le {E : C} (hE : ¬ IsZero E) (n : ℤ) :
    (s.tStructure a).IsGE E n ↔ s.phiPlus E ≤ a + 1 - n := by
  rw [isGE_tStructure_iff, s.interval_iff_of_ordConnected hE, mem_Iic, mem_Iic]
  exact and_iff_right_of_imp (s.phiMinus_le_phiPlus E).trans

/-- An object with `a - n < φ⁻(E)` is `≤ n` for `s.tStructure a`, a zero object included. -/
theorem isLE_tStructure_of_lt (E : C) {n : ℤ} (h : a - n < s.phiMinus E) :
    (s.tStructure a).IsLE E n :=
  (s.isLE_tStructure_iff a E n).2 (s.interval_mono
    (fun _ hx ↦ mem_Ioi.2 (h.trans_le (mem_Icc.1 hx).1)) E (s.interval_Icc_phiMinus_phiPlus E))

/-- An object with `φ⁺(E) ≤ a + 1 - n` is `≥ n` for `s.tStructure a`, a zero object included. -/
theorem isGE_tStructure_of_le (E : C) {n : ℤ} (h : s.phiPlus E ≤ a + 1 - n) :
    (s.tStructure a).IsGE E n :=
  (s.isGE_tStructure_iff a E n).2 (s.interval_mono
    (fun _ hx ↦ mem_Iic.2 ((mem_Icc.1 hx).2.trans h)) E (s.interval_Icc_phiMinus_phiPlus E))

/-- Every object is bounded for `s.tStructure a` (Bridgeland, §5, proof of Proposition 5.3, at
`a = 0`). -/
@[simp]
theorem bounded_tStructure (E : C) : (s.tStructure a).bounded E := by
  obtain ⟨m, hm⟩ := exists_int_lt (a + 1 - s.phiPlus E)
  obtain ⟨n, hn⟩ := exists_int_gt (a - s.phiMinus E)
  exact (TStructure.mem_bounded_iff _ E).2 ⟨⟨m, s.isGE_tStructure_of_le a E (by linarith)⟩,
    ⟨n, s.isLE_tStructure_of_lt a E (by linarith)⟩⟩

/-- Moving `a` by an integer `k` moves the aisles of `s.tStructure a` by `k` degrees. -/
theorem tStructure_add_intCast_le (k n : ℤ) :
    (s.tStructure (a + k)).le n = (s.tStructure a).le (n - k) := by
  simp [sub_sub_eq_add_sub]

/-- Moving `a` by an integer `k` moves the coaisles of `s.tStructure a` by `k` degrees. -/
theorem tStructure_add_intCast_ge (k n : ℤ) :
    (s.tStructure (a + k)).ge n = (s.tStructure a).ge (n - k) := by
  simp [sub_sub_eq_add_sub, add_right_comm a]

/-- `(s.tStructure (a + 1)).le n = (s.tStructure a).le (n - 1)`. -/
theorem tStructure_add_one_le (n : ℤ) :
    (s.tStructure (a + 1)).le n = (s.tStructure a).le (n - 1) :=
  mod_cast s.tStructure_add_intCast_le a 1 n

/-- `(s.tStructure (a + 1)).ge n = (s.tStructure a).ge (n - 1)`. -/
theorem tStructure_add_one_ge (n : ℤ) :
    (s.tStructure (a + 1)).ge n = (s.tStructure a).ge (n - 1) :=
  mod_cast s.tStructure_add_intCast_ge a 1 n

/-- The t-structure at `a` of the slicing `s.shift c`, whose slices are those of `s` with phases
decreased by `c`, is the t-structure of `s` at `a + c`. -/
@[simp]
theorem tStructure_shift (c : ℝ) : (s.shift c).tStructure a = s.tStructure (a + c) := by
  ext n X <;> simp [sub_add_eq_add_sub, add_right_comm a]

/-- Each slice `P(φ)` with `a < φ ≤ a + 1` lies in the heart `P((a, a + 1])` of
`s.tStructure a`. -/
theorem P_le_heart_tStructure {φ : ℝ} (hφ : φ ∈ Ioc a (a + 1)) :
    s.P φ ≤ (s.tStructure a).heart := by
  rw [heart_tStructure]
  exact s.P_le_interval hφ

/-- The slice `P(φ)` lies in the heart `P((φ - 1, φ])` of `s.tStructure (φ - 1)`, as its top
slice. -/
theorem P_le_heart_tStructure_sub_one (φ : ℝ) : s.P φ ≤ (s.tStructure (φ - 1)).heart :=
  s.P_le_heart_tStructure (φ - 1) (mem_Ioc.2 ⟨sub_one_lt φ, (sub_add_cancel φ 1).ge⟩)

/-- The top slice `P(φ)` of the heart `P((φ - 1, φ])` of `s.tStructure (φ - 1)` is closed under
quotients there (Bridgeland, proof of Lemma 5.2): an object of the heart which is a quotient of an
object of `P(φ)` lies in `P(φ)`. -/
instance isClosedUnderQuotients_inverseImage_heart_ι (φ : ℝ) :
    ((s.P φ).inverseImage (s.tStructure (φ - 1)).heart.ι).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    let := (s.tStructure (φ - 1)).hasHeartFullSubcategory
    -- The short exact sequence `0 ⟶ ker f ⟶ X ⟶ Y ⟶ 0` of the heart is a distinguished triangle.
    obtain ⟨δ, hT⟩ := (s.tStructure (φ - 1)).exists_distTriang_of_shortExact
      (TauCeti.kernelSequence_shortExact f)
    have hK : s.interval (Ioc (φ - 1) φ) (kernel f).obj := by simpa using (kernel f).property
    have hY : s.interval (Ioc (φ - 1) φ) Y.obj := by simpa using Y.property
    refine ((s.P φ).prop_inverseImage_iff _ _).2 ?_
    -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition, so
    -- the vertices of `hT` are `(kernel f).obj`, `X.obj` and `Y.obj`.
    exact s.P_obj₃_of_distTriang _ hT
      (s.interval_mono (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self) _ hK)
      (s.P_le_interval self_mem_Ici _ (((s.P φ).prop_inverseImage_iff _ _).1 hX))
      (s.interval_mono Ioc_subset_Iic_self _ hY)

/-- The truncation `τ_{≤ n} E` for `s.tStructure a` has all its phases above `a - n`. -/
theorem interval_Ioi_truncLE_obj (n : ℤ) (E : C) :
    s.interval (Ioi (a - n)) (((s.tStructure a).truncLE n).obj E) :=
  (s.isLE_tStructure_iff a _ n).1 inferInstance

/-- The truncation `τ_{≥ n} E` for `s.tStructure a` has all its phases at most `a + 1 - n`. -/
theorem interval_Iic_truncGE_obj (n : ℤ) (E : C) :
    s.interval (Iic (a + 1 - n)) (((s.tStructure a).truncGE n).obj E) :=
  (s.isGE_tStructure_iff a _ n).1 inferInstance

/-- A distinguished triangle `E' ⟶ E ⟶ E'' ⟶ E'⟦1⟧` with `E'` in `P((a - n, ∞))` and `E''` in
`P((-∞, a - n])` is isomorphic to the truncation triangle `τ_{≤ n} E ⟶ E ⟶ τ_{≥ n + 1} E ⟶ …` of
`s.tStructure a`, by an isomorphism which is the identity of `E`. -/
theorem exists_iso_triangleLEGE (n : ℤ) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : s.interval (Ioi (a - n)) T.obj₁) (h₃ : s.interval (Iic (a - n)) T.obj₃) :
    ∃ e : T ≅ ((s.tStructure a).triangleLEGE n (n + 1) rfl).obj T.obj₂, e.hom.hom₂ = 𝟙 T.obj₂ :=
  have := (s.isLE_tStructure_iff a _ n).2 h₁
  have := (s.isGE_tStructure_iff a _ (n + 1)).2 (by simpa using h₃)
  (s.tStructure a).exists_iso_triangleLEGE T hT n (n + 1) rfl

end TauCeti.Slicing
