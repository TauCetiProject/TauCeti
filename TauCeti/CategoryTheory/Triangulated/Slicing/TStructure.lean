/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import TauCeti.CategoryTheory.Triangulated.Slicing.Interval
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

/-!
# The t-structures of a slicing

Let `s` be a slicing of a triangulated category `C` and let `a` be a real number. The interval
subcategories `D^{≤ n} = P((a - n, ∞))` and `D^{≥ n} = P((-∞, a + 1 - n])` form a bounded
t-structure `s.tStructure a`, with `D^{≤ 0} = P((a, ∞))` and `D^{≥ 0} = P((-∞, a + 1])`, whose
heart is `P((a, a + 1])` (Bridgeland, the paragraph after Lemma 3.4, and §5, Proposition 5.3).
Each slice `P(φ)` with `a < φ ≤ a + 1` lies in the heart. There it is closed under extensions,
since it is closed under extensions in distinguished triangles
(`CategoryTheory.Triangulated.TStructure.isClosedUnderExtensions_inverseImage_heart_ι`).

The truncation triangle `τ_{≤ 0} E ⟶ E ⟶ τ_{≥ 1} E ⟶ …` of `s.tStructure a` cuts the phases of
`E` at `a`, and every distinguished triangle doing so is isomorphic to it by an isomorphism which
is the identity of `E`. So the truncation triangles of
`TauCeti.Slicing.extensionProduct_interval_Ioi_Iic` can be chosen functorially in `E`, as Mathlib's
`CategoryTheory.Triangulated.TStructure.truncLE` and
`CategoryTheory.Triangulated.TStructure.truncGE`.

## Main definitions

* `TauCeti.Slicing.tStructure`: the t-structure of a slicing at `a : ℝ`.

## Main results

* `TauCeti.Slicing.tStructure_le`, `TauCeti.Slicing.tStructure_ge`: the aisles and coaisles.
* `TauCeti.Slicing.heart_tStructure`: the heart is `P((a, a + 1])`.
* `TauCeti.Slicing.bounded_tStructure`: the t-structure is bounded.
* `TauCeti.Slicing.tStructure_add_one_le`, `TauCeti.Slicing.tStructure_add_one_ge`: moving `a`
  to `a + 1` moves the aisles and coaisles by one degree; `TauCeti.Slicing.shift_tStructure`
  relates moving `a` to moving the phases of `s`.
* `TauCeti.Slicing.P_le_heart_tStructure`: each slice `P(φ)` with `a < φ ≤ a + 1` lies in the
  heart.
* `TauCeti.Slicing.interval_Ioi_truncLE_obj`, `TauCeti.Slicing.interval_Iic_truncGE_obj`,
  `TauCeti.Slicing.exists_iso_triangleLEGE`: the truncations `τ_{≤ 0}` and `τ_{≥ 1}` of
  `s.tStructure a` have phases above `a` and at most `a`, and every distinguished triangle with
  such vertices around `E` is isomorphic to the truncation triangle of `E`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraph after Lemma 3.4, and §5, Proposition 5.3.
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

/-- The heart of `s.tStructure a` is `P((a, a + 1])` (Bridgeland, the paragraph after
Lemma 3.4). -/
@[simp]
theorem heart_tStructure : (s.tStructure a).heart = s.interval (Ioc a (a + 1)) := by
  ext X
  rw [TStructure.mem_heart_iff, isLE_tStructure_iff, isGE_tStructure_iff, ← Ioi_inter_Iic,
    interval_inter]
  simp

/-- The t-structure `s.tStructure a` is bounded: an object with phases in `[φ⁻, φ⁺]` is `≥ m`
for every integer `m < a + 1 - φ⁺` and `≤ n` for every integer `n > a - φ⁻` (Bridgeland, §5,
Proposition 5.3). -/
theorem bounded_tStructure (E : C) : (s.tStructure a).bounded E := by
  have hE := s.interval_Icc_phiMinus_phiPlus E
  obtain ⟨m, hm⟩ := exists_int_lt (a + 1 - s.phiPlus E)
  obtain ⟨n, hn⟩ := exists_int_gt (a - s.phiMinus E)
  refine (TStructure.bounded_iff _ E).2 ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
  · exact (s.isGE_tStructure_iff a E m).2 (s.interval_mono
      (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 (by linarith [hm]))) E hE)
  · exact (s.isLE_tStructure_iff a E n).2 (s.interval_mono
      (fun x hx ↦ mem_Ioi.2 (by linarith [hx.1, hn])) E hE)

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
theorem shift_tStructure (c : ℝ) : (s.shift c).tStructure a = s.tStructure (a + c) := by
  ext n X <;> simp [sub_add_eq_add_sub, add_right_comm a]

/-- Each slice `P(φ)` with `a < φ ≤ a + 1` lies in the heart `P((a, a + 1])` of
`s.tStructure a`. -/
theorem P_le_heart_tStructure {φ : ℝ} (hφ : φ ∈ Ioc a (a + 1)) :
    s.P φ ≤ (s.tStructure a).heart := by
  rw [heart_tStructure]
  exact s.P_le_interval hφ

/-- The truncation `τ_{≤ 0} E` for `s.tStructure a` has all its phases above `a`. -/
theorem interval_Ioi_truncLE_obj (E : C) :
    s.interval (Ioi a) (((s.tStructure a).truncLE 0).obj E) := by
  simpa using (s.isLE_tStructure_iff a _ 0).1 inferInstance

/-- The truncation `τ_{≥ 1} E` for `s.tStructure a` has all its phases at most `a`. -/
theorem interval_Iic_truncGE_obj (E : C) :
    s.interval (Iic a) (((s.tStructure a).truncGE 1).obj E) := by
  simpa using (s.isGE_tStructure_iff a _ 1).1 inferInstance

/-- A distinguished triangle `E' ⟶ E ⟶ E'' ⟶ E'⟦1⟧` with `E'` in `P((a, ∞))` and `E''` in
`P((-∞, a])` is isomorphic to the truncation triangle `τ_{≤ 0} E ⟶ E ⟶ τ_{≥ 1} E ⟶ …` of
`s.tStructure a`, by an isomorphism which is the identity of `E`. -/
theorem exists_iso_triangleLEGE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : s.interval (Ioi a) T.obj₁) (h₃ : s.interval (Iic a) T.obj₃) :
    ∃ e : T ≅ ((s.tStructure a).triangleLEGE 0 1 (zero_add 1)).obj T.obj₂,
      e.hom.hom₂ = 𝟙 T.obj₂ :=
  (s.tStructure a).triangle_iso_exists hT ((s.tStructure a).triangleLEGE_distinguished 0 1 _ _)
    (Iso.refl _) 0 1 ((s.isLE_tStructure_iff a _ 0).2 (by simpa using h₁))
    ((s.isGE_tStructure_iff a _ 1).2 (by simpa using h₃))
    (by rw [TStructure.triangleLEGE_obj_obj₁]; infer_instance)
    (by rw [TStructure.triangleLEGE_obj_obj₃]; infer_instance)

end TauCeti.Slicing
