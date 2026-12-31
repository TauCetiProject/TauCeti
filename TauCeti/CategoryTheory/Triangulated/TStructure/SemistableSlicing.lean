/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.HNFiltration
public import TauCeti.CategoryTheory.Triangulated.TStructure.Slicing
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The slicing of a bounded heart with Harder–Narasimhan filtrations

Let `t` be a t-structure on a triangulated category `C`, `P` a class of objects of its heart, the
*semistable* objects, and `φ` a function from the heart to `ℝ`, the *phase*, with values in
`(0, 1]` on the nonzero objects of `P`. The *slice* `t.semistableSlice P φ ψ` of phase `ψ : ℝ` is
made of the zero objects and of the objects `X` with a shift `X⟦n⟧` isomorphic to an object of `P`
of phase `ψ + n`. For `ψ ∈ (0, 1]` these are the zero objects and the objects isomorphic to an
object of `P` of phase `ψ`, and the other slices are their shifts.

Suppose that `t` is bounded, that there is no nonzero morphism from an object of `P` to an object of
`P` of smaller phase, and that every object of the heart has a Harder–Narasimhan filtration with
respect to `P` and `φ`. Then the slices form a slicing `t.semistableSlicing ht hφ hHN` of `C`, whose
t-structure at `0` is `t`. The filtration of an object of `C` refines the filtration by its
cohomology objects, whose factors are shifts of objects of the heart, by the Harder–Narasimhan
filtrations of these objects. This is the slicing of the stability condition that Bridgeland's
Proposition 5.3 attaches to a stability function on a bounded heart. It is stated for a class `P`
and a phase `φ`, so that it applies both to stability functions and to weak stability functions.

When every nonzero object of the heart lies in `P` and has phase `1`, the slices are the slices
`t.heart.slice` of the heart (`CategoryTheory.Triangulated.TStructure.semistableSlice_eq_slice`),
which are those of the slicing `t.slicing` of the t-structure.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.semistableSlice`: the slices of `C` given by a class of
  objects of the heart and their phases.
* `CategoryTheory.Triangulated.TStructure.semistableSlicing`: the slicing of a bounded heart with
  Harder–Narasimhan filtrations.

## Main results

* `CategoryTheory.Triangulated.TStructure.semistableSlice_iff_isZero_or_exists_iso`: for
  `ψ ∈ (0, 1]`, the nonzero objects of the slice of phase `ψ` are the nonzero objects isomorphic to
  an object of `P` of phase `ψ`. They are the nonzero objects of `P` of phase `ψ` when `P` is closed
  under isomorphisms and isomorphic nonzero objects of `P` have the same phase
  (`CategoryTheory.Triangulated.TStructure.semistableSlice_iff_of_mem_Ioc`).
* `CategoryTheory.Triangulated.TStructure.exists_hnFiltration_of_heart`: a Harder–Narasimhan
  filtration in an abelian category `H` which is a heart of `t` gives one in `C`, whose phases are
  those of its nonzero factors.
* `CategoryTheory.Triangulated.TStructure.exists_abelianHNFiltration`: conversely, a
  Harder–Narasimhan filtration in `C` of an object of `H`, whose factors are objects of `P` with the
  phases of the filtration, gives one in `H` with the same phases.
* `CategoryTheory.Triangulated.TStructure.nonempty_hnFiltration_semistableSlice`: every bounded
  object of `C` has a Harder–Narasimhan filtration with respect to the slices, when every object of
  the heart has one with respect to `P` and `φ`.
* `CategoryTheory.Triangulated.TStructure.tStructure_semistableSlicing`: the t-structure at `0` of
  the slicing is `t`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  proof of Proposition 5.3.
* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry, Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), Lemma 14.4, for weak stability
  functions.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, files `Heart/EquivalenceReverse.lean`, `Heart/HomVanishing.lean` and
  `HarderNarasimhan/Ambient.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/` (MIT licence), for the
  slices `ambientPhasePredicate` given by a weak stability function on a heart, their shift and
  hom-vanishing axioms, and the filtrations `toAmbientNormalizedHN` and
  `ambientHN_exists_of_bounded`; the statements and proofs here are redone for a class `P` and a
  phase `φ`, on Tau Ceti's filtrations.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits ObjectProperty Pretriangulated TauCeti ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

section Slice

variable (P : ObjectProperty t.heart.FullSubcategory) (φ : t.heart.FullSubcategory → ℝ)

/-- The slice of phase `ψ` for a class `P` of objects of the heart of `t` and a phase function `φ`:
the zero objects, and the objects `X` with a shift `X⟦n⟧` isomorphic to an object of `P` of phase
`ψ + n`. When `φ` takes values in `(0, 1]` on the nonzero objects of `P`, the only possible `n` for
a nonzero object `X` is the one with `ψ + n ∈ (0, 1]`. -/
def semistableSlice (ψ : ℝ) : ObjectProperty C := fun X ↦
  IsZero X ∨ ∃ (n : ℤ) (Y : t.heart.FullSubcategory),
    P Y ∧ φ Y = ψ + n ∧ Nonempty (X⟦n⟧ ≅ Y.obj)

/-- An object `X` lies in the slice of phase `ψ` exactly when it is zero or a shift `X⟦n⟧` is
isomorphic to an object of `P` of phase `ψ + n`. -/
lemma semistableSlice_def (ψ : ℝ) (X : C) : t.semistableSlice P φ ψ X ↔
    IsZero X ∨ ∃ (n : ℤ) (Y : t.heart.FullSubcategory),
      P Y ∧ φ Y = ψ + n ∧ Nonempty (X⟦n⟧ ≅ Y.obj) :=
  Iff.rfl

/-- A nonzero object `X` lies in the slice of phase `ψ` exactly when a shift `X⟦n⟧` is isomorphic
to a nonzero object of `P` of phase `ψ + n`. -/
lemma semistableSlice_iff_of_not_isZero (ψ : ℝ) {X : C} (hX : ¬ IsZero X) :
    t.semistableSlice P φ ψ X ↔ ∃ (n : ℤ) (Y : t.heart.FullSubcategory),
      ¬ IsZero Y ∧ P Y ∧ φ Y = ψ + n ∧ Nonempty (X⟦n⟧ ≅ Y.obj) := by
  rw [semistableSlice_def, or_iff_right hX]
  refine exists₂_congr fun n Y ↦ ⟨fun ⟨hY, hn, ⟨e⟩⟩ ↦ ⟨fun h ↦ hX ?_, hY, hn, ⟨e⟩⟩, And.right⟩
  rw [← (shiftFunctor C n).isZero_obj_iff_of_isEquivalence X, e.isZero_iff]
  rwa [← t.heart.ι.isZero_obj_iff, ι_obj] at h

/-- Each slice contains the zero objects. -/
instance (ψ : ℝ) : (t.semistableSlice P φ ψ).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, Or.inl (isZero_zero C)⟩

/-- The slices are closed under isomorphisms. -/
instance (ψ : ℝ) : (t.semistableSlice P φ ψ).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [semistableSlice_def] at h ⊢
    exact h.imp (fun hX ↦ hX.of_iso e.symm) fun ⟨n, Y, hY, hn, ⟨e'⟩⟩ ↦
      ⟨n, Y, hY, hn, ⟨(shiftFunctor C n).mapIso e.symm ≪≫ e'⟩⟩

variable {P φ} in
/-- The slices depend only on the nonzero objects of the class `P` and on their phases. -/
lemma semistableSlice_congr {Q : ObjectProperty t.heart.FullSubcategory}
    {χ : t.heart.FullSubcategory → ℝ} (hP : ∀ X, ¬ IsZero X → (P X ↔ Q X))
    (hφ : ∀ X, ¬ IsZero X → Q X → φ X = χ X) :
    t.semistableSlice P φ = t.semistableSlice Q χ := by
  ext ψ X
  by_cases hX : IsZero X
  · simp [semistableSlice_def, hX]
  rw [t.semistableSlice_iff_of_not_isZero P φ ψ hX, t.semistableSlice_iff_of_not_isZero Q χ ψ hX]
  refine exists₂_congr fun _ Y ↦ and_congr_right fun hY ↦ ?_
  rw [hP Y hY]
  exact and_congr_right fun hY' ↦ by rw [hφ Y hY hY']

variable {P φ} in
/-- When every nonzero object of the heart lies in `P` and has phase `1`, the slices are the slices
`t.heart.slice` of the heart. -/
theorem semistableSlice_eq_slice (hP : ∀ X, ¬ IsZero X → P X) (hφ : ∀ X, ¬ IsZero X → φ X = 1) :
    t.semistableSlice P φ = t.heart.slice := by
  ext ψ X
  by_cases hX : IsZero X
  · simp [semistableSlice_def, slice_def, hX]
  rw [t.semistableSlice_iff_of_not_isZero P φ ψ hX, slice_def, or_iff_right hX]
  constructor
  · rintro ⟨n, Y, hY, -, hn, ⟨e⟩⟩
    rw [hφ Y hY] at hn
    exact ⟨1 - n, by simp [hn], by simpa using t.heart.prop_of_iso e.symm Y.property⟩
  · rintro ⟨n, rfl, h⟩
    have h₀ : ¬ IsZero (⟨X⟦1 - n⟧, h⟩ : t.heart.FullSubcategory) := fun h₀ ↦ hX <| by
      rw [← (shiftFunctor C (1 - n)).isZero_obj_iff_of_isEquivalence X]
      rwa [← t.heart.ι.isZero_obj_iff, ι_obj] at h₀
    exact ⟨1 - n, _, h₀, hP _ h₀, by simp [hφ _ h₀], ⟨Iso.refl _⟩⟩

/-- The shift axiom of a slicing for the slices, for every integer `a`: `X⟦a⟧` lies in the slice of
phase `ψ + a` exactly when `X` lies in the slice of phase `ψ`. -/
@[simp]
lemma semistableSlice_shift_iff (ψ : ℝ) (a : ℤ) (X : C) :
    t.semistableSlice P φ (ψ + a) (X⟦a⟧) ↔ t.semistableSlice P φ ψ X := by
  rw [semistableSlice_def, semistableSlice_def]
  exact or_congr ((shiftFunctor C a).isZero_obj_iff_of_isEquivalence X)
    ((Equiv.addLeft a).exists_congr fun m ↦ exists_congr fun Y ↦ and_congr_right' <|
      and_congr (by simp [add_assoc]) (shiftAdd X a m).symm.isoCongrLeft.nonempty_congr)

/-- The shift axiom of a slicing for the slices: `X⟦1⟧` lies in the slice of phase `ψ + 1` exactly
when `X` lies in the slice of phase `ψ`. -/
@[simp]
lemma semistableSlice_shift_one_iff (ψ : ℝ) (X : C) :
    t.semistableSlice P φ (ψ + 1) (X⟦(1 : ℤ)⟧) ↔ t.semistableSlice P φ ψ X :=
  mod_cast t.semistableSlice_shift_iff P φ ψ 1 X

/-- The shift axiom of a slicing as an equality of properties: the objects `X` such that `X⟦a⟧` lies
in the slice of phase `ψ` are those of the slice of phase `ψ - a`. -/
@[simp]
lemma shift_semistableSlice (ψ : ℝ) (a : ℤ) :
    (t.semistableSlice P φ ψ).shift a = t.semistableSlice P φ (ψ - a) := by
  ext X
  rw [prop_shift_iff, ← t.semistableSlice_shift_iff P φ (ψ - a) a, sub_add_cancel]

variable {P φ}

/-- An object of `P` lies in the slice of its phase. -/
lemma semistableSlice_phase {X : t.heart.FullSubcategory} (hX : P X) :
    t.semistableSlice P φ (φ X) X.obj :=
  Or.inr ⟨0, X, hX, by simp, ⟨shiftZero ℤ X.obj⟩⟩

section Phase

variable (hφ : ∀ X, P X → ¬ IsZero X → φ X ∈ Set.Ioc (0 : ℝ) 1)

include hφ

/-- When `φ` takes values in `(0, 1]` on the nonzero objects of `P`, the slice of a phase
`ψ ∈ (0, 1]` is made of the zero objects and of the objects isomorphic to an object of `P` of phase
`ψ`. -/
lemma semistableSlice_iff_isZero_or_exists_iso {ψ : ℝ} (hψ : ψ ∈ Set.Ioc (0 : ℝ) 1) (X : C) :
    t.semistableSlice P φ ψ X ↔ IsZero X ∨ ∃ Y, P Y ∧ φ Y = ψ ∧ Nonempty (X ≅ Y.obj) := by
  by_cases hX : IsZero X
  · simp [semistableSlice_def, hX]
  rw [or_iff_right hX]
  constructor
  · rw [t.semistableSlice_iff_of_not_isZero P φ ψ hX]
    rintro ⟨n, Y, hY₀, hY, hn, ⟨e⟩⟩
    -- `ψ` and `ψ + n` both lie in `(0, 1]`
    obtain rfl : n = 0 := (existsUnique_add_zsmul_mem_Ioc (zero_lt_one' ℝ) ψ 0).unique
      (by simpa [hn] using hφ _ hY hY₀) (by simpa using hψ)
    exact ⟨Y, hY, by simpa using hn, ⟨(shiftZero ℤ X).symm ≪≫ e⟩⟩
  · rintro ⟨Y, hY, rfl, ⟨e⟩⟩
    exact prop_of_iso _ e.symm (t.semistableSlice_phase hY)

/-- When `φ` takes values in `(0, 1]` on the nonzero objects of `P`, `P` is closed under
isomorphisms and isomorphic nonzero objects of `P` have the same phase, the slice of a phase
`ψ ∈ (0, 1]` is made of the zero objects and of the objects of `P` of phase `ψ`. -/
lemma semistableSlice_iff_of_mem_Ioc [P.IsClosedUnderIsomorphisms]
    (h : ∀ ⦃X Y⦄, (X ≅ Y) → P X → P Y → ¬ IsZero X → φ X = φ Y) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioc (0 : ℝ) 1) (X : C) :
    t.semistableSlice P φ ψ X ↔ IsZero X ∨ ∃ hX : t.heart X, P ⟨X, hX⟩ ∧ φ ⟨X, hX⟩ = ψ := by
  rw [t.semistableSlice_iff_isZero_or_exists_iso hφ hψ]
  refine or_congr_right' fun hX ↦ ⟨?_, fun ⟨_, hP, hψ⟩ ↦ ⟨_, hP, hψ, ⟨Iso.refl _⟩⟩⟩
  rintro ⟨Y, hY, rfl, ⟨e⟩⟩
  let Z : t.heart.FullSubcategory := ⟨X, t.heart.prop_of_iso e.symm Y.property⟩
  let e' : Z ≅ Y := t.heart.isoMk e
  have hZ : P Z := P.prop_of_iso e'.symm hY
  have hZ₀ : ¬ IsZero Z := by rwa [← t.heart.ι.isZero_obj_iff, ι_obj]
  exact ⟨Z.property, hZ, h e' hZ hY hZ₀⟩

/-- When `φ` takes values in `(0, 1]` on the nonzero objects of `P` and there are no nonzero
morphisms from an object of `P` to an object of `P` of smaller phase, there are no nonzero morphisms
from an object of a slice to an object of a slice of smaller phase: the hom-vanishing axiom of a
slicing. -/
lemma semistableSlice_hom_eq_zero [P.HomVanishing φ] ⦃ψ₁ ψ₂ : ℝ⦄ (h : ψ₂ < ψ₁) ⦃X Y : C⦄
    (hX : t.semistableSlice P φ ψ₁ X) (hY : t.semistableSlice P φ ψ₂ Y) (f : X ⟶ Y) : f = 0 := by
  by_cases hX₀ : IsZero X
  · exact hX₀.eq_of_src _ _
  by_cases hY₀ : IsZero Y
  · exact hY₀.eq_of_tgt _ _
  obtain ⟨m, X', hX', hX, hm, ⟨eX⟩⟩ := (t.semistableSlice_iff_of_not_isZero P φ ψ₁ hX₀).1 hX
  obtain ⟨n, Y', hY', hY, hn, ⟨eY⟩⟩ := (t.semistableSlice_iff_of_not_isZero P φ ψ₂ hY₀).1 hY
  -- `X⟦m⟧` and `Y⟦n⟧` lie in the heart and have phases `ψ₁ + m ≤ 1` and `ψ₂ + n > 0`, so `m ≤ n`
  have hmn : m ≤ n := Int.lt_add_one_iff.1 <| by
    exact_mod_cast (by linarith [(hφ _ hX hX').2, (hφ _ hY hY').1] : (m : ℝ) < n + 1)
  rcases hmn.eq_or_lt with rfl | hmn
  · have := HomVanishing.hom_eq_zero (φ := φ) (t.heart.homMk (eX.inv ≫ f⟦m⟧' ≫ eY.hom)) hX hY
      (by linarith)
    exact (shiftFunctor C m).map_injective (by simpa using congrArg (·.hom) this)
  · -- `X` and `Y` lie in the slices of the heart of phases `1 - m > 1 - n`
    have hX := (t.heart.slice_intCast_iff (1 - m) X).2
      (.inr (by simpa using t.heart.prop_of_iso eX.symm X'.property))
    have hY := (t.heart.slice_intCast_iff (1 - n) Y).2
      (.inr (by simpa using t.heart.prop_of_iso eY.symm Y'.property))
    exact t.heart.slice_hom_eq_zero t.hom_eq_zero_of_heart (by simpa using hmn) hX hY f

end Phase

end Slice

/-- Let the abelian category `H` be a heart of `t`, with inclusion `t.ιHeart : H ⥤ C`, and let `Q`
be a family of classes of objects of `C` such that `Q (φ X)` contains the image of `X` for every
nonzero object `X` of `P`. A Harder–Narasimhan filtration of an object `E` of `H`, for the class `P`
and the phase function `φ`, gives a Harder–Narasimhan filtration of the image of `E` in `C` for the
family `Q`, whose phases are those of the nonzero factors of the filtration in `H`. -/
theorem exists_hnFiltration_of_heart {H : Type*} [Category* H] [Abelian H] [t.Heart H]
    {P : ObjectProperty H} {φ : H → ℝ} {Q : ℝ → ObjectProperty C}
    (hQ : ∀ X, P X → ¬ IsZero X → Q (φ X) (t.ιHeart.obj X)) {E : H}
    (F : Abelian.HNFiltration P φ E) :
    ∃ G : HNFiltration Q (t.ιHeart.obj E),
      Set.range G.phase =
        (fun j ↦ φ (F.factor j)) '' (Set.Iio F.n ∩ {j | ¬ IsZero (F.factor j)}) := by
  suffices ∀ k ≤ F.n, ∃ G : HNFiltration Q (t.ιHeart.obj (F.chain k : H)),
      Set.range G.phase = (fun j ↦ φ (F.factor j)) '' (Set.Iio k ∩ {j | ¬ IsZero (F.factor j)}) by
    obtain ⟨G, hG⟩ := this F.n le_rfl
    let e : (F.chain F.n : H) ≅ E :=
      Subobject.isoOfEq _ _ (F.chain_eq_top _ le_rfl) ≪≫ asIso (⊤ : Subobject E).arrow
    exact ⟨G.ofIso (t.ιHeart.mapIso e), by rw [HNFiltration.range_ofIso_phase, hG]⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨.ofIsZero (t.ιHeart.map_isZero ?_), by simp⟩
    rw [F.chain_zero]
    exact (isZero_zero _).of_iso Subobject.botCoeIsoZero
  | succ k ih =>
    have hk' : k < F.n := by lia
    obtain ⟨G, hG⟩ := ih hk'.le
    have h_succ : Set.Iio (k + 1) = insert k (Set.Iio k) := by
      rw [← Order.succ_eq_add_one, Order.Iio_succ_eq_insert]
    -- the triangle of the short exact sequence `0 → Eₖ → Eₖ₊₁ → Eₖ₊₁ / Eₖ → 0` of `H`
    let f : (F.chain k : H) ⟶ F.chain (k + 1) := Subobject.ofLE _ _ (F.monotone_chain k.le_succ)
    obtain ⟨δ, hδ⟩ : ∃ δ,
        Triangle.mk (t.ιHeart.map f) (t.ιHeart.map (cokernel.π f)) δ ∈ distTriang C :=
      t.exists_distTriang_of_shortExact (cokernelSequence_shortExact f)
    by_cases h₀ : IsZero (F.factor k)
    · -- the zero factor `Eₖ₊₁ / Eₖ` adds no phase
      have : IsIso (t.ιHeart.map f) :=
        (Triangle.isZero₃_iff_isIso₁ _ hδ).1 (t.ιHeart.map_isZero h₀)
      exact ⟨G.ofIso (asIso (t.ιHeart.map f)), by
        rw [HNFiltration.range_ofIso_phase, hG, h_succ, Set.insert_inter_of_notMem (not_not.2 h₀)]⟩
    · refine ⟨G.snoc (φ := φ (F.factor k)) _ _ δ hδ (hQ _ (F.isSemistable_factor k hk') h₀)
        (fun h ↦ h₀ (h.of_full_of_faithful_of_isZero t.ιHeart _)) fun i ↦ ?_, ?_⟩
      · obtain ⟨j, ⟨hj, -⟩, h⟩ := hG.subset (Set.mem_range_self i)
        exact (F.phase_factor_lt hj hk').trans_eq h
      · rw [HNFiltration.range_snoc_phase, hG, h_succ, Set.insert_inter_of_mem h₀,
          Set.image_insert_eq]

/-- Let the abelian category `H` be a heart of `t`, with inclusion `t.ιHeart : H ⥤ C`, and let `P`
be a class of objects of `H` closed under isomorphisms and `φ` a phase function which is equal on
isomorphic objects of `P`. A Harder–Narasimhan filtration in `C` of the image of an object `E` of
`H`, for any family `Q` of classes of objects of `C`, whose factor of each phase `ψ` is isomorphic
to the image of an object of `P` of phase `ψ`, gives a Harder–Narasimhan filtration of `E` for `P`
and `φ` with the same phases. -/
theorem exists_abelianHNFiltration {H : Type*} [Category* H] [Abelian H] [t.Heart H]
    {P : ObjectProperty H} [P.IsClosedUnderIsomorphisms] {φ : H → ℝ}
    (hφ : ∀ ⦃X Y⦄, (X ≅ Y) → P X → P Y → φ X = φ Y) {Q : ℝ → ObjectProperty C} {E : H}
    (F : HNFiltration Q (t.ιHeart.obj E))
    (hF : ∀ i, ∃ X, P X ∧ φ X = F.phase i ∧ Nonempty (F.factor i ≅ t.ιHeart.obj X)) :
    ∃ G : Abelian.HNFiltration P φ E,
      (fun j ↦ φ (G.factor j)) '' Set.Iio G.n = Set.range F.phase := by
  choose A hA hAφ hAF using hF
  suffices ∀ (k : Fin (F.n + 1)) (X : H), (t.ιHeart.obj X ≅ F.obj k) →
      ∃ G : Abelian.HNFiltration P φ X,
        (fun j ↦ φ (G.factor j)) '' Set.Iio G.n = F.phase '' {i | i.castSucc < k} by
    obtain ⟨G, hG⟩ := this (Fin.last _) E F.isoTop.symm
    exact ⟨G, by simp [hG, Fin.castSucc_lt_last]⟩
  intro k
  induction k using Fin.induction with
  | zero =>
    intro X e
    exact ⟨.ofIsZero ((F.isZero_obj_zero.of_iso e).of_full_of_faithful_of_isZero t.ιHeart _),
      by simp⟩
  | succ i ih =>
    intro X e
    obtain ⟨Y, ⟨eY⟩⟩ := t.exists_iso_ιHeart_obj H <|
      F.prop_obj_of_forall_factor t.heart i.castSucc fun j _ ↦
        t.heart.prop_of_iso (hAF j).some.symm (t.ιHeart_obj_mem _)
    obtain ⟨G, hG⟩ := ih Y eY
    -- `Eᵢ ⟶ Eᵢ₊₁ ⟶ Aᵢ ⟶ Eᵢ⟦1⟧` is a short exact sequence `0 ⟶ Y ⟶ X ⟶ A i ⟶ 0` of `H`
    obtain ⟨g, δ, hT⟩ := F.exists_distTriang i
    have hw : F.mor i ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    obtain ⟨eA⟩ := hAF i
    have hS : (ShortComplex.mk (t.ιHeart.preimage (eY.hom ≫ F.mor i ≫ e.inv))
        (t.ιHeart.preimage (e.hom ≫ g ≫ eA.hom))
        (t.ιHeart.map_injective (by simp [reassoc_of% hw]))).ShortExact :=
      (t.shortExact_iff_exists_distTriang _).2 ⟨eA.inv ≫ δ ≫ eY.inv⟦1⟧',
        by simpa using distinguished_mk_of_iso hT eY.symm e.symm eA⟩
    -- append the factor `A i`, whose phase is smaller than those of `G`
    let G' : Abelian.HNFiltration P φ (A i) := .single (hA i)
    have hG' {l : ℕ} (hl : l < G'.n) : φ (G'.factor l) = F.phase i :=
      (Abelian.HNFiltration.phase_factor_single (hA i) hφ hl).trans (hAφ i)
    refine ⟨.ofShortExact hS G G' hφ fun j hj l hl ↦ ?_, ?_⟩
    · obtain ⟨m, hm, h⟩ := hG.subset ⟨j, hj, rfl⟩
      exact (hG' hl).trans_lt ((F.phase_strictAnti (Fin.castSucc_lt_castSucc_iff.1 hm)).trans_eq h)
    · have hs : (fun l ↦ φ (G'.factor l)) '' Set.Iio G'.n = {F.phase i} := by
        have hn : G'.n = 1 := Abelian.HNFiltration.single_n _
        rw [← hG' (l := 0) (by omega), hn]
        simp
      rw [Abelian.HNFiltration.image_phase_factor_ofShortExact, hG, hs, Set.union_singleton,
        ← Set.image_insert_eq]
      congr 1
      ext l
      simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt]

variable [IsTriangulated C] {P : ObjectProperty t.heart.FullSubcategory}
  {φ : t.heart.FullSubcategory → ℝ}

/-- When `φ` takes values in `(0, 1]` on the nonzero objects of `P` and every object of the heart
has a Harder–Narasimhan filtration with respect to `P` and `φ`, every object of the heart has a
Harder–Narasimhan filtration in `C` with respect to the slices, with phases in `(0, 1]`. -/
private lemma exists_hnFiltration_semistableSlice_of_heart
    (hφ : ∀ X, P X → ¬ IsZero X → φ X ∈ Set.Ioc (0 : ℝ) 1) (hHN : Abelian.HasHNProperty P φ)
    {X : C} (hX : t.heart X) :
    ∃ H : HNFiltration (t.semistableSlice P φ) X, ∀ i, H.phase i ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨F⟩ := hHN.nonempty_hnFiltration ⟨X, hX⟩
  -- for the heart structure `t.hasHeartFullSubcategory`, `t.ιHeart` is `t.heart.ι` by definition
  let := t.hasHeartFullSubcategory
  obtain ⟨G, hG⟩ := t.exists_hnFiltration_of_heart (Q := t.semistableSlice P φ)
    (fun _ hY _ ↦ t.semistableSlice_phase hY) F
  refine ⟨G, fun i ↦ ?_⟩
  obtain ⟨j, hj, h⟩ := hG.subset (Set.mem_range_self i)
  rw [Set.mem_inter_iff, Set.mem_Iio, Set.mem_ofPred_eq] at hj
  rw [← h]
  exact hφ _ (F.isSemistable_factor j hj.1) hj.2

/-- When `φ` takes values in `(0, 1]` on the nonzero objects of `P` and every object of the heart
has a Harder–Narasimhan filtration with respect to `P` and `φ`, every bounded object `E` of `C` has
a Harder–Narasimhan filtration with respect to the slices (Bridgeland, proof of Proposition 5.3). -/
theorem nonempty_hnFiltration_semistableSlice
    (hφ : ∀ X, P X → ¬ IsZero X → φ X ∈ Set.Ioc (0 : ℝ) 1) (hHN : Abelian.HasHNProperty P φ)
    {E : C} (hE : t.bounded E) :
    Nonempty (HNFiltration (t.semistableSlice P φ) E) := by
  obtain ⟨F⟩ := t.nonempty_hnFiltration_heart_slice hE
  -- the factor of integer phase `m` lies in `t.heart⟦m - 1⟧`, and the filtration of its shift to
  -- the heart gives one with phases in `(m - 1, m]`
  have key (i : Fin F.n) : ∃ (m : ℤ) (G : HNFiltration (t.semistableSlice P φ) (F.factor i)),
      F.phase i = m ∧ ∀ j, G.phase j ∈ Set.Ioc (m - 1 : ℝ) m := by
    obtain ⟨m, hm⟩ := t.heart.exists_intCast_eq_of_slice (F.mem_factor i) (F.not_isZero_factor i)
    have h := F.mem_factor i
    rw [← hm, slice_intCast, prop_shift_iff] at h
    obtain ⟨H, hH⟩ := t.exists_hnFiltration_semistableSlice_of_heart hφ hHN h
    refine ⟨m, (H.shift (m - 1) fun ψ X ↦ (t.semistableSlice_shift_iff P φ ψ (m - 1) X).2).ofIso
      ((shiftFunctorCompIsoId C (1 - m) (m - 1) (by lia)).app _), hm.symm, ?_⟩
    rw [← Set.range_subset_iff, HNFiltration.range_ofIso_phase, HNFiltration.range_shift_phase]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    simpa [← le_sub_iff_add_le] using hH k
  choose m G hm hG using key
  obtain ⟨H, -⟩ := F.exists_of_forall_factor G fun i j hij k l ↦ Int.ceil_mono.reflect_lt <| by
    simpa [Int.ceil_eq_on_Ioc _ _ (hG _ _), hm] using F.phase_strictAnti hij
  exact ⟨H⟩

variable [P.HomVanishing φ] (ht : ∀ X, t.bounded X)
  (hφ : ∀ X, P X → ¬ IsZero X → φ X ∈ Set.Ioc (0 : ℝ) 1) (hHN : Abelian.HasHNProperty P φ)

/-- The slicing of a bounded t-structure `t` whose heart has Harder–Narasimhan filtrations with
respect to a class `P` of semistable objects and a phase function `φ` with values in `(0, 1]` on the
nonzero objects of `P`, when there are no nonzero morphisms from an object of `P` to an object of
`P` of smaller phase (Bridgeland, proof of Proposition 5.3): its slices are the slices
`t.semistableSlice P φ`. -/
def semistableSlicing : Slicing C where
  P := t.semistableSlice P φ
  isClosedUnderIsomorphisms _ := inferInstance
  containsZero _ := inferInstance
  shift_iff := t.semistableSlice_shift_one_iff P φ
  hom_eq_zero := t.semistableSlice_hom_eq_zero hφ
  nonempty_hnFiltration E := t.nonempty_hnFiltration_semistableSlice hφ hHN (ht E)

/-- The slices of `t.semistableSlicing ht hφ hHN` are the slices `t.semistableSlice P φ`. -/
@[simp]
lemma semistableSlicing_P : (t.semistableSlicing ht hφ hHN).P = t.semistableSlice P φ := (rfl)

/-- The t-structure at `0` of the slicing of a bounded heart with Harder–Narasimhan filtrations is
the given t-structure, so its heart `P((0, 1])` is the given heart (Bridgeland, proof of
Proposition 5.3). -/
@[simp]
theorem tStructure_semistableSlicing : (t.semistableSlicing ht hφ hHN).tStructure 0 = t := by
  refine (eq_of_heart_le t ht fun X hX ↦ ?_).symm
  rw [Slicing.heart_tStructure, zero_add, Slicing.interval_iff, semistableSlicing_P]
  exact t.exists_hnFiltration_semistableSlice_of_heart hφ hHN hX

end CategoryTheory.Triangulated.TStructure
