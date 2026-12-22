/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.HNFiltration
public import TauCeti.CategoryTheory.Triangulated.TStructure.Slicing
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Triangulated.Slicing.Filtration
import Mathlib.Tactic.Linarith

/-!
# The slicing of a bounded heart with Harder–Narasimhan filtrations

Let `t` be a t-structure on a triangulated category `C`, `P` a class of objects of its heart, the
*semistable* objects, and `φ` a function from the heart to `ℝ`, the *phase*, with values in
`(0, 1]` on `P`. The *slice* `t.semistableSlice P φ ψ` of phase `ψ : ℝ` is made of the zero objects
and of the objects `X` with a shift `X⟦n⟧` isomorphic to an object of `P` of phase `ψ + n`. For
`ψ ∈ (0, 1]` these are the zero objects and the objects isomorphic to an object of `P` of phase
`ψ`, and the other slices are their shifts.

Suppose that `t` is bounded, that there is no nonzero morphism from an object of `P` to an object of
`P` of smaller phase, and that every object of the heart has a Harder–Narasimhan filtration with
respect to `P` and `φ`. Then the slices form a slicing `t.semistableSlicing ht hφ hHN` of `C`, whose
t-structure at `0` is `t`. The filtration of an object of `C` refines the filtration by its
cohomology objects, whose factors are shifts of objects of the heart, by the Harder–Narasimhan
filtrations of these objects. This is the passage from a stability function on a bounded heart to a
stability condition in Bridgeland's Proposition 5.3. It is stated for a class `P` and a phase `φ`,
so that it applies both to stability functions and to weak stability functions.

When `P` is the class of all nonzero objects of the heart and `φ` is `1`, the slices are the slices
`t.heart.slice` of the heart (`CategoryTheory.Triangulated.TStructure.semistableSlice_one`), and the
slicing is the slicing `t.slicing` of the t-structure.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.semistableSlice`: the slices of `C` given by a class of
  objects of the heart and their phases.
* `CategoryTheory.Triangulated.TStructure.semistableSlicing`: the slicing of a bounded heart with
  Harder–Narasimhan filtrations.

## Main results

* `CategoryTheory.Triangulated.TStructure.semistableSlice_iff_of_mem_Ioc`: for `ψ ∈ (0, 1]`, the
  nonzero objects of the slice of phase `ψ` are the nonzero objects of `P` of phase `ψ`, when `P` is
  closed under isomorphisms and has no nonzero morphisms to smaller phases.
* `CategoryTheory.Triangulated.TStructure.exists_hnFiltration_semistableSlice`: a
  Harder–Narasimhan filtration in the heart gives one in `C`, with respect to the slices.
* `CategoryTheory.Triangulated.TStructure.nonempty_hnFiltration_semistableSlice`: every bounded
  object of `C` has a Harder–Narasimhan filtration with respect to the slices.
* `CategoryTheory.Triangulated.TStructure.tStructure_semistableSlicing`: the t-structure at `0` of
  the slicing is `t`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  proof of Proposition 5.3.
* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry, Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), Lemma 14.4, for weak stability
  functions.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `EquivalenceReverse.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Heart/` (MIT licence), which
  builds slices and filtrations in `C` from a weak stability function on a heart. The definitions
  here are different, and the statements and proofs are new.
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
`ψ + n`. When `φ` takes values in `(0, 1]` on `P`, the only possible `n` is the one with
`ψ + n ∈ (0, 1]`. -/
def semistableSlice (ψ : ℝ) : ObjectProperty C := fun X ↦
  IsZero X ∨ ∃ (n : ℤ) (Y : t.heart.FullSubcategory),
    P Y ∧ φ Y = ψ + n ∧ Nonempty (X⟦n⟧ ≅ Y.obj)

/-- An object lies in the slice of phase `ψ` when it is zero, or when a shift `X⟦n⟧` is isomorphic
to an object of `P` of phase `ψ + n`. -/
lemma semistableSlice_def (ψ : ℝ) (X : C) : t.semistableSlice P φ ψ X ↔
    IsZero X ∨ ∃ (n : ℤ) (Y : t.heart.FullSubcategory),
      P Y ∧ φ Y = ψ + n ∧ Nonempty (X⟦n⟧ ≅ Y.obj) :=
  Iff.rfl

/-- Each slice contains the zero objects. -/
instance (ψ : ℝ) : (t.semistableSlice P φ ψ).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, Or.inl (isZero_zero C)⟩

/-- The slices are closed under isomorphisms. -/
instance (ψ : ℝ) : (t.semistableSlice P φ ψ).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [semistableSlice_def] at h ⊢
    exact h.imp (fun hX ↦ hX.of_iso e.symm) fun ⟨n, Y, hY, hn, ⟨e'⟩⟩ ↦
      ⟨n, Y, hY, hn, ⟨(shiftFunctor C n).mapIso e.symm ≪≫ e'⟩⟩

/-- For the class of all nonzero objects of the heart, with constant phase `1`, the slices are the
slices `t.heart.slice` of the heart. -/
@[simp]
theorem semistableSlice_one :
    t.semistableSlice (fun X ↦ ¬ IsZero X) (fun _ ↦ 1) = t.heart.slice := by
  ext ψ X
  rw [semistableSlice_def, slice_def]
  refine or_congr_right' fun hX ↦ ⟨?_, ?_⟩
  · rintro ⟨n, Y, -, hn, ⟨e⟩⟩
    exact ⟨1 - n, by push_cast; linarith, by simpa using t.heart.prop_of_iso e.symm Y.property⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨1 - n, ⟨_, h⟩, fun h₀ ↦ hX ?_, by push_cast; linarith, ⟨Iso.refl _⟩⟩
    exact ((shiftFunctor C (1 - n)).isZero_obj_iff_of_isEquivalence X).1 (t.heart.ι.map_isZero h₀)

/-- The shift axiom of a slicing for the slices, for every integer `a`: `X⟦a⟧` lies in the slice of
phase `ψ + a` exactly when `X` lies in the slice of phase `ψ`. -/
@[simp]
lemma semistableSlice_shift_iff (ψ : ℝ) (a : ℤ) (X : C) :
    t.semistableSlice P φ (ψ + a) (X⟦a⟧) ↔ t.semistableSlice P φ ψ X := by
  rw [semistableSlice_def, semistableSlice_def]
  refine or_congr ((shiftFunctor C a).isZero_obj_iff_of_isEquivalence X) ⟨?_, ?_⟩
  · rintro ⟨m, Y, hY, hm, ⟨e⟩⟩
    exact ⟨a + m, Y, hY, by push_cast; linarith, ⟨(shiftFunctorAdd C a m).app X ≪≫ e⟩⟩
  · rintro ⟨n, Y, hY, hn, ⟨e⟩⟩
    exact ⟨n - a, Y, hY, by push_cast; linarith,
      ⟨((shiftFunctorAdd' C a (n - a) n (by lia)).app X).symm ≪≫ e⟩⟩

variable {P φ}

/-- An object of `P` lies in the slice of its phase. -/
lemma semistableSlice_phase {X : t.heart.FullSubcategory} (hX : P X) :
    t.semistableSlice P φ (φ X) X.obj :=
  Or.inr ⟨0, X, hX, by simp, ⟨(shiftFunctorZero C ℤ).app X.obj⟩⟩

section Phase

variable (hφ : ∀ X, P X → φ X ∈ Set.Ioc (0 : ℝ) 1) [P.HomVanishing φ]

include hφ

/-- For a phase `ψ ∈ (0, 1]`, the slice of phase `ψ` is made of the zero objects and of the objects
of `P` of phase `ψ`, when `P` is closed under isomorphisms and there are no nonzero morphisms from
an object of `P` to an object of `P` of smaller phase. -/
lemma semistableSlice_iff_of_mem_Ioc [P.IsClosedUnderIsomorphisms] {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioc (0 : ℝ) 1) (X : C) :
    t.semistableSlice P φ ψ X ↔ IsZero X ∨ ∃ h : t.heart X, P ⟨X, h⟩ ∧ φ ⟨X, h⟩ = ψ := by
  refine ⟨fun hX ↦ or_iff_not_imp_left.2 fun hX' ↦ ?_, ?_⟩
  · obtain ⟨n, Y, hY, hn, ⟨e⟩⟩ := ((t.semistableSlice_def P φ ψ X).1 hX).resolve_left hX'
    -- `ψ` and `ψ + n` both lie in `(0, 1]`
    obtain rfl : n = 0 := by
      have h₁ : (n : ℝ) < 1 := by linarith [(hφ _ hY).2, hψ.1]
      have h₂ : (-1 : ℝ) < n := by linarith [(hφ _ hY).1, hψ.2]
      norm_cast at h₁ h₂
      lia
    let e₀ : X ≅ Y.obj := ((shiftFunctorZero C ℤ).app X).symm ≪≫ e
    let Z : t.heart.FullSubcategory := ⟨X, t.heart.prop_of_iso e₀.symm Y.property⟩
    let e' : Z ≅ Y := t.heart.isoMk e₀
    have hZ : P Z := P.prop_of_iso e'.symm hY
    -- the isomorphisms `Z ≅ Y` are not zero, so `Y` and `Z` have the same phase
    have hZ' : ¬ IsZero Z := fun h ↦ hX' (t.heart.ι.map_isZero h)
    have h₁ : φ Z ≤ φ Y := not_lt.1 fun h ↦
      hZ' (.of_mono_eq_zero e'.hom (HomVanishing.hom_eq_zero e'.hom hZ hY h))
    have h₂ : φ Y ≤ φ Z := not_lt.1 fun h ↦
      hZ' (.of_epi_eq_zero e'.inv (HomVanishing.hom_eq_zero e'.inv hY hZ h))
    exact ⟨Z.property, hZ, by simpa using (h₁.antisymm h₂).trans hn⟩
  · rintro (hX | ⟨h, hP, rfl⟩)
    · exact Or.inl hX
    · exact t.semistableSlice_phase hP

/-- When `φ` takes values in `(0, 1]` on `P` and there are no nonzero morphisms from an object of
`P` to an object of `P` of smaller phase, there are no nonzero morphisms from an object of a slice
to an object of a slice of smaller phase: the hom-vanishing axiom of a slicing. -/
lemma semistableSlice_hom_eq_zero ⦃ψ₁ ψ₂ : ℝ⦄ (h : ψ₂ < ψ₁) ⦃X Y : C⦄
    (hX : t.semistableSlice P φ ψ₁ X) (hY : t.semistableSlice P φ ψ₂ Y) (f : X ⟶ Y) : f = 0 := by
  rw [semistableSlice_def] at hX hY
  rcases hX with hX | ⟨m, X', hX, hm, ⟨eX⟩⟩
  · exact hX.eq_of_src _ _
  rcases hY with hY | ⟨n, Y', hY, hn, ⟨eY⟩⟩
  · exact hY.eq_of_tgt _ _
  -- `X⟦m⟧` and `Y⟦n⟧` lie in the heart and have phases `ψ₁ + m ≤ 1` and `ψ₂ + n > 0`, so `m ≤ n`
  have hmn : m ≤ n := Int.lt_add_one_iff.1 <| by
    exact_mod_cast (by linarith [(hφ _ hX).2, (hφ _ hY).1] : (m : ℝ) < n + 1)
  rcases hmn.eq_or_lt with rfl | hmn
  · have := HomVanishing.hom_eq_zero (φ := φ) (t.heart.homMk (eX.inv ≫ f⟦m⟧' ≫ eY.hom)) hX hY
      (by linarith)
    exact (shiftFunctor C m).map_injective (by simpa using congrArg (·.hom) this)
  · have := (t.isLE_shift_iff X m m 0).1
      ((t.mem_heart_iff _).1 (t.heart.prop_of_iso eX.symm X'.property)).1
    have := (t.isGE_shift_iff Y n n 0).1
      ((t.mem_heart_iff _).1 (t.heart.prop_of_iso eY.symm Y'.property)).2
    exact t.zero f m n hmn

end Phase

end Slice

variable [IsTriangulated C] {P : ObjectProperty t.heart.FullSubcategory}
  {φ : t.heart.FullSubcategory → ℝ}

/-- A Harder–Narasimhan filtration of an object `E` of the heart of `t`, for a class `P` and a phase
function `φ`, gives a Harder–Narasimhan filtration of `E` in `C` with respect to the slices: its
factors are the nonzero factors of the filtration in the heart, with the same phases. -/
theorem exists_hnFiltration_semistableSlice {E : t.heart.FullSubcategory}
    (F : Abelian.HNFiltration P φ E) :
    ∃ H : HNFiltration (t.semistableSlice P φ) E.obj,
      ∀ i, ∃ j < F.n, H.phase i = φ (F.factor j) := by
  suffices ∀ k ≤ F.n, ∃ H : HNFiltration (t.semistableSlice P φ)
      (F.chain k : t.heart.FullSubcategory).obj, ∀ i, ∃ j < k, H.phase i = φ (F.factor j) by
    obtain ⟨H, hH⟩ := this F.n le_rfl
    exact ⟨H.ofIso (t.heart.ι.mapIso
      (Subobject.isoOfEq _ _ (F.chain_eq_top _ le_rfl) ≪≫ asIso (⊤ : Subobject E).arrow)), hH⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨.ofIsZero (t.heart.ι.map_isZero ?_), fun i ↦ i.elim0⟩
    rw [F.chain_zero]
    exact (isZero_zero _).of_iso Subobject.botCoeIsoZero
  | succ k ih =>
    obtain ⟨H, hH⟩ := ih (by lia)
    -- the triangle of the short exact sequence `0 → Eₖ → Eₖ₊₁ → Eₖ₊₁ / Eₖ → 0` of the heart
    let := t.hasHeartFullSubcategory
    let S := ShortComplex.cokernelSequence (Subobject.ofLE _ _ (F.monotone_chain k.le_succ))
    obtain ⟨δ, hδ⟩ := (t.shortExact_iff_exists_distTriang S).1 (cokernelSequence_shortExact _)
    by_cases h₀ : IsZero (F.factor k).obj
    · have : IsIso (t.ιHeart.map S.f) := (Triangle.isZero₃_iff_isIso₁ _ hδ).1 h₀
      let e := asIso (t.ιHeart.map S.f)
      exact ⟨H.ofIso e,
        fun i ↦ (hH i).imp fun j hj ↦ ⟨hj.1.trans k.lt_succ_self, hj.2⟩⟩
    · refine ⟨H.snoc _ _ δ hδ (t.semistableSlice_phase (F.isSemistable_factor k hk)) h₀ fun i ↦ ?_,
        fun i ↦ ?_⟩
      · obtain ⟨j, hj, h⟩ := hH i
        exact (F.phase_factor_lt hj hk).trans_eq h.symm
      · rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
        · obtain ⟨j, hj, h⟩ := hH i
          exact ⟨j, hj.trans k.lt_succ_self, (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _).trans h⟩
        · exact ⟨k, k.lt_succ_self, Fin.snoc_last (α := fun _ ↦ ℝ) _ _⟩

/-- When `φ` takes values in `(0, 1]` on `P` and every object of the heart has a Harder–Narasimhan
filtration with respect to `P` and `φ`, every bounded object `E` of `C` has a Harder–Narasimhan
filtration with respect to the slices (Bridgeland, proof of Proposition 5.3): the filtration of `E`
by its cohomology objects, refined by the Harder–Narasimhan filtrations of these objects in the
heart. -/
theorem nonempty_hnFiltration_semistableSlice (hφ : ∀ X, P X → φ X ∈ Set.Ioc (0 : ℝ) 1)
    (hHN : Abelian.HasHNProperty P φ) {E : C} (hE : t.bounded E) :
    Nonempty (HNFiltration (t.semistableSlice P φ) E) := by
  obtain ⟨F⟩ := t.nonempty_hnFiltration_heart_slice hE
  -- the factor of integer phase `m` lies in `t.heart⟦m - 1⟧`, and the filtration of its shift to
  -- the heart gives one with phases in `(m - 1, m]`
  have key (i : Fin F.n) : ∃ (m : ℤ) (G : HNFiltration (t.semistableSlice P φ) (F.factor i)),
      F.phase i = m ∧ ∀ j, G.phase j ∈ Set.Ioc (m - 1 : ℝ) m := by
    obtain ⟨m, hm⟩ := t.heart.exists_intCast_eq_of_slice (F.mem_factor i) (F.not_isZero_factor i)
    have h := F.mem_factor i
    rw [← hm, slice_intCast, prop_shift_iff] at h
    obtain ⟨G⟩ := hHN.nonempty_hnFiltration ⟨_, h⟩
    obtain ⟨H, hH⟩ := t.exists_hnFiltration_semistableSlice G
    let H' := H.shift (m - 1) fun ψ X ↦ (t.semistableSlice_shift_iff P φ ψ (m - 1) X).2
    have hH' (j : Fin H'.n) : H'.phase j ∈ Set.Ioc (m - 1 : ℝ) m := by
      obtain ⟨k, hk, h⟩ := hH (j.cast (HNFiltration.shift_n _ _ _))
      have h' := hφ _ (G.isSemistable_factor k hk)
      rw [HNFiltration.shift_phase_eq_add, h]
      push_cast
      constructor <;> linarith [h'.1, h'.2]
    exact ⟨m, H'.ofIso ((shiftFunctorCompIsoId C (1 - m) (m - 1) (by lia)).app _), hm.symm, hH'⟩
  choose m G hm hG using key
  obtain ⟨H, -⟩ := F.exists_of_forall_factor G fun i j hij k l ↦ by
    have h := F.phase_strictAnti hij
    rw [hm, hm, Int.cast_lt] at h
    have h : (m j : ℝ) ≤ m i - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
    exact (hG j l).2.trans_lt (h.trans_lt (hG i k).1)
  exact ⟨H⟩

variable [P.HomVanishing φ] (ht : ∀ X, t.bounded X) (hφ : ∀ X, P X → φ X ∈ Set.Ioc (0 : ℝ) 1)
  (hHN : Abelian.HasHNProperty P φ)

/-- The slicing of a bounded t-structure `t` whose heart has Harder–Narasimhan filtrations with
respect to a class `P` of semistable objects and a phase function `φ` with values in `(0, 1]` on
`P`, when there are no nonzero morphisms from an object of `P` to an object of `P` of smaller phase
(Bridgeland, proof of Proposition 5.3): its slices are the slices `t.semistableSlice P φ`. -/
def semistableSlicing : Slicing C where
  P := t.semistableSlice P φ
  isClosedUnderIsomorphisms _ := inferInstance
  containsZero _ := inferInstance
  shift_iff ψ X := mod_cast t.semistableSlice_shift_iff P φ ψ 1 X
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
  obtain ⟨F⟩ := hHN.nonempty_hnFiltration ⟨X, hX⟩
  obtain ⟨H, hH⟩ := t.exists_hnFiltration_semistableSlice F
  rw [Slicing.heart_tStructure, zero_add]
  refine (Slicing.interval_iff _).2 ⟨H, fun i ↦ ?_⟩
  obtain ⟨j, hj, h⟩ := hH i
  rw [h]
  exact hφ _ (F.isSemistable_factor j hj)

end CategoryTheory.Triangulated.TStructure
