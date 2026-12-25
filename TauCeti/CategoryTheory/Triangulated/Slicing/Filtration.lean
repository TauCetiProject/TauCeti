/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Basic
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso
import Mathlib.Tactic.Linarith

/-!
# Harder–Narasimhan filtrations and extension-closed properties

A Harder–Narasimhan filtration `E₀ → E₁ → ⋯ → Eₙ ≅ E`, with `E₀` a zero object, builds `E`
from its factors `A₀, …, Aₙ₋₁` by extensions. So a property of objects that contains the zero
objects and is closed under isomorphisms and extensions holds for every step `Eᵢ` whose earlier
factors `A₀, …, Aᵢ₋₁` have it (`TauCeti.HNFiltration.prop_obj_of_forall_factor`), and for `E` when
every factor has it (`TauCeti.HNFiltration.prop_of_forall_factor`).

For a filtration with respect to the slices of a slicing `s`, the orthogonals of a slice are such
properties. They give the vanishing and nonvanishing of maps between the steps, the factors and the
slices, which identify the extreme phases `TauCeti.Slicing.phiPlus` and
`TauCeti.Slicing.phiMinus` with the first and last phases of any filtration with a factor.

When `C` satisfies the octahedral axiom, filtrations can also be put together. When
`E → E' → A → E⟦1⟧` is a distinguished triangle and `E` has a filtration whose phases are greater
than those of a filtration of `A`, the two give a filtration of `E'`
(`TauCeti.HNFiltration.exists_of_distTriang`); so filtrations of the factors of a filtration of `E`,
with phases that decrease from one factor to the next, give a filtration of `E` with all of their
phases (`TauCeti.HNFiltration.exists_of_forall_factor`).

## Main results

* `TauCeti.HNFiltration.exists_of_distTriang`, `TauCeti.HNFiltration.exists_of_forall_factor`:
  concatenation and refinement of Harder–Narasimhan filtrations.
* `TauCeti.HNFiltration.extensionProduct_singleton_obj`: a step `Eₖ` is the first term of a
  distinguished triangle `Eₖ → E → B → Eₖ⟦1⟧` in which `B` has a given property `Q`, when `Q`
  contains a zero object, is closed under extensions and holds for the factors `Aᵢ` with `k ≤ i`.
* `TauCeti.Slicing.rightOrthogonal_obj_of_phase_lt`,
  `TauCeti.Slicing.leftOrthogonal_obj_of_lt_phase`: a step `Eᵢ` whose earlier factors all have
  phase below `φ` receives no nonzero map from `P φ`, and one whose earlier factors all have phase
  above `φ` has no nonzero map to `P φ`. `TauCeti.Slicing.rightOrthogonal_of_phase_lt` and
  `TauCeti.Slicing.leftOrthogonal_of_lt_phase` state this for `E` and all of its factors.
* `TauCeti.Slicing.mor₂_comp_injective`, `TauCeti.Slicing.comp_mor_injective`: in a
  distinguished triangle `Eᵢ → Eᵢ₊₁ → Aᵢ → Eᵢ⟦1⟧` on a map of a filtration, precomposition with
  `Eᵢ₊₁ → Aᵢ` is injective on maps to objects of `P ψ` when `ψ < φⱼ + 1` for every `j < i`, and
  postcomposition with `Eᵢ → Eᵢ₊₁` is injective on maps from objects of `P φ` with `φᵢ - 1 < φ`,
  and more generally (`TauCeti.Slicing.comp_mor_injective_of_leftOrthogonal`) on maps from
  objects with no nonzero map to `P (φᵢ - 1)`. They are the cases of
  `CategoryTheory.Pretriangulated.Triangle.mor₂_comp_injective` and
  `CategoryTheory.Pretriangulated.Triangle.comp_mor₁_injective` in which the phases give the
  vanishing of maps.
* `TauCeti.HNFiltration.exists_comp_mor_eq`: for a filtration with respect to any family `P`,
  every map into `Eᵢ₊₁` from an object with no nonzero map to `P φᵢ` factors through `Eᵢ → Eᵢ₊₁`.
* `TauCeti.Slicing.comp_ι_injective_of_leftOrthogonal`, `TauCeti.Slicing.comp_ι_injective_of_iso`:
  postcomposition with the map `Eᵢ → E` is injective on maps from an object with no nonzero map to
  `P (φₗ - 1)` for every factor `Aₗ` with `i ≤ l`, in particular from an object isomorphic to a
  step `Eₘ` with `m ≤ i`.
* `TauCeti.Slicing.mor₂_ne_zero_of_distTriang`, `TauCeti.Slicing.not_isZero_obj_succ`: the map
  `Eᵢ₊₁ → Aᵢ` of such a triangle is nonzero, and so is every step `Eᵢ₊₁` after a factor.
* `TauCeti.Slicing.exists_hom_from_factor_zero_to_obj_ne_zero`,
  `TauCeti.Slicing.exists_hom_from_factor_zero_ne_zero`,
  `TauCeti.Slicing.exists_hom_to_factor_last_ne_zero`: the first factor of a filtration with a
  factor maps nonzero to every step `Eᵢ` with `0 < i` and to `E`, and `E` maps nonzero to its last
  factor.
* `TauCeti.Slicing.n_eq_zero_iff`: a filtration of `E` has no factor exactly when `E` is zero.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraph after Definition 3.3.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `FiltrationOperations.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Foundation/Slicing/`
  (MIT licence), for `HNFiltration.exists_of_distinguished_triangle`; the statement and proof of
  `TauCeti.HNFiltration.exists_of_distTriang` are redone on Tau Ceti's filtrations.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace HNFiltration

variable {P : ℝ → ObjectProperty C} {E : C}

/-- A property `Q` that contains the zero objects and is closed under isomorphisms and extensions
holds for every step `Eᵢ` of a Harder–Narasimhan filtration whose factors `A₀, …, Aᵢ₋₁` all
have `Q`. -/
lemma prop_obj_of_forall_factor (F : HNFiltration P E) (Q : ObjectProperty C) [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] (i : Fin (F.n + 1))
    (hi : ∀ j : Fin F.n, j.castSucc < i → Q (F.factor j)) : Q (F.obj i) := by
  induction i using Fin.induction with
  | zero => exact Q.prop_of_isZero F.isZero_obj_zero
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    exact Q.ext_of_isTriangulatedClosed₂ _ hT (ih fun j hj ↦ hi j (hj.trans Fin.castSucc_lt_succ))
      (hi i Fin.castSucc_lt_succ)

/-- A property `Q` that contains the zero objects and is closed under isomorphisms and extensions
holds for `E` when it holds for every factor of a Harder–Narasimhan filtration of `E`. -/
lemma prop_of_forall_factor (F : HNFiltration P E) (Q : ObjectProperty C) [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] (h : ∀ j, Q (F.factor j)) : Q E :=
  Q.prop_of_iso F.isoTop (F.prop_obj_of_forall_factor Q _ fun j _ ↦ h j)

/-- Let `Q` be a property that contains a zero object, is closed under extensions and holds for the
factors `Aᵢ` with `k ≤ i` of a Harder–Narasimhan filtration of `E`. Then the step `Eₖ` is the first
term of a distinguished triangle `Eₖ → E → B → Eₖ⟦1⟧` in which `B` has `Q`. -/
theorem extensionProduct_singleton_obj [IsTriangulated C] (F : HNFiltration P E)
    (k : Fin (F.n + 1)) (Q : ObjectProperty C) [Q.ContainsZero] [Q.IsTriangulatedClosed₂]
    (hQ : ∀ i : Fin F.n, k ≤ i.castSucc → Q (F.factor i)) :
    ObjectProperty.extensionProduct (.singleton (F.obj k)) Q E := by
  have step (i : Fin (F.n + 1)) (hi : k ≤ i) :
      ObjectProperty.extensionProduct (.singleton (F.obj k)) Q (F.obj i) := by
    induction i using Fin.induction with
    | zero =>
      obtain rfl := Fin.le_zero_iff.1 hi
      exact ObjectProperty.le_extensionProduct_left Q _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    | succ i ih =>
      obtain rfl | hi := hi.eq_or_lt
      · exact ObjectProperty.le_extensionProduct_left Q _ ((ObjectProperty.singleton_iff _ _).2 rfl)
      have hki := Fin.le_castSucc_iff.2 hi
      -- Append the factor `Aᵢ` to the quotient by the octahedral axiom.
      obtain ⟨g, δ, hT⟩ := F.exists_distTriang i
      have h : ObjectProperty.extensionProduct
          (ObjectProperty.extensionProduct (.singleton (F.obj k)) Q) Q (F.obj i.succ) :=
        ⟨_, _, _, _, _, hT, ih hki, hQ i hki⟩
      rw [ObjectProperty.extensionProduct_assoc] at h
      rw [← ObjectProperty.extensionProduct_isoClosure_right]
      exact ObjectProperty.monotone_extensionProduct_right _
        (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂' le_rfl le_rfl) _ h
  exact (ObjectProperty.extensionProduct _ Q).prop_of_iso F.isoTop (step _ (Fin.le_last k))

/-- **Concatenation of Harder–Narasimhan filtrations.** For a distinguished triangle
`E → E' → A → E⟦1⟧` and Harder–Narasimhan filtrations of `E` and `A` such that every phase of the
filtration of `E` is greater than every phase of that of `A`, the object `E'` has a
Harder–Narasimhan filtration whose phases are those of both. -/
theorem exists_of_distTriang [IsTriangulated C] {E' A : C} (F : HNFiltration P E)
    (G : HNFiltration P A) {f : E ⟶ E'} {g : E' ⟶ A} {h : A ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hφ : ∀ i j, G.phase j < F.phase i) :
    ∃ H : HNFiltration P E', Set.range H.phase = Set.range F.phase ∪ Set.range G.phase := by
  obtain ⟨n, hn⟩ : ∃ n, G.n = n := ⟨_, rfl⟩
  induction n generalizing A E' with
  | zero =>
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (G.isZero_of_n_eq_zero hn)
    have : IsEmpty (Fin G.n) := Fin.isEmpty_iff.2 hn
    exact ⟨F.ofIso (asIso f), by simp [Set.range_eq_empty]⟩
  | succ n ih =>
    have : NeZero G.n := ⟨by omega⟩
    -- the last triangle `A' → A → B → A'⟦1⟧` of the filtration of `A`, and the octahedron on the
    -- composite `E' → A → B`: its fibre `E''` is an extension of `A'` by `E`
    obtain ⟨p, q, hp⟩ := G.exists_distTriang ⊤
    have hT' : Triangle.mk (G.mor ⊤ ≫ G.isoSuccTop.hom) (G.isoSuccTop.inv ≫ p) q ∈
        distTriang C := by
      simpa using distinguished_mk_of_iso hp (Iso.refl _) G.isoSuccTop (Iso.refl _)
    obtain ⟨E'', f'', h'', hT''⟩ := distinguished_cocone_triangle₁ (g ≫ G.isoSuccTop.inv ≫ p)
    have hE'' := (Triangulated.someOctahedron' rfl hT hT' hT'').mem
    obtain ⟨H, hH⟩ := ih (G.truncate (Fin.castSucc ⊤)) hE'' (fun i j ↦ hφ i _) (by simp [hn])
    simp only [range_truncate_phase, Fin.castSucc_lt_castSucc_iff, Set.Iio_def] at hH
    have hlt (i : Fin H.n) : G.phase ⊤ < H.phase i := by
      obtain ⟨j, hj⟩ | ⟨j, hj, hj'⟩ := hH.subset (Set.mem_range_self i)
      · exact (hφ j ⊤).trans_eq hj
      · exact (G.phase_strictAnti hj).trans_eq hj'
    have h_range : insert (G.phase ⊤) (G.phase '' Set.Iio ⊤) = Set.range G.phase := by
      rw [← Set.image_insert_eq, Set.insert_Iio, Set.Iic_top, Set.image_univ]
    refine ⟨H.snoc _ _ _ hT'' (G.mem_factor ⊤) (G.not_isZero_factor ⊤) hlt, ?_⟩
    rw [range_snoc_phase, hH, ← Set.union_insert, h_range]

/-- **Refinement of Harder–Narasimhan filtrations.** Given a Harder–Narasimhan filtration of `E` for
a family `P` and Harder–Narasimhan filtrations of its factors for a family `Q`, such that every
phase of the filtration of `Aᵢ` is greater than every phase of that of `Aⱼ` for `i < j`, the object
`E` has a Harder–Narasimhan filtration for `Q` whose phases are those of the filtrations of the
factors. -/
theorem exists_of_forall_factor [IsTriangulated C] {Q : ℝ → ObjectProperty C}
    (F : HNFiltration P E) (G : ∀ i, HNFiltration Q (F.factor i))
    (h : ∀ ⦃i j⦄, i < j → ∀ k l, (G j).phase l < (G i).phase k) :
    ∃ H : HNFiltration Q E, Set.range H.phase = ⋃ i, Set.range (G i).phase := by
  suffices ∀ k : Fin (F.n + 1), ∃ H : HNFiltration Q (F.obj k),
      Set.range H.phase = ⋃ (i : Fin F.n) (_ : i.castSucc < k), Set.range (G i).phase by
    obtain ⟨H, hH⟩ := this (Fin.last _)
    exact ⟨H.ofIso F.isoTop, by simp [hH, Fin.castSucc_lt_last]⟩
  intro k
  induction k using Fin.induction with
  | zero => exact ⟨.ofIsZero F.isZero_obj_zero, by simp⟩
  | succ i ih =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨g, k, hT⟩ := F.exists_distTriang i
    obtain ⟨H', hH'⟩ := H.exists_of_distTriang (G i) hT fun a b ↦ by
      obtain ⟨j, hj, c, hc⟩ : ∃ j < i, ∃ c, (G j).phase c = H.phase a := by
        simpa using hH.subset (Set.mem_range_self a)
      exact (h hj c b).trans_eq hc
    refine ⟨H', ?_⟩
    rw [hH', hH]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff, Set.biUnion_le]

/-- Every map into the step `Eᵢ₊₁` of a Harder–Narasimhan filtration from an object with no
nonzero map to `P φᵢ` factors through `Eᵢ → Eᵢ₊₁`. -/
theorem exists_comp_mor_eq (F : HNFiltration P E) (i : Fin F.n) {W : C}
    (hW : (P (F.phase i)).leftOrthogonal W) (f : W ⟶ F.obj i.succ) :
    ∃ u : W ⟶ F.obj i.castSucc, u ≫ F.mor i = f := by
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT f (hW _ (F.mem_factor i))
  exact ⟨u, hu.symm⟩

end HNFiltration

namespace Slicing

variable (s : Slicing C) {E : C}

/-- A step `Eᵢ` of a Harder–Narasimhan filtration for the slices of `s` whose factors
`A₀, …, Aᵢ₋₁` all have phase less than `φ` is right orthogonal to `P φ`: it receives no nonzero
map from an object of `P φ`. -/
theorem rightOrthogonal_obj_of_phase_lt (F : HNFiltration s.P E) (i : Fin (F.n + 1)) {φ : ℝ}
    (h : ∀ j : Fin F.n, j.castSucc < i → F.phase j < φ) : (s.P φ).rightOrthogonal (F.obj i) :=
  F.prop_obj_of_forall_factor _ i fun j hj _ f hA ↦ s.hom_eq_zero (h j hj) hA (F.mem_factor j) f

/-- A step `Eᵢ` of a Harder–Narasimhan filtration for the slices of `s` whose factors
`A₀, …, Aᵢ₋₁` all have phase greater than `φ` is left orthogonal to `P φ`: it has no nonzero map
to an object of `P φ`. -/
theorem leftOrthogonal_obj_of_lt_phase (F : HNFiltration s.P E) (i : Fin (F.n + 1)) {φ : ℝ}
    (h : ∀ j : Fin F.n, j.castSucc < i → φ < F.phase j) : (s.P φ).leftOrthogonal (F.obj i) :=
  F.prop_obj_of_forall_factor _ i fun j hj _ f hB ↦ s.hom_eq_zero (h j hj) (F.mem_factor j) hB f

/-- An object with a Harder–Narasimhan filtration for the slices of `s` whose phases are all less
than `φ` is right orthogonal to `P φ`: it receives no nonzero map from an object of `P φ`. -/
theorem rightOrthogonal_of_phase_lt (F : HNFiltration s.P E) {φ : ℝ} (h : ∀ j, F.phase j < φ) :
    (s.P φ).rightOrthogonal E :=
  F.prop_of_forall_factor _ fun j _ f hA ↦ s.hom_eq_zero (h j) hA (F.mem_factor j) f

/-- An object with a Harder–Narasimhan filtration for the slices of `s` whose phases are all
greater than `φ` is left orthogonal to `P φ`: it has no nonzero map to an object of `P φ`. -/
theorem leftOrthogonal_of_lt_phase (F : HNFiltration s.P E) {φ : ℝ} (h : ∀ j, φ < F.phase j) :
    (s.P φ).leftOrthogonal E :=
  F.prop_of_forall_factor _ fun j _ f hB ↦ s.hom_eq_zero (h j) (F.mem_factor j) hB f

/-- In a distinguished triangle `Eᵢ → Eᵢ₊₁ → Aᵢ → Eᵢ⟦1⟧` on the map `Eᵢ → Eᵢ₊₁` of a
Harder–Narasimhan filtration for the slices of `s`, precomposition with `Eᵢ₊₁ → Aᵢ` is injective
on maps to an object of `P ψ` when `ψ < φⱼ + 1` for every earlier factor `Aⱼ`, `j < i`. -/
theorem mor₂_comp_injective (F : HNFiltration s.P E) (i : Fin F.n)
    {g : F.obj i.succ ⟶ F.factor i} {k : F.factor i ⟶ (F.obj i.castSucc)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (F.mor i) g k ∈ distTriang C) {ψ : ℝ}
    (hψ : ∀ j : Fin F.n, j < i → ψ < F.phase j + 1) {B : C} (hB : s.P ψ B) :
    Function.Injective fun f : F.factor i ⟶ B ↦ g ≫ f := by
  -- `Eᵢ` has the factors `Aⱼ` with `j < i`, of phases `φⱼ > ψ - 1`, so it has no nonzero map to
  -- `B⟦-1⟧ ∈ P (ψ - 1)`; hence `Eᵢ⟦1⟧` has no nonzero map to `B`
  have hE := s.leftOrthogonal_obj_of_lt_phase F i.castSucc (φ := ψ + ((-1 : ℤ) : ℝ))
    fun j hj ↦ by have := hψ j (Fin.castSucc_lt_castSucc_iff.1 hj); push_cast; linarith
  exact Triangle.mor₂_comp_injective _ hT <|
    (forall_shift_hom_eq_zero_iff (F.obj i.castSucc) B (add_neg_cancel (1 : ℤ))).2
      fun f ↦ hE f ((s.shift_int_iff _ _ _).2 hB)

/-- For a step `Eᵢ → Eᵢ₊₁` of a Harder–Narasimhan filtration for the slices of `s`,
postcomposition with it is injective on maps from an object `X` with no nonzero map to
`P (φᵢ - 1)`. -/
theorem comp_mor_injective_of_leftOrthogonal (F : HNFiltration s.P E) (i : Fin F.n) {X : C}
    (hX : (s.P (F.phase i - 1)).leftOrthogonal X) :
    Function.Injective fun f : X ⟶ F.obj i.castSucc ↦ f ≫ F.mor i := by
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  -- `X` has no nonzero map to `Aᵢ⟦-1⟧ ∈ P (φᵢ - 1)`
  exact Triangle.comp_mor₁_injective _ hT fun u ↦
    hX u (by simpa [sub_eq_add_neg] using (s.shift_int_iff _ (-1) _).2 (F.mem_factor i))

/-- For a step `Eᵢ → Eᵢ₊₁` of a Harder–Narasimhan filtration for the slices of `s`,
postcomposition with it is injective on maps from an object of `P φ` with `φᵢ - 1 < φ`. -/
theorem comp_mor_injective (F : HNFiltration s.P E) (i : Fin F.n) {φ : ℝ}
    (hφ : F.phase i - 1 < φ) {A : C} (hA : s.P φ A) :
    Function.Injective fun f : A ⟶ F.obj i.castSucc ↦ f ≫ F.mor i :=
  s.comp_mor_injective_of_leftOrthogonal F i fun _ f hB ↦ s.hom_eq_zero hφ hA hB f

/-- Postcomposition with the map `Eᵢ → E` of a Harder–Narasimhan filtration for the slices of `s`
is injective on maps from an object with no nonzero map to `P (φₗ - 1)` for any factor `Aₗ` with
`i ≤ l`. -/
theorem comp_ι_injective_of_leftOrthogonal (F : HNFiltration s.P E) (i : Fin (F.n + 1)) {W : C}
    (hW : ∀ l : Fin F.n, i ≤ l.castSucc → (s.P (F.phase l - 1)).leftOrthogonal W) :
    Function.Injective fun f : W ⟶ F.obj i ↦ f ≫ F.ι i :=
  F.comp_ι_injective i fun l hl f ↦ hW l hl f <| by
    simpa [sub_eq_add_neg] using (s.shift_int_iff (F.phase l) (-1) (F.factor l)).2 (F.mem_factor l)

/-- Postcomposition with the map `Eᵢ → E` of a Harder–Narasimhan filtration for the slices of `s`
is injective on maps from any object isomorphic to a step `Eₘ` with `m ≤ i`. -/
theorem comp_ι_injective_of_iso (F : HNFiltration s.P E) {m i : Fin (F.n + 1)} (hmi : m ≤ i)
    {W : C} (e : W ≅ F.obj m) : Function.Injective fun f : W ⟶ F.obj i ↦ f ≫ F.ι i :=
  -- `Eₘ` is built from the factors `Aₖ`, `k < m ≤ l`, of phases `φₖ > φₗ > φₗ - 1`
  s.comp_ι_injective_of_leftOrthogonal F i fun l hl ↦
    (s.P _).leftOrthogonal.prop_of_iso e.symm <| s.leftOrthogonal_obj_of_lt_phase F m fun k hk ↦ by
      linarith [F.phase_strictAnti (Fin.castSucc_lt_castSucc_iff.1 (hk.trans_le (hmi.trans hl)))]

/-- In every distinguished triangle `Eᵢ → Eᵢ₊₁ → Aᵢ → Eᵢ⟦1⟧` on the map `Eᵢ → Eᵢ₊₁` of a
Harder–Narasimhan filtration for the slices of `s`, the map `Eᵢ₊₁ → Aᵢ` is nonzero. -/
theorem mor₂_ne_zero_of_distTriang (F : HNFiltration s.P E) (i : Fin F.n)
    {g : F.obj i.succ ⟶ F.factor i} {k : F.factor i ⟶ (F.obj i.castSucc)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (F.mor i) g k ∈ distTriang C) : g ≠ 0 := fun hg ↦
  F.not_isZero_factor i ((IsZero.iff_id_eq_zero _).2
    (s.mor₂_comp_injective F i hT (fun j hj ↦ (F.phase_strictAnti hj).trans (lt_add_one _))
      (F.mem_factor i) (by simp [hg])))

/-- Every step `Eᵢ₊₁` after a factor of a Harder–Narasimhan filtration for the slices of `s` is
nonzero. -/
theorem not_isZero_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) : ¬ IsZero (F.obj i.succ) :=
  fun h ↦ by
    obtain ⟨g, k, hT⟩ := F.exists_distTriang i
    exact s.mor₂_ne_zero_of_distTriang F i hT (h.eq_of_src _ _)

/-- The first factor `A₀` of a Harder–Narasimhan filtration for the slices of `s` maps nonzero to
every step `Eᵢ` with `0 < i`. -/
theorem exists_hom_from_factor_zero_to_obj_ne_zero (F : HNFiltration s.P E)
    [NeZero F.n] (i : Fin (F.n + 1)) (hi : 0 < i) : ∃ f : F.factor 0 ⟶ F.obj i, f ≠ 0 := by
  obtain ⟨e⟩ := F.nonempty_iso_obj_one_factor_zero
  induction i using Fin.induction with
  | zero => exact absurd hi (lt_irrefl _)
  | succ i ih =>
    by_cases h0 : i = 0
    · subst h0
      exact ⟨e.inv, fun h ↦ F.not_isZero_factor 0 (IsZero.of_mono_eq_zero _ h)⟩
    obtain ⟨f, hf⟩ := ih (Fin.castSucc_pos_iff.2 (Fin.pos_iff_ne_zero.2 h0))
    exact ⟨f ≫ F.mor i, fun h ↦ hf (s.comp_mor_injective F i
      (by linarith [F.phase_le_phase_zero i]) (F.mem_factor 0) (by simpa using h))⟩

/-- The first factor `A₀` of a Harder–Narasimhan filtration for the slices of `s` maps nonzero to
the filtered object. -/
theorem exists_hom_from_factor_zero_ne_zero (F : HNFiltration s.P E) [NeZero F.n] :
    ∃ f : F.factor 0 ⟶ E, f ≠ 0 := by
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_to_obj_ne_zero F (Fin.last F.n) Fin.last_pos'
  exact ⟨f ≫ F.isoTop.hom, by simpa using hf⟩

/-- The filtered object maps nonzero to the last factor `Aₙ₋₁`, at the index `⊤`, of a
Harder–Narasimhan filtration for the slices of `s`. -/
theorem exists_hom_to_factor_last_ne_zero (F : HNFiltration s.P E) [NeZero F.n] :
    ∃ f : E ⟶ F.factor ⊤, f ≠ 0 := by
  obtain ⟨g, k, hT⟩ := F.exists_distTriang ⊤
  exact ⟨F.isoSuccTop.inv ≫ g, by simpa using s.mor₂_ne_zero_of_distTriang F _ hT⟩

/-- An object with a Harder–Narasimhan filtration for the slices of `s` with a factor is
nonzero. -/
theorem not_isZero_of_n_pos (F : HNFiltration s.P E) (hn : 0 < F.n) : ¬ IsZero E := fun hE ↦
  have := NeZero.of_pos hn
  s.not_isZero_obj_succ F ⊤ (hE.of_iso F.isoSuccTop)

/-- A Harder–Narasimhan filtration for the slices of `s` has no factor exactly when the filtered
object is zero. -/
theorem n_eq_zero_iff (F : HNFiltration s.P E) : F.n = 0 ↔ IsZero E :=
  ⟨F.isZero_of_n_eq_zero, fun hE ↦ Nat.eq_zero_of_not_pos fun hn ↦ s.not_isZero_of_n_pos F hn hE⟩

end Slicing

end TauCeti
