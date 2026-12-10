/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Phases

/-!
# Uniqueness of Harder–Narasimhan filtrations

Let `s` be a slicing of a pretriangulated category `C`. A Harder–Narasimhan filtration
`E₀ → E₁ → ⋯ → Eₙ ≅ E` of `E` for the slices of `s`, with `E₀` a zero object, factors
`A₀, …, Aₙ₋₁` and phases `φ₀ > ⋯ > φₙ₋₁`, is unique up to unique isomorphism (Bridgeland, the
paragraph after Definition 3.3). Filtrations of isomorphic objects `X ≅ Y` have the same number
of factors and the same phases, and their factors are isomorphic. Their steps are isomorphic by
isomorphisms `Eᵢ ≅ E'ᵢ` that commute with the maps `Eᵢ → X` and `E'ᵢ → Y` and with `X ≅ Y`, which
determine them, and with the maps `Eᵢ → Eᵢ₊₁` between steps. The category is only assumed
pretriangulated.

The factors of a chosen filtration are therefore the Harder–Narasimhan factors of `E`, up to
isomorphism.

## Main definitions

* `TauCeti.HNFiltration.ι`: the map `Eᵢ → E` from a step of a Harder–Narasimhan filtration to
  the filtered object.
* `TauCeti.Slicing.hnFiltration`: a Harder–Narasimhan filtration of `E` for the slices of `s`,
  chosen once for all.
* `TauCeti.Slicing.hnFactor`: the Harder–Narasimhan factors of `E`, the factors of
  `s.hnFiltration E`.

## Main results

* `TauCeti.HNFiltration.comp_ι_injective`: postcomposition with `Eᵢ → E` is injective on maps
  from an object with no nonzero map to any shifted later factor `Aⱼ⟦-1⟧`, `i ≤ j`.
* `TauCeti.Slicing.phiMinus_obj_succ`: the phase `φᵢ` is `φ⁻(Eᵢ₊₁)`.
* `TauCeti.Slicing.exists_iso_obj_castSucc_comp_mor`,
  `TauCeti.Slicing.nonempty_iso_factor_of_iso_obj_succ`: isomorphic steps `Eᵢ₊₁ ≅ E'ⱼ₊₁` of two
  filtrations come after isomorphic steps `Eᵢ ≅ E'ⱼ`, compatibly with the maps `Eᵢ → Eᵢ₊₁` and
  `E'ⱼ → E'ⱼ₊₁`, and after isomorphic factors of the same phase.
* `TauCeti.Slicing.val_eq_of_iso_obj`: isomorphic steps of two filtrations have the same index.
* Uniqueness, for filtrations `F` of `X` and `G` of `Y` and an isomorphism `X ≅ Y`:
  * `TauCeti.Slicing.n_eq_n`: they have the same number of factors;
  * `TauCeti.Slicing.phase_eq_phase`: they have the same phases;
  * `TauCeti.Slicing.nonempty_iso_factor`: they have isomorphic factors;
  * `TauCeti.Slicing.existsUnique_iso_obj_comp_ι`: their steps of the same index are isomorphic
    by a unique isomorphism that commutes with the maps to `X` and `Y`;
  * `TauCeti.Slicing.mor_comp_eq_hom_comp_mor`: such isomorphisms commute with the maps between
    steps.
* `TauCeti.Slicing.nonempty_iso_hnFactor`, `TauCeti.Slicing.nonempty_iso_hnFactor_of_iso`,
  `TauCeti.Slicing.nonempty_iso_hnFactor_shift`: the factors of any filtration of `E`, the
  Harder–Narasimhan factors of an object isomorphic to `E`, and the shifted Harder–Narasimhan
  factors of `E` are isomorphic to those of `E`, of `E`, and of the shift of `E`.
* `TauCeti.Slicing.n_eq_zero_iff`: a filtration of `E` has no factor exactly when `E` is zero.
* `TauCeti.Slicing.isZero_of_forall_P_isZero`: if the slices contain only zero objects, every
  object is zero; so the family of zero objects is a slicing only of a category whose objects are
  all zero.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraph after Definition 3.3.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace HNFiltration

variable {P : ℝ → ObjectProperty C} {E : C} (F : HNFiltration P E)

/-- The map `Eᵢ → E` from the step `Eᵢ` of a Harder–Narasimhan filtration to the filtered object:
the composite of the maps `Eᵢ → Eᵢ₊₁ → ⋯ → Eₙ` and of the isomorphism `Eₙ ≅ E`. -/
def ι (i : Fin (F.n + 1)) : F.obj i ⟶ E :=
  Fin.reverseInduction (motive := fun i ↦ F.obj i ⟶ E) F.isoTop.hom (fun i f ↦ F.mor i ≫ f) i

/-- `Eᵢ → E` is defined by descending induction from `Eₙ ≅ E`, through the maps `Eᵢ → Eᵢ₊₁`. -/
lemma ι_def (i : Fin (F.n + 1)) :
    F.ι i =
      Fin.reverseInduction (motive := fun i ↦ F.obj i ⟶ E) F.isoTop.hom (fun i f ↦ F.mor i ≫ f) i :=
  (rfl)

/-- The map from the last step `Eₙ` to `E` is the isomorphism `Eₙ ≅ E`. -/
@[simp]
lemma ι_last : F.ι (Fin.last F.n) = F.isoTop.hom := by
  rw [ι_def, Fin.reverseInduction_last]

/-- The map `Eᵢ → E` is `Eᵢ → Eᵢ₊₁` followed by `Eᵢ₊₁ → E`. -/
@[reassoc (attr := simp)]
lemma mor_ι (i : Fin F.n) : F.mor i ≫ F.ι i.succ = F.ι i.castSucc := by
  rw [ι_def, ι_def, Fin.reverseInduction_castSucc]

/-- Postcomposition with the map `Eᵢ → E` from a step of a Harder–Narasimhan filtration is
injective on maps from an object `W` with no nonzero map to `Aⱼ⟦-1⟧` for any factor `Aⱼ` with
`i ≤ j`. -/
theorem comp_ι_injective (i : Fin (F.n + 1)) {W : C}
    (hW : ∀ j : Fin F.n, i ≤ j.castSucc → ∀ f : W ⟶ (F.factor j)⟦(-1 : ℤ)⟧, f = 0) :
    Function.Injective fun f : W ⟶ F.obj i ↦ f ≫ F.ι i := by
  induction i using Fin.reverseInduction with
  | last =>
    intro f₁ f₂ h
    simpa using h
  | cast i ih =>
    have h₁ := ih fun j hj ↦ hW j (Fin.castSucc_le_succ i |>.trans hj)
    obtain ⟨g, k, hT⟩ := F.exists_distTriang i
    have h₂ : Function.Injective fun f : W ⟶ F.obj i.castSucc ↦ f ≫ F.mor i := by
      -- the function is the additive map `Preadditive.rightComp W (F.mor i)`, by definition of
      -- `rightComp`
      refine (injective_iff_map_eq_zero (Preadditive.rightComp W (F.mor i))).2 fun f hf ↦ ?_
      -- `Aᵢ⟦-1⟧ → Eᵢ → Eᵢ₊₁` is exact, and the first vertex of `Triangle.invRotate` is `Aᵢ⟦-1⟧`
      -- by definition, so `f` factors through a map `W → Aᵢ⟦-1⟧`, which is zero
      obtain ⟨u, rfl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f hf
      rw [hW i le_rfl u, zero_comp]
    intro f₁ f₂ h
    simp only [← F.mor_ι] at h
    exact h₂ (h₁ (by simpa only [Category.assoc] using h))

/-- An object with a Harder–Narasimhan filtration for a family `P` whose members contain only zero
objects is zero. -/
lemma isZero_of_forall_isZero (F : HNFiltration P E) (h : ∀ φ X, P φ X → IsZero X) : IsZero E :=
  F.isZero_of_n_eq_zero <| Nat.eq_zero_of_not_pos fun hn ↦
    F.not_isZero_factor ⟨0, hn⟩ (h _ _ (F.mem_factor _))

end HNFiltration

namespace Slicing

variable (s : Slicing C) {E X Y : C}

/-- The phase `φᵢ` of a Harder–Narasimhan filtration for the slices of `s` is the smallest phase
`φ` such that the step `Eᵢ₊₁` maps nonzero to an object of `P φ`. -/
theorem isLeast_phase_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) :
    IsLeast {φ | ∃ (B : C) (f : F.obj i.succ ⟶ B), s.P φ B ∧ f ≠ 0} (F.phase i) := by
  refine ⟨?_, fun φ ⟨B, f, hB, hf⟩ ↦ not_lt.1 fun h ↦ hf (s.leftOrthogonal_obj_of_lt_phase F i.succ
    (fun j hj ↦ h.trans_le (F.phase_strictAnti.antitone (Fin.castSucc_lt_succ_iff.1 hj))) f hB)⟩
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  exact ⟨_, g, F.mem_factor i, s.mor₂_ne_zero_of_distTriang F i hT⟩

/-- The phase `φᵢ` of a Harder–Narasimhan filtration for the slices of `s` is `φ⁻(Eᵢ₊₁)`. -/
theorem phiMinus_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) :
    s.phiMinus (F.obj i.succ) = F.phase i :=
  s.phiMinus_def.trans (s.isLeast_phase_obj_succ F i).csInf_eq

/-- Every step `Eᵢ₊₁` after a factor of a Harder–Narasimhan filtration for the slices of `s` is
nonzero. -/
theorem not_isZero_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) : ¬ IsZero (F.obj i.succ) :=
  fun h ↦ by
    obtain ⟨g, k, hT⟩ := F.exists_distTriang i
    exact s.mor₂_ne_zero_of_distTriang F i hT (h.eq_of_src _ _)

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

/-- Factors of two Harder–Narasimhan filtrations for the slices of `s` that precede isomorphic
steps `Eᵢ₊₁ ≅ E'ⱼ₊₁` have the same phase. -/
theorem phase_eq_of_iso_obj_succ (F : HNFiltration s.P X) (G : HNFiltration s.P Y) {i : Fin F.n}
    {j : Fin G.n} (e : F.obj i.succ ≅ G.obj j.succ) : F.phase i = G.phase j := by
  rw [← s.phiMinus_obj_succ F i, ← s.phiMinus_obj_succ G j, s.phiMinus_congr e]

/-- For Harder–Narasimhan filtrations `F` and `G` for the slices of `s` and a map
`f : Eᵢ₊₁ → E'ⱼ₊₁` between their steps, the composite `Eᵢ → Eᵢ₊₁ → E'ⱼ₊₁` factors through
`E'ⱼ → E'ⱼ₊₁` when the phase `ψⱼ` is less than the phase `φₗ` of every factor `Aₗ` with `l < i`. -/
theorem exists_comp_mor_eq_mor_comp (F : HNFiltration s.P X) (G : HNFiltration s.P Y)
    {i : Fin F.n} {j : Fin G.n} (f : F.obj i.succ ⟶ G.obj j.succ)
    (hψ : ∀ l : Fin F.n, l < i → G.phase j < F.phase l) :
    ∃ u : F.obj i.castSucc ⟶ G.obj j.castSucc, u ≫ G.mor j = F.mor i ≫ f := by
  obtain ⟨g, k, hT⟩ := G.exists_distTriang j
  -- `Eᵢ` is built from the factors `Aₗ`, `l < i`, of phases `φₗ > ψⱼ`, so it has no nonzero map
  -- to `A'ⱼ ∈ P ψⱼ`
  have h := s.leftOrthogonal_obj_of_lt_phase F i.castSucc (φ := G.phase j) fun l hl ↦
    hψ l (Fin.castSucc_lt_castSucc_iff.1 hl)
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT (F.mor i ≫ f) (h _ (G.mem_factor j))
  exact ⟨u, hu.symm⟩

/-- Two maps `u : Eᵢ → E'ⱼ` and `v : E'ⱼ → Eᵢ` that lift an isomorphism `e : Eᵢ₊₁ ≅ E'ⱼ₊₁` and
its inverse along the maps `Eᵢ → Eᵢ₊₁` and `E'ⱼ → E'ⱼ₊₁` compose to the identity of `Eᵢ`. -/
private lemma comp_eq_id_of_comp_mor_eq (F : HNFiltration s.P X) (G : HNFiltration s.P Y)
    {i : Fin F.n} {j : Fin G.n} (e : F.obj i.succ ≅ G.obj j.succ)
    {u : F.obj i.castSucc ⟶ G.obj j.castSucc} {v : G.obj j.castSucc ⟶ F.obj i.castSucc}
    (hu : u ≫ G.mor j = F.mor i ≫ e.hom) (hv : v ≫ F.mor i = G.mor j ≫ e.inv) :
    u ≫ v = 𝟙 _ :=
  s.comp_ι_injective_of_iso F le_rfl (Iso.refl _) (by
    simp only [← F.mor_ι, Category.assoc, reassoc_of% hv, reassoc_of% hu, e.hom_inv_id_assoc,
      Category.id_comp])

/-- **Uniqueness of Harder–Narasimhan filtrations, one step.** If the steps `Eᵢ₊₁` and `E'ⱼ₊₁`
of Harder–Narasimhan filtrations `F` and `G` for the slices of `s` are isomorphic by `e`, then so
are the steps `Eᵢ` and `E'ⱼ` before them, by an isomorphism that commutes with `e` and the maps
`Eᵢ → Eᵢ₊₁` and `E'ⱼ → E'ⱼ₊₁`. -/
theorem exists_iso_obj_castSucc_comp_mor (F : HNFiltration s.P X) (G : HNFiltration s.P Y)
    {i : Fin F.n} {j : Fin G.n} (e : F.obj i.succ ≅ G.obj j.succ) :
    ∃ e' : F.obj i.castSucc ≅ G.obj j.castSucc, e'.hom ≫ G.mor j = F.mor i ≫ e.hom := by
  have hφ := s.phase_eq_of_iso_obj_succ F G e
  obtain ⟨u, hu⟩ := s.exists_comp_mor_eq_mor_comp F G e.hom fun l hl ↦
    hφ.symm.trans_lt (F.phase_strictAnti hl)
  obtain ⟨v, hv⟩ := s.exists_comp_mor_eq_mor_comp G F e.inv fun l hl ↦
    hφ.trans_lt (G.phase_strictAnti hl)
  exact ⟨⟨u, v, s.comp_eq_id_of_comp_mor_eq F G e hu hv,
    s.comp_eq_id_of_comp_mor_eq G F e.symm (by simpa using hv) (by simpa using hu)⟩, hu⟩

/-- The factors `Aᵢ` and `A'ⱼ` of two Harder–Narasimhan filtrations for the slices of `s` before
isomorphic steps `Eᵢ₊₁ ≅ E'ⱼ₊₁` are isomorphic. -/
theorem nonempty_iso_factor_of_iso_obj_succ (F : HNFiltration s.P X) (G : HNFiltration s.P Y)
    {i : Fin F.n} {j : Fin G.n} (e : F.obj i.succ ≅ G.obj j.succ) :
    Nonempty (F.factor i ≅ G.factor j) := by
  obtain ⟨e', he'⟩ := s.exists_iso_obj_castSucc_comp_mor F G e
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  obtain ⟨g', k', hT'⟩ := G.exists_distTriang j
  obtain ⟨eT, -, -⟩ := exists_iso_of_arrow_iso _ _ hT hT' (Arrow.isoMk' _ _ e' e he')
  -- the third vertices of the two triangles are `Aᵢ` and `A'ⱼ`, by definition of `Triangle.π₃`
  -- and `Triangle.mk`
  exact ⟨Triangle.π₃.mapIso eT⟩

/-- Isomorphic steps `Eᵢ ≅ E'ⱼ` of two Harder–Narasimhan filtrations for the slices of `s` have the
same index: `i = j` as natural numbers. -/
theorem val_eq_of_iso_obj (F : HNFiltration s.P X) (G : HNFiltration s.P Y) {i : Fin (F.n + 1)}
    {j : Fin (G.n + 1)} (e : F.obj i ≅ G.obj j) : (i : ℕ) = j := by
  induction i using Fin.induction generalizing j with
  | zero =>
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · rfl
    · exact absurd (F.isZero_obj_zero.of_iso e.symm) (s.not_isZero_obj_succ G j)
  | succ i ih =>
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · exact absurd (G.isZero_obj_zero.of_iso e) (s.not_isZero_obj_succ F i)
    · obtain ⟨e', -⟩ := s.exists_iso_obj_castSucc_comp_mor F G e
      simpa using ih e'

/-- **Uniqueness of Harder–Narasimhan filtrations: the number of factors.** Harder–Narasimhan
filtrations of isomorphic objects for the slices of `s` have the same number of factors. -/
theorem n_eq_n (F : HNFiltration s.P X) (G : HNFiltration s.P Y) (e : X ≅ Y) : F.n = G.n := by
  simpa using s.val_eq_of_iso_obj F G (F.isoTop ≪≫ e ≪≫ G.isoTop.symm)

/-- **Uniqueness of Harder–Narasimhan filtrations: the steps.** For Harder–Narasimhan filtrations
of `X` and `Y` for the slices of `s` and an isomorphism `e₀ : X ≅ Y`, the steps `Eᵢ` and `E'ⱼ` of
the same index `i = j` are isomorphic by a unique isomorphism that commutes with `e₀` and the maps
`Eᵢ → X` and `E'ⱼ → Y`. -/
theorem existsUnique_iso_obj_comp_ι (F : HNFiltration s.P X) (G : HNFiltration s.P Y) (e₀ : X ≅ Y)
    {i : Fin (F.n + 1)} {j : Fin (G.n + 1)} (h : (i : ℕ) = j) :
    ∃! e : F.obj i ≅ G.obj j, e.hom ≫ G.ι j = F.ι i ≫ e₀.hom := by
  have hn := s.n_eq_n F G e₀
  have key (i : Fin (F.n + 1)) : ∀ j : Fin (G.n + 1), (i : ℕ) = j →
      ∃ e : F.obj i ≅ G.obj j, e.hom ≫ G.ι j = F.ι i ≫ e₀.hom := by
    induction i using Fin.reverseInduction with
    | last =>
      intro j hj
      obtain rfl : j = Fin.last G.n := Fin.ext (by rw [Fin.val_last, ← hj, Fin.val_last, hn])
      exact ⟨F.isoTop ≪≫ e₀ ≪≫ G.isoTop.symm, by simp⟩
    | cast i ih =>
      intro j hj
      obtain ⟨j, rfl⟩ := (Fin.exists_castSucc_eq (i := j)).2 fun hl ↦ by
        rw [hl, Fin.val_castSucc, Fin.val_last, ← hn] at hj
        exact i.isLt.ne hj
      obtain ⟨e, he⟩ := ih j.succ (by simpa using hj)
      obtain ⟨e', he'⟩ := s.exists_iso_obj_castSucc_comp_mor F G e
      exact ⟨e', by rw [← G.mor_ι, reassoc_of% he', he, F.mor_ι_assoc]⟩
  obtain ⟨e, he⟩ := key i j h
  exact ⟨e, he, fun e' he' ↦ Iso.ext (s.comp_ι_injective_of_iso G le_rfl e (he'.trans he.symm))⟩

/-- **Uniqueness of Harder–Narasimhan filtrations: the maps between steps.** For
Harder–Narasimhan filtrations of `X` and `Y` for the slices of `s` and a map `g : X ⟶ Y`, an
isomorphism `Eᵢ ≅ E'ⱼ` and a map `Eᵢ₊₁ → E'ⱼ₊₁` between steps that commute with `g` and the maps to
`X` and `Y` also commute with the maps `Eᵢ → Eᵢ₊₁` and `E'ⱼ → E'ⱼ₊₁`. -/
theorem mor_comp_eq_hom_comp_mor (F : HNFiltration s.P X) (G : HNFiltration s.P Y) {g : X ⟶ Y}
    {i : Fin F.n} {j : Fin G.n} {e : F.obj i.castSucc ≅ G.obj j.castSucc}
    {e' : F.obj i.succ ⟶ G.obj j.succ} (he : e.hom ≫ G.ι j.castSucc = F.ι i.castSucc ≫ g)
    (he' : e' ≫ G.ι j.succ = F.ι i.succ ≫ g) : F.mor i ≫ e' = e.hom ≫ G.mor j :=
  s.comp_ι_injective_of_iso G (Fin.castSucc_le_succ j) e (by simp [he, he'])

/-- **Uniqueness of Harder–Narasimhan filtrations: the phases.** For Harder–Narasimhan filtrations
of isomorphic objects for the slices of `s`, the phases `φᵢ` and `ψⱼ` of the same index `i = j` are
equal. -/
theorem phase_eq_phase (F : HNFiltration s.P X) (G : HNFiltration s.P Y) (e₀ : X ≅ Y)
    {i : Fin F.n} {j : Fin G.n} (h : (i : ℕ) = j) : F.phase i = G.phase j := by
  obtain ⟨e, -⟩ := (s.existsUnique_iso_obj_comp_ι F G e₀ (i := i.succ) (j := j.succ)
    (by simpa using h)).exists
  exact s.phase_eq_of_iso_obj_succ F G e

/-- **Uniqueness of Harder–Narasimhan filtrations: the factors.** For Harder–Narasimhan
filtrations of isomorphic objects for the slices of `s`, the factors `Aᵢ` and `A'ⱼ` of the same
index `i = j` are isomorphic. -/
theorem nonempty_iso_factor (F : HNFiltration s.P X) (G : HNFiltration s.P Y) (e₀ : X ≅ Y)
    {i : Fin F.n} {j : Fin G.n} (h : (i : ℕ) = j) : Nonempty (F.factor i ≅ G.factor j) := by
  obtain ⟨e, -⟩ := (s.existsUnique_iso_obj_comp_ι F G e₀ (i := i.succ) (j := j.succ)
    (by simpa using h)).exists
  exact s.nonempty_iso_factor_of_iso_obj_succ F G e

/-- A Harder–Narasimhan filtration for the slices of `s` has no factor exactly when the filtered
object is zero. -/
theorem n_eq_zero_iff (F : HNFiltration s.P E) : F.n = 0 ↔ IsZero E :=
  ⟨F.isZero_of_n_eq_zero, fun hE ↦ Nat.eq_zero_of_not_pos fun hn ↦ s.not_isZero_of_n_pos F hn hE⟩

/-- A Harder–Narasimhan filtration of `E` for the slices of `s`, chosen once for all. Any other
one has the same number of factors (`TauCeti.Slicing.n_eq_n`) and the same phases
(`TauCeti.Slicing.phase_eq_phase`), and isomorphic factors and steps. -/
noncomputable def hnFiltration (E : C) : HNFiltration s.P E :=
  (s.nonempty_hnFiltration E).some

/-- `s.hnFiltration E` is the filtration chosen from `s.nonempty_hnFiltration E`. -/
lemma hnFiltration_def (E : C) : s.hnFiltration E = (s.nonempty_hnFiltration E).some :=
  (rfl)

/-- The Harder–Narasimhan factors `A₀, …, Aₙ₋₁` of `E` for the slices of `s`: the factors of the
chosen filtration `s.hnFiltration E`. Up to isomorphism they are the factors of every
Harder–Narasimhan filtration of `E` (`TauCeti.Slicing.nonempty_iso_hnFactor`). -/
noncomputable def hnFactor (E : C) (i : Fin (s.hnFiltration E).n) : C :=
  (s.hnFiltration E).factor i

/-- `s.hnFactor E i` is the factor `Aᵢ` of `s.hnFiltration E`. -/
lemma hnFactor_def (i : Fin (s.hnFiltration E).n) :
    s.hnFactor E i = (s.hnFiltration E).factor i :=
  (rfl)

/-- The Harder–Narasimhan factor `Aᵢ` of `E` lies in the slice of the phase `φᵢ` of
`s.hnFiltration E`. -/
lemma mem_hnFactor (i : Fin (s.hnFiltration E).n) :
    s.P ((s.hnFiltration E).phase i) (s.hnFactor E i) := by
  rw [hnFactor_def]
  exact (s.hnFiltration E).mem_factor i

/-- The Harder–Narasimhan factors of `E` are nonzero. -/
lemma not_isZero_hnFactor (i : Fin (s.hnFiltration E).n) : ¬ IsZero (s.hnFactor E i) := by
  rw [hnFactor_def]
  exact (s.hnFiltration E).not_isZero_factor i

/-- The factor `Aᵢ` of any Harder–Narasimhan filtration of `E` for the slices of `s` is
isomorphic to the Harder–Narasimhan factor of `E` of the same index. -/
theorem nonempty_iso_hnFactor (F : HNFiltration s.P E) {i : Fin F.n}
    {j : Fin (s.hnFiltration E).n} (h : (i : ℕ) = j) : Nonempty (F.factor i ≅ s.hnFactor E j) := by
  rw [hnFactor_def]
  exact s.nonempty_iso_factor F _ (Iso.refl E) h

/-- Isomorphic objects have isomorphic Harder–Narasimhan factors, index by index. -/
theorem nonempty_iso_hnFactor_of_iso {E' : C} (e : E ≅ E') {i : Fin (s.hnFiltration E).n}
    {j : Fin (s.hnFiltration E').n} (h : (i : ℕ) = j) :
    Nonempty (s.hnFactor E i ≅ s.hnFactor E' j) := by
  rw [hnFactor_def, hnFactor_def]
  exact s.nonempty_iso_factor _ _ e h

/-- `E⟦a⟧` has as many Harder–Narasimhan factors as `E`. -/
@[simp]
theorem hnFiltration_n_shift (a : ℤ) : (s.hnFiltration (E⟦a⟧)).n = (s.hnFiltration E).n :=
  (s.n_eq_n _ ((s.hnFiltration E).shift a fun φ X ↦ (s.shift_int_iff φ a X).2) (Iso.refl _)).trans
    (HNFiltration.shift_n ..)

/-- The Harder–Narasimhan phases of `E⟦a⟧` are those of `E` increased by `a`, index by index. -/
theorem hnFiltration_phase_shift (a : ℤ) {i : Fin (s.hnFiltration E).n}
    {j : Fin (s.hnFiltration (E⟦a⟧)).n} (h : (i : ℕ) = j) :
    (s.hnFiltration (E⟦a⟧)).phase j = (s.hnFiltration E).phase i + a := by
  have hP : ∀ (φ : ℝ) (X : C), s.P φ X → s.P (φ + a) (X⟦a⟧) := fun φ X ↦ (s.shift_int_iff φ a X).2
  rw [← s.phase_eq_phase ((s.hnFiltration E).shift a hP) _ (Iso.refl _)
    (i := i.cast ((s.hnFiltration E).shift_n a hP).symm) (by simpa using h),
    HNFiltration.shift_phase_eq_add, Fin.cast_cast, Fin.cast_eq_self]

/-- The Harder–Narasimhan factors of `E⟦a⟧` are those of `E` shifted by `a`, index by index. -/
theorem nonempty_iso_hnFactor_shift (a : ℤ) {i : Fin (s.hnFiltration E).n}
    {j : Fin (s.hnFiltration (E⟦a⟧)).n} (h : (i : ℕ) = j) :
    Nonempty (s.hnFactor (E⟦a⟧) j ≅ (s.hnFactor E i)⟦a⟧) := by
  rw [s.hnFactor_def i]
  -- `(s.hnFiltration E).shift a _` has the indices of `s.hnFiltration E`, by definition of
  -- `HNFiltration.shift`
  obtain ⟨e⟩ := s.nonempty_iso_hnFactor
    ((s.hnFiltration E).shift a fun φ X ↦ (s.shift_int_iff φ a X).2) (i := i) h
  rw [HNFiltration.shift_factor] at e
  exact ⟨e.symm⟩

/-- **The family of zero objects is a slicing only of a category whose objects are all zero.** If
every slice of `s` contains only zero objects, every object of `C` is zero. -/
theorem isZero_of_forall_P_isZero (h : ∀ φ X, s.P φ X → IsZero X) (E : C) : IsZero E :=
  (s.hnFiltration E).isZero_of_forall_isZero h

end Slicing

end TauCeti
