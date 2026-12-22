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

* `TauCeti.Slicing.hnFiltration`: a Harder–Narasimhan filtration of `E` for the slices of `s`,
  chosen once for all.
* `TauCeti.Slicing.hnFactor`: the Harder–Narasimhan factors of `E`, the factors of
  `s.hnFiltration E`.

## Main results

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
* `TauCeti.Slicing.exists_iso_obj`: two Harder–Narasimhan filtrations of `E` have the same number
  of factors, and a family of isomorphic steps compatible with their maps and with the
  identifications of their last steps with `E`.
* `TauCeti.Slicing.nonempty_iso_hnFactor`, `TauCeti.Slicing.nonempty_iso_hnFactor_of_iso`,
  `TauCeti.Slicing.nonempty_iso_hnFactor_shift`: the factors of any filtration of `E`, the
  Harder–Narasimhan factors of an object isomorphic to `E`, and the shifted Harder–Narasimhan
  factors of `E` are isomorphic to those of `E`, of `E`, and of the shift of `E`.
* `TauCeti.Slicing.hnFiltration_n_shift`, `TauCeti.Slicing.hnFiltration_phase_shift`: `E⟦a⟧` has
  as many Harder–Narasimhan factors as `E`, with phases increased by `a`.

## Implementation notes

`TauCeti.Slicing.exists_iso_obj` is proved by an induction on the number of factors that peels
off the last step, through the truncations `TauCeti.HNFiltration.truncate`. The other uniqueness
statements descend from the top step along the maps `Eᵢ → X`, one step at a time
(`TauCeti.Slicing.exists_iso_obj_castSucc_comp_mor`). Only the hom-vanishing axiom of the slicing
and the long exact hom sequences of distinguished triangles are used, so no octahedral axiom is
needed.

The steps and factors of an index `i` of `F` and `j` of `G` are compared when `(i : ℕ) = j`, since
the indices of the two filtrations live in `Fin (F.n + 1)` and `Fin (G.n + 1)`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraph after Definition 3.3.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable (s : Slicing C) {E X Y : C}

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
    ∃ u : F.obj i.castSucc ⟶ G.obj j.castSucc, u ≫ G.mor j = F.mor i ≫ f :=
  -- `Eᵢ` is built from the factors `Aₗ`, `l < i`, of phases `φₗ > ψⱼ`, so it has no nonzero map
  -- to `P ψⱼ`
  G.exists_comp_mor_eq j (s.leftOrthogonal_obj_of_lt_phase F i.castSucc fun l hl ↦
    hψ l (Fin.castSucc_lt_castSucc_iff.1 hl)) _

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
  simpa using (⟨Triangle.π₃.mapIso eT⟩ : Nonempty _)

/-- Isomorphic steps `Eᵢ ≅ E'ⱼ` of two Harder–Narasimhan filtrations for the slices of `s` have the
same index: `i = j` as natural numbers. -/
theorem val_eq_of_iso_obj (F : HNFiltration s.P X) (G : HNFiltration s.P Y) {i : Fin (F.n + 1)}
    {j : Fin (G.n + 1)} (e : F.obj i ≅ G.obj j) : (i : ℕ) = j := by
  induction i using Fin.induction generalizing j with
  | zero =>
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · simp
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
      obtain rfl : j = Fin.last G.n := by grind
      exact ⟨F.isoTop ≪≫ e₀ ≪≫ G.isoTop.symm, by simp⟩
    | cast i ih =>
      intro j hj
      obtain ⟨j, rfl⟩ := (Fin.exists_castSucc_eq (i := j)).2 (by grind)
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

/-- The step `Eₙ₋₁` before the last of a Harder–Narasimhan filtration for the slices of `s` with a
factor has no nonzero map to an object of `P φ` for `φ ≤ φₙ₋₁`. -/
private lemma leftOrthogonal_obj_castSucc_top (F : HNFiltration s.P E) [NeZero F.n] {φ : ℝ}
    (hφ : φ ≤ F.phase ⊤) : (s.P φ).leftOrthogonal (F.obj (⊤ : Fin F.n).castSucc) :=
  s.leftOrthogonal_obj_of_lt_phase F _ fun _ hj ↦
    hφ.trans_lt (F.phase_strictAnti (Fin.castSucc_lt_castSucc_iff.1 hj))

/-- The map `Eₙ₋₁ → E` of a Harder–Narasimhan filtration `F` with a factor factors through the
corresponding map `E'ₘ₋₁ → E` of any other filtration `G` of `E`. -/
private lemma exists_comp_mor_top (F G : HNFiltration s.P E) [NeZero F.n] [NeZero G.n] :
    ∃ u : F.obj (⊤ : Fin F.n).castSucc ⟶ G.obj (⊤ : Fin G.n).castSucc,
      u ≫ G.mor ⊤ ≫ G.isoSuccTop.hom = F.mor ⊤ ≫ F.isoSuccTop.hom := by
  obtain ⟨g, h, hT⟩ := G.exists_distTriang ⊤
  -- both last phases are `φ⁻(E)`, so `Eₙ₋₁` has no nonzero map to the last factor of `G`
  have hφ : G.phase ⊤ ≤ F.phase ⊤ := by
    rw [← s.phiMinus_eq_phase F, ← s.phiMinus_eq_phase G]
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT (F.mor ⊤ ≫ F.isoSuccTop.hom ≫ G.isoSuccTop.inv)
    (s.leftOrthogonal_obj_castSucc_top F hφ _ (G.mem_factor ⊤))
  exact ⟨u, by simpa using hu.symm =≫ G.isoSuccTop.hom⟩

/-- The steps `Eₙ₋₁` and `E'ₘ₋₁` before the last of two Harder–Narasimhan filtrations of `E` with
a factor are isomorphic, compatibly with their maps to `E`. -/
private lemma exists_iso_obj_castSucc_top (F G : HNFiltration s.P E) [NeZero F.n] [NeZero G.n] :
    ∃ u : F.obj (⊤ : Fin F.n).castSucc ≅ G.obj (⊤ : Fin G.n).castSucc,
      u.hom ≫ G.mor ⊤ ≫ G.isoSuccTop.hom = F.mor ⊤ ≫ F.isoSuccTop.hom := by
  obtain ⟨u, hu⟩ := s.exists_comp_mor_top F G
  obtain ⟨w, hw⟩ := s.exists_comp_mor_top G F
  -- `u ≫ w` and `𝟙` agree after `Eₙ₋₁ → Eₙ`, which is injective on maps from `Eₙ₋₁`
  have inj (F : HNFiltration s.P E) [NeZero F.n] :=
    s.comp_mor_injective_of_leftOrthogonal F ⊤ (s.leftOrthogonal_obj_castSucc_top F (by linarith))
  refine ⟨⟨u, w, inj F ?_, inj G ?_⟩, hu⟩
  · simp only [← cancel_mono F.isoSuccTop.hom, Category.assoc, hw, hu, Category.id_comp]
  · simp only [← cancel_mono G.isoSuccTop.hom, Category.assoc, hu, hw, Category.id_comp]

/-- **Uniqueness of Harder–Narasimhan filtrations** (Bridgeland, the paragraph after
Definition 3.3). Two Harder–Narasimhan filtrations `F` and `G` of `E` for the slices of `s` have
the same number of factors, and there are isomorphisms `e i j : Eᵢ ≅ E'ⱼ` between their steps of
the same index, `(i : ℕ) = j`, which commute with the maps `Eᵢ → Eᵢ₊₁` and `E'ⱼ → E'ⱼ₊₁` and with
the identifications of the last steps with `E`. -/
theorem exists_iso_obj (F G : HNFiltration s.P E) :
    ∃ (_ : F.n = G.n)
      (e : ∀ (i : Fin (F.n + 1)) (j : Fin (G.n + 1)), (i : ℕ) = j → (F.obj i ≅ G.obj j)),
      (∀ (i : Fin F.n) (j : Fin G.n) (h : (i : ℕ) = j),
        F.mor i ≫ (e i.succ j.succ (by simpa using h)).hom =
          (e i.castSucc j.castSucc (by simpa using h)).hom ≫ G.mor j) ∧
      ∀ h, (e (Fin.last F.n) (Fin.last G.n) h).hom ≫ G.isoTop.hom = F.isoTop.hom := by
  obtain ⟨k, hk⟩ : ∃ k, F.n = k := ⟨_, rfl⟩
  induction k generalizing E with
  | zero =>
    -- `E` is zero, so both filtrations have no factors and all their steps are zero
    have hE := F.isZero_of_n_eq_zero hk
    have hG : G.n = 0 := Nat.eq_zero_of_not_pos fun h ↦ s.not_isZero_of_n_pos G h hE
    have hF₀ (i : Fin (F.n + 1)) : IsZero (F.obj i) := by
      rw [show i = 0 from Fin.ext (by omega)]
      exact F.isZero_obj_zero
    have hG₀ (j : Fin (G.n + 1)) : IsZero (G.obj j) := by
      rw [show j = 0 from Fin.ext (by omega)]
      exact G.isZero_obj_zero
    exact ⟨hk.trans hG.symm, fun i j _ ↦ (hF₀ i).iso (hG₀ j), fun i ↦ (Fin.cast hk i).elim0,
      fun _ ↦ (hF₀ _).eq_of_src _ _⟩
  | succ k ih =>
    have : NeZero F.n := ⟨by omega⟩
    have hE := s.not_isZero_of_n_pos F (by omega)
    have : NeZero G.n := ⟨(G.n_pos hE).ne'⟩
    -- the steps before the last are isomorphic over `E`; truncating there, the induction
    -- hypothesis compares the remaining filtrations
    obtain ⟨u, hu⟩ := s.exists_iso_obj_castSucc_top F G
    obtain ⟨hn, e, he, he'⟩ := ih (F.truncate (⊤ : Fin F.n).castSucc)
      ((G.truncate (⊤ : Fin G.n).castSucc).ofIso u.symm) (by simp [Fin.val_top]; omega)
    simp only [HNFiltration.ofIso_n, HNFiltration.truncate_n, Fin.val_castSucc,
      Fin.val_top] at hn
    have hFG : F.n = G.n := by have := G.n_pos hE; omega
    -- the truncation of `G` is a filtration of `G.obj ⊤.castSucc`, so its last step is that
    -- object by definition, and its identification with `F.obj ⊤.castSucc` is `u.symm`
    have key : (e ⟨(⊤ : Fin F.n), by simp [Fin.val_top]⟩ ⟨(⊤ : Fin G.n), by simp [Fin.val_top]⟩
        (by simp [hFG])).hom = u.hom :=
      ((Iso.comp_hom_eq_id _).1 (he' (by simpa using hn))).trans (Category.comp_id u.hom)
    refine ⟨hFG, fun i j hij ↦ if hi : (i : ℕ) < F.n then
        e ⟨i, by simp [Fin.val_top]; omega⟩ ⟨j, by simp [Fin.val_top]; omega⟩ hij else
        eqToIso (congrArg F.obj (Fin.ext (by simp; omega))) ≪≫ F.isoTop ≪≫ G.isoTop.symm ≪≫
          eqToIso (congrArg G.obj (Fin.ext (by simp; omega))), fun i j hij ↦ ?_, fun _ ↦ ?_⟩
    · by_cases hi : (i : ℕ) + 1 < F.n
      · simp only [Fin.val_succ, Fin.val_castSucc, hi, show (i : ℕ) < F.n by omega, ↓reduceDIte]
        -- the steps and maps of the truncations are those of `F` and `G` by definition
        exact he ⟨i, by simp [Fin.val_top]; omega⟩ ⟨j, by simp [Fin.val_top]; omega⟩ hij
      · obtain rfl : i = ⊤ := Fin.ext (by simp [Fin.val_top]; omega)
        obtain rfl : j = ⊤ := Fin.ext (by simp [Fin.val_top]; omega)
        simp only [Fin.val_succ, Fin.val_castSucc, hi, show ((⊤ : Fin F.n) : ℕ) < F.n by omega,
          ↓reduceDIte]
        rw [key, ← cancel_mono G.isoSuccTop.hom]
        simpa using hu.symm
    · simp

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

/-- The Harder–Narasimhan factors of `E` for the slices of `s` are nonzero. -/
lemma not_isZero_hnFactor (i : Fin (s.hnFiltration E).n) : ¬ IsZero (s.hnFactor E i) := by
  rw [hnFactor_def]
  exact (s.hnFiltration E).not_isZero_factor i

/-- The factor `Aᵢ` of any Harder–Narasimhan filtration of `E` for the slices of `s` is
isomorphic to the Harder–Narasimhan factor of `E` of the same index. -/
theorem nonempty_iso_hnFactor (F : HNFiltration s.P E) {i : Fin F.n}
    {j : Fin (s.hnFiltration E).n} (h : (i : ℕ) = j) : Nonempty (F.factor i ≅ s.hnFactor E j) := by
  rw [hnFactor_def]
  exact s.nonempty_iso_factor F _ (Iso.refl E) h

/-- Isomorphic objects have isomorphic Harder–Narasimhan factors for the slices of `s`, index by
index. -/
theorem nonempty_iso_hnFactor_of_iso {E' : C} (e : E ≅ E') {i : Fin (s.hnFiltration E).n}
    {j : Fin (s.hnFiltration E').n} (h : (i : ℕ) = j) :
    Nonempty (s.hnFactor E i ≅ s.hnFactor E' j) := by
  rw [hnFactor_def, hnFactor_def]
  exact s.nonempty_iso_factor _ _ e h

/-- `E⟦a⟧` has as many Harder–Narasimhan factors for the slices of `s` as `E`. -/
@[simp]
theorem hnFiltration_n_shift (a : ℤ) : (s.hnFiltration (E⟦a⟧)).n = (s.hnFiltration E).n :=
  (s.n_eq_n _ ((s.hnFiltration E).shift a fun φ X ↦ (s.shift_int_iff φ a X).2) (Iso.refl _)).trans
    (HNFiltration.shift_n ..)

/-- The Harder–Narasimhan phases of `E⟦a⟧` for the slices of `s` are those of `E` increased by
`a`, index by index. -/
theorem hnFiltration_phase_shift (a : ℤ) {i : Fin (s.hnFiltration E).n}
    {j : Fin (s.hnFiltration (E⟦a⟧)).n} (h : (i : ℕ) = j) :
    (s.hnFiltration (E⟦a⟧)).phase j = (s.hnFiltration E).phase i + a := by
  have hP : ∀ (φ : ℝ) (X : C), s.P φ X → s.P (φ + a) (X⟦a⟧) := fun φ X ↦ (s.shift_int_iff φ a X).2
  simpa using (s.phase_eq_phase ((s.hnFiltration E).shift a hP) (s.hnFiltration (E⟦a⟧))
    (Iso.refl _) (i := i.cast ((s.hnFiltration E).shift_n a hP).symm) (by simpa using h)).symm

/-- The Harder–Narasimhan factors of `E⟦a⟧` for the slices of `s` are those of `E` shifted by `a`,
index by index. -/
theorem nonempty_iso_hnFactor_shift (a : ℤ) {i : Fin (s.hnFiltration E).n}
    {j : Fin (s.hnFiltration (E⟦a⟧)).n} (h : (i : ℕ) = j) :
    Nonempty (s.hnFactor (E⟦a⟧) j ≅ (s.hnFactor E i)⟦a⟧) := by
  have hP : ∀ (φ : ℝ) (X : C), s.P φ X → s.P (φ + a) (X⟦a⟧) := fun φ X ↦ (s.shift_int_iff φ a X).2
  obtain ⟨e⟩ := s.nonempty_iso_hnFactor ((s.hnFiltration E).shift a hP)
    (i := i.cast ((s.hnFiltration E).shift_n a hP).symm) (by simpa using h)
  exact ⟨(by simpa [hnFactor_def] using e : _ ≅ _).symm⟩

end Slicing

end TauCeti
