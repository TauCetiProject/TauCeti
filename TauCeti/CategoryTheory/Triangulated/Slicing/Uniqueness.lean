/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Phases

/-!
# Uniqueness of Harder–Narasimhan filtrations

Let `s` be a slicing of a pretriangulated category `C`. Every object `E` has a Harder–Narasimhan
filtration `0 = E₀ → E₁ → ⋯ → Eₙ ≅ E` for the slices of `s`, and it is unique up to isomorphism
(Bridgeland, the paragraph after Definition 3.3): two filtrations `F` and `G` of `E` have the same
number of factors, and there are isomorphisms `Eᵢ ≅ E'ᵢ` between their steps that commute with the
maps `Eᵢ → Eᵢ₊₁` and with the identifications of the last steps with `E`. So the two filtrations
have isomorphic factors and the same phases.

## Main results

* `TauCeti.Slicing.exists_iso_obj`: two Harder–Narasimhan filtrations of `E` have the same number
  of factors, and isomorphic steps compatible with their maps and with the identifications of
  their last steps with `E`.
* `TauCeti.Slicing.n_eq`: they have the same number of factors.
* `TauCeti.Slicing.nonempty_factor_iso`: their factors of the same index are isomorphic.
* `TauCeti.Slicing.phase_eq`: their phases of the same index are equal.

## Implementation notes

The proof of `TauCeti.Slicing.exists_iso_obj` is an induction on the number of factors that
peels off the last step. Both last phases are `φ⁻(E)`, so the step `Eₙ₋₁`, whose factors
have phases above `φ⁻(E)`, has no nonzero map to the last factor of the other filtration. The long
exact hom sequences of the two last triangles then give mutually inverse maps between the steps
before the last over `E`, and the truncations of the filtrations at these steps are filtrations of
isomorphic objects with fewer factors. Only the hom-vanishing axiom of the slicing and the long
exact hom sequences of distinguished triangles are used, so no octahedral axiom is needed.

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

variable (s : Slicing C) {E : C}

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

/-- Two Harder–Narasimhan filtrations of `E` for the slices of `s` have the same number of
factors. -/
theorem n_eq (F G : HNFiltration s.P E) : F.n = G.n :=
  (s.exists_iso_obj F G).1

/-- The factors of the same index of two Harder–Narasimhan filtrations of `E` for the slices of `s`
are isomorphic. -/
theorem nonempty_factor_iso (F G : HNFiltration s.P E) {i : Fin F.n} {j : Fin G.n}
    (h : (i : ℕ) = j) : Nonempty (F.factor i ≅ G.factor j) := by
  obtain ⟨-, e, he, -⟩ := s.exists_iso_obj F G
  obtain ⟨_, _, hF⟩ := F.exists_distTriang i
  obtain ⟨_, _, hG⟩ := G.exists_distTriang j
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hF hG _ _ (he i j h))⟩

/-- The phases of the same index of two Harder–Narasimhan filtrations of `E` for the slices of `s`
are equal. -/
theorem phase_eq (F G : HNFiltration s.P E) {i : Fin F.n} {j : Fin G.n} (h : (i : ℕ) = j) :
    F.phase i = G.phase j := by
  obtain ⟨e⟩ := s.nonempty_factor_iso F G h
  have hA : s.P (F.phase i) (G.factor j) := (s.P _).prop_of_iso e (F.mem_factor i)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact G.not_isZero_factor j (s.isZero_of_lt hlt (G.mem_factor j) hA)
  · exact G.not_isZero_factor j (s.isZero_of_lt hlt hA (G.mem_factor j))

end Slicing

end TauCeti
