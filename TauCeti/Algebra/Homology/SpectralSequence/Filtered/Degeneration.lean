/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page
public import TauCeti.Algebra.Homology.SpectralSequence.Tower

/-!
# Degeneration at the first page of the spectral sequence of a filtered complex

Let `G : EInt ⥤ CochainComplex C ℤ` be a functor with monomorphic transition maps, for instance the
functor of an increasing filtration. The first page of `CochainComplex.spectralSequence G`, which is
page `2` in its indexing, consists of the cohomology of the graded pieces `G_{q+1}/G_q`. This file
proves that the spectral sequence degenerates at that page if and only if every class in
`H^n(G_{q+1}/G_q)` lifts to `H^n(G_{q+1}/G_a)` for all `a ≤ q`.

## Main results

* `CochainComplex.spectralSequence_degeneratesAt_two_iff_forall_epi`: the criterion.
-/

public section

open CategoryTheory Limits

open TauCeti (eIntHomOfLE)

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

variable (G : EInt ⥤ CochainComplex C ℤ) [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)]

/-- The connecting map `H^n(G_c/G_b) ⟶ H^{n+1}(G_b/G_a)`. -/
private noncomputable abbrev gradedδ {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℤ) :
    (cokernel (G.map (eIntHomOfLE hbc))).homology n ⟶
      (cokernel (G.map (eIntHomOfLE hab))).homology (n + 1) :=
  (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE hab))
    (G.map (eIntHomOfLE hbc))).δ n (n + 1) rfl

/-- The connecting map `H^n(G_c/G_b) ⟶ H^{n+1}(G_b/G_a)` vanishes if and only if
`H^n(G_c/G_a) ⟶ H^n(G_c/G_b)` is an epimorphism. -/
private lemma gradedδ_eq_zero_iff_epi {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℤ) :
    gradedδ G hab hbc n = 0 ↔
      Epi (HomologicalComplex.homologyMap (cokernelMapOfLE G hab hbc) n) := by
  -- The two presentations of `G_c/G_a` agree since morphisms of `EInt` are unique.
  have he : cokernelMapOfLE G hab hbc =
      (cokernelIsoOfEq (by rw [← G.map_comp]; rfl)).inv ≫
        (TauCeti.cokernelCompSequence (G.map (eIntHomOfLE hab)) (G.map (eIntHomOfLE hbc))).g := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    simp
  rw [← ((TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE hab))
    (G.map (eIntHomOfLE hbc))).homology_exact₃ n (n + 1) rfl).epi_f_iff, he,
    HomologicalComplex.homologyMap_comp]
  exact (epi_comp_iff_of_epi _ _).symm

/-- The differential of page `r` at `(p, q)` vanishes if and only if the connecting map
`H^n(G_{q+1}/G_q) ⟶ H^{n+1}(G_q/G_{q-r+1})` vanishes on the image of `H^n(G_{q+1}/G_{q-r+2})`. -/
private lemma page_d_eq_zero_iff (r : ℤ) (hr : 2 ≤ r) (p q a b n : ℤ) (ha : a = q - r + 1)
    (hb : b = q - r + 2) (hn : n = p + q) :
    ((spectralSequence G).page r).d (p, q) (p + r, q - r + 1) = 0 ↔
      HomologicalComplex.homologyMap
        (cokernelMapOfLE G (show b ≤ q by lia) (show q ≤ q + 1 by lia)) n ≫
          gradedδ G (show a ≤ q by lia) (show q ≤ q + 1 by lia) n = 0 := by
  subst ha hb
  have h₂ : q - r + 1 ≤ q := by lia
  have h₃ : q ≤ q + r - 1 := by lia
  have h₄ : q + 1 ≤ q + r - 1 := by lia
  have h₉ : q ≤ q + 1 := by lia
  -- The ladder from the triple `(q - r + 1, q, q + 1)` to the triple `(q - r + 1, q, q + r - 1)`.
  let φ := TauCeti.cokernelCompSequenceMap (a := G.map (eIntHomOfLE h₂))
    (b := G.map (eIntHomOfLE h₉)) (a' := G.map (eIntHomOfLE h₂)) (b' := G.map (eIntHomOfLE h₃))
    (𝟙 _) (𝟙 _) (G.map (eIntHomOfLE h₄)) (by simp) (by rw [Category.id_comp, ← G.map_comp]; rfl)
  have hφδ := HomologicalComplex.HomologySequence.δ_naturality φ
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₂)) (G.map (eIntHomOfLE h₉)))
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₂)) (G.map (eIntHomOfLE h₃)))
    n (n + 1) rfl
  have hφ : φ.τ₁ = 𝟙 _ := by simp [φ]
  rw [hφ, HomologicalComplex.homologyMap_id, Category.comp_id] at hφδ
  have hfac : cokernel.map (G.map (eIntHomOfLE (show q - r + 2 ≤ q + 1 by lia)))
      (G.map (eIntHomOfLE h₃)) (G.map (eIntHomOfLE (show q - r + 2 ≤ q by lia)))
      (G.map (eIntHomOfLE h₄)) (by simp only [← G.map_comp]; rfl) =
      cokernelMapOfLE G (show q - r + 2 ≤ q by lia) h₉ ≫ φ.τ₃ := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    simp [φ]
  rw [← cancel_epi (toSpectralSequencePageX G r hr (p, q) (q - r + 2) (q + 1) rfl rfl n hn),
    ← cancel_mono (fromSpectralSequencePageX G r hr (p + r, q - r + 1) (q - r + 1) q rfl
      (by dsimp; lia) (n + 1) (by dsimp; lia)), comp_zero, zero_comp, Category.assoc,
    d_fromSpectralSequencePageX G r hr p q (q - r + 1) q (q + r - 1) rfl rfl rfl n hn,
    toSpectralSequencePageX_fromSpectralSequencePageX_assoc G r hr (p, q) (q - r + 2) q
      (q + 1) (q + r - 1) rfl rfl rfl rfl n hn, hfac, HomologicalComplex.homologyMap_comp,
    Category.assoc, ← hφδ]

/-- The spectral sequence of `G` degenerates at its first page if and only if all the connecting
maps `H^n(G_{q+1}/G_q) ⟶ H^{n+1}(G_q/G_a)` vanish. -/
private lemma degeneratesAt_two_iff_gradedδ :
    (spectralSequence G).DegeneratesAt 2 ↔ ∀ (a q n : ℤ) (h : a ≤ q),
      gradedδ G h (show q ≤ q + 1 by lia) n = 0 := by
  rw [(spectralSequence G).degeneratesAt_iff 2 le_rfl]
  constructor
  · intro hG a q n h
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, a = q - t := ⟨(q - a).toNat, by lia⟩
    induction t with
    | zero =>
      have : IsIso (G.map (eIntHomOfLE h)) := by
        -- Here `a = q - 0`, and the only morphism between equal objects of `EInt` is `eqToHom`.
        rw [show eIntHomOfLE h = eqToHom (by simp) from Subsingleton.elim _ _]
        infer_instance
      exact ((HomologicalComplex.homologyFunctor C _ (n + 1)).map_isZero
        (isZero_cokernel_of_epi _)).eq_of_tgt _ _
    | succ t ih =>
      have := (gradedδ_eq_zero_iff_epi G (show q - t ≤ q by lia) (show q ≤ q + 1 by lia) n).1
        (ih (by lia))
      have h0 := (page_d_eq_zero_iff G (t + 2) (by lia) (n - q) q (q - (t + 1 : ℕ)) (q - t) n
        (by push_cast; lia) (by lia) (by lia)).1 (hG _ (by lia) _ _)
      exact (cancel_epi _).1 (h0.trans comp_zero.symm)
  · intro h r hr i j
    by_cases hij : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j
    · obtain ⟨p, q⟩ := i
      obtain rfl : (p + r, q - r + 1) = j := by
        rw [← hij, Prod.mk_add_mk, add_sub_assoc', sub_add]
        congr 1; lia
      rw [page_d_eq_zero_iff G r hr p q _ _ _ rfl rfl rfl, h _ q (p + q) (by lia), comp_zero]
    · exact ((spectralSequence G).page r).shape _ _ hij

/-- **Degeneration at the first page.** The spectral sequence of `G` degenerates at its first page,
page `2` in the indexing of `CochainComplex.spectralSequence`, if and only if all the maps
`H^n(G_{q+1}/G_a) ⟶ H^n(G_{q+1}/G_q)` for `a ≤ q` are epimorphisms. -/
theorem spectralSequence_degeneratesAt_two_iff_forall_epi :
    (spectralSequence G).DegeneratesAt 2 ↔ ∀ (a q n : ℤ) (h : a ≤ q),
      Epi (HomologicalComplex.homologyMap
        (cokernelMapOfLE G h (show q ≤ q + 1 by lia)) n) := by
  simp only [degeneratesAt_two_iff_gradedδ, gradedδ_eq_zero_iff_epi]

end CochainComplex
