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

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), 5–57, Proposition 1.3.2, which
  characterizes degeneration by strictness of the differential. The criterion here is stated with
  cohomology classes of the quotients instead.
-/

public section

open CategoryTheory Limits

open TauCeti (eIntHomOfLE)

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

variable (G : EInt ⥤ CochainComplex C ℤ) [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)]

/-- **Degeneration at the first page.** The spectral sequence of `G` degenerates at its first page,
page `2` in the indexing of `CochainComplex.spectralSequence`, if and only if all the maps
`H^n(G_{q+1}/G_a) ⟶ H^n(G_{q+1}/G_q)` for `a ≤ q` are epimorphisms. -/
theorem spectralSequence_degeneratesAt_two_iff_forall_epi :
    (spectralSequence G).DegeneratesAt 2 ↔ ∀ (a q n : ℤ) (h : a ≤ q),
      Epi (HomologicalComplex.homologyMap
        (cokernelMapOfLE G h (show q ≤ q + 1 by lia)) n) := by
  simp only [epi_homologyMap_cokernelMapOfLE_iff]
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
      have := (epi_homologyMap_cokernelMapOfLE_iff G (show q - t ≤ q by lia)
        (show q ≤ q + 1 by lia) n).2 (ih (by lia))
      have h0 := (spectralSequence_page_d_eq_zero_iff G (t + 2) (by lia) (n - q) q
        (q - (t + 1 : ℕ)) (q - t) n (by push_cast; lia) (by lia) (by lia)).1 (hG _ (by lia) _ _)
      exact (cancel_epi _).1 (h0.trans comp_zero.symm)
  · intro h r hr i j
    by_cases hij : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j
    · obtain ⟨p, q⟩ := i
      obtain rfl : (p + r, q - r + 1) = j := by
        rw [← hij, Prod.mk_add_mk, add_sub_assoc', sub_add]
        congr 1; lia
      rw [spectralSequence_page_d_eq_zero_iff G r hr p q _ _ _ rfl rfl rfl, h _ q (p + q) (by lia),
        comp_zero]
    · exact ((spectralSequence G).page r).shape _ _ hij

end CochainComplex
