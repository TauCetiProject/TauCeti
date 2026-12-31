/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Hom
import Mathlib.Data.Finset.Grade
import TauCeti.Data.Finset.Card

/-!
# Lifting obstructions for maps of hypercubes of chain complexes

A map of hypercubes of chain complexes `F : (C, D) → (C', D')` has a component
`F_{S,T} : C S → C' T` for every pair of vertices `S ⊆ T`, subject to the relation
`∑_U D'_{U,T} ∘ F_{S,U} = ∑_U F_{U,T} ∘ D_{S,U}` (`TauCeti.ChainHypercube.Hom`). The total map of
`F` is filtered by the length `#(T \ S)` of its components: the components of length zero are
chain maps between the vertex complexes, and those of length `k` are higher homotopies. This file
develops the obstruction theory for building such a map one length at a time, which is how a
comparison of total complexes is constructed from a leading identification of the vertices.

For an arbitrary family `f` of components, `TauCeti.ChainHypercube.homObstruction H H' f S T` is
the failure `∑_U D'_{U,T} ∘ f_{S,U} - ∑_U f_{U,T} ∘ D_{S,U}` of the relation at `(S, T)`. Suppose
that it vanishes on all pairs of length less than `k`. Then at each pair `(S, T)` of length `k`:

* it is a cycle: `D'_{T,T} ∘ O + O ∘ D_{S,S} = 0` for `O = homObstruction H H' f S T`
  (`TauCeti.ChainHypercube.arrow_comp_homObstruction_add_homObstruction_comp_arrow`);
* changing the components of length `k` by `g` changes it by `D'_{T,T} ∘ g - g ∘ D_{S,S}`
  (`TauCeti.ChainHypercube.homObstruction_eq_arrow_comp_sub_comp_arrow`);
* so the components of length `k` can be changed to make the relation hold up to length `k`
  exactly when every obstruction of length `k` has the form `D'_{T,T} ∘ g - g ∘ D_{S,S}`
  (`TauCeti.ChainHypercube.exists_homObstruction_eq_zero_iff`).

In other words the obstruction is a cycle of the two-periodic complex of linear maps
`C S → C' T` whose differentials are `g ↦ D'_{T,T} ∘ g + g ∘ D_{S,S}` and
`g ↦ D'_{T,T} ∘ g - g ∘ D_{S,S}`, the latter being the differential whose cycles are the
chain maps, and it must be a boundary for the lift to exist. Hypercubes carry no grading, so
this is the ungraded form of the filtered `Hom` complex, with the signs absorbed into the
relation as in Manolescu and Ozsváth. When these complexes have no homology in the relevant
spot for all pairs of length at least `k`, every family satisfying the relation below length `k`
extends to a map of hypercubes (`TauCeti.ChainHypercube.exists_hom_of_homObstruction_eq_zero`).
In particular chain maps between the vertex complexes extend
(`TauCeti.ChainHypercube.Hom.exists_arrow_self_eq`). When these vertex maps are
quasi-isomorphisms, `TauCeti.ChainHypercube.Hom.bijective_homologyMap_total` applied to the
extension shows that its total map is a quasi-isomorphism of the total complexes.

## Main definitions

* `TauCeti.ChainHypercube.homObstruction H H' f S T`: the obstruction to the relation of a map
  of hypercubes at `(S, T)` for a family of components `f`.

## Main results

* `TauCeti.ChainHypercube.exists_hom_arrow_eq_iff`: a family of components vanishing off `S ⊆ T`
  is the family of a map of hypercubes exactly when all its obstructions vanish.
* `TauCeti.ChainHypercube.arrow_comp_homObstruction_add_homObstruction_comp_arrow`: the first
  nonvanishing obstructions are cycles.
* `TauCeti.ChainHypercube.exists_homObstruction_eq_zero_iff`: the components of the next length
  can be chosen exactly when the obstructions of that length are boundaries.
* `TauCeti.ChainHypercube.exists_hom_of_homObstruction_eq_zero`: if the obstruction complexes
  have no homology from length `k` on, a family satisfying the relation below length `k` extends
  to a map of hypercubes.
* `TauCeti.ChainHypercube.exists_hom_of_comp_arrow_eq_id`,
  `TauCeti.ChainHypercube.exists_hom_of_arrow_comp_eq_id`: a single obstruction, from `∅` to the
  whole index set, can be removed if a first edge map of the source has a left inverse, or a last
  edge map of the target has a right inverse.
* `TauCeti.ChainHypercube.Hom.exists_arrow_self_eq`: if the obstruction complexes have no homology,
  chain maps between the vertex complexes extend to maps of hypercubes.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes and maps between them).
-/

public section

open Finset Function LinearMap

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [Semiring R] [Fintype ι] {C C' : Finset ι → Type*}
  [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)] [∀ S, AddCommGroup (C' S)]
  [∀ S, Module R (C' S)] (H : ChainHypercube R C) (H' : ChainHypercube R C')

/-- The **obstruction** to the relation of a map of hypercubes from `H` to `H'` at the pair of
vertices `(S, T)`, for a family `f` of components `f_{S,T} : C S → C' T`: the difference
`∑_U D'_{U,T} ∘ f_{S,U} - ∑_U f_{U,T} ∘ D_{S,U}`. The family is the family of a map of hypercubes
exactly when these all vanish (`TauCeti.ChainHypercube.exists_hom_arrow_eq_iff`). -/
def homObstruction (f : ∀ S T, C S →ₗ[R] C' T) (S T : Finset ι) : C S →ₗ[R] C' T :=
  ∑ U, H'.arrow U T ∘ₗ f S U - ∑ U, f U T ∘ₗ H.arrow S U

variable {H H'}

theorem homObstruction_def (f : ∀ S T, C S →ₗ[R] C' T) (S T : Finset ι) :
    homObstruction H H' f S T = ∑ U, H'.arrow U T ∘ₗ f S U - ∑ U, f U T ∘ₗ H.arrow S U :=
  (rfl)

/-- The obstruction of a family of components vanishing off `S ⊆ T` vanishes off `S ⊆ T`. -/
theorem homObstruction_eq_zero_of_not_subset {f : ∀ S T, C S →ₗ[R] C' T}
    (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0) {S T : Finset ι} (h : ¬S ⊆ T) :
    homObstruction H H' f S T = 0 := by
  rw [homObstruction_def, sum_comp_eq_zero_of_not_subset hf H'.arrow_eq_zero h,
    sum_comp_eq_zero_of_not_subset H.arrow_eq_zero hf h, sub_zero]

@[simp]
theorem homObstruction_zero : homObstruction H H' (0 : ∀ S T, C S →ₗ[R] C' T) = 0 := by
  funext S T
  simp [homObstruction_def]

@[simp]
theorem homObstruction_neg (f : ∀ S T, C S →ₗ[R] C' T) :
    homObstruction H H' (-f) = -homObstruction H H' f := by
  funext S T
  simp only [homObstruction_def, Pi.neg_apply, comp_neg, neg_comp, sum_neg_distrib]
  abel

@[simp]
theorem homObstruction_add (f g : ∀ S T, C S →ₗ[R] C' T) :
    homObstruction H H' (f + g) = homObstruction H H' f + homObstruction H H' g := by
  funext S T
  simp only [homObstruction_def, Pi.add_apply, comp_add, add_comp, sum_add_distrib]
  abel

@[simp]
theorem homObstruction_sub (f g : ∀ S T, C S →ₗ[R] C' T) :
    homObstruction H H' (f - g) = homObstruction H H' f - homObstruction H H' g := by
  funext S T
  simp only [homObstruction_def, Pi.sub_apply, comp_sub, sub_comp, sum_sub_distrib]
  abel

/-- The components of a map of hypercubes have no obstructions. -/
@[simp]
theorem Hom.homObstruction_arrow (F : Hom H H') : homObstruction H H' F.arrow = 0 :=
  funext₂ fun S T ↦ sub_eq_zero.2 (F.sum_comp_arrow_eq_sum_arrow_comp S T)

/-- The obstructions are the components of `D' ∘ f - f ∘ D`, for the total differentials `D`
and `D'` and the map `f` of total complexes assembled from the components. -/
theorem ofBlocks_homObstruction (f : ∀ S T, C S →ₗ[R] C' T) :
    ofBlocks (homObstruction H H' f) = H'.total ∘ₗ ofBlocks f - ofBlocks f ∘ₗ H.total := by
  rw [total_def, total_def, ofBlocks_comp_ofBlocks, ofBlocks_comp_ofBlocks, ← ofBlocks_sub]
  exact congrArg ofBlocks (funext₂ fun S T ↦ by rw [homObstruction_def, Pi.sub_apply, Pi.sub_apply])

/-- **The obstructions anticommute with the differentials**: for every family of components,
`∑_U D'_{U,T} ∘ O_{S,U} + ∑_U O_{U,T} ∘ D_{S,U} = 0`, where `O` is the family of obstructions.
This is the component form of `D' ∘ (D' ∘ f - f ∘ D) + (D' ∘ f - f ∘ D) ∘ D = 0`. -/
theorem sum_arrow_comp_homObstruction_add_sum_homObstruction_comp_arrow
    (f : ∀ S T, C S →ₗ[R] C' T) (S T : Finset ι) :
    ∑ U, H'.arrow U T ∘ₗ homObstruction H H' f S U +
      ∑ U, homObstruction H H' f U T ∘ₗ H.arrow S U = 0 := by
  have h : H'.total ∘ₗ ofBlocks (homObstruction H H' f) +
      ofBlocks (homObstruction H H' f) ∘ₗ H.total = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp [ofBlocks_homObstruction]
  rw [total_def, total_def, ofBlocks_comp_ofBlocks, ofBlocks_comp_ofBlocks, ← ofBlocks_add,
    ← ofBlocks_zero] at h
  exact congr_fun₂ (ofBlocks_injective h) S T

section Length

variable [DecidableEq ι]

/-- **The first obstructions are cycles**: if the obstructions of a family of components
vanishing off `S ⊆ T` vanish on all pairs shorter than `(S, T)`, then the obstruction `O` at
`(S, T)` satisfies `D'_{T,T} ∘ O + O ∘ D_{S,S} = 0`. -/
theorem arrow_comp_homObstruction_add_homObstruction_comp_arrow {f : ∀ S T, C S →ₗ[R] C' T}
    (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0) {S T : Finset ι}
    (hk : ∀ ⦃S' T'⦄, S' ⊆ T' → #(T' \ S') < #(T \ S) → homObstruction H H' f S' T' = 0) :
    H'.arrow T T ∘ₗ homObstruction H H' f S T + homObstruction H H' f S T ∘ₗ H.arrow S S =
      0 := by
  have hO : ∀ ⦃S T⦄, ¬S ⊆ T → homObstruction H H' f S T = 0 := fun _ _ ↦
    homObstruction_eq_zero_of_not_subset hf
  rw [← sum_arrow_comp_homObstruction_add_sum_homObstruction_comp_arrow f S T,
    sum_comp_eq_self_comp hO H'.arrow_eq_zero
      fun U hSU hUT ↦ hk hSU (card_sdiff_lt_card_sdiff_of_ssubset_right hSU hUT),
    sum_comp_eq_comp_self H.arrow_eq_zero hO
      fun U hSU hUT ↦ hk hUT (card_sdiff_lt_card_sdiff_of_ssubset_left hSU hUT)]

/-- **Changing the components of one length**: if the family `g` vanishes except on the pairs
`S ⊆ T` of length `#(T \ S) = m`, then at a pair `(S, T)` with `#(T \ S) ≤ m` its obstruction is
`D'_{T,T} ∘ g_{S,T} - g_{S,T} ∘ D_{S,S}`. So changing the components of length `m` of a family
leaves the shorter obstructions unchanged and changes those of length `m` by such a term. -/
theorem homObstruction_eq_arrow_comp_sub_comp_arrow {m : ℕ} {g : ∀ S T, C S →ₗ[R] C' T}
    (hg : ∀ ⦃S T⦄, ¬(S ⊆ T ∧ #(T \ S) = m) → g S T = 0) {S T : Finset ι} (hm : #(T \ S) ≤ m) :
    homObstruction H H' g S T = H'.arrow T T ∘ₗ g S T - g S T ∘ₗ H.arrow S S := by
  have hg' : ∀ ⦃S T⦄, ¬S ⊆ T → g S T = 0 := fun S T h ↦ hg fun h' ↦ h h'.1
  rw [homObstruction_def,
    sum_comp_eq_self_comp hg' H'.arrow_eq_zero fun U hSU hUT ↦ hg fun h ↦ by
      have := card_sdiff_lt_card_sdiff_of_ssubset_right hSU hUT
      omega,
    sum_comp_eq_comp_self H.arrow_eq_zero hg' fun U hSU hUT ↦ hg fun h ↦ by
      have := card_sdiff_lt_card_sdiff_of_ssubset_left hSU hUT
      omega]

/-- **The lifting step**: suppose that the obstructions of a family `f` of components vanish on
all pairs `S ⊆ T` of length less than `m`. Then the components of length `m` can be changed so
that the obstructions vanish on all pairs of length at most `m` exactly when every obstruction
`O` of length `m`, at `(S, T)`, has the form `D'_{T,T} ∘ g - g ∘ D_{S,S}`. -/
theorem exists_homObstruction_eq_zero_iff {m : ℕ} {f : ∀ S T, C S →ₗ[R] C' T}
    (hm : ∀ ⦃S T⦄, S ⊆ T → #(T \ S) < m → homObstruction H H' f S T = 0) :
    (∃ f' : ∀ S T, C S →ₗ[R] C' T, (∀ ⦃S T⦄, ¬(S ⊆ T ∧ #(T \ S) = m) → f' S T = f S T) ∧
        ∀ ⦃S T⦄, S ⊆ T → #(T \ S) ≤ m → homObstruction H H' f' S T = 0) ↔
      ∀ ⦃S T⦄, S ⊆ T → #(T \ S) = m →
        ∃ g : C S →ₗ[R] C' T, H'.arrow T T ∘ₗ g - g ∘ₗ H.arrow S S = homObstruction H H' f S T := by
  constructor
  · rintro ⟨f', hf', hf'm⟩ S T hST hcard
    -- The family `f - f'` vanishes except in length `m`, where it is the required `g`.
    refine ⟨f S T - f' S T, ?_⟩
    have hg : ∀ ⦃S T⦄, ¬(S ⊆ T ∧ #(T \ S) = m) → (f - f') S T = 0 := fun S T h ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, hf' h, sub_self]
    have h := homObstruction_eq_arrow_comp_sub_comp_arrow (H := H) (H' := H') hg hcard.le
    simp only [homObstruction_sub, Pi.sub_apply, hf'm hST hcard.le, sub_zero] at h
    exact h.symm
  · intro h
    classical
    have h' : ∀ S T, S ⊆ T → #(T \ S) = m → ∃ g : C S →ₗ[R] C' T,
        H'.arrow T T ∘ₗ g - g ∘ₗ H.arrow S S = homObstruction H H' f S T :=
      fun S T hST hcard ↦ h hST hcard
    choose! g hg using h'
    -- Subtract the chosen `g` in length `m`.
    let g' : ∀ S T, C S →ₗ[R] C' T := fun S T ↦ if S ⊆ T ∧ #(T \ S) = m then g S T else 0
    have hg' : ∀ ⦃S T⦄, ¬(S ⊆ T ∧ #(T \ S) = m) → g' S T = 0 := fun S T h ↦ by simp [g', h]
    refine ⟨f - g', fun S T h ↦ by rw [Pi.sub_apply, Pi.sub_apply, hg' h, sub_zero],
      fun S T hST hcard ↦ ?_⟩
    rw [homObstruction_sub, Pi.sub_apply, Pi.sub_apply,
      homObstruction_eq_arrow_comp_sub_comp_arrow hg' hcard, sub_eq_zero]
    rcases hcard.lt_or_eq with hcard | hcard
    · rw [hm hST hcard, hg' fun h ↦ hcard.ne h.2, comp_zero, zero_comp, sub_zero]
    · rw [← hg S T hST hcard]
      simp [g', hST, hcard]

/-- **Vanishing obstruction groups give lifts**: suppose that the obstructions of a family `f`
of components vanishing off `S ⊆ T` vanish on all pairs of length less than `k`, and that for
every pair `S ⊆ T` of length at least `k` each linear map `g : C S → C' T` with
`D'_{T,T} ∘ g + g ∘ D_{S,S} = 0` has the form `D'_{T,T} ∘ h - h ∘ D_{S,S}`. Then there is a map
of hypercubes from `H` to `H'` whose components of length less than `k` are those of `f`. -/
theorem exists_hom_of_homObstruction_eq_zero (k : ℕ) {f : ∀ S T, C S →ₗ[R] C' T}
    (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (hk : ∀ ⦃S T⦄, S ⊆ T → #(T \ S) < k → homObstruction H H' f S T = 0)
    (hH : ∀ ⦃S T⦄, S ⊆ T → k ≤ #(T \ S) → ∀ g : C S →ₗ[R] C' T,
      H'.arrow T T ∘ₗ g + g ∘ₗ H.arrow S S = 0 →
        ∃ h : C S →ₗ[R] C' T, H'.arrow T T ∘ₗ h - h ∘ₗ H.arrow S S = g) :
    ∃ F : Hom H H', ∀ ⦃S T⦄, #(T \ S) < k → F.arrow S T = f S T := by
  -- Lift one length at a time, from `k` up to `k + n`.
  have key (n : ℕ) : ∃ f' : ∀ S T, C S →ₗ[R] C' T, (∀ ⦃S T⦄, ¬S ⊆ T → f' S T = 0) ∧
      (∀ ⦃S T⦄, #(T \ S) < k → f' S T = f S T) ∧
      ∀ ⦃S T⦄, S ⊆ T → #(T \ S) < k + n → homObstruction H H' f' S T = 0 := by
    induction n with
    | zero => exact ⟨f, hf, fun _ _ _ ↦ rfl, hk⟩
    | succ n ih =>
      obtain ⟨f', hf', hff', hk'⟩ := ih
      obtain ⟨f'', hf''f', hk''⟩ := (exists_homObstruction_eq_zero_iff hk').2
        fun S T hST hcard ↦ hH hST (by omega) _
          (arrow_comp_homObstruction_add_homObstruction_comp_arrow hf'
            fun _ _ h h' ↦ hk' h (hcard ▸ h'))
      refine ⟨f'', fun S T h ↦ ?_, fun S T h ↦ ?_, fun S T hST h ↦ hk'' hST (by omega)⟩
      · rw [hf''f' fun h' ↦ h h'.1, hf' h]
      · rw [hf''f' fun h' ↦ by omega, hff' h]
  -- Past the dimension of the cube every obstruction vanishes.
  obtain ⟨f', hf', hff', hk'⟩ := key (Fintype.card ι + 1)
  refine ⟨⟨f', hf', fun S T hST ↦ sub_eq_zero.1 (hk' hST ?_)⟩, hff'⟩
  have := card_le_univ (T \ S)
  omega

end Length

/-- **Maps of hypercubes are the families with no obstructions**: a family of components
vanishing off `S ⊆ T` is the family of components of a map of hypercubes exactly when all its
obstructions vanish. -/
theorem exists_hom_arrow_eq_iff {f : ∀ S T, C S →ₗ[R] C' T}
    (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0) :
    (∃ F : Hom H H', F.arrow = f) ↔ ∀ S T, homObstruction H H' f S T = 0 := by
  constructor
  · rintro ⟨F, rfl⟩ S T
    rw [F.homObstruction_arrow, Pi.zero_apply, Pi.zero_apply]
  · exact fun h ↦ ⟨⟨f, hf, fun S T _ ↦ sub_eq_zero.1 (h S T)⟩, rfl⟩

/-! ### An obstruction along the long diagonal

Suppose that the only obstruction of a family of components is the one from `∅` to the whole index
set, along the long diagonal of the cube. It can be removed by changing one component of length one
less, if an edge map at one end of the diagonal has a one-sided inverse and the vertex differential
at the other end of that edge vanishes. The relation of the edge then shows that the differential at
the end of the diagonal vanishes too, and so does the composite of the obstruction with the
differential at the opposite end, since the obstruction is a cycle. -/

section Diagonal

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Changing a single component of a family.** Suppose that, for the family `g` whose only
component is `φ` at the pair `A ⊆ B`, the obstructions of `f` and `g` cancel at all pairs. Then
changing the component of `f` at `(A, B)` gives a map of hypercubes. -/
private theorem exists_hom_of_homObstruction_add_eq_zero {f : ∀ S T, C S →ₗ[R] C' T}
    (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0) {A B : Finset ι} (hAB : A ⊆ B) (φ : C A →ₗ[R] C' B)
    (h : ∀ g : ∀ S T, C S →ₗ[R] C' T, g A B = φ → (∀ ⦃S T⦄, ¬(S = A ∧ T = B) → g S T = 0) →
      ∀ S T, homObstruction H H' f S T + homObstruction H H' g S T = 0) :
    ∃ F : Hom H H', ∀ ⦃S T⦄, ¬(S = A ∧ T = B) → F.arrow S T = f S T := by
  classical
  let g : ∀ S T, C S →ₗ[R] C' T := Pi.single A (Pi.single B φ)
  have hgφ : g A B = φ := by simp only [g, Pi.single_eq_same]
  have hg ⦃S T : Finset ι⦄ (hST : ¬(S = A ∧ T = B)) : g S T = 0 := by
    by_cases hS : S = A
    · subst hS
      simp only [g, Pi.single_eq_same, Pi.single_eq_of_ne fun hT ↦ hST ⟨rfl, hT⟩]
    · simp only [g, Pi.single_eq_of_ne hS, Pi.zero_apply]
  have hfg ⦃S T : Finset ι⦄ (hST : ¬S ⊆ T) : (f + g) S T = 0 := by
    rw [Pi.add_apply, Pi.add_apply, hf hST, hg ?_, add_zero]
    rintro ⟨rfl, rfl⟩
    exact hST hAB
  obtain ⟨F, hF⟩ := (exists_hom_arrow_eq_iff (H := H) (H' := H') hfg).2 fun S T ↦ by
    rw [homObstruction_add, Pi.add_apply, Pi.add_apply, h g hgφ hg]
  exact ⟨F, fun S T hST ↦ by rw [hF, Pi.add_apply, Pi.add_apply, hg hST, add_zero]⟩

omit [DecidableEq ι] in
/-- If the obstructions of a family of components vanish except possibly the one from `∅` to the
whole index set, then that one is a cycle. -/
private theorem arrow_comp_homObstruction_add_homObstruction_comp_arrow_empty_univ
    {f : ∀ S T, C S →ₗ[R] C' T} (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (h : ∀ ⦃S T⦄, ¬(S = ∅ ∧ T = univ) → homObstruction H H' f S T = 0) :
    H'.arrow univ univ ∘ₗ homObstruction H H' f ∅ univ +
      homObstruction H H' f ∅ univ ∘ₗ H.arrow ∅ ∅ = 0 := by
  classical
  refine arrow_comp_homObstruction_add_homObstruction_comp_arrow hf fun S T _ hlt ↦ h ?_
  rintro ⟨rfl, rfl⟩
  exact hlt.false

omit [DecidableEq ι] in
/-- **An obstruction along the long diagonal, and a first edge with a left inverse.** Suppose that
the obstructions of a family `f` of components vanish except possibly the one from `∅` to the whole
index set, that the differential of `H` at `{v}` vanishes, and that the edge map of `H` from `∅` to
`{v}` has a linear left inverse. Then changing the component of `f` from `{v}` to the whole index
set gives a map of hypercubes. -/
theorem exists_hom_of_comp_arrow_eq_id {f : ∀ S T, C S →ₗ[R] C' T}
    (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (h : ∀ ⦃S T⦄, ¬(S = ∅ ∧ T = univ) → homObstruction H H' f S T = 0) {v : ι}
    (hv : H.arrow {v} {v} = 0) {K : C {v} →ₗ[R] C ∅}
    (hK : K ∘ₗ H.arrow ∅ {v} = LinearMap.id) :
    ∃ F : Hom H H', ∀ ⦃S T⦄, ¬(S = {v} ∧ T = univ) → F.arrow S T = f S T := by
  classical
  -- The differential of `H` at `∅` vanishes, by the relation of the edge.
  have hempty : H.arrow ∅ ∅ = 0 := by
    have he := H.arrow_comp_arrow_add_arrow_comp_arrow_of_covBy (empty_covBy_singleton v)
    rw [hv, zero_comp, zero_add] at he
    rw [← LinearMap.id_comp (H.arrow ∅ ∅), ← hK, LinearMap.comp_assoc, he, comp_zero]
  have hO := arrow_comp_homObstruction_add_homObstruction_comp_arrow_empty_univ hf h
  rw [hempty, comp_zero, add_zero] at hO
  refine exists_hom_of_homObstruction_add_eq_zero hf (subset_univ {v})
    (homObstruction H H' f ∅ univ ∘ₗ K) fun g hgv hg S T ↦ ?_
  rw [homObstruction_def g]
  -- The first sum vanishes, and the second one has at most the term at `{v}`.
  rw [sum_eq_zero fun U _ ↦ ?_, zero_sub,
    sum_eq_single {v} (fun U _ hU ↦ by rw [hg fun h ↦ hU h.1, zero_comp]) (by simp)]
  · by_cases hT : T = univ
    · subst hT
      rw [hgv]
      by_cases hS : S = ∅
      · subst hS
        rw [LinearMap.comp_assoc, hK, LinearMap.comp_id, add_neg_cancel]
      · rw [h fun h' ↦ hS h'.1, zero_add, neg_eq_zero]
        by_cases hSv : S = {v}
        · subst hSv
          rw [hv, comp_zero]
        · rw [H.arrow_eq_zero fun h' ↦ (subset_singleton_iff.1 h').elim hS hSv, comp_zero]
    · rw [h fun h' ↦ hT h'.2, hg fun h' ↦ hT h'.2, zero_comp, neg_zero, add_zero]
  · by_cases hU : U = univ
    · subst hU
      by_cases hT : T = univ
      · subst hT
        by_cases hS : S = {v}
        · subst hS
          rw [hgv, ← LinearMap.comp_assoc, hO, zero_comp]
        · rw [hg fun h' ↦ hS h'.1, comp_zero]
      · rw [H'.arrow_eq_zero fun h' ↦ hT (univ_subset_iff.1 h'), zero_comp]
    · rw [hg fun h' ↦ hU h'.2, comp_zero]

/-- **An obstruction along the long diagonal, and a last edge with a right inverse.** Suppose that
the obstructions of a family `f` of components vanish except possibly the one from `∅` to the whole
index set, that the differential of `H'` at the complement of `{v}` vanishes, and that the edge map
of `H'` from the complement of `{v}` to the whole index set has a linear right inverse. Then
changing the component of `f` from `∅` to the complement of `{v}` gives a map of hypercubes. -/
theorem exists_hom_of_arrow_comp_eq_id {f : ∀ S T, C S →ₗ[R] C' T}
    (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (h : ∀ ⦃S T⦄, ¬(S = ∅ ∧ T = univ) → homObstruction H H' f S T = 0) {v : ι}
    (hv : H'.arrow {v}ᶜ {v}ᶜ = 0) {K : C' univ →ₗ[R] C' {v}ᶜ}
    (hK : H'.arrow {v}ᶜ univ ∘ₗ K = LinearMap.id) :
    ∃ F : Hom H H', ∀ ⦃S T⦄, ¬(S = ∅ ∧ T = {v}ᶜ) → F.arrow S T = f S T := by
  -- The differential of `H'` at the whole index set vanishes, by the relation of the edge.
  have huniv : H'.arrow univ univ = 0 := by
    have he := H'.arrow_comp_arrow_add_arrow_comp_arrow_of_covBy
      (covBy_top_iff.2 (isCoatom_compl_singleton v))
    rw [hv, comp_zero, add_zero] at he
    rw [← LinearMap.comp_id (H'.arrow univ univ), ← hK, ← LinearMap.comp_assoc]
    exact (congrArg (· ∘ₗ K) he).trans (zero_comp _)
  have hO := arrow_comp_homObstruction_add_homObstruction_comp_arrow_empty_univ hf h
  rw [huniv, zero_comp, zero_add] at hO
  refine exists_hom_of_homObstruction_add_eq_zero hf (empty_subset {v}ᶜ)
    (-(K ∘ₗ homObstruction H H' f ∅ univ)) fun g hgv hg S T ↦ ?_
  rw [homObstruction_def g]
  -- The second sum vanishes, and the first one has at most the term at the complement of `v`.
  rw [sum_eq_zero (f := fun U ↦ g U T ∘ₗ H.arrow S U) fun U _ ↦ ?_, sub_zero,
    sum_eq_single {v}ᶜ (fun U _ hU ↦ by rw [hg fun h ↦ hU h.2, comp_zero]) (by simp)]
  · by_cases hS : S = ∅
    · subst hS
      rw [hgv]
      by_cases hT : T = univ
      · subst hT
        rw [comp_neg, ← LinearMap.comp_assoc, hK, LinearMap.id_comp, add_neg_cancel]
      · rw [h fun h' ↦ hT h'.2, zero_add]
        by_cases hTv : T = {v}ᶜ
        · subst hTv
          rw [hv, zero_comp]
        · rw [H'.arrow_eq_zero fun h' ↦ ?_, zero_comp]
          exact hTv (((isCoatom_compl_singleton v).le_iff_eq hT).1 h')
    · rw [h fun h' ↦ hS h'.1, hg fun h' ↦ hS h'.1, comp_zero, add_zero]
  · by_cases hU : U = ∅
    · subst hU
      by_cases hS : S = ∅
      · subst hS
        by_cases hT : T = {v}ᶜ
        · subst hT
          rw [hgv, neg_comp, LinearMap.comp_assoc, hO, comp_zero, neg_zero]
        · rw [hg fun h' ↦ hT h'.2, zero_comp]
      · rw [H.arrow_eq_zero fun h' ↦ hS (subset_empty.1 h'), comp_zero]
    · rw [hg fun h' ↦ hU h'.1, zero_comp]

end Diagonal

namespace Hom

/-- **Vertex chain maps extend to maps of hypercubes** when the obstruction complexes have no
homology: if for every pair `S ⊂ T` each linear map `g : C S → C' T` with
`D'_{T,T} ∘ g + g ∘ D_{S,S} = 0` has the form `D'_{T,T} ∘ h - h ∘ D_{S,S}`, then every family of
chain maps `φ_S` between the vertex complexes is the family of vertex maps of a map of
hypercubes. -/
theorem exists_arrow_self_eq (φ : ∀ S, C S →ₗ[R] C' S)
    (hφ : ∀ S, H'.arrow S S ∘ₗ φ S = φ S ∘ₗ H.arrow S S)
    (hH : ∀ ⦃S T⦄, S ⊂ T → ∀ g : C S →ₗ[R] C' T,
      H'.arrow T T ∘ₗ g + g ∘ₗ H.arrow S S = 0 →
        ∃ h : C S →ₗ[R] C' T, H'.arrow T T ∘ₗ h - h ∘ₗ H.arrow S S = g) :
    ∃ F : Hom H H', ∀ S, F.arrow S S = φ S := by
  classical
  -- The family whose only components are the `φ_S`, the blocks of the diagonal map.
  let f : ∀ S T, C S →ₗ[R] C' T := fun S T ↦ proj T ∘ₗ piMap φ ∘ₗ single R C S
  have hfS (S : Finset ι) : f S S = φ S := by
    ext x
    simp [f]
  have hf {S T : Finset ι} (h : S ≠ T) : f S T = 0 := by
    ext x
    simp [f, Pi.single_eq_of_ne' h]
  have hf' : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0 := fun S T h ↦ hf fun hST ↦ h hST.le
  obtain ⟨F, hF⟩ := exists_hom_of_homObstruction_eq_zero 1 hf'
    (fun S T hST hcard ↦ by
      obtain rfl : S = T := hST.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega)))
      rw [homObstruction_def, sum_comp_self hf' H'.arrow_eq_zero,
        sum_comp_self H.arrow_eq_zero hf', hfS, hφ, sub_self])
    fun S T hST hcard ↦ hH (hST.ssubset_of_ne fun h ↦ by simp [h] at hcard)
  exact ⟨F, fun S ↦ by rw [hF (by simp), hfS]⟩

end Hom

end TauCeti.ChainHypercube
