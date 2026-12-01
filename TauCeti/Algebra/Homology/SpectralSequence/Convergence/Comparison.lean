/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom

/-!
# The comparison theorem for weakly converging spectral sequences

Let `(f, h)` be a morphism of weakly converging spectral sequences in degrees `I`, and suppose
that `f` is an isomorphism at every position of some page `s`. Then `f` is an isomorphism on
every later page, so on the limit page `E_∞` at every position where both spectral sequences have
one. Through the comparison isomorphisms `β : E_∞ ≅ gr`, the filtered morphism `h_n` is then an
isomorphism on every graded piece `gr^p H^n` for `n ∈ I`: at a position of total degree `n` and
filtration degree `p` it is `β⁻¹ ≫ E_∞(f) ≫ β′`, and otherwise both graded pieces vanish. When the
filtrations of `H^n` and `H′^n` are finite, the five-lemma induction makes `h_n` an isomorphism.

## Main results

* `CategoryTheory.SpectralSequence.Hom.isIso_limitPageMap_of_isIso_hom_f`: a morphism of spectral
  sequences which is an isomorphism at every position of some page is an isomorphism on limit
  pages.
* `TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_gr_map_h`: the induced morphism on every
  graded piece of the abutment in degrees `n ∈ I` is an isomorphism.
* `TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_h_of_isFinite`: **the comparison theorem**
  for finite filtrations: `h_n` is an isomorphism of filtered objects.
-/

@[expose] public section

open CategoryTheory Limits

universe v u w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type w}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} {E E' : SpectralSequence C c r₀}

/-- An isomorphism of spectral sequences is an isomorphism on limit pages. -/
instance Hom.isIso_limitPageMap (f : E ⟶ E') [IsIso f] (pq : κ)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    IsIso (f.limitPageMap pq) :=
  ⟨(inv f).limitPageMap pq, by rw [← limitPageMap_comp, IsIso.hom_inv_id, limitPageMap_id],
    by rw [← limitPageMap_comp, IsIso.inv_hom_id, limitPageMap_id]⟩

/-- **Comparison on limit pages.** A morphism of spectral sequences which is an isomorphism at
every position of some page `s ≥ r₀` is an isomorphism on the limit page at every position where
both have one: rebased at page `s` it is an isomorphism of spectral sequences. -/
theorem Hom.isIso_limitPageMap_of_isIso_hom_f (f : E ⟶ E') (s : ℤ) (hs : r₀ ≤ s)
    (h : ∀ pq, IsIso ((f.hom s hs).f pq)) (pq : κ)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    IsIso (f.limitPageMap pq) := by
  have : (E.fromPage s hs).HasInfiniteCyclesAt pq :=
    (E.hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr inferInstance
  have : (E.fromPage s hs).HasInfiniteBoundariesAt pq :=
    (E.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr inferInstance
  have : (E'.fromPage s hs).HasInfiniteCyclesAt pq :=
    (E'.hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr inferInstance
  have : (E'.fromPage s hs).HasInfiniteBoundariesAt pq :=
    (E'.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr inferInstance
  have : IsIso (f.fromPage s hs) :=
    (f.fromPage s hs).isIso_of_isIso_hom_f fun pq' ↦ by
      rw [Hom.fromPage_hom]
      exact h pq'
  have hcomm := f.limitPageMap_comp_limitPageIsoFromPage_hom pq s hs
  rw [← Iso.eq_comp_inv] at hcomm
  rw [hcomm]
  infer_instance

end CategoryTheory.SpectralSequence

namespace TauCeti.WeaklyConvergingSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type w}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} {A : BidegreeAssignment c r₀} {I : Set ℤ}
  {X Y : WeaklyConvergingSpectralSequence C A I}

/-- A morphism of weakly converging spectral sequences which is an isomorphism at every position of
some page `s` is an isomorphism on the graded pieces `gr^p H^n` of the abutments for every
`n ∈ I`: at a position of total degree `n` and filtration degree `p` through the comparison
isomorphisms, and otherwise because both graded pieces vanish. -/
theorem Hom.isIso_gr_map_h (φ : X ⟶ Y) (s : ℤ) (hs : r₀ ≤ s)
    (h : ∀ pq, IsIso ((φ.f.hom s hs).f pq)) {n : ℤ} (hn : n ∈ I) (p : ℤ) :
    IsIso ((FilteredObject.gr p).map (φ.h n)) := by
  by_cases hpn : ∃ pq, A.fil pq = p ∧ A.deg pq = n
  · obtain ⟨pq, rfl, rfl⟩ := hpn
    have := X.V.hasLimitPageAt pq hn
    have := Y.V.hasLimitPageAt pq hn
    have := φ.f.isIso_limitPageMap_of_isIso_hom_f s hs h pq
    have hcomm : (FilteredObject.gr (A.fil pq)).map (φ.h (A.deg pq)) =
        (X.V.comparison pq hn).inv ≫ φ.f.limitPageMap pq ≫ (Y.V.comparison pq hn).hom := by
      rw [Iso.eq_inv_comp]
      exact (φ.comm pq hn).symm
    rw [hcomm]
    infer_instance
  · exact isIso_of_source_target_iso_zero _
      ((X.V.isZero_gr n hn p hpn).isoZero) ((Y.V.isZero_gr n hn p hpn).isoZero)

/-- **The comparison theorem for finite filtrations.** Let `(f, h)` be a morphism of weakly
converging spectral sequences in degrees `I`, with `f` an isomorphism at every position of some
page `s`. If `n ∈ I` and the filtrations of `H^n` and `H′^n` are finite, then `h_n` is an
isomorphism of filtered objects. -/
theorem Hom.isIso_h_of_isFinite (φ : X ⟶ Y) (s : ℤ) (hs : r₀ ≤ s)
    (h : ∀ pq, IsIso ((φ.f.hom s hs).f pq)) {n : ℤ} (hn : n ∈ I) (hX : (X.H n).IsFinite)
    (hY : (Y.H n).IsFinite) : IsIso (φ.h n) :=
  FilteredObject.isIso_of_isIso_gr (φ.h n) hX hY (φ.isIso_gr_map_h s hs h hn)

end TauCeti.WeaklyConvergingSpectralSequence
