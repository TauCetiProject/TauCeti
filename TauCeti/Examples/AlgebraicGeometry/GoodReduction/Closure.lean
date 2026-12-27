/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.RingTheory.Localization.Ideal

/-!
# Closures of generic subschemes: degenerate cases, and saturation

* For `p : X ⟶ S` flat, the closure of the whole generic fibre is the total space. The closure of
  the empty subscheme is empty.
* Let `R` be a domain and `π` a prime element, for instance the local ring of an abelian scheme at
  a point of the fibre over `s`, with `π` a uniformiser of the base at `s`. Let `f = π ^ a * g` with
  `π ∤ g`. The closure in `Spec R` of the hypersurface `V(f)` of `Spec R[1/π]` is `V(g)`
  (`TauCeti.Examples.GoodReductionClosure.map_ker_SpecMap_quotient_span_pow_mul`): it is given by
  the saturation of the ideal, and not by the chosen equation. If `a ≥ 1`, the equation `f`
  reduces to `0` modulo `π` and cuts out the whole special fibre `Spec (R/π)`, while for `R` local
  and Noetherian and `g` a nonunit the special fibre `Spec (R/(π, g))` of the closure has dimension
  one less.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.Examples.GoodReductionClosure

section Degenerate

variable {X S Xη η : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X} {j : η ⟶ S} {q : Xη ⟶ η}

/-- The closure of the whole generic fibre is the total space, when `p` is flat. -/
example (h : IsPullback ι q p j) [Flat p] [IsSchemeTheoreticallyDominant j] [QuasiCompact j] :
    (⊥ : Xη.IdealSheafData).map ι = ⊥ := by
  have : IsSchemeTheoreticallyDominant ι := .of_isPullback h.flip
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip ‹_›
  rw [Scheme.IdealSheafData.map_bot, Scheme.Hom.ker_eq_bot]

/-- The whole generic fibre of a smooth morphism, such as an abelian scheme, has good reduction at
every point. -/
example (h : IsPullback ι q p j) [Flat j] [Mono j] [IsSchemeTheoreticallyDominant j]
    [QuasiCompact j] [Smooth p]
    [LocallyOfFinitePresentation (((⊥ : Xη.IdealSheafData).map ι).subschemeι ≫ p)] (s : S) :
    (⊥ : Xη.IdealSheafData).HasGoodReductionAt p ι s :=
  (Scheme.IdealSheafData.hasGoodReduction_bot h).hasGoodReductionAt s

/-- The closure of the empty subscheme is empty. -/
example : IsEmpty ((⊤ : Xη.IdealSheafData).map ι).subscheme := by
  rw [Scheme.IdealSheafData.map_top]
  infer_instance

end Degenerate

section Saturation

variable {R R' : Type u} [CommRing R] [IsDomain R] [CommRing R'] [Algebra R R'] {π g : R}
  [IsLocalization.Away π R']

/-- **The closure of a hypersurface is given by the saturated equation.** For a prime element `π`
not dividing `g`, the closure in `Spec R` of the closed subscheme `V(π ^ a * g)` of `Spec R[1/π]` is
`V(g)`. -/
theorem map_ker_SpecMap_quotient_span_pow_mul (hπ : Prime π) (hg : ¬π ∣ g) (a : ℕ) :
    (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {algebraMap R R' (π ^ a * g)})))).ker.map
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker := by
  rw [← Scheme.Hom.ker_comp, ← Spec.map_comp, Scheme.Hom.ker_Spec_map, Scheme.Hom.ker_Spec_map]
  congr 2
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, ← RingHom.comap_ker, Ideal.mk_ker]
  exact IsLocalization.Away.comap_span_singleton_pow_mul π hπ
    (IsRegular.of_ne_zero hπ.ne_zero).left hg a

omit [IsDomain R] in
/-- The equation `π ^ a * g` with `a ≥ 1` reduces to zero modulo `π`, so it cuts out the whole
special fibre. -/
example {a : ℕ} (ha : a ≠ 0) : Ideal.Quotient.mk (Ideal.span {π}) (π ^ a * g) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr <|
    Ideal.mul_mem_right _ _ <| Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self π) a
      (Nat.pos_of_ne_zero ha)

omit [IsDomain R] in
/-- The special fibre of the closure `V(g)` has dimension one less than the special fibre of
`Spec R`, when `R` is local and Noetherian and `g` is a nonunit. -/
example [IsLocalRing R] [IsNoetherianRing R] (hπ : Prime π) (hg : ¬π ∣ g) (hu : ¬IsUnit g) :
    ringKrullDim ((R ⧸ Ideal.span {π}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {π}) g}) + 1 =
      ringKrullDim (R ⧸ Ideal.span {π}) := by
  have hprime : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hloc : IsLocalRing (R ⧸ Ideal.span {π}) :=
    .of_surjective' _ Ideal.Quotient.mk_surjective
  refine ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero ?_) ?_
  · rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk (Ideal.span {π}))
      Ideal.Quotient.mk_surjective
    rwa [isUnit_map_iff]

end Saturation

end TauCeti.Examples.GoodReductionClosure
