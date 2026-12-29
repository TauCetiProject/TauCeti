/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk.Dimension
public import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.AlgebraicGeometry.AffineScheme.RegularSequence
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.LinearAlgebra.Unimodular

/-!
# Regular sequences on affine neighbourhoods of a zero scheme

Let `d` functions on a Noetherian affine open have germs at `x` generating an ideal
whose radical contains the stalk ideal of a closed subscheme. If `x` lies on the
subscheme, suppose the ambient stalk is Cohen–Macaulay and its dimension is at least
the local dimension of the subscheme plus `d`.
This includes the case where the ambient local dimension at every generization of
`x` on the subscheme, including `x`, is `d`.
If `x` lies in the support, the subscheme then has local dimension zero at `x`.

At a common zero the quotient by the germs has dimension at most that of the
subscheme at `x`. Thus the germs form a regular sequence by
`Module.IsCohenMacaulay.isRegular_of_ringKrullDim_quotient_add_length_le`. See
[Stacks, Tag 00N6](https://stacks.math.columbia.edu/tag/00N6).
Away from the common zeros one germ is a unit and can be moved to the front. In either case
weak regularity spreads to a principal neighbourhood.
-/

public section

open RingTheory.Sequence

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {U : X.Opens}

/-- On a Noetherian affine open let the germs of `d` functions at `x` generate an ideal
whose radical contains the stalk ideal of `I`.
If `x ∈ V(I)`, assume the ambient stalk is Cohen–Macaulay and its dimension is at
least the local dimension of `V(I)` plus `d`. After a permutation the functions form
a weakly regular sequence on a principal neighbourhood of `x`. -/
theorem exists_basicOpen_exists_perm_isWeaklyRegular_of_isCohenMacaulay_of_dim_le
    [IsNoetherianRing Γ(X, U)] (I : X.IdealSheafData) {d : ℕ}
    (x : U) (hcm : (x : X) ∈ I.support →
      Module.IsCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x))
    (hdim : (x : X) ∈ I.support →
      ringKrullDim (X.presheaf.stalk x ⧸ I.stalkIdeal x) + d ≤ ringKrullDim (X.presheaf.stalk x))
    (hU : IsAffineOpen U) {f : Fin d → Γ(X, U)}
    (hf : I.stalkIdeal x ≤ (Ideal.span (Set.range (X.presheaf.germ U x x.property ∘ f))).radical) :
    ∃ g : Γ(X, U), (x : X) ∈ X.basicOpen g ∧ ∃ e : Equiv.Perm (Fin d),
      IsWeaklyRegular Γ(X, X.basicOpen g)
        (List.ofFn (algebraMap Γ(X, U) Γ(X, X.basicOpen g) ∘ f ∘ e)) := by
  let a := X.presheaf.germ U x x.property
  have hreg : ∃ e : Equiv.Perm (Fin d), IsWeaklyRegular (X.presheaf.stalk x)
      (List.ofFn ((a ∘ f) ∘ e)) := by
    by_cases h : Ideal.span (Set.range (a ∘ f)) = ⊤
    · -- Move a unit to the first position.
      apply exists_perm_isWeaklyRegular_of_exists_isUnit
      rw [← TauCeti.Module.isUnimodular_iff_exists_isUnit,
        TauCeti.Module.isUnimodular_pi_iff_span_range_eq_top]
      exact h
    · have hx : (x : X) ∈ I.support :=
        (I.mem_support_iff_stalkIdeal_ne_top _).mpr
          (ne_top_of_le_ne_top (mt Ideal.radical_eq_top.mp h) hf)
      have := hU.isLocalization_stalk x
      have : IsNoetherianRing (X.presheaf.stalk x) :=
        IsLocalization.isNoetherianRing (hU.primeIdealOf x).asIdeal.primeCompl _ inferInstance
      refine ⟨Equiv.refl _, ?_⟩
      apply RingTheory.Sequence.IsRegular.toIsWeaklyRegular
      apply (hcm hx).isRegular_of_ringKrullDim_quotient_add_length_le
      · intro r hr
        apply IsLocalRing.le_maximalIdeal h
        exact Ideal.subset_span ((List.mem_ofFn' (a ∘ f) r).mp hr)
      · rw [List.length_ofFn, Ideal.ofList_ofFn, EquivLike.range_comp]
        exact (add_le_add_left (TauCeti.ringKrullDim_quotient_le_of_le_radical hf) _).trans
          (hdim hx)
  obtain ⟨e, he⟩ := hreg
  obtain ⟨g, hg, h⟩ := hU.exists_basicOpen_isWeaklyRegular x (rs := List.ofFn (f ∘ e))
    (by rw [List.map_ofFn]; exact he)
  exact ⟨g, hg, e, by rwa [List.map_ofFn] at h⟩

/-- On a Noetherian affine open let the germs of `d` functions at `x` generate an ideal
whose radical contains the stalk ideal of `I`.
Assume the ambient local dimension is `d` at every generization of `x` in `V(I)`,
including `x` if it belongs to `V(I)`. If `x ∈ V(I)`, assume also that the ambient
stalk at `x` is Cohen–Macaulay. Then after a permutation the equations form a weakly
regular sequence on some principal neighbourhood of `x`. -/
theorem exists_basicOpen_exists_perm_isWeaklyRegular_of_isCohenMacaulay
    [IsNoetherianRing Γ(X, U)] (I : X.IdealSheafData) {d : ℕ}
    (x : U) (hcm : (x : X) ∈ I.support →
      Module.IsCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x))
    (hdim : ∀ y ∈ I.support, y ⤳ (x : X) → ringKrullDim (X.presheaf.stalk y) = d)
    (hU : IsAffineOpen U) {f : Fin d → Γ(X, U)}
    (hf : I.stalkIdeal x ≤ (Ideal.span (Set.range (X.presheaf.germ U x x.property ∘ f))).radical) :
    ∃ g : Γ(X, U), (x : X) ∈ X.basicOpen g ∧ ∃ e : Equiv.Perm (Fin d),
      IsWeaklyRegular Γ(X, X.basicOpen g)
        (List.ofFn (algebraMap Γ(X, U) Γ(X, X.basicOpen g) ∘ f ∘ e)) := by
  apply I.exists_basicOpen_exists_perm_isWeaklyRegular_of_isCohenMacaulay_of_dim_le x hcm _ hU hf
  intro hx
  have hdx := hdim x hx (specializes_refl _)
  have hfin : ringKrullDim (X.presheaf.stalk x) ≠ ⊤ := by
    rw [hdx]
    exact (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d)).ne
  rw [I.ringKrullDim_quotient_stalkIdeal_eq_zero_of_le hx hfin
    (fun y hy h ↦ hdx.trans_le (hdim y hy h).ge), zero_add, hdx]

end AlgebraicGeometry.Scheme.IdealSheafData
