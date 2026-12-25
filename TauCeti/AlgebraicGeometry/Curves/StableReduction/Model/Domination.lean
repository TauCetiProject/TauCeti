/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.NormalizedBlowup
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Tower.Valuation
import TauCeti.AlgebraicGeometry.Fibers.Algebraic
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.CommonRefinement
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Factorization
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Map

/-!
# Dominating modifications of a normal model by normalized blowups

Let `R` be a discrete valuation ring with fraction field `K`, `C` a smooth curve over `K`, and `M`
a proper model of `C` over `R` whose total space `X` is normal and integral. Every modification
`p : W ⟶ X` from a normal scheme of dimension at most two is dominated by a finite sequence of
normalized blowups of `M` in closed points of special fibres: there are a sequence of normalized
blowups `f : N ⟶ M` and a morphism `g` from the total space of `N` to `W` with `g ≫ p = f`
(`TauCeti.Model.exists_isNormalizedBlowupSequence_comp_eq`). In particular every proper model of
`C` receives a morphism of models from the end of such a sequence
(`TauCeti.Model.exists_isNormalizedBlowupSequence_nonempty_hom`).

This is the domination of modifications by normalized blowups in Lipman's resolution of
two-dimensional schemes. Each normalized blowup of a proper model of a smooth curve is again a
proper model with normal total space, over an arbitrary, possibly non-excellent, discrete
valuation ring (`TauCeti.Model.normalizedBlowup`), so no Nagata hypothesis is needed.

## Zariski's descent along normalized blowups

Let `V` be a discrete valuation ring and `s : Spec V ⟶ X` a dominant morphism. Suppose that
`φ a = u * φ b` for elements `a, b` of the local ring of `X` at the centre `x` of `s`, the image of
the closed point, where `φ` is the local homomorphism defined by `s`, `φ b ≠ 0`, and the residue
of `u` is transcendental over `κ(x)`. This is the situation of the local ring of `W` at the
generic point of a curve contracted by `p`. Then normalized blowups at the successive centres of
`s` eventually make the centre a non-closed point
(`TauCeti.Model.exists_isNormalizedBlowupSequence_lift_not_isClosed`).

At each step, the normalized blowup `M' ⟶ M` in the closed point `x` is a modification, so the
dominant morphism `s` lifts to `t : Spec V ⟶ M'`, as `V` is a valuation ring
(`TauCeti.AlgebraicGeometry.IsModification.lift`). Composed with the normalization morphism, `t`
is a lift of `s` to the blowup of `X` in `x`, where dividing `a` and `b` by a local equation of the
exceptional divisor keeps the ratio `u` and strictly lowers the valuation of the numerator
(`AlgebraicGeometry.Scheme.IdealSheafData.exists_addVal_lt_of_comp_blowupToBase`). If the new
centre is closed, its residue field is finite over `κ(x)`, so the residue of `u` stays
transcendental over it, and the step repeats; the valuation cannot drop forever.

Finitely many such valuations are separated by one sequence
(`TauCeti.Model.exists_isNormalizedBlowupSequence_forall_lift_not_isClosed`): separate them one at
a time, lifting those already separated along each new sequence; their centres stay non-closed,
since a normalized blowup is a closed map. For the domination, apply this to the generic points
`η` of the finitely many curves contracted by `p`, each with a discrete valuation ring as local
ring since `W` is normal; a sequence separating them factors through `p`
(`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_forall_lift_not_isClosed`).

## Main definitions and results

* `TauCeti.Model.toBase_eq_closedPoint_of_isClosed`: a closed point of a proper model lies in
  its special fibre.
* `TauCeti.Model.exists_isNormalizedBlowupSequence_lift_not_isClosed`: normalized blowups at the
  successive centres of a divisorial valuation make its centre non-closed.
* `TauCeti.Model.exists_isNormalizedBlowupSequence_forall_lift_not_isClosed`: one sequence of
  normalized blowups makes the centres of finitely many divisorial valuations non-closed.
* `TauCeti.Model.exists_isNormalizedBlowupSequence_comp_eq`: a modification of the total space of
  a normal proper model by a normal surface is dominated by a sequence of normalized blowups.
* `TauCeti.Model.exists_isNormalizedBlowupSequence_nonempty_hom`: every proper model is dominated
  by a sequence of normalized blowups of a normal proper model.

## References

* [The Stacks Project, Lemma 54.5.3](https://stacks.math.columbia.edu/tag/0BBT), domination of a
  proper birational morphism onto a two-dimensional scheme by normalized blowups; used in the
  proof of Lemma 54.14.3 (0BGM) towards Lipman's theorem 54.14.5 (0BGP).
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing Polynomial
  Order
open IsDiscreteValuationRing (addVal addVal_eq_top_iff addVal_eq_zero_iff)

namespace TauCeti

universe u

namespace Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
variable (M : Model R K C toK)

/-- **Closed points of a proper model lie in its special fibre.** The structure morphism of a
proper model is a closed map, and the only closed point of the spectrum of a discrete valuation
ring is its closed point. -/
theorem toBase_eq_closedPoint_of_isClosed [M.IsProper] {x : M.total} (hx : IsClosed {x}) :
    M.toBase x = closedPoint R := by
  have h := M.toBase.isClosedMap {x} hx
  rw [Set.image_singleton] at h
  exact PrimeSpectrum.ext
    (IsLocalRing.eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h))

variable [SmoothOfRelativeDimension 1 toK]
variable {V : CommRingCat.{u}} [IsDomain V] [IsDiscreteValuationRing V]

/-- **One step of Zariski's descent along a normalized blowup.** Let `s : Spec V ⟶ X` be a
dominant morphism to the total space of a proper model, with centre `x` in the special fibre, and
let `φ a = u * φ b` for the local homomorphism `φ` defined by `s`, with `φ b ≠ 0` and the residue
of `u` transcendental over `κ(x)`. Then `s` lifts to the normalized blowup of `M` in `x`, and the
lift `t` carries elements `a', b'` with the same ratio `u` and with `ψ a'` of strictly smaller
valuation than `φ a`, for the local homomorphism `ψ` defined by `t`. -/
private theorem exists_lift_normalizedBlowupHom [M.IsProper] (s : Spec V ⟶ M.total)
    [IsDominant s] {x : M.total} (hxs : s (closedPoint V) = x) (hx : M.toBase x = closedPoint R)
    {a b : M.total.presheaf.stalk (s (closedPoint V))} {u : V}
    (hab : (Scheme.stalkClosedPointTo s).hom a = u * (Scheme.stalkClosedPointTo s).hom b)
    (hb : (Scheme.stalkClosedPointTo s).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (M.total.presheaf.stalk (s (closedPoint V))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s).hom) (residue V u) = 0 → p = 0) :
    ∃ t : Spec V ⟶ (M.normalizedBlowup x hx).total,
      t ≫ (M.normalizedBlowupHom x hx).hom = s ∧
      ∃ a' b' : (M.normalizedBlowup x hx).total.presheaf.stalk (t (closedPoint V)),
        (Scheme.stalkClosedPointTo t).hom a' = u * (Scheme.stalkClosedPointTo t).hom b' ∧
        (Scheme.stalkClosedPointTo t).hom b' ≠ 0 ∧
        addVal V ((Scheme.stalkClosedPointTo t).hom a') <
          addVal V ((Scheme.stalkClosedPointTo s).hom a) := by
  have := M.isNoetherian_total
  have := isModification_hom (M.normalizedBlowupHom x hx)
  -- The dominant morphism `s` lifts along the normalized blowup, a modification.
  obtain ⟨t, ht⟩ : ∃ t, t ≫ (M.normalizedBlowupHom x hx).hom = s :=
    ⟨IsModification.lift _ (fun _ ↦ inferInstance) s, IsModification.lift_fac _ _ _⟩
  refine ⟨t, ht, ?_⟩
  rw [normalizedBlowupHom_hom] at ht
  -- Composed with the normalization morphism, `t` lifts `s` to the blowup in `x`.
  obtain ⟨s', hs', rfl⟩ : ∃ s', t ≫ Scheme.Hom.fromNormalization _ = s' ∧
      s' ≫ (Scheme.IdealSheafData.vanishingIdeal (X := M.total)
        ⟨_root_.closure {x}, isClosed_closure⟩).blowupToBase = s :=
    ⟨_, rfl, (Category.assoc _ _ _).trans ht⟩
  obtain ⟨a', b', hab', hb', hlt⟩ :=
    Scheme.IdealSheafData.exists_addVal_lt_of_comp_blowupToBase _ rfl s' hxs hab hb hu
  subst hs'
  -- Pull `a'` and `b'` back along the normalization morphism.
  have hψ (w) : (Scheme.stalkClosedPointTo (t ≫ Scheme.Hom.fromNormalization _)).hom w =
      (Scheme.stalkClosedPointTo t).hom
        ((Scheme.Hom.stalkMap (Scheme.Hom.fromNormalization _) (t (closedPoint V))).hom w) :=
    congr($(Scheme.stalkClosedPointTo_comp t _).hom w)
  exact ⟨_, _, (hψ a').symm.trans (hab'.trans (by rw [hψ b'])), hψ b' ▸ hb', hψ a' ▸ hlt⟩

/-- **A divisorial valuation is reached by normalized blowups** (Zariski). Let `M` be a proper
model of a smooth curve, `V` a discrete valuation ring, and `s : Spec V ⟶ X` a dominant morphism
to the total space of `M`. Write `φ` for the local homomorphism defined by `s` from the local ring
at its centre `x`, and suppose that `φ a = u * φ b` with `φ b ≠ 0`, where the residue of `u` is
transcendental over `κ(x)`. Then there are a sequence of normalized blowups `f : N ⟶ M` in closed
points of special fibres and a lift `t` of `s` to the total space of `N` whose centre is not a
closed point. -/
theorem exists_isNormalizedBlowupSequence_lift_not_isClosed [M.IsProper] (s : Spec V ⟶ M.total)
    [IsDominant s] {a b : M.total.presheaf.stalk (s (closedPoint V))} {u : V}
    (hab : (Scheme.stalkClosedPointTo s).hom a = u * (Scheme.stalkClosedPointTo s).hom b)
    (hb : (Scheme.stalkClosedPointTo s).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (M.total.presheaf.stalk (s (closedPoint V))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s).hom) (residue V u) = 0 → p = 0) :
    ∃ (N : Model R K C toK) (f : N ⟶ M) (t : Spec V ⟶ N.total),
      IsNormalizedBlowupSequence f ∧ t ≫ f.hom = s ∧ ¬ IsClosed {t (closedPoint V)} := by
  -- Induct on a bound `n` for the valuation of the numerator.
  obtain ⟨hu', ha, hb'⟩ := isUnit_and_not_isUnit_of_transcendental _ hab hu
  obtain ⟨n, hn⟩ : ∃ n : ℕ, addVal V ((Scheme.stalkClosedPointTo s).hom a) ≤ n :=
    ⟨_, (ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (hab ▸ mul_ne_zero hu'.ne_zero hb))).ge⟩
  clear hu'
  induction n generalizing M with
  | zero =>
    -- The numerator would be a unit, while it lies in the maximal ideal.
    have := addVal_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by exact_mod_cast hn))
    exact (ha ((isUnit_map_iff _ a).mp this)).elim
  | succ n ih =>
    by_cases hxc : IsClosed {s (closedPoint V)}
    swap
    · exact ⟨M, 𝟙 M, s, .id, by simp, hxc⟩
    -- Take the normalized blowup of `M` in the centre `x` of `s` and lift `s` to it.
    obtain ⟨x, hxs⟩ : ∃ x, s (closedPoint V) = x := ⟨_, rfl⟩
    have hx : M.toBase x = closedPoint R := M.toBase_eq_closedPoint_of_isClosed (hxs ▸ hxc)
    have hf₁ := isNormalizedBlowupSequence_normalizedBlowupHom hx (hxs ▸ hxc)
    obtain ⟨t, ht, a', b', hab', hb'0, hlt⟩ :=
      M.exists_lift_normalizedBlowupHom s hxs hx hab hb hu
    have := isModification_hom (M.normalizedBlowupHom x hx)
    have : IsDominant (t ≫ (M.normalizedBlowupHom x hx).hom) := ht ▸ ‹IsDominant s›
    have := IsModification.isDominant_of_isDominant_comp (M.normalizedBlowupHom x hx).hom t
    by_cases hz : IsClosed {t (closedPoint V)}
    · -- The new centre is closed: continue with the smaller valuation.
      subst ht
      have hu'' := Scheme.Hom.eval₂_residueField_map_eq_zero_imp _ t hz hu
      obtain ⟨-, ha', hb''⟩ := isUnit_and_not_isUnit_of_transcendental _ hab' hu''
      obtain ⟨N, f, t', hf, ht', htc⟩ := ih (M.normalizedBlowup x hx) t hab' hb'0 hu'' ha' hb''
        ((ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mp (by exact_mod_cast hlt.trans_le hn))
      exact ⟨N, f ≫ M.normalizedBlowupHom x hx, t', hf₁.trans hf, by simp [reassoc_of% ht'],
        htc⟩
    · exact ⟨_, _, t, hf₁, ht, hz⟩

/-- A lift `t` of a morphism `s` satisfying the hypotheses of
`TauCeti.Model.exists_isNormalizedBlowupSequence_lift_not_isClosed` along a sequence of
normalized blowups `f : N ⟶ M` lifts further, along a second sequence of normalized blowups of
`N`, to a morphism whose centre is not a closed point. -/
private theorem exists_isNormalizedBlowupSequence_lift_not_isClosed_of_comp [M.IsProper]
    {N : Model R K C toK} {f : N ⟶ M} (hf : IsNormalizedBlowupSequence f)
    (s : Spec V ⟶ M.total) [IsDominant s] {a b : M.total.presheaf.stalk (s (closedPoint V))}
    {u : V} (hab : (Scheme.stalkClosedPointTo s).hom a = u * (Scheme.stalkClosedPointTo s).hom b)
    (hb : (Scheme.stalkClosedPointTo s).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (M.total.presheaf.stalk (s (closedPoint V))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s).hom) (residue V u) = 0 → p = 0)
    (t : Spec V ⟶ N.total) (ht : t ≫ f.hom = s) :
    ∃ (N' : Model R K C toK) (f' : N' ⟶ N) (t' : Spec V ⟶ N'.total),
      IsNormalizedBlowupSequence f' ∧ t' ≫ f'.hom = t ∧ ¬ IsClosed {t' (closedPoint V)} := by
  subst ht
  have := hf.isProper
  have := isModification_hom f
  have := IsModification.isDominant_of_isDominant_comp f.hom t
  by_cases hc : IsClosed {t (closedPoint V)}
  swap
  · exact ⟨N, 𝟙 N, t, .id, by simp, hc⟩
  -- The ratio `u` of images of `a` and `b` is one of images of their pullbacks to `N`.
  have hφ (w) : (Scheme.stalkClosedPointTo (t ≫ f.hom)).hom w =
      (Scheme.stalkClosedPointTo t).hom ((f.hom.stalkMap (t (closedPoint V))).hom w) :=
    congr($(Scheme.stalkClosedPointTo_comp t f.hom).hom w)
  exact N.exists_isNormalizedBlowupSequence_lift_not_isClosed t
    (a := (f.hom.stalkMap (t (closedPoint V))).hom a)
    (b := (f.hom.stalkMap (t (closedPoint V))).hom b)
    ((hφ a).symm.trans (hab.trans (by rw [hφ b]))) (hφ b ▸ hb)
    (Scheme.Hom.eval₂_residueField_map_eq_zero_imp f.hom t hc hu)

/-- **Finitely many divisorial valuations are reached by one sequence of normalized blowups.**
Let `M` be a proper model of a smooth curve and, for `i` in a finite type `ι`, let `V i` be a
discrete valuation ring and `s i : Spec (V i) ⟶ X` a dominant morphism to the total space of `M`
satisfying the hypotheses of `TauCeti.Model.exists_isNormalizedBlowupSequence_lift_not_isClosed`:
some ratio `u` of images of elements of the local ring at the centre has residue transcendental
over the residue field of the centre. Then there is a single sequence of normalized blowups
`f : N ⟶ M` such that every `s i` lifts to the total space of `N` with a centre that is not a
closed point. -/
theorem exists_isNormalizedBlowupSequence_forall_lift_not_isClosed [M.IsProper] {ι : Type*}
    [Finite ι] {V : ι → CommRingCat.{u}} [∀ i, IsDomain (V i)]
    [∀ i, IsDiscreteValuationRing (V i)] (s : ∀ i, Spec (V i) ⟶ M.total)
    [∀ i, IsDominant (s i)]
    (h : ∀ i, ∃ (a b : M.total.presheaf.stalk (s i (closedPoint (V i)))) (u : V i),
      (Scheme.stalkClosedPointTo (s i)).hom a = u * (Scheme.stalkClosedPointTo (s i)).hom b ∧
      (Scheme.stalkClosedPointTo (s i)).hom b ≠ 0 ∧
      ∀ p : (ResidueField (M.total.presheaf.stalk (s i (closedPoint (V i)))))[X],
        p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo (s i)).hom)
          (residue (V i) u) = 0 → p = 0) :
    ∃ (N : Model R K C toK) (f : N ⟶ M), IsNormalizedBlowupSequence f ∧
      ∀ i, ∃ t : Spec (V i) ⟶ N.total, t ≫ f.hom = s i ∧ ¬ IsClosed {t (closedPoint (V i))} := by
  classical
  have := Fintype.ofFinite ι
  -- Separate the valuations one at a time, lifting those already separated along each new
  -- sequence.
  suffices H : ∀ S : Finset ι, ∃ (N : Model R K C toK) (f : N ⟶ M),
      IsNormalizedBlowupSequence f ∧ ∀ i ∈ S,
        ∃ t : Spec (V i) ⟶ N.total, t ≫ f.hom = s i ∧ ¬ IsClosed {t (closedPoint (V i))} by
    obtain ⟨N, f, hf, hS⟩ := H Finset.univ
    exact ⟨N, f, hf, fun i ↦ hS i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨M, 𝟙 M, .id, by simp⟩
  | insert j S _ ih =>
    obtain ⟨N, f, hf, hS⟩ := ih
    obtain ⟨a, b, u, hab, hb, hu⟩ := h j
    have := hf.isProper
    have := isModification_hom f
    -- Lift `s j` to `N`, then separate it by a second sequence.
    obtain ⟨t, ht⟩ : ∃ t, t ≫ f.hom = s j :=
      ⟨IsModification.lift _ (fun _ ↦ inferInstance) (s j), IsModification.lift_fac _ _ _⟩
    obtain ⟨N', f', t', hf', ht', htc⟩ :=
      M.exists_isNormalizedBlowupSequence_lift_not_isClosed_of_comp hf (s j) hab hb hu t ht
    have := hf'.isProper
    have := isModification_hom f'
    refine ⟨N', f' ≫ f, hf.trans hf', fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨t', by rw [comp_hom, reassoc_of% ht', ht], htc⟩
    -- A centre that is not closed stays so along the second sequence, a closed map.
    obtain ⟨t₀, ht₀, hc₀⟩ := hS i hi
    have : IsDominant (t₀ ≫ f.hom) := ht₀ ▸ inferInstance
    have := IsModification.isDominant_of_isDominant_comp f.hom t₀
    obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ ≫ f'.hom = t₀ :=
      ⟨IsModification.lift _ (fun _ ↦ inferInstance) t₀, IsModification.lift_fac _ _ _⟩
    refine ⟨t₁, by rw [comp_hom, reassoc_of% ht₁, ht₀], fun hc ↦ hc₀ ?_⟩
    have hc' := f'.hom.isClosedMap {t₁ (closedPoint (V i))} hc
    rw [Set.image_singleton] at hc'
    rw [← ht₁]
    exact hc'

/-- **Modifications of a normal model are dominated by normalized blowups** (Zariski, Lipman).
Let `M` be a proper model of a smooth curve whose total space `X` is normal and integral, and
`p : W ⟶ X` a modification from a normal scheme of dimension at most two. Then there are a
sequence of normalized blowups `f : N ⟶ M` in closed points of special fibres and a morphism `g`
from the total space of `N` to `W` with `g ≫ p = f`. -/
theorem exists_isNormalizedBlowupSequence_comp_eq [M.IsProper] [IsIntegral M.total]
    [IsNormalScheme M.total] {W : Scheme.{u}} [IsNormalScheme W] (hW : topologicalKrullDim W ≤ 2)
    (p : W ⟶ M.total) [IsModification p] :
    ∃ (N : Model R K C toK) (f : N ⟶ M) (g : N.total ⟶ W),
      IsNormalizedBlowupSequence f ∧ g ≫ p = f.hom := by
  have := M.isNoetherian_total
  have hX := M.topologicalKrullDim_total_le (d := 1)
  have := (IsModification.birational p).irreducibleSpace
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  have : IsNoetherian W := isNoetherian_of_finiteType p
  -- The points of codimension one over the centre of `p` are finitely many. The non-closed ones
  -- are the generic points of contracted curves.
  have hSfin := p.finite_setOf_mem_centre_coheight_eq_one
  let S := {η ∈ p ⁻¹' p.centre | coheight η = 1 ∧ ¬ IsClosed ({η} : Set W)}
  have : Finite S := (hSfin.subset fun η (hη : η ∈ S) ↦ ⟨hη.1, hη.2.1⟩).to_subtype
  have (η : S) : IsDiscreteValuationRing (W.presheaf.stalk η.val) :=
    IsNormalScheme.isDiscreteValuationRing_stalk η.val η.property.2.1
  -- One sequence of normalized blowups separates the generic points of the contracted curves.
  obtain ⟨N, f, hf, hlift⟩ := M.exists_isNormalizedBlowupSequence_forall_lift_not_isClosed
    (V := fun η : S ↦ W.presheaf.stalk η.val) (fun η ↦ W.fromSpecStalk η.val ≫ p) fun η ↦ by
      -- A point of the closure of `η` which is closed lies over the same closed point of `X`,
      -- so `κ(η)` contains an element transcendental over `κ(p η)`.
      obtain ⟨y, hy, hycl⟩ := isClosed_closure.exists_closed_singleton
        ⟨η.val, subset_closure (Set.mem_singleton η.val)⟩
      have hyη := specializes_iff_mem_closure.mpr hy
      have hfy : p y = p η.val := (hyη.map p.continuous).mem_closed
        (p.centre_subset_closedPoints hX η.property.1) rfl
      obtain ⟨_, hw⟩ := p.exists_transcendental_of_specializes hyη
        (fun h ↦ η.property.2.2 (h ▸ hycl)) hfy
      exact p.exists_ratio_of_transcendental η.val hw
  -- That sequence factors through `p`.
  have := hf.isProper
  have := hf.isNormalScheme_total
  have := isModification_hom f
  have := N.isNoetherian_total
  obtain ⟨g, hg⟩ := p.exists_comp_eq_of_forall_lift_not_isClosed hW f.hom
    fun η hη h1 hcl ↦ hlift ⟨η, hη, h1, hcl⟩
  exact ⟨N, f, g, hf, hg⟩

/-- **Every proper model is dominated by normalized blowups of a normal one.** Let `M` be a
proper model of a smooth curve `C` whose total space is normal and integral, and `N` any proper
model of `C`. Then there is a sequence of normalized blowups `f : P ⟶ M` in closed points of
special fibres such that `P` admits a morphism of models to `N`. -/
theorem exists_isNormalizedBlowupSequence_nonempty_hom [M.IsProper] [IsIntegral M.total]
    [IsNormalScheme M.total] (N : Model R K C toK) [N.IsProper] :
    ∃ (P : Model R K C toK) (f : P ⟶ M), IsNormalizedBlowupSequence f ∧ Nonempty (P ⟶ N) := by
  have : Smooth toK := SmoothOfRelativeDimension.smooth 1 toK
  obtain ⟨Q, hQ, ⟨a⟩, ⟨b⟩⟩ := exists_isProper_nonempty_hom M N
  -- The normalization of the common refinement is a normal proper model mapping to `M`.
  have : IsNormalScheme Q.normalization.total := Q.isNormalScheme_normalization_of_smooth
  have := Q.isProper_normalization
  let e := Q.normalizationHom ≫ a
  have := isModification_hom e
  obtain ⟨P, f, h, hf, hh⟩ := M.exists_isNormalizedBlowupSequence_comp_eq
    (Q.normalization.topologicalKrullDim_total_le (d := 1)) e.hom
  -- The morphism `h` of total spaces is a morphism of models.
  have hgen : P.genericι ≫ h = Q.normalization.genericι := by
    have := M.isOpenImmersion_genericι
    have := M.nonempty_generic
    have : IsIntegral C := isIntegral_of_isOpenImmersion M.genericι
    have : IsDominant ((P.genericι ≫ h) ≫ e.hom) := by
      rw [Category.assoc, hh, genericι_hom]; infer_instance
    refine IsModification.hom_ext e.hom ?_
    rw [Category.assoc, hh, genericι_hom, genericι_hom]
  let k : P ⟶ Q.normalization :=
    { hom := h
      overBase := by
        rw [← e.overBase, ← f.overBase]
        exact (reassoc_of% hh) M.toBase
      genericFiber := genericFiberMapOfHom_genericFiberIso_hom_left _ _ hgen }
  exact ⟨P, f, hf, ⟨k ≫ Q.normalizationHom ≫ b⟩⟩

end Model

end TauCeti
