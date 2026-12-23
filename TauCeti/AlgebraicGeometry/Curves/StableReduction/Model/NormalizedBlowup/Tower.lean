/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.NormalizedBlowup.Basic
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Valuation
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Modification
import TauCeti.RingTheory.LocalRing.ResidueField.Map

/-!
# Towers of normalized blowups of models

Let `R` be a discrete valuation ring with fraction field `K`, and let `C` be a smooth curve over
`K`. A *tower of normalized blowups* of a model `M` of `C` is a finite sequence

`P = Mₙ ⟶ Mₙ₋₁ ⟶ ⋯ ⟶ M₁ ⟶ M₀ = M`

in which each `Mᵢ₊₁ ⟶ Mᵢ` is the normalized blowup of `Mᵢ` in a closed point of its special
fibre (`TauCeti.Model.normalizedBlowup`). These are the steps of Lipman's resolution of a normal
model. Over an arbitrary discrete valuation ring each step is a model, since the generic fibre is
smooth.

Zariski's descent along quadratic transforms carries over to normalized blowups of proper
models. Let `V` be a discrete valuation ring and `s : Spec V ⟶ M.total` a morphism whose generic
point lies in the generic fibre, with centre `x`, the image of the closed point. Suppose that some
ratio `u = φ a / φ b` of elements of `𝒪_x` lies in `V` and has residue transcendental over `κ(x)`,
for the local homomorphism `φ : 𝒪_x → V` defined by `s`; this is the situation of a divisorial
valuation, such as the local ring of a normal model at the generic point of a curve that a
morphism of models contracts to `x`. Then blowing up the successive centres of `s` and normalizing
eventually makes the centre a non-closed point
(`TauCeti.Model.exists_normalizedBlowupTower_lift_not_isClosed`), and finitely many such
valuations are separated by a single tower
(`TauCeti.Model.exists_normalizedBlowupTower_forall_lift_not_isClosed`).

## Main definitions

* `TauCeti.Model.NormalizedBlowupTower M P`: a tower of normalized blowups of `M` in closed points
  of special fibres, with top `P`.
* `TauCeti.Model.NormalizedBlowupTower.toHom`: its composite morphism of models `P ⟶ M`.
* `TauCeti.Model.NormalizedBlowupTower.append`: perform the normalized blowups of a second tower,
  built on the top of the first, after those of the first.

## Main results

* `TauCeti.Model.NormalizedBlowupTower.isProper` and
  `TauCeti.Model.NormalizedBlowupTower.isNormalScheme`: the top of a tower over a proper, resp.
  normal, model is proper, resp. normal.
* `TauCeti.Model.exists_normalizedBlowupTower_lift_not_isClosed`: finitely many normalized
  blowups at the successive centres of a divisorial valuation make its centre non-closed.
* `TauCeti.Model.exists_normalizedBlowupTower_forall_lift_not_isClosed`: one tower makes the
  centres of finitely many divisorial valuations non-closed simultaneously.

## Proof

Each lift is given by the valuative criterion, since normalized blowups of a proper model are
proper (`TauCeti.Model.exists_comp_hom_eq`). At the new centre `z` of `s`, over the centre `x` of
the previous step, the maximal ideal of `𝒪_x` generates the principal ideal of the exceptional
divisor of the blowup, pulled back along the normalization: every non-unit of `𝒪_x` becomes a
multiple of one element `d` of the maximal ideal of `𝒪_z`. Dividing `a` and `b` by `d` keeps
their ratio `u` and lowers the valuation of the numerator; if `z` is closed, its residue field is
finite over `κ(x)`, so the residue of `u` stays transcendental, and the step repeats
(`AlgebraicGeometry.Scheme.Hom.exists_addVal_lt_of_mul_eq_stalkMap`).

## References

* The Stacks Project, [Lemma 54.5.3](https://stacks.math.columbia.edu/tag/0BBT), whose proof
  contains this argument for normalized blowups.
* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing Polynomial
open IsDiscreteValuationRing (addVal addVal_eq_top_iff addVal_eq_zero_iff)

namespace TauCeti

universe u

namespace Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]

/-- **A tower of normalized blowups** of a model `M` of a smooth curve, with top `P`: a finite
sequence of normalized blowups, each in a closed point of the special fibre of the model produced
by the preceding stages. -/
inductive NormalizedBlowupTower (M : Model R K C toK) : Model R K C toK → Type (u + 1)
  /-- The empty tower on `M`. -/
  | nil : NormalizedBlowupTower M M
  /-- Take the normalized blowup of the top of a tower in a closed point of its special fibre. -/
  | snoc {P : Model R K C toK} (T : NormalizedBlowupTower M P) (x : P.total)
      (hx : P.toBase x = closedPoint R) (hcl : IsClosed {x}) :
      NormalizedBlowupTower M (P.normalizedBlowup x hx)

namespace NormalizedBlowupTower

variable {M P Q : Model R K C toK}

/-- The composite morphism of models from the top of a tower to its base. -/
def toHom : {P : Model R K C toK} → NormalizedBlowupTower M P → (P ⟶ M)
  | _, .nil => 𝟙 M
  | _, .snoc T x hx _ => normalizedBlowupHom _ x hx ≫ T.toHom

@[simp]
theorem toHom_nil : (nil : NormalizedBlowupTower M M).toHom = 𝟙 M := (rfl)

@[simp]
theorem toHom_snoc (T : NormalizedBlowupTower M P) (x : P.total)
    (hx : P.toBase x = closedPoint R) (hcl : IsClosed {x}) :
    (T.snoc x hx hcl).toHom = P.normalizedBlowupHom x hx ≫ T.toHom := (rfl)

/-- Concatenate two towers: perform the normalized blowups of the second tower, which is built on
the top of the first, after those of the first. -/
def append (T : NormalizedBlowupTower M P) :
    {Q : Model R K C toK} → NormalizedBlowupTower P Q → NormalizedBlowupTower M Q
  | _, .nil => T
  | _, .snoc U x hx hcl => (T.append U).snoc x hx hcl

@[simp]
theorem append_nil (T : NormalizedBlowupTower M P) : T.append nil = T := (rfl)

@[simp]
theorem append_snoc (T : NormalizedBlowupTower M P) (U : NormalizedBlowupTower P Q)
    (x : Q.total) (hx : Q.toBase x = closedPoint R) (hcl : IsClosed {x}) :
    T.append (U.snoc x hx hcl) = (T.append U).snoc x hx hcl := (rfl)

/-- The morphism of a concatenation is the composite of the two morphisms. -/
@[simp]
theorem toHom_append (T : NormalizedBlowupTower M P) (U : NormalizedBlowupTower P Q) :
    (T.append U).toHom = U.toHom ≫ T.toHom := by
  induction U with
  | nil => simp
  | snoc U x hx hcl ih => simp [ih]

/-- The top of a tower of normalized blowups of a proper model is proper. -/
theorem isProper [M.IsProper] (T : NormalizedBlowupTower M P) : P.IsProper := by
  induction T with
  | nil => infer_instance
  | snoc _ _ hx _ ih =>
    have := ih
    exact isProper_normalizedBlowup _ hx

/-- The top of a tower of normalized blowups of a model with normal total space has normal total
space. -/
theorem isNormalScheme [IsNormalScheme M.total] (T : NormalizedBlowupTower M P) :
    IsNormalScheme P.total := by
  induction T with
  | nil => infer_instance
  | snoc _ _ hx _ _ => exact isNormalScheme_normalizedBlowup _ hx

end NormalizedBlowupTower

/-- At a point `z` of a normalized blowup of `M` in `x`, lying over `x`, the maximal ideal of
`𝒪_x` becomes divisible by a single element `d` of the maximal ideal of `𝒪_z`: the pullback of the
local equation of the exceptional divisor of the blowup. -/
private lemma exists_mul_eq_stalkMap_normalizedBlowupHom (M : Model R K C toK) {x : M.total}
    (hx : M.toBase x = closedPoint R) (z : (M.normalizedBlowup x hx).total)
    (hz : (M.normalizedBlowupHom x hx).hom z = x) :
    ∃ d ∈ maximalIdeal ((M.normalizedBlowup x hx).total.presheaf.stalk z),
      ∀ w, ¬ IsUnit w → ∃ w', w' * d = ((M.normalizedBlowupHom x hx).hom.stalkMap z).hom w := by
  rw [normalizedBlowupHom_hom] at hz ⊢
  set I := Scheme.IdealSheafData.vanishingIdeal (X := M.total) ⟨closure {x}, isClosed_closure⟩
  set ν :=
    (M.blowup I (M.disjoint_range_genericι_support_vanishingIdeal hx)).genericι.fromNormalization
  obtain ⟨d, hdm, hfac⟩ := I.exists_mul_eq_stalkMap_blowupToBase rfl (z := ν z) hz
  refine ⟨(ν.stalkMap z).hom d, map_nonunit _ d hdm, fun w hw ↦ ?_⟩
  obtain ⟨w', hw'⟩ := hfac w hw
  refine ⟨(ν.stalkMap z).hom w', ?_⟩
  rw [Scheme.Hom.stalkMap_comp, ← map_mul]
  exact congrArg (ν.stalkMap z).hom hw'

variable {V : CommRingCat.{u}} [IsDomain V] [IsDiscreteValuationRing V]

/-- **A divisorial valuation is reached by normalized blowups** (Zariski, Lipman). Let `M` be a
proper model of a smooth curve, `V` a discrete valuation ring, and `s : Spec V ⟶ M.total` a
morphism whose composite to `Spec R` is dominant. Write `φ : 𝒪_x → V` for the local homomorphism
defined by `s` at its centre `x`, and suppose that `φ a = u * φ b` with `φ b ≠ 0`, where the
residue of `u` is transcendental over `κ(x)`. Then there are a tower `T` of normalized blowups in
closed points and a lift `t` of `s` to its top whose centre is not a closed point. -/
theorem exists_normalizedBlowupTower_lift_not_isClosed (M : Model R K C toK) [M.IsProper]
    (s : Spec V ⟶ M.total) [IsDominant (s ≫ M.toBase)]
    {a b : M.total.presheaf.stalk (s (closedPoint V))} {u : V}
    (hab : (Scheme.stalkClosedPointTo s).hom a = u * (Scheme.stalkClosedPointTo s).hom b)
    (hb : (Scheme.stalkClosedPointTo s).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (M.total.presheaf.stalk (s (closedPoint V))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s).hom) (IsLocalRing.residue V u) = 0 →
        p = 0) :
    ∃ (P : Model R K C toK) (T : NormalizedBlowupTower M P) (t : Spec V ⟶ P.total),
      t ≫ T.toHom.hom = s ∧ ¬ IsClosed {t (closedPoint V)} := by
  -- Induct on a bound `N` for the valuation of the numerator.
  obtain ⟨hu', ha, hb'⟩ := isUnit_and_not_isUnit_of_transcendental _ hab hu
  obtain ⟨N, hN⟩ : ∃ N : ℕ, addVal V ((Scheme.stalkClosedPointTo s).hom a) ≤ N :=
    ⟨_, (ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (hab ▸ mul_ne_zero hu'.ne_zero hb))).ge⟩
  clear hu'
  induction N generalizing M with
  | zero =>
    -- The numerator would be a unit, while it lies in the maximal ideal.
    have := addVal_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by exact_mod_cast hN))
    exact (ha ((isUnit_map_iff _ a).mp this)).elim
  | succ N ih =>
    by_cases hxc : IsClosed {s (closedPoint V)}
    swap
    · exact ⟨M, .nil, s, by simp, hxc⟩
    -- Take the normalized blowup in the centre `x` of `s` and lift `s` to it.
    obtain ⟨x, hxs⟩ : ∃ x, s (closedPoint V) = x := ⟨_, rfl⟩
    have hx : M.toBase x = closedPoint R := M.toBase_eq_closedPoint_of_isClosed (hxs ▸ hxc)
    set h := M.normalizedBlowupHom x hx
    have := isProper_hom h
    obtain ⟨s', rfl⟩ := exists_comp_hom_eq h s
    obtain ⟨d, hdm, hfac⟩ := exists_mul_eq_stalkMap_normalizedBlowupHom M hx _ hxs
    obtain ⟨a', b', hab', hb'0, hlt, hcl⟩ :=
      h.hom.exists_addVal_lt_of_mul_eq_stalkMap s' hdm hfac hab hb hu
    have : IsDominant (s' ≫ (M.normalizedBlowup x hx).toBase) := by
      rw [← h.overBase, ← Category.assoc]
      infer_instance
    by_cases hz : IsClosed {s' (closedPoint V)}
    · -- The new centre is closed: continue with the smaller valuation.
      obtain ⟨-, ha', hb''⟩ := isUnit_and_not_isUnit_of_transcendental _ hab' (hcl hz)
      obtain ⟨P, T, t, ht, htc⟩ := ih (M.normalizedBlowup x hx) s' hab' hb'0 (hcl hz) ha' hb''
        ((ENat.lt_add_one_iff (ENat.natCast_ne_top N)).mp (by exact_mod_cast hlt.trans_le hN))
      refine ⟨P, (NormalizedBlowupTower.nil.snoc x hx (hxs ▸ hxc)).append T, t, ?_, htc⟩
      simp [h, reassoc_of% ht]
    · exact ⟨_, NormalizedBlowupTower.nil.snoc x hx (hxs ▸ hxc), s', by simp [h], hz⟩

/-- A lift `t` of a morphism `s` satisfying the hypotheses of
`TauCeti.Model.exists_normalizedBlowupTower_lift_not_isClosed` along a tower `T` lifts further,
along a second tower over the top of `T`, to a morphism whose centre is not a closed point. -/
private theorem exists_normalizedBlowupTower_lift_not_isClosed_of_comp {M P : Model R K C toK}
    [M.IsProper] (T : NormalizedBlowupTower M P) (s : Spec V ⟶ M.total)
    {a b : M.total.presheaf.stalk (s (closedPoint V))} {u : V}
    (hab : (Scheme.stalkClosedPointTo s).hom a = u * (Scheme.stalkClosedPointTo s).hom b)
    (hb : (Scheme.stalkClosedPointTo s).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (M.total.presheaf.stalk (s (closedPoint V))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s).hom) (IsLocalRing.residue V u) = 0 →
        p = 0)
    (t : Spec V ⟶ P.total) [IsDominant (t ≫ P.toBase)] (ht : t ≫ T.toHom.hom = s) :
    ∃ (Q : Model R K C toK) (T' : NormalizedBlowupTower P Q) (t' : Spec V ⟶ Q.total),
      t' ≫ T'.toHom.hom = t ∧ ¬ IsClosed {t' (closedPoint V)} := by
  subst ht
  have := T.isProper
  have := isProper_hom T.toHom
  by_cases hc : IsClosed {t (closedPoint V)}
  swap
  · exact ⟨P, .nil, t, by simp, hc⟩
  -- The ratio `u` of images of `a` and `b` is one of images of their pullbacks to `P`.
  have hφ (w) : (Scheme.stalkClosedPointTo (t ≫ T.toHom.hom)).hom w =
      (Scheme.stalkClosedPointTo t).hom ((T.toHom.hom.stalkMap (t (closedPoint V))).hom w) :=
    congr($(Scheme.stalkClosedPointTo_comp t T.toHom.hom).hom w)
  exact exists_normalizedBlowupTower_lift_not_isClosed P t
    (a := (T.toHom.hom.stalkMap (t (closedPoint V))).hom a)
    (b := (T.toHom.hom.stalkMap (t (closedPoint V))).hom b)
    ((hφ a).symm.trans (hab.trans (by rw [hφ b]))) (hφ b ▸ hb)
    (T.toHom.hom.eval₂_residueField_map_eq_zero_imp t hc hu)

/-- **Finitely many divisorial valuations are reached by one tower of normalized blowups.** Let
`M` be a proper model of a smooth curve and, for `i` in a finite type `ι`, let `V i` be a discrete
valuation ring and `s i : Spec (V i) ⟶ M.total` a morphism with dominant composite to `Spec R`,
satisfying the hypotheses of `TauCeti.Model.exists_normalizedBlowupTower_lift_not_isClosed`: some
ratio `u` of images of elements of the local ring at the centre has residue transcendental over
the residue field of the centre. Then there is a single tower `T` of normalized blowups in closed
points such that every `s i` lifts to the top of `T` with a centre that is not a closed point. -/
theorem exists_normalizedBlowupTower_forall_lift_not_isClosed (M : Model R K C toK) [M.IsProper]
    {ι : Type*} [Finite ι] {V : ι → CommRingCat.{u}} [∀ i, IsDomain (V i)]
    [∀ i, IsDiscreteValuationRing (V i)] (s : ∀ i, Spec (V i) ⟶ M.total)
    [∀ i, IsDominant (s i ≫ M.toBase)]
    (h : ∀ i, ∃ (a b : M.total.presheaf.stalk (s i (closedPoint (V i)))) (u : V i),
      (Scheme.stalkClosedPointTo (s i)).hom a = u * (Scheme.stalkClosedPointTo (s i)).hom b ∧
      (Scheme.stalkClosedPointTo (s i)).hom b ≠ 0 ∧
      ∀ p : (ResidueField (M.total.presheaf.stalk (s i (closedPoint (V i)))))[X],
        p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo (s i)).hom)
          (IsLocalRing.residue (V i) u) = 0 → p = 0) :
    ∃ (P : Model R K C toK) (T : NormalizedBlowupTower M P),
      ∀ i, ∃ t : Spec (V i) ⟶ P.total, t ≫ T.toHom.hom = s i ∧
        ¬ IsClosed {t (closedPoint (V i))} := by
  classical
  have := Fintype.ofFinite ι
  -- Separate the valuations one at a time, lifting those already separated along each new tower.
  suffices H : ∀ S : Finset ι, ∃ (P : Model R K C toK) (T : NormalizedBlowupTower M P),
      ∀ i ∈ S, ∃ t : Spec (V i) ⟶ P.total, t ≫ T.toHom.hom = s i ∧
        ¬ IsClosed {t (closedPoint (V i))} by
    obtain ⟨P, T, hS⟩ := H Finset.univ
    exact ⟨P, T, fun i ↦ hS i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨M, .nil, by simp⟩
  | insert j S _ ih =>
    obtain ⟨P, T, hS⟩ := ih
    have := T.isProper
    have := isProper_hom T.toHom
    obtain ⟨a, b, u, hab, hb, hu⟩ := h j
    -- Lift `s j` to the top of `T`, then separate it by a second tower.
    obtain ⟨t, ht⟩ := exists_comp_hom_eq T.toHom (s j)
    have : IsDominant (t ≫ P.toBase) := by
      rw [← T.toHom.overBase, ← Category.assoc, ht]
      infer_instance
    obtain ⟨Q, T', t', ht', htc⟩ :=
      exists_normalizedBlowupTower_lift_not_isClosed_of_comp T (s j) hab hb hu t ht
    have := T'.isProper
    have := isProper_hom T'.toHom
    refine ⟨Q, T.append T', fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨t', by rw [NormalizedBlowupTower.toHom_append, comp_hom, reassoc_of% ht', ht], htc⟩
    -- A centre that is not closed stays so along the second tower, whose morphism is closed.
    obtain ⟨t₀, ht₀, hc₀⟩ := hS i hi
    have : IsDominant (t₀ ≫ P.toBase) := by
      rw [← T.toHom.overBase, ← Category.assoc, ht₀]
      infer_instance
    obtain ⟨t₁, ht₁⟩ := exists_comp_hom_eq T'.toHom t₀
    refine ⟨t₁, by rw [NormalizedBlowupTower.toHom_append, comp_hom, reassoc_of% ht₁, ht₀],
      fun hc ↦ hc₀ ?_⟩
    have hc' := T'.toHom.hom.isClosedMap {t₁ (closedPoint (V i))} hc
    rw [Set.image_singleton] at hc'
    rw [← ht₁]
    exact hc'

end Model

end TauCeti
