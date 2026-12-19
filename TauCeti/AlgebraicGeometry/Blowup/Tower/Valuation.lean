/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.PrincipalIdealRing
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Fibers.Algebraic
import TauCeti.RingTheory.LocalRing.ResidueField.Map

/-!
# Centres of discrete valuations along towers of point blowups

Let `V` be a discrete valuation ring and `s : Spec V ⟶ X` a morphism to a locally Noetherian
scheme, sending the closed point of `Spec V` to a point `x`, the *centre* of `s`, at which `X` is
regular of dimension two. Write `φ : 𝒪_{X,x} → V` for the local homomorphism defined by `s`
(`AlgebraicGeometry.Scheme.stalkClosedPointTo`). Suppose that some ratio `u = φ a / φ b` of
elements of `𝒪_{X,x}` lies in `V` and has residue transcendental over `κ(x)`. This is the
situation of a *divisorial* valuation centred at `x`: the local ring of a normal surface at the
generic point of a curve contracted to `x`, whose residue field is the function field of that
curve and so has transcendence degree one over `κ(x)`.

Zariski's descent along quadratic transforms shows that blowing up the successive centres of `s`
eventually makes the centre a non-closed point: there is a regular point tower `T` over `X`, with
top `Y`, and a lift `t : Spec V ⟶ Y` of `s` whose centre is not a closed point
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed`). When `X` is a
surface, such a centre is the generic point of a curve. This is the
termination argument in the proof that a proper birational morphism onto a two-dimensional scheme
is dominated by a finite sequence of blowups in closed points: each curve contracted by the
morphism is a divisorial valuation that the blowups eventually separate.

For a contracted curve the hypothesis on `u` is automatic. Let `f : Y ⟶ X` be a morphism of integral
schemes inducing an isomorphism of function fields, for instance a modification, and let `η` be a
point of `Y` whose local ring is a discrete valuation ring and which specializes to another point
`y` of its fibre, such as the generic point of a curve contracted by `f`. Then `κ(η)` contains an
element transcendental over `κ(f η)`
(`AlgebraicGeometry.Scheme.Hom.exists_transcendental_of_specializes`), and every element of
`𝒪_{Y,η}` is a ratio of images of elements of `𝒪_{X,f η}`, since both rings have the function field
of `X` as fraction field. So the canonical morphism `Spec 𝒪_{Y,η} ⟶ Y ⟶ X` lifts to the top of a
regular point tower with non-closed centre
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed_of_specializes`).

## Proof

At each step the centre `x` is blown up. The pullback of the reduced point `x` to `Spec V` is a
nonzero ideal sheaf on the spectrum of a principal ideal domain, hence effective Cartier, so `s`
lifts to the blowup by its universal property. At the new centre `z` the maximal ideal of `x`
generates a principal ideal `(d)`, the local equation of the exceptional divisor, with `d` in the
maximal ideal of `z`. The transcendence of the residue of `u` forces `a` and `b` to lie in the
maximal ideal of `x`, so they factor as `a = a' d` and `b = b' d`. The ratio of `a'` and `b'` is
still `u`, while the valuation of the numerator drops by the positive valuation of `d`. If the
new centre is closed, its residue field is finite over `κ(x)`, so the residue of `u` stays
transcendental over it, and the step repeats; the valuation of the numerator cannot drop forever.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed`: finitely many
  blowups at the successive centres of a divisorial valuation make its centre non-closed.
* `AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed_of_transcendental`:
  the same for the local ring of a birational morphism `f : Y ⟶ X` at a point `η` whose residue
  field is transcendental over that of `f η`.
* `AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed_of_specializes`:
  the same at a point `η` with a proper specialization in its fibre, such as the generic point of a
  curve contracted by `f`.

## References

* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
* [The Stacks Project, Lemma 54.5.3](https://stacks.math.columbia.edu/tag/0BBT), whose proof
  contains this argument for normalized blowups.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing Polynomial TauCeti.AlgebraicGeometry
open IsDiscreteValuationRing (addVal addVal_mul addVal_eq_top_iff addVal_eq_zero_iff)

universe u

namespace AlgebraicGeometry

variable {V : CommRingCat.{u}} [IsDomain V] [IsDiscreteValuationRing V] {X : Scheme.{u}}

open Scheme.IdealSheafData

/-- If `s : Spec V ⟶ X` sends the closed point to `x` and some non-unit of `𝒪_{X,x}` has nonzero
image in `V`, then the reduced point `x` pulls back to an effective Cartier divisor on `Spec V`. -/
private lemma isEffectiveCartier_comap_vanishingIdeal (s : Spec V ⟶ X) {x : X}
    (hx : s (closedPoint V) = x) {a : X.presheaf.stalk (s (closedPoint V))} (ha : ¬ IsUnit a)
    (ha0 : (Scheme.stalkClosedPointTo s).hom a ≠ 0) :
    ((vanishingIdeal (X := X) ⟨closure {x}, isClosed_closure⟩).comap s).IsEffectiveCartier := by
  subst hx
  set P := vanishingIdeal (X := X) ⟨closure {s (closedPoint V)}, isClosed_closure⟩
  refine isEffectiveCartier_of_ideal_top_ne_bot _ fun h0 ↦ ha0 ?_
  -- The stalk of the pullback at the closed point would vanish, but it contains the image of `a`.
  have hst := ((stalkIdeal_comap P s (closedPoint V)).symm.trans
    ((P.comap s).stalkIdeal_eq_map ⟨⊤, isAffineOpen_top _⟩ (closedPoint V) trivial)).trans
      (by rw [h0, Ideal.map_bot])
  rw [stalkIdeal_vanishingIdeal_closure_singleton_self] at hst
  have hmem := Ideal.mem_map_of_mem (s.stalkMap (closedPoint V)).hom ((mem_maximalIdeal a).mpr ha)
  rw [hst, Ideal.mem_bot] at hmem
  simp [Scheme.stalkClosedPointTo, hmem]

/-- At a point `z` over `x` of the blowup `π` of `X` at `x`, the maximal ideal of `𝒪_{X,x}`
generates a principal ideal `(d)` of `𝒪_z` with `d` in the maximal ideal: the image of every
non-unit of `𝒪_{X,x}` is a multiple of `d`. -/
private lemma exists_mul_eq_stalkMap {x : X} (P : X.IdealSheafData)
    (hP : P = vanishingIdeal ⟨closure {x}, isClosed_closure⟩) {z : P.blowup}
    (hz : P.blowupToBase z = x) :
    ∃ d ∈ maximalIdeal (P.blowup.presheaf.stalk z),
      ∀ w, ¬ IsUnit w → ∃ w', w' * d = (P.blowupToBase.stalkMap z).hom w := by
  -- The exceptional divisor is cut out at `z` by a single equation `d`.
  obtain ⟨d, -, hd⟩ := P.isEffectiveCartier_comap_blowupToBase.exists_stalkIdeal_eq_span_singleton z
  have hPz : P.stalkIdeal (P.blowupToBase z) = maximalIdeal _ := by
    rw [hz, hP]
    exact stalkIdeal_vanishingIdeal_closure_singleton_self _
  rw [stalkIdeal_comap, hPz] at hd
  refine ⟨d, ?_, fun w hw ↦ Ideal.mem_span_singleton'.mp ?_⟩
  · have : Ideal.span {d} ≤ maximalIdeal _ := by
      rw [← hd]
      exact Ideal.map_le_iff_le_comap.mpr fun w hw ↦ map_nonunit _ w hw
    exact this (Ideal.mem_span_singleton_self d)
  · rw [← hd]
    exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal w).mpr hw)

omit [IsDomain V] [IsDiscreteValuationRing V] in
/-- Let `π : Y ⟶ X` be locally of finite type and let the centre `z` of `s' : Spec V ⟶ Y` be a
closed point. If the residue of `u` is transcendental over `κ(π z)` for the local homomorphism
defined by `s' ≫ π`, it is transcendental over `κ(z)`, which is finite over `κ(π z)`. -/
private lemma eval₂_residueField_map_eq_zero_imp [IsLocalRing V] {Y : Scheme.{u}} (π : Y ⟶ X)
    [LocallyOfFiniteType π] (s' : Spec V ⟶ Y) (hz : IsClosed {s' (closedPoint V)}) {u : V}
    (hu : ∀ p : (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo (s' ≫ π)).hom) (residue V u) = 0 →
        p = 0) :
    ∀ q : (ResidueField (Y.presheaf.stalk (s' (closedPoint V))))[X],
      q.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s').hom) (residue V u) = 0 → q = 0 := by
  let F := ResidueField.map (π.stalkMap (s' (closedPoint V))).hom
  let G := ResidueField.map (Scheme.stalkClosedPointTo s').hom
  let := F.toAlgebra
  let := G.toAlgebra
  let := (G.comp F).toAlgebra
  have : IsScalarTower (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))
      (ResidueField (Y.presheaf.stalk (s' (closedPoint V)))) (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))
      (ResidueField (Y.presheaf.stalk (s' (closedPoint V)))) :=
    π.finite_residueFieldMap_of_isClosed hz
  -- `G ∘ F` is the residue map of `s' ≫ π`.
  have hGF : G.comp F = ResidueField.map (Scheme.stalkClosedPointTo (s' ≫ π)).hom := by
    refine RingHom.ext fun w ↦ ?_
    obtain ⟨w, rfl⟩ := residue_surjective w
    simp only [F, G, RingHom.comp_apply, ResidueField.map_residue]
    exact congrArg (residue V) congr($(Scheme.stalkClosedPointTo_comp s' π).hom w).symm
  have ht : Transcendental (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))
      (residue V u) :=
    transcendental_iff.mpr fun p hp ↦ hu p (by
      rwa [aeval_def, RingHom.algebraMap_toAlgebra, hGF] at hp)
  have := (Algebra.IsAlgebraic.transcendental_iff _
    (ResidueField (Y.presheaf.stalk (s' (closedPoint V))))).mp ht
  exact fun q hq ↦ transcendental_iff.mp this q (by rwa [aeval_def])

/-- **One step of Zariski's descent.** Let `π` be the blowup of `X` at a point `x` at which `X` is
regular of dimension two, and `s'` a morphism from `Spec V` to the blowup whose centre `z` lies
over `x`. Let `a, b` in `𝒪_{X,x}` satisfy `φ a = u * φ b` for the local homomorphism `φ` defined
by `s' ≫ π`, with `φ b ≠ 0` and the residue of `u` transcendental over `κ(x)`. Then there are
`a', b'` in `𝒪_z` with the same ratio `u` and with `ψ a'` of strictly smaller valuation than
`φ a`, for the local homomorphism `ψ` defined by `s'`. The local ring at `z` is regular, and when
`z` is a closed point it is of dimension two and the residue of `u` is transcendental over
`κ(z)`. -/
private theorem exists_addVal_lt_of_lift [IsLocallyNoetherian X] {x : X}
    [IsRegularLocalRing (X.presheaf.stalk x)] (hdim : ringKrullDim (X.presheaf.stalk x) = 2)
    (P : X.IdealSheafData) (hP : P = vanishingIdeal ⟨closure {x}, isClosed_closure⟩)
    (s' : Spec V ⟶ P.blowup) (hx : P.blowupToBase (s' (closedPoint V)) = x)
    {a b : X.presheaf.stalk (P.blowupToBase (s' (closedPoint V)))} {u : V}
    (hab : (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom a =
      u * (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom b)
    (hb : (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (X.presheaf.stalk (P.blowupToBase (s' (closedPoint V)))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom)
        (residue V u) = 0 → p = 0) :
    ∃ a' b' : P.blowup.presheaf.stalk (s' (closedPoint V)),
      (Scheme.stalkClosedPointTo s').hom a' = u * (Scheme.stalkClosedPointTo s').hom b' ∧
      (Scheme.stalkClosedPointTo s').hom b' ≠ 0 ∧
      addVal V ((Scheme.stalkClosedPointTo s').hom a') <
        addVal V ((Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom a) ∧
      IsRegularLocalRing (P.blowup.presheaf.stalk (s' (closedPoint V))) ∧
      (IsClosed {s' (closedPoint V)} →
        ringKrullDim (P.blowup.presheaf.stalk (s' (closedPoint V))) = 2 ∧
        ∀ p : (ResidueField (P.blowup.presheaf.stalk (s' (closedPoint V))))[X],
          p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s').hom) (residue V u) = 0 →
            p = 0) := by
  set φ := (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom
  set ψ := (Scheme.stalkClosedPointTo s').hom
  have hφ (w) : φ w = ψ ((P.blowupToBase.stalkMap (s' (closedPoint V))).hom w) :=
    congr($(Scheme.stalkClosedPointTo_comp s' P.blowupToBase).hom w)
  obtain ⟨hu', ha, hb'⟩ := isUnit_and_not_isUnit_of_transcendental φ hab hu
  -- Divide `a` and `b` by the local equation `d` of the exceptional divisor.
  obtain ⟨d, hdm, hfac⟩ := exists_mul_eq_stalkMap P hP hx
  obtain ⟨a', ha'⟩ := hfac a ha
  obtain ⟨b', hb''⟩ := hfac b hb'
  have hφa : φ a = ψ a' * ψ d := (hφ a).trans (by rw [← ha', map_mul])
  have hφb : φ b = ψ b' * ψ d := (hφ b).trans (by rw [← hb'', map_mul])
  have hψd : ¬ IsUnit (ψ d) := (mem_maximalIdeal _).mp (map_nonunit ψ d hdm)
  have hψd0 : ψ d ≠ 0 := fun h ↦ hb (by rw [hφb, h, mul_zero])
  have hab' : ψ a' = u * ψ b' := mul_right_cancel₀ hψd0 (by rw [← hφa, mul_assoc, ← hφb, hab])
  have hb'0 : ψ b' ≠ 0 := fun h ↦ hb (by rw [hφb, h, zero_mul])
  subst hP
  refine ⟨a', b', hab', hb'0, ?_, isRegularLocalRing_stalk_blowup_vanishingIdeal_closure_singleton
    hdim hx, fun hzc ↦ ⟨ringKrullDim_stalk_blowup_vanishingIdeal_eq_two_of_isClosed hdim hzc hx,
      eval₂_residueField_map_eq_zero_imp _ s' hzc hu⟩⟩
  -- The valuation drops by the positive valuation of `ψ d`.
  have h1 : addVal V (ψ a') ≠ ⊤ :=
    addVal_eq_top_iff.not.mpr (by rw [hab']; exact mul_ne_zero hu'.ne_zero hb'0)
  have h2 : addVal V (ψ d) ≠ 0 := addVal_eq_zero_iff.not.mpr hψd
  rw [hφa, addVal_mul]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h1
  rw [← hn]
  simpa using (ENat.add_lt_add_iff_left (ENat.natCast_ne_top n)).mpr (pos_iff_ne_zero.mpr h2)

/-- **A divisorial valuation is reached by point blowups** (Zariski). Let `X` be a locally
Noetherian scheme, `V` a discrete valuation ring, and `s : Spec V ⟶ X` a morphism whose centre
`x`, the image of the closed point, is a point at which `X` is regular of dimension two. Write
`φ : 𝒪_{X,x} → V` for the local homomorphism defined by `s`, and suppose that `φ a = u * φ b`
with `φ b ≠ 0`, where the residue of `u` is transcendental over `κ(x)`. Then there are a tower `T`
of blowups at closed points at which the current scheme is regular of dimension two, and a lift
`t` of `s` to the top of `T`, such that the centre of `t` is not a closed point. -/
theorem Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed [IsLocallyNoetherian X]
    (s : Spec V ⟶ X) [IsRegularLocalRing (X.presheaf.stalk (s (closedPoint V)))]
    (hdim : ringKrullDim (X.presheaf.stalk (s (closedPoint V))) = 2)
    {a b : X.presheaf.stalk (s (closedPoint V))} {u : V}
    (hab : (Scheme.stalkClosedPointTo s).hom a = u * (Scheme.stalkClosedPointTo s).hom b)
    (hb : (Scheme.stalkClosedPointTo s).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (X.presheaf.stalk (s (closedPoint V))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s).hom) (IsLocalRing.residue V u) = 0 →
        p = 0) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y) (t : Spec V ⟶ Y),
      BlowupTower.IsRegularPointTower X T ∧ t ≫ T.toBase = s ∧
        ¬ IsClosed {t (closedPoint V)} := by
  -- Induct on a bound `N` for the valuation of the numerator.
  obtain ⟨hu', ha, hb'⟩ := isUnit_and_not_isUnit_of_transcendental _ hab hu
  obtain ⟨N, hN⟩ : ∃ N : ℕ, addVal V ((Scheme.stalkClosedPointTo s).hom a) ≤ N :=
    ⟨_, (ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (hab ▸ mul_ne_zero hu'.ne_zero hb))).ge⟩
  clear hu'
  induction N generalizing X with
  | zero =>
    -- The numerator would be a unit, while it lies in the maximal ideal.
    have := addVal_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by exact_mod_cast hN))
    exact (ha ((isUnit_map_iff _ a).mp this)).elim
  | succ N ih =>
    by_cases hxc : IsClosed {s (closedPoint V)}
    swap
    · exact ⟨0, X, .nil, s, .nil, by simp, hxc⟩
    -- Blow up the centre `x` of `s` and lift `s` to the blowup.
    obtain ⟨x, hxs⟩ : ∃ x, s (closedPoint V) = x := ⟨_, rfl⟩
    have : IsRegularLocalRing (X.presheaf.stalk x) := hxs ▸ ‹_›
    have hT₁ : BlowupTower.IsRegularPointTower X
        (BlowupTower.nil.snoc (vanishingIdeal ⟨closure {x}, isClosed_closure⟩)) :=
      .snoc .nil x (hxs ▸ hxc) inferInstance (hxs ▸ hdim)
    obtain ⟨s', rfl⟩ :
        ∃ s', s' ≫ (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).blowupToBase = s :=
      ⟨_, blowupLift_blowupToBase _ s (isEffectiveCartier_comap_vanishingIdeal s hxs hb' hb)⟩
    obtain ⟨a', b', hab', hb'0, hlt, hreg', hcl⟩ :=
      exists_addVal_lt_of_lift (hxs ▸ hdim) _ rfl s' hxs hab hb hu
    have := LocallyOfFiniteType.isLocallyNoetherian
      (vanishingIdeal (X := X) ⟨closure {x}, isClosed_closure⟩).blowupToBase
    by_cases hz : IsClosed {s' (closedPoint V)}
    · -- The new centre is closed: continue with the smaller valuation.
      obtain ⟨hdim', hu''⟩ := hcl hz
      obtain ⟨-, ha', hb''⟩ := isUnit_and_not_isUnit_of_transcendental _ hab' hu''
      obtain ⟨n, Y, T, t, hT, ht, htc⟩ := ih s' hdim' hab' hb'0 hu'' ha' hb''
        ((ENat.lt_add_one_iff (ENat.natCast_ne_top N)).mp (by exact_mod_cast hlt.trans_le hN))
      refine ⟨1 + n, Y, _, t, hT₁.append hT, ?_, htc⟩
      simp [reassoc_of% ht]
    · exact ⟨1, _, _, s', hT₁, by simp, hz⟩

/-- `Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed`, for a local homomorphism `ψ` out of
the stalk at a point `x` that is the centre of `s`, when `ψ` is the homomorphism defined by `s`
up to the identification of the stalks at `x` and at the centre. Every element of `V` is to be a
ratio of images under `ψ`. -/
private theorem exists_isRegularPointTower_lift_not_isClosed_of_stalkClosedPointTo_eq
    [IsLocallyNoetherian X] (s : Spec V ⟶ X) {x : X} (hx : s (closedPoint V) = x)
    (ψ : X.presheaf.stalk x ⟶ V) [IsLocalHom ψ.hom]
    (hψ : Scheme.stalkClosedPointTo s = (X.presheaf.stalkCongr (.of_eq hx)).hom ≫ ψ)
    [IsRegularLocalRing (X.presheaf.stalk x)] (hdim : ringKrullDim (X.presheaf.stalk x) = 2)
    (hfrac : ∀ u : V, ∃ a b, ψ a = u * ψ b ∧ ψ b ≠ 0) {w : ResidueField V}
    (hw : ∀ p : (ResidueField (X.presheaf.stalk x))[X],
      p.eval₂ (ResidueField.map ψ.hom) w = 0 → p = 0) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y) (t : Spec V ⟶ Y),
      BlowupTower.IsRegularPointTower X T ∧ t ≫ T.toBase = s ∧
        ¬ IsClosed {t (closedPoint V)} := by
  subst hx
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp] at hψ
  subst hψ
  obtain ⟨u, rfl⟩ := residue_surjective w
  obtain ⟨a, b, hab, hb⟩ := hfrac u
  exact s.exists_isRegularPointTower_lift_not_isClosed hdim hab hb hw

/-- **The valuation of a contracted curve is reached by point blowups.** Let `X` be a locally
Noetherian integral scheme and `f : Y ⟶ X` a dominant morphism from an integral scheme which
induces an isomorphism of function fields, for instance a modification. Let `η` be a point of `Y`
whose local ring is a discrete valuation ring, such that `X` is regular of dimension two at `f η`
and some element `w` of `κ(η)` is transcendental over `κ(f η)`. Then there are a tower `T` of
blowups at closed points at which the current scheme is regular of dimension two, and a lift `t`
of the canonical morphism `Spec 𝒪_{Y,η} ⟶ Y ⟶ X` to the top of `T`, such that the centre of `t` is
not a closed point. -/
theorem Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed_of_transcendental
    {Y : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    [IsDominant f] [IsIso f.functionFieldMap] (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] [IsRegularLocalRing (X.presheaf.stalk (f η))]
    (hdim : ringKrullDim (X.presheaf.stalk (f η)) = 2) {w : Y.residueField η}
    (hw : ∀ p : (X.residueField (f η))[X], p.eval₂ (f.residueFieldMap η).hom w = 0 → p = 0) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (T : BlowupTower X n Z) (t : Spec (Y.presheaf.stalk η) ⟶ Z),
      BlowupTower.IsRegularPointTower X T ∧ t ≫ T.toBase = Y.fromSpecStalk η ≫ f ∧
        ¬ IsClosed {t (closedPoint (Y.presheaf.stalk η))} := by
  -- The function fields agree, so every element of `𝒪_{Y,η}` is a ratio of images of `𝒪_{X,f η}`.
  have hfrac (u : Y.presheaf.stalk η) : ∃ a b : X.presheaf.stalk (f η),
      f.stalkMap η a = u * f.stalkMap η b ∧ f.stalkMap η b ≠ 0 := by
    obtain ⟨e, he⟩ := (ConcreteCategory.bijective_of_isIso f.functionFieldMap).2
      (algebraMap (Y.presheaf.stalk η) Y.functionField u)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk (f η)) e
    rw [map_div₀, f.functionFieldMap_algebraMap_stalk, f.functionFieldMap_algebraMap_stalk] at he
    have hb' : f.stalkMap η b ≠ 0 := fun h0 ↦
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb (f.functionFieldMap.hom.injective
        (by rw [f.functionFieldMap_algebraMap_stalk, h0, map_zero, map_zero]))
    refine ⟨a, b, IsFractionRing.injective (Y.presheaf.stalk η) Y.functionField ?_, hb'⟩
    rw [map_mul, ← he, div_mul_cancel₀ _
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb')]
  have hx : (Y.fromSpecStalk η ≫ f) (closedPoint (Y.presheaf.stalk η)) = f η :=
    congrArg f Scheme.fromSpecStalk_closedPoint
  refine exists_isRegularPointTower_lift_not_isClosed_of_stalkClosedPointTo_eq _ hx
    (f.stalkMap η) ?_ hdim hfrac hw
  rw [Scheme.stalkClosedPointTo_comp, Scheme.stalkClosedPointTo_fromSpecStalk]
  exact f.stalkMap_congr f rfl _ η Scheme.fromSpecStalk_closedPoint

/-- **A curve contracted by a birational morphism is separated by point blowups.** Let `X` be a
locally Noetherian integral scheme and `f : Y ⟶ X` a dominant morphism from an integral scheme
which induces an isomorphism of function fields, for instance a modification. Let `η ⤳ y` be a
specialization of distinct points of `Y` with `f y = f η`, for instance the generic point of a curve
contracted by `f` and a point of that curve, such that the local ring of `Y` at `η` is a discrete
valuation ring and `X` is regular of dimension two at `f η`. Then there are a tower `T` of blowups
at closed points at which the current scheme is regular of dimension two, and a lift `t` of the
canonical morphism `Spec 𝒪_{Y,η} ⟶ Y ⟶ X` to the top of `T`, such that the centre of `t` is not a
closed point. -/
theorem Scheme.Hom.exists_isRegularPointTower_lift_not_isClosed_of_specializes
    {Y : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    [IsDominant f] [IsIso f.functionFieldMap] {η y : Y} (h : η ⤳ y) (hne : η ≠ y)
    (hf : f y = f η) [IsDiscreteValuationRing (Y.presheaf.stalk η)]
    [IsRegularLocalRing (X.presheaf.stalk (f η))]
    (hdim : ringKrullDim (X.presheaf.stalk (f η)) = 2) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (T : BlowupTower X n Z) (t : Spec (Y.presheaf.stalk η) ⟶ Z),
      BlowupTower.IsRegularPointTower X T ∧ t ≫ T.toBase = Y.fromSpecStalk η ≫ f ∧
        ¬ IsClosed {t (closedPoint (Y.presheaf.stalk η))} :=
  have ⟨_, hw⟩ := f.exists_transcendental_of_specializes h hne hf
  f.exists_isRegularPointTower_lift_not_isClosed_of_transcendental η hdim hw

end AlgebraicGeometry
