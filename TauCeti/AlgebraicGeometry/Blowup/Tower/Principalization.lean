/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Blowup.Point.Transform
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.DivisorialPart
import TauCeti.AlgebraicGeometry.IdealSheaf.FiniteLength
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Length.Quotient
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Principalization at regular surface points

Let `X` be a locally Noetherian scheme and `I` an ideal sheaf on `X` whose support is a finite set
of points at each of which `𝒪_X` is regular of dimension two. Then a finite sequence of blowups in
closed points, each regular of dimension two, makes `I` invertible: there is a regular point tower
`T` over `X` such that the total transform of `I` on its top is an effective Cartier divisor
(`AlgebraicGeometry.Scheme.IdealSheafData.exists_isRegularPointTower_isEffectiveCartier_comap`).

This is Zariski's principalization of ideals on a regular surface by quadratic transformations.
On a regular Noetherian integral scheme of dimension at most two, a nonzero ideal sheaf is the
product of an effective Cartier divisor and an ideal sheaf supported at finitely many regular
surface points. Applying the finite-support result to the second factor principalizes the whole
ideal. The universal property of blowing up then gives a map from the top of the tower to the
blowup along the original ideal, as needed in constructing common resolutions of regular models.

## Implementation notes

The points of the support are closed, since a proper specialization would have larger local
dimension (`TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ringKrullDim_stalk_eq`), so
`I` has finite colength `ℓ(𝒪_{X,x} ⧸ I_x)` at each of them
(`AlgebraicGeometry.Scheme.IdealSheafData.length_stalkIdeal_lt_top_of_forall_isClosed_singleton`).
Blow up a point `p` of the support, where `I` has order `r ≥ 1`. The total transform factors as
`I 𝒪 = Eʳ · I'` through the exceptional divisor `E`
(`AlgebraicGeometry.Scheme.IdealSheafData.comap_blowupToBase_eq_pow_mul_blowupTransform`). Over the
other points of the support the blowup is an isomorphism, and at every point over `p` the transform
`I'` has strictly smaller colength than `I` at `p`
(`AlgebraicGeometry.Scheme.IdealSheafData.length_quotient_stalkIdeal_blowupTransform_lt`). The
points over `p` in the support of `I'` are closed and regular of dimension two, so `I'` satisfies
the same hypotheses. The induction runs on the largest colength `N` at a point of the support, and
then on the number of points where it is attained; the blowup of one of these points lowers that
number by one. Pulling back the effective Cartier divisor `Eʳ` along the rest of the tower keeps it
effective Cartier (`TauCeti.AlgebraicGeometry.BlowupTower.isEffectiveCartier_comap_toBase`).

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_isRegularPointTower_isEffectiveCartier_comap`:
  finitely many blowups at regular surface points make an ideal cosupported at finitely many such
  points invertible.
* `exists_isRegularPointTower_isEffectiveCartier_comap_of_topologicalKrullDim_le_two`:
  principalization of nonzero ideal sheaves on regular Noetherian integral schemes of dimension
  at most two.
* `AlgebraicGeometry.Scheme.IdealSheafData.exists_isRegularPointTower_factor_blowup`:
  the blowup along such an ideal is dominated by a finite tower of regular point blowups.

## References

* O. Zariski, *Polynomial ideals defined by infinitely near base points*, Amer. J. Math. 60
  (1938), 151–204.
* J. Lipman, *Rational singularities with applications to algebraic surfaces and unique
  factorization*, Publ. Math. IHÉS 36 (1969), Lemma 21.2.
* C. Huneke, I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge University Press, 2006, Chapter 14.
* [The Stacks Project, Lemma 54.4.3](https://stacks.math.columbia.edu/tag/0C5H), principalization
  on regular surfaces.
* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R), factoring
  modifications via principalization.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The colength `ℓ(𝒪_{X,x} ⧸ I_x)` of an ideal sheaf at a point. -/
private noncomputable def colength (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x)

/-- The hypotheses of the principalization induction: finite support, at whose points the local
ring is regular of dimension two and the ideal has finite colength. -/
private def IsRegularSurfaceCosupported (I : X.IdealSheafData) : Prop :=
  (I.support : Set X).Finite ∧ ∀ x ∈ I.support, IsRegularLocalRing (X.presheaf.stalk x) ∧
    ringKrullDim (X.presheaf.stalk x) = 2 ∧ colength I x < ⊤

/-- Points of the support have positive colength. -/
private theorem one_le_colength {I : X.IdealSheafData} {x : X} (hx : x ∈ I.support) :
    1 ≤ colength I x := by
  have : Nontrivial (X.presheaf.stalk x ⧸ I.stalkIdeal x) :=
    Ideal.Quotient.nontrivial_iff.mpr ((I.mem_support_iff_stalkIdeal_ne_top x).mp hx)
  exact Order.one_le_iff_pos.mpr Module.length_pos

/-- Over a closed point `p`, the stalk of the transform of `I` at a point off the centre is the
image of the stalk of `I` under a ring isomorphism of local rings. -/
private theorem exists_ringEquiv_stalkIdeal_blowupTransform {p : X} (hp : IsClosed ({p} : Set X))
    {P : X.IdealSheafData} (hP : P = vanishingIdeal ⟨closure {p}, isClosed_closure⟩)
    (I : X.IdealSheafData) (r : ℕ) {z : P.blowup} (hz : P.blowupToBase z ≠ p) :
    P.blowupToBase z ∈ P.blowupToBase.isoLocus ∧
      ∃ e : X.presheaf.stalk (P.blowupToBase z) ≃+* P.blowup.presheaf.stalk z,
        (P.blowupTransform I r).stalkIdeal z =
          (I.stalkIdeal (P.blowupToBase z)).map (e : _ →+* _) := by
  have hsupp : (P.support : Set X) = {p} := by
    rw [hP, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk, hp.closure_eq]
  have hz' : P.blowupToBase z ∉ P.support := by
    rwa [← SetLike.mem_coe, hsupp, Set.mem_singleton_iff]
  have hiso : P.blowupToBase z ∈ P.blowupToBase.isoLocus :=
    (P.blowupToBase.le_isoLocus_iff (U := P.support.compl)).mpr inferInstance hz'
  have := P.blowupToBase.isIso_stalkMap_of_mem_isoLocus hiso
  refine ⟨hiso, (asIso (P.blowupToBase.stalkMap z)).commRingCatIsoToRingEquiv, ?_⟩
  rw [Iso.commRingCatIsoToRingEquiv_toRingHom, asIso_hom]
  exact stalkIdeal_blowupTransform_of_notMem_support P I r hz'

/-- Over a closed point `p` of the support at which the ideal has order `r`, the points of the
support of the transform over `p` have smaller colength, and the other points have the colength,
regularity and dimension of their images. -/
private theorem blowupTransform_step {I : X.IdealSheafData}
    (hI : IsRegularSurfaceCosupported I) {p : X} (hp : p ∈ I.support) {r : ℕ} (hr0 : r ≠ 0)
    (hr : I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1))
    {P : X.IdealSheafData} (hP : P = vanishingIdeal ⟨closure {p}, isClosed_closure⟩)
    {z : P.blowup} :
    (P.blowupToBase z = p → colength (P.blowupTransform I r) z < colength I p) ∧
      (P.blowupToBase z ≠ p → P.blowupToBase z ∈ P.blowupToBase.isoLocus ∧
        colength (P.blowupTransform I r) z = colength I (P.blowupToBase z) ∧
        (P.blowupToBase z ∈ I.support → IsRegularLocalRing (P.blowup.presheaf.stalk z) ∧
          ringKrullDim (P.blowup.presheaf.stalk z) = 2)) := by
  obtain ⟨hpreg, hpdim, hpfin⟩ := hI.2 p hp
  have hpcl := I.isClosed_singleton_of_length_stalkIdeal_lt_top (fun x hx ↦ (hI.2 x hx).2.2) hp
  refine ⟨fun hzp ↦ ?_, fun hzp ↦ ?_⟩
  · obtain ⟨s, hs⟩ := TauCeti.exists_maximalIdeal_pow_le_of_length_quotient_ne_top hpfin.ne
    subst hP
    exact length_quotient_stalkIdeal_blowupTransform_lt hpdim
      ((le_vanishingIdeal_closure_singleton_pow_iff hpcl).mpr hr) hr0 hs hr' hzp
  obtain ⟨hiso, e, he⟩ := exists_ringEquiv_stalkIdeal_blowupTransform hpcl hP I r hzp
  refine ⟨hiso, ?_, fun hzI ↦ ?_⟩
  · rw [colength, colength, he, Ideal.length_quotient_map_ringEquiv]
  obtain ⟨hreg, hdim, -⟩ := hI.2 _ hzI
  exact ⟨.of_ringEquiv e, (ringKrullDim_eq_of_ringEquiv e).symm.trans hdim⟩

/-- The local dimension two at closed points over a regular surface point, for the blowup along
the reduced closure of the point. -/
private theorem ringKrullDim_stalk_eq_two [IsLocallyNoetherian X] {p : X}
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    {z : (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup}
    (hz : IsClosed ({z} : Set (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup))
    (hzp : (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupToBase z = p) :
    ringKrullDim
      ((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup.presheaf.stalk z) = 2 := by
  revert z
  rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p]
  exact fun hz hzp ↦ ringKrullDim_stalk_blowup_eq_two_of_isClosed hdim hz hzp

/-- **The induction step.** Blowing up a point of the support at which the ideal has order `r`
keeps the hypotheses for the transform of order `r`. -/
private theorem isRegularSurfaceCosupported_blowupTransform [IsLocallyNoetherian X]
    {I : X.IdealSheafData} (hI : IsRegularSurfaceCosupported I) {p : X} (hp : p ∈ I.support)
    {r : ℕ} (hr0 : r ≠ 0) (hr : I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1)) :
    IsRegularSurfaceCosupported
      ((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupTransform I r) := by
  set P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩ with hP
  set J := P.blowupTransform I r
  obtain ⟨hpreg, hpdim, hpfin⟩ := hI.2 p hp
  have hstep {z : P.blowup} := blowupTransform_step (z := z) hI hp hr0 hr hr' hP
  have hJ : ∀ z ∈ J.support, colength J z < ⊤ := fun z hz ↦ by
    by_cases hzp : P.blowupToBase z = p
    · exact ((hstep).1 hzp).trans hpfin
    · rw [((hstep).2 hzp).2.1]
      exact (hI.2 _ (P.support_blowupTransform_le I r hz)).2.2
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
    have := J.isLocallyArtinian_subscheme_of_length_stalkIdeal_lt_top hJ
    exact J.finite_support_of_isLocallyArtinian
      ((P.blowupToBase.isProperMap.isCompact_preimage hI.1.isCompact).of_isClosed_subset
        J.support.isClosed (P.support_blowupTransform_le I r))
  by_cases hzp : P.blowupToBase z = p
  · exact ⟨isRegularLocalRing_stalk_blowup_vanishingIdeal_closure_singleton hpdim hzp,
      ringKrullDim_stalk_eq_two hpdim (J.isClosed_singleton_of_length_stalkIdeal_lt_top hJ hz) hzp,
      hJ z hz⟩
  · exact ⟨(((hstep).2 hzp).2.2 (P.support_blowupTransform_le I r hz)).1,
      (((hstep).2 hzp).2.2 (P.support_blowupTransform_le I r hz)).2, hJ z hz⟩

/-- **The induction measure drops.** Blowing up a point of the support at which the colength
attains its maximum `N` lowers the number of points of colength `N`, without creating points of
larger colength. -/
private theorem ncard_lt_of_blowupTransform {I : X.IdealSheafData}
    (hI : IsRegularSurfaceCosupported I) {N : ℕ} (hN : ∀ x ∈ I.support, colength I x ≤ N)
    {p : X} (hp : p ∈ I.support) (hpN : colength I p = N) {r : ℕ} (hr0 : r ≠ 0)
    (hr : I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1))
    {P : X.IdealSheafData} (hP : P = vanishingIdeal ⟨closure {p}, isClosed_closure⟩) :
    (∀ z ∈ (P.blowupTransform I r).support, colength (P.blowupTransform I r) z ≤ N) ∧
      {z | z ∈ (P.blowupTransform I r).support ∧ colength (P.blowupTransform I r) z = N}.ncard <
        {x | x ∈ I.support ∧ colength I x = N}.ncard := by
  set J := P.blowupTransform I r
  have hstep {z : P.blowup} := blowupTransform_step (z := z) hI hp hr0 hr hr' hP
  have hS : {x | x ∈ I.support ∧ colength I x = N}.Finite := hI.1.subset fun _ hx ↦ hx.1
  -- Points of colength `N` of the transform lie off the centre.
  have hne {z : P.blowup} (hz : colength J z = N) : P.blowupToBase z ≠ p := fun hzp ↦
    (lt_irrefl _) ((hstep).1 hzp |>.trans_eq hpN |>.trans_eq hz.symm)
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · by_cases hzp : P.blowupToBase z = p
    · exact ((hstep).1 hzp).le.trans (hpN ▸ le_rfl)
    · rw [((hstep).2 hzp).2.1]
      exact hN _ (P.support_blowupTransform_le I r hz)
  calc {z | z ∈ J.support ∧ colength J z = N}.ncard
      ≤ ({x | x ∈ I.support ∧ colength I x = N} \ {p}).ncard := by
        refine Set.ncard_le_ncard_of_injOn P.blowupToBase (fun z hz ↦ ⟨⟨?_, ?_⟩, hne hz.2⟩)
          ((P.blowupToBase.injOn_preimage_isoLocus).mono fun z hz ↦ ((hstep).2 (hne hz.2)).1)
          hS.sdiff
        · exact P.support_blowupTransform_le I r hz.1
        · rw [← ((hstep).2 (hne hz.2)).2.1, hz.2]
    _ < {x | x ∈ I.support ∧ colength I x = N}.ncard :=
        Set.ncard_sdiff_singleton_lt_of_mem ⟨hp, hpN⟩ hS

/-- Blowing up along `P` first: if the transform of order `r` of an ideal `I ≤ Pʳ` becomes an
effective Cartier divisor on the top of a tower over the blowup, so does `I`. -/
private theorem isEffectiveCartier_comap_toBase_append {P I : X.IdealSheafData} {r : ℕ}
    (h : I ≤ P ^ r) {n : ℕ} {Y : Scheme.{u}} (T : BlowupTower P.blowup n Y)
    (hT : ((P.blowupTransform I r).comap T.toBase).IsEffectiveCartier) :
    (I.comap ((BlowupTower.nil.snoc P).append T).toBase).IsEffectiveCartier := by
  rw [BlowupTower.toBase_append, BlowupTower.toBase_snoc, BlowupTower.toBase_nil,
    Category.comp_id, comap_comp, comap_blowupToBase_eq_pow_mul_blowupTransform h, comap_mul,
    comap_pow]
  exact TauCeti.isEffectiveCartier_mul (TauCeti.isEffectiveCartier_pow
    (T.isEffectiveCartier_comap_toBase P.isEffectiveCartier_comap_blowupToBase) r) hT

/-- The conclusion of principalization: a regular point tower on whose top the total transform is
an effective Cartier divisor. -/
private def IsPrincipalizable (I : X.IdealSheafData) : Prop :=
  ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y),
    BlowupTower.IsRegularPointTower X T ∧ (I.comap T.toBase).IsEffectiveCartier

/-- **One quadratic transformation.** If the transform of `I` at a point of its support, of order
the order of `I` there, can be principalized, then so can `I`. -/
private theorem isPrincipalizable_of_blowupTransform
    {I : X.IdealSheafData} (hI : IsRegularSurfaceCosupported I) {p : X} (hp : p ∈ I.support)
    {r : ℕ} (hr : I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ r)
    (h : IsPrincipalizable
      ((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupTransform I r)) :
    IsPrincipalizable I := by
  obtain ⟨hpreg, hpdim, -⟩ := hI.2 p hp
  have hpcl := I.isClosed_singleton_of_length_stalkIdeal_lt_top (fun x hx ↦ (hI.2 x hx).2.2) hp
  obtain ⟨n, Y, T, hT, hTI⟩ := h
  exact ⟨_, _, _, (BlowupTower.IsRegularPointTower.nil.snoc p hpcl hpreg hpdim).append hT,
    isEffectiveCartier_comap_toBase_append
      ((le_vanishingIdeal_closure_singleton_pow_iff hpcl).mpr hr) T hTI⟩

/-- Principalization by induction on the largest colength `N` and on the number `c` of points of
the support where it is attained. -/
private theorem isPrincipalizable_of_ncard_le (N : ℕ) : ∀ (c : ℕ) {X : Scheme.{u}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData), IsRegularSurfaceCosupported I →
    (∀ x ∈ I.support, colength I x ≤ N) →
    {x | x ∈ I.support ∧ colength I x = N}.ncard ≤ c → IsPrincipalizable I := by
  induction N with
  | zero =>
    intro c X _ I _ hN _
    -- Points of the support have positive colength, so the support is empty.
    have hI : I = ⊤ := (support_eq_bot_iff (I := I)).mp <| eq_bot_iff.mpr fun x hx ↦
      absurd ((one_le_colength hx).trans (hN x hx)) (by simp)
    refine ⟨0, X, .nil, .nil, ?_⟩
    rw [hI, comap_top]
    exact isEffectiveCartier_top X
  | succ N ihN =>
    intro c
    induction c with
    | zero =>
      intro X _ I hI hN hc
      -- No point attains `N + 1`.
      have hS : {x | x ∈ I.support ∧ colength I x = (N + 1 : ℕ)} = ∅ :=
        (Set.ncard_eq_zero (hI.1.subset (Set.sep_subset _ _))).mp (Nat.le_zero.mp hc)
      refine ihN _ I hI (fun x hx ↦ ?_) le_rfl
      have hlt : colength I x < (N + 1 : ℕ) := lt_of_le_of_ne (hN x hx) fun h ↦
        (Set.eq_empty_iff_forall_notMem.mp hS) x ⟨hx, h⟩
      exact Order.le_of_lt_add_one (by simpa only [Nat.cast_add, Nat.cast_one] using hlt)
    | succ c ihc =>
      intro X _ I hI hN hc
      by_cases hp : ∃ p ∈ I.support, colength I p = (N + 1 : ℕ)
      · obtain ⟨p, hp, hpN⟩ := hp
        obtain ⟨r, hr0, hr, hr'⟩ :=
          I.exists_le_maximalIdeal_pow_not_le_succ_of_length_stalkIdeal_lt_top hp (hI.2 p hp).2.2
            (by rw [(hI.2 p hp).2.1]; decide)
        obtain ⟨hN', hc'⟩ := ncard_lt_of_blowupTransform hI hN hp hpN hr0 hr hr' rfl
        have : IsLocallyNoetherian
            (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup :=
          LocallyOfFiniteType.isLocallyNoetherian
            (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupToBase
        exact isPrincipalizable_of_blowupTransform hI hp hr
          (ihc _ (isRegularSurfaceCosupported_blowupTransform hI hp hr0 hr hr') hN' (by omega))
      · refine ihN _ I hI (fun x hx ↦ ?_) le_rfl
        have hlt : colength I x < (N + 1 : ℕ) :=
          lt_of_le_of_ne (hN x hx) fun h ↦ hp ⟨x, hx, h⟩
        exact Order.le_of_lt_add_one (by simpa only [Nat.cast_add, Nat.cast_one] using hlt)

/-- **Principalization at regular surface points** (Zariski). Let `X` be locally Noetherian and
let `I` be an ideal sheaf with finite support, such that at each point `x` of the support the local
ring `𝒪_{X,x}` is regular of dimension two. Then there is a tower of blowups `T` of `X`, each at a
closed point at which the current scheme is regular of dimension two, such that the total transform
of `I` on the top of `T` is an effective Cartier divisor. -/
theorem exists_isRegularPointTower_isEffectiveCartier_comap [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hreg : ∀ x ∈ I.support, IsRegularLocalRing (X.presheaf.stalk x))
    (hdim : ∀ x ∈ I.support, ringKrullDim (X.presheaf.stalk x) = 2) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y),
      BlowupTower.IsRegularPointTower X T ∧ (I.comap T.toBase).IsEffectiveCartier := by
  have := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have hlen (x : X) : colength I x < ⊤ :=
    I.length_stalkIdeal_lt_top_of_forall_isClosed_singleton (fun _ hy ↦
      Scheme.isClosed_singleton_of_ringKrullDim_stalk_eq I.support.isClosed (n := 2) (by decide)
        hdim hy) x
  have hI : IsRegularSurfaceCosupported I := ⟨hfin, fun x hx ↦ ⟨hreg x hx, hdim x hx, hlen x⟩⟩
  -- The colengths at the finitely many points of the support are bounded.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ I.support, colength I x ≤ N := by
    obtain ⟨N, hN⟩ := (hfin.image fun x ↦ (colength I x).toNat).bddAbove
    refine ⟨N, fun x hx ↦ ?_⟩
    rw [← ENat.natCast_toNat (hlen x).ne]
    exact Nat.cast_le.mpr (hN ⟨x, hx, rfl⟩)
  exact isPrincipalizable_of_ncard_le N _ I hI hN le_rfl

/-- On a regular Noetherian integral scheme of dimension at most two, the pullback of a nonzero
ideal sheaf along some finite tower of closed regular point blowups is an effective Cartier
divisor. -/
theorem exists_isRegularPointTower_isEffectiveCartier_comap_of_topologicalKrullDim_le_two
    [IsIntegral X] [IsNoetherian X] [IsRegular X]
    (hX : topologicalKrullDim X ≤ 2) {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y),
      BlowupTower.IsRegularPointTower X T ∧ (I.comap T.toBase).IsEffectiveCartier := by
  obtain ⟨D, J, hD, rfl, hcodim⟩ := exists_isEffectiveCartier_mul_eq hI
  have hdim (p : X) (hp : p ∈ J.support) : ringKrullDim (X.presheaf.stalk p) = 2 := by
    have hco : Order.coheight p = 2 := le_antisymm
      (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim p).trans hX)) (hcodim p hp)
    rw [ringKrullDim_stalk_eq_coheight, hco]
    norm_num
  have hfin : (J.support : Set X).Finite :=
    J.support.isClosed.finite_of_subset_closedPoints fun _ hp ↦
      Scheme.isClosed_singleton_of_ringKrullDim_stalk_eq J.support.isClosed (n := 2)
        (by decide) hdim hp
  obtain ⟨n, Y, T, hT, hJ⟩ :=
    J.exists_isRegularPointTower_isEffectiveCartier_comap hfin (fun _ _ ↦ inferInstance) hdim
  refine ⟨n, Y, T, hT, ?_⟩
  rw [comap_mul]
  exact TauCeti.isEffectiveCartier_mul (T.isEffectiveCartier_comap_toBase hD) hJ

/-- Every blowup along a nonzero ideal sheaf on a regular Noetherian integral scheme of dimension
at most two is dominated by a finite tower of closed regular point blowups. -/
theorem exists_isRegularPointTower_factor_blowup
    [IsIntegral X] [IsNoetherian X] [IsRegular X]
    (hX : topologicalKrullDim X ≤ 2) {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y) (h : Y ⟶ I.blowup),
      BlowupTower.IsRegularPointTower X T ∧ h ≫ I.blowupToBase = T.toBase := by
  obtain ⟨n, Y, T, hT, hcart⟩ :=
    exists_isRegularPointTower_isEffectiveCartier_comap_of_topologicalKrullDim_le_two hX hI
  exact ⟨n, Y, T, I.blowupLift T.toBase hcart, hT, I.blowupLift_blowupToBase T.toBase hcart⟩

end AlgebraicGeometry.Scheme.IdealSheafData
