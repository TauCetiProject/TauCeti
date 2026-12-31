/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Straight
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension
import TauCeti.NumberTheory.HeckeStacks.ADLV.Straight
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The dimension of affine Deligne–Lusztig varieties of straight elements

Let `k` be a field of characteristic `p`, let `b ∈ GL_n(W(k)[1/p])` and let `σ` be a nontrivial
power of the Witt vector Frobenius. Let `w` be a straight element of the Iwahori–Weyl group
`ℤ ^ n ⋊ S_n`, that is `ℓ(w ^ m) = m ℓ(w)` for all `m`, with monomial lift `m_w` for the uniformizer
`p`. This file computes the dimension of the affine Deligne–Lusztig locus `X_w(b)` in the Witt
vector affine flag variety (`TauCeti.ADLV.wittIwahoriLocus`): it is `0` if `b` is `σ`-conjugate to
`m_w` over an algebraically closed extension field of `k`, and otherwise `X_w(b)` has no points over
perfect fields and dimension `⊥`.

This is the case of straight elements of the dimension formula `dim X_w(b) = ℓ(w) - ⟨ν_b, 2ρ⟩` for
elements `w` of minimal length in their `σ`-conjugacy class, where `ν_b` is the dominant Newton
point of `b`. A straight element satisfies `ℓ(w) = ⟨ν_b, 2ρ⟩` for `b = m_w`
(`RootPairing.Base.isStraight_iff_iwahoriWeylLength_eq`), so the right side is `0`.

For the proof, let `K` be an algebraically closed extension field of `k`. Every point of `X_w(b)`
over `K` is of the form `g L`, where `L` is the standard chain of lattices and `g⁻¹ b σ(g) = m_w`.
The matrices `b` and `m_w` are defined over the algebraic closure of `k` in `K`. Hence so is `g`
(`TauCeti.ADLV.mem_range_wittMapGL_of_twistedConjugate_eq`), and all points of `X_w(b)` have
transcendence degree `0` over `k`.

## Main results

* `TauCeti.ADLV.mem_wittIwahoriLocus_iff_of_isStraight`: over an algebraically closed field the
  points of `X_w(b)` are the flags `g L` with `g⁻¹ b σ(g) = m_w`.
* `TauCeti.ADLV.nonempty_wittIwahoriLocus_obj_iff_of_isStraight`: `X_w(b)` has a point over an
  algebraically closed field `K` of characteristic `p` if and only if `b` and `m_w` are
  `σ`-conjugate over `K`.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_le_zero_of_isStraight`: `dim X_w(b) ≤ 0`. This needs no
  assumption on the characteristic of `k`, since `X_w(b)` is empty in the other characteristics.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_zero_iff_of_isStraight` and
  `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_bot_iff_of_isStraight`: the dimension is `0` if `b`
  and `m_w` are `σ`-conjugate over an algebraically closed extension field of characteristic `p`,
  and `⊥` if they are not.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_iwahoriWeylLift_of_isStraight` and
  `TauCeti.ADLV.dimension_wittIwahoriLocus_iwahoriWeylLift_inl`: `dim X_w(m_w) = 0`, in particular
  for all translations `w`.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq`: for every `w`,
  straight or not, `X_w(b)` is nonempty if `b` is `σ`-conjugate to `m_w` over an extension field
  of `k` of characteristic `p`. The case `b = m_w` is
  `TauCeti.ADLV.dimension_wittIwahoriLocus_iwahoriWeylLift_nonneg`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 4.8.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 3.2.
-/

public section

open CategoryTheory Equiv Matrix MonoidHom TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-- The unit `p` of `W(A)[1/p]`. -/
local notation "ϖ" A => IsLocalization.Away.algebraMap_isUnit
  (S := Localization.Away (p : WittVector p A)) (p : WittVector p A)

variable {n r : ℕ} (hr : r ≠ 0)
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  (hw : (MonoidHom.id _).IsStraight (diagonalRootBase n).iwahoriWeylLength
    (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w))

include hr hw

/-- **The points of `X_w(b)` for straight `w`.** Let `σ` be the `r`-th power of the Frobenius,
`r ≠ 0`, and let `w` be straight with monomial lift `m_w`. Over an algebraically closed field, the
points of `X_w(b)` are the flags `g L` with `g⁻¹ b σ(g) = m_w`, for the standard chain of
lattices `L`. -/
theorem mem_wittIwahoriLocus_iff_of_isStraight {k : Type u} [CommRing k]
    {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
    {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
    {Λ : Fin (n + 1) → ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin (n + 1) → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (wittIwahoriLocus r b w).obj ⟨.of k K, hK⟩ ↔
      ∃ g, (wittFrobeniusGL p _ r K).twistedConjugate (wittMapGL K b) g =
        iwahoriWeylLift (ϖ K).unit w ∧ ∀ i, g • standardChain (ϖ K) i = Λ i := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hΛ⟩ ↦ funext hΛ ▸
    smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq hg⟩
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 <|
    mem_wittFlags_field_iff.1 (wittIwahoriLocus_le_wittFlags r b w _ h)
  obtain rfl := funext hg
  rw [smul_standardChain_mem_wittIwahoriLocus_iff, wittFrobeniusGL_def] at h
  obtain ⟨g', hg', hgg'⟩ :=
    exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints_of_isStraight hw
    (Localization.awayNatCastMap_algebraMap p _) hr
    ((IsLocalRing.residue _).map_pow_endomorphism_apply WittVector.residue_frobenius r)
    (WittVector.irreducible p) (map_natCast _ p) (IsUnit.unit_spec _) h
  rw [← wittFrobeniusGL_def] at hg'
  rw [QuotientGroup.eq, iwahori, (WittVector.irreducible p).maximalIdeal_eq] at hgg'
  exact ⟨g', hg', forall_smul_standardChain_eq_iff.2 hgg'⟩

/-- **Nonemptiness of `X_w(b)` for straight `w`.** Let `σ` be the `r`-th power of the Frobenius,
`r ≠ 0`, and let `w` be straight with monomial lift `m_w`. The locus `X_w(b)` has a point over a
given algebraically closed field `K` if and only if `b` and `m_w` are `σ`-conjugate in
`GL_(n+1)(W(K)[1/p])`. -/
theorem nonempty_wittIwahoriLocus_obj_iff_of_isStraight {k : Type u} [CommRing k]
    {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
    {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)} :
    ((wittIwahoriLocus r b w).obj ⟨.of k K, hK⟩).Nonempty ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  rw [TwistedConjClasses.mk_eq_mk_iff_exists_twistedConjugate_eq]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨g, hg⟩ ↦
    ⟨_, smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq hg⟩⟩
  obtain ⟨g, hg, -⟩ := (mem_wittIwahoriLocus_iff_of_isStraight hr hw).1 h
  exact ⟨g, hg⟩

variable {k : Type u} [Field k] {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}

/-- **The locus of a straight element has dimension at most `0`.** Let `b ∈ GL_(n+1)(W(k)[1/p])`
for a field `k`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` be straight. All
points of `X_w(b)` are defined over algebraic extensions of `k`, so `dim X_w(b) ≤ 0`. -/
theorem dimension_wittIwahoriLocus_le_zero_of_isStraight :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor ≤ 0 := by
  refine dimension_le_iff.2 fun x ↦ (WithBot.coe_eq_zero.2 (pointSet.trdeg_eq_zero_iff.2 ?_)).le
  obtain ⟨K, _, _, _, hK, ⟨Λ, hΛ⟩, rfl, -⟩ := x.exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  obtain ⟨g, hg, hgΛ⟩ := (mem_wittIwahoriLocus_iff_of_isStraight hr hw).1 hΛ
  -- `g` is defined over the algebraic closure `E` of `k` in `K`
  let E := algebraicClosure k K
  have : IsAlgClosed E := (algebraicClosure.isAlgClosure k K).isAlgClosed
  have : CharP E p := (algebraMap E K).charP (algebraMap E K).injective p
  have hE : CommAlgCat.isPerfectFpAlgebra p (.of k E) :=
    CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨inferInstanceAs (PerfectRing E p), CharP.cast_eq_zero E p⟩
  rw [← wittMapGL_wittMapGL (S := E) K, ← wittMapGL_iwahoriWeylLift E K] at hg
  obtain ⟨h, rfl⟩ := mem_range_wittMapGL_of_twistedConjugate_eq hr K hg
  have hh : (wittFrobeniusGL p _ r E).twistedConjugate (wittMapGL E b) h =
      iwahoriWeylLift (ϖ E).unit w := wittMapGL_injective K <| by
    rw [← hg, map_twistedConjugate _ (MonoidHom.ext (wittMapGL_wittFrobeniusGL K r))]
  let φ : (⟨.of k E, hE⟩ : PerfectFpAlgCat.{w} p k) ⟶ ⟨.of k K, hK⟩ :=
    ObjectProperty.homMk (CommAlgCat.ofHom E.val)
  let y : (wittIwahoriLocus.{w} r b w).toFunctor.obj ⟨.of k E, hE⟩ :=
    ⟨_, smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq hh⟩
  refine ⟨_, Field.toIsField E, y, ?_, inferInstanceAs (Algebra.IsAlgebraic k E)⟩
  rw [← pointSet.mk_map (Field.toIsField E) (Field.toIsField K) φ y]
  refine congrArg (pointSet.mk _) (Subtype.ext (funext fun i ↦ ?_))
  -- the ring homomorphism which underlies `φ` is the inclusion of `E`
  have hφ : (φ.hom.hom : E →+* K) = algebraMap E K := rfl
  rw [Subfunctor.toFunctor_map_val, FunctorToTypes.pi_map_apply,
    perfectAlgebraWittLatticeFunctor_map_apply, hφ]
  -- the member `i` of the flag `y` is `h • standardChain (ϖ E) i`
  refine (awayNatCastBaseChange_GL_smul _ _ _).trans ?_
  rw [awayNatCastBaseChange_standardChain _ _ (ϖ K), ← wittMapGL_def]
  exact hgΛ i

omit [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component] hr hw in
/-- **A criterion for `X_w(b)` to be nonempty.** Let `w` be any element of the Iwahori–Weyl group,
straight or not, with monomial lift `m_w`. If `b` and `m_w` are `σ`-conjugate over an extension
field `K` of `k` of characteristic `p`, then `X_w(b)` is nonempty. -/
theorem dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq (K : Type w) [Field K]
    [Algebra k K] [CharP K p]
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (h : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit w)) :
    0 ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor := by
  let E := AlgebraicClosure K
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hE : CommAlgCat.isPerfectFpAlgebra p (.of k E) := CommAlgCat.isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing E p), CharP.cast_eq_zero E p⟩
  obtain ⟨g, hg⟩ := TwistedConjClasses.mk_eq_mk_iff_exists_twistedConjugate_eq.1 h
  replace hg := congrArg (wittMapGL E) hg
  rw [map_twistedConjugate _ (MonoidHom.ext (wittMapGL_wittFrobeniusGL E r)), wittMapGL_wittMapGL,
    wittMapGL_iwahoriWeylLift] at hg
  exact dimension_nonneg_iff.2 ⟨⟨.of k E, hE⟩, Field.toIsField E,
    ⟨_, smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq hg⟩⟩

/-- For straight `w`, the dimension of `X_w(b)` is nonnegative if and only if `b` is `σ`-conjugate
to `m_w` over a given algebraically closed field `K` containing `k`. -/
private theorem dimension_wittIwahoriLocus_nonneg_iff_of_isStraight (K : Type w) [Field K]
    [IsAlgClosed K] [Algebra k K] [CharP K p] :
    0 ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  refine ⟨fun h ↦ ?_, dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq K⟩
  obtain ⟨L, hL, ⟨y⟩⟩ := dimension_nonneg_iff.1 h
  obtain ⟨L, _, _, _, hL, y, -⟩ := (pointSet.mk hL y).exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  have h := (nonempty_wittIwahoriLocus_obj_iff_of_isStraight hr hw).1 ⟨_, y.property⟩
  rw [← wittMapGL_iwahoriWeylLift k] at h ⊢
  exact (twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff_of_isAlgClosed L K).1 h

/-- **The dimension of `X_w(b)` for straight `w`.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`,
let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` be straight with monomial lift
`m_w`. Let `K` be any algebraically closed extension field of `k` of characteristic `p`. Then
`dim X_w(b) = 0` if and only if `b` and `m_w` are `σ`-conjugate in `GL_(n+1)(W(K)[1/p])`. -/
theorem dimension_wittIwahoriLocus_eq_zero_iff_of_isStraight (K : Type w) [Field K]
    [IsAlgClosed K] [Algebra k K] [CharP K p] :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor = 0 ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  rw [← dimension_wittIwahoriLocus_nonneg_iff_of_isStraight hr hw K, le_antisymm_iff,
    and_iff_right (dimension_wittIwahoriLocus_le_zero_of_isStraight hr hw)]

/-- **Emptiness of `X_w(b)` for straight `w`.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`, let
`σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` be straight with monomial lift `m_w`.
Let `K` be any algebraically closed extension field of `k` of characteristic `p`. Then
`dim X_w(b) = ⊥`, that is `X_w(b)` has no points over perfect fields, if and only if `b` and `m_w`
are not `σ`-conjugate in `GL_(n+1)(W(K)[1/p])`. -/
theorem dimension_wittIwahoriLocus_eq_bot_iff_of_isStraight (K : Type w) [Field K]
    [IsAlgClosed K] [Algebra k K] [CharP K p] :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor = ⊥ ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) ≠
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  rw [ne_eq, ← dimension_wittIwahoriLocus_nonneg_iff_of_isStraight hr hw K, not_le,
    WithBot.lt_zero_iff_eq_bot]

/-- Let `k` be a field of characteristic `p`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`,
and let `w` be straight with monomial lift `m_w`. Then `dim X_w(m_w) = 0`. -/
theorem dimension_wittIwahoriLocus_iwahoriWeylLift_of_isStraight [CharP k p] :
    dimension (wittIwahoriLocus.{u} r (iwahoriWeylLift (ϖ k).unit w) w).toFunctor = 0 := by
  have := charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  rw [dimension_wittIwahoriLocus_eq_zero_iff_of_isStraight hr hw (AlgebraicClosure k),
    wittMapGL_iwahoriWeylLift]

omit [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component] hr hw in
/-- For every element `w` of the Iwahori–Weyl group with monomial lift `m_w`, and every field `k` of
characteristic `p`, the locus `X_w(m_w)` is nonempty. -/
theorem dimension_wittIwahoriLocus_iwahoriWeylLift_nonneg [CharP k p]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    0 ≤ dimension (wittIwahoriLocus.{u} r (iwahoriWeylLift (ϖ k).unit w) w).toFunctor :=
  dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq k
    (by rw [wittMapGL_iwahoriWeylLift])

omit [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component] hw in
/-- **Translations.** Let `k` be a field of characteristic `p` and let `σ` be the `r`-th power of
the Frobenius, `r ≠ 0`. If `w` is the translation by `a`, whose monomial lift is `diag(p ^ (-a i))`,
then `dim X_w(diag(p ^ (-a i))) = 0`. -/
theorem dimension_wittIwahoriLocus_iwahoriWeylLift_inl [CharP k p]
    (a : Fin (n + 1) → Multiplicative ℤ) :
    dimension (wittIwahoriLocus.{u} r (iwahoriWeylLift (ϖ k).unit (.inl a)) (.inl a)).toFunctor =
      0 := by
  classical
  exact dimension_wittIwahoriLocus_iwahoriWeylLift_of_isStraight hr
    (isStraight_diagonalExtendedAffineWeylGroupMulEquiv_inl.{0} a)

end TauCeti.ADLV
