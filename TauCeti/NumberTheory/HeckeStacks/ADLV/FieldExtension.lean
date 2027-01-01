/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Spherical
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.IwahoriWeyl
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Module.ProjectiveLattice.Descent
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Descent
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Descent
import TauCeti.RingTheory.Isocrystal.SlopeSpace.WittVector
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.BaseChange
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Periodic
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.ResidueField
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# `σ`-conjugacy over an extension of algebraically closed fields

Let `k ⊆ K` be an extension of fields of characteristic `p`, where `k` is algebraically closed. Let
`σ = φ ^ r` be a nontrivial power of the Frobenius of the Witt vectors, acting on `GL_n(W(k)[1/p])`
and on `GL_n(W(K)[1/p])`. For `b` and `b'` in `GL_n(W(k)[1/p])`, this file shows that every
`g ∈ GL_n(W(K)[1/p])` with `g⁻¹ b σ(g) = b'` lies in `GL_n(W(k)[1/p])`. So the `σ`-centralizer
`J_b` of `b` does not change under the extension `k ⊆ K`, and two elements of `GL_n(W(k)[1/p])`
which are `σ`-conjugate over `K` are so over `k`. Likewise, every vector `x` over `W(K)[1/p]` with
`b σ(x) = x` comes from a vector over `W(k)[1/p]`.

The affine Deligne–Lusztig locus `X_w(b)` of a straight element `w` is a single orbit of `J_b` on
points over algebraically closed fields, or it is empty. So all these points are defined over an
algebraic closure of the base field, and `X_w(b)` has dimension at most `0`. This is proved in
`TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Straight`.

## Main results

* `TauCeti.ADLV.twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL`: `σ`-conjugate matrices stay
  `σ`-conjugate after base change.
* `TauCeti.ADLV.dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq_wittVector`: elements of the
  Iwahori–Weyl group whose monomial lifts are `σ`-conjugate have the same dominant Newton point.
* `TauCeti.ADLV.mem_range_wittMapGL_of_twistedConjugate_eq`: a matrix over `K` which conjugates `b`
  to `b'` is defined over `k`.
* `TauCeti.ADLV.mem_range_compLeft_of_wittFrobeniusMulVec_eq`: a vector `x` over `K` with
  `b σ(x) = x` is defined over `k`.
* `TauCeti.ADLV.map_wittMapGL_stabilizer_twistedConjAction`: the `σ`-centralizer of `b` is the same
  over `k` and over `K`.
* `TauCeti.ADLV.twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff`: `σ`-conjugacy over `K` is
  `σ`-conjugacy over `k`.
* `TauCeti.ADLV.twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff_of_isAlgClosed`: for matrices
  over any field `k` of characteristic `p`, `σ`-conjugacy over an algebraically closed extension
  field does not depend on this field.
* `TauCeti.ADLV.exists_wittMapGL_smul_standard_eq`: for a perfect extension field `K` of `k` and a
  nontrivial power `σ` of the Frobenius, every lattice over `K` which is fixed by
  `bσ`, for a matrix `b` over `k`, is the translate of the standard lattice by a matrix over `k`.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of `F`-isocrystals with
  additional structure*, Compositio Math. 103 (1996), Lemma 1.3.
* M. Rapoport and Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Math. Studies 141
  (1996), §1.12.
-/

public section

open Matrix MonoidHom

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear

universe v

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-- **`σ`-conjugate matrices stay `σ`-conjugate after base change** along an algebra `k → S`, for a
power `σ` of the Frobenius. For fields the converse is
`TauCeti.ADLV.twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff`, if `k` is algebraically
closed. -/
theorem twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} {k : Type*} [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    {b b' : GL ι (Localization.Away (p : WittVector p k))}
    (h : TwistedConjClasses.mk (wittFrobeniusGL p ι r k) b = .mk _ b') :
    TwistedConjClasses.mk (wittFrobeniusGL p ι r S) (wittMapGL S b) = .mk _ (wittMapGL S b') := by
  simpa using congrArg (TwistedConjClasses.map (wittMapGL S)
    (MonoidHom.ext (wittMapGL_wittFrobeniusGL S r))) h

/-- **Monomial lifts in the same class have the same Newton point.** Let `σ` be the `r`-th power of
the Frobenius over a field `K` of characteristic `p`. If the monomial lifts of `w` and `w'` for the
uniformizer `p` are `σ`-conjugate in `GL_n(W(K)[1/p])`, then `w` and `w'` have the same dominant
Newton point. -/
theorem dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq_wittVector {n r : ℕ} {K : Type*} [Field K]
    [CharP K p] {w w' : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm (Fin n)) (Fin n)}
    (b : (diagonalRootDatum.{v} n).Base)
    (h : TwistedConjClasses.mk (wittFrobeniusGL p _ r K)
        (iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit w) =
      .mk _ (iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit w')) :
    b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) =
      b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w') := by
  -- Pass to the algebraic closure `E` of `K`, for which `W(E)` is a discrete valuation ring.
  let E := AlgebraicClosure K
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let := IsFractionRing.toField (𝕎 E) (K := Localization.Away (p : 𝕎 E))
  have hp : Irreducible (p : 𝕎 E) := WittVector.irreducible p
  have h := twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL E h
  rw [wittMapGL_iwahoriWeylLift, wittMapGL_iwahoriWeylLift, wittFrobeniusGL_def] at h
  refine dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq (by simp)
    (TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible (π := (p : 𝕎 E))
      (Localization.awayNatCastMap_algebraMap p _) (by rwa [map_natCast])) ?_ b h
  rw [IsUnit.unit_spec,
    TauCeti.IsDiscreteValuationRing.valuation_algebraMap_of_irreducible _ hp]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : r ≠ 0)
  {k : Type*} [Field k] [IsAlgClosed k]

include hr

variable (K : Type*) [Field K] [Algebra k K] [CharP K p]
  {b b' : GL ι (Localization.Away (p : WittVector p k))}

/-- The case of a perfect field `K` of
`TauCeti.ADLV.mem_range_compLeft_of_wittFrobeniusMulVec_eq`. -/
private theorem mem_range_compLeft_of_wittFrobeniusMulVec_eq_of_perfectRing [PerfectRing K p]
    {x : ι → Localization.Away (p : 𝕎 K)} (hx : wittFrobeniusMulVec r b K x = x) :
    x ∈ Set.range ((Localization.awayNatCastMap p
      (WittVector.map (algebraMap k K))).compLeft ι) := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  let := IsFractionRing.toField (𝕎 k) (K := Localization.Away (p : 𝕎 k))
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  let := (Localization.awayNatCastMap p (WittVector.map (p := p) (algebraMap k K))).toAlgebra
  have hp : Irreducible (p : 𝕎 K) := WittVector.irreducible p
  have hj : ⇑((Algebra.linearMap (Localization.Away (p : 𝕎 k)) (Localization.Away (p : 𝕎 K))
      ).compLeft ι) =
      (Localization.awayNatCastMap p (WittVector.map (algebraMap k K))).compLeft ι := by
    ext x i
    simp [RingHom.algebraMap_toAlgebra]
  rw [← hj, ← LinearMap.coe_range, SetLike.mem_coe]
  exact LinearMap.mem_range_of_iterate_eq (π₀ := (p : Localization.Away (p : 𝕎 k))) (c := 0)
    (j := (Algebra.linearMap _ _).compLeft ι) (Φ₀ := wittFrobeniusMulVec r b k)
    (Φ := wittFrobeniusMulVec r b K) (by simp)
    (TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible (π := (p : 𝕎 K))
      (Localization.awayNatCastMap_algebraMap p _) (by rwa [map_natCast]))
    (WittVector.natCast_p_away_ne_zero p k) (by
      rw [map_natCast]
      exact (WittVector.isUniformizer_natCast_p_away p K).val_lt_one.ne)
    (WittVector.periodicPts_awayNatCastMap_frobenius_pow_subset_range _ hr)
    ((IsBaseChange.linearMap _ _).finitePow ι)
    (fun x ↦ by
      simpa only [hj, Algebra.toRingHom_ofId] using
        compLeft_wittFrobeniusMulVec (Algebra.ofId k K) r b x)
    (WittVector.iSup_slopeSpace_eq_top hr (Localization.awayNatCastMap_algebraMap p _) (by
      rw [wittFrobeniusMulVec_self]
      exact mulVecSemilinear_injective (RingHom.injective _)
        (mulVec_injective_of_isUnit b.isUnit)))
    one_pos (by simpa using hx)

/-- **Fixed vectors are defined over the small field.** Let `K` be an extension field of the
algebraically closed field `k` of characteristic `p`, and let `σ` be the `r`-th power of the
Frobenius, `r ≠ 0`. If `b` lies in `GL_n(W(k)[1/p])`, then every vector `x` over `W(K)[1/p]` with
`b σ(x) = x` comes from a vector over `W(k)[1/p]`. -/
theorem mem_range_compLeft_of_wittFrobeniusMulVec_eq {x : ι → Localization.Away (p : 𝕎 K)}
    (hx : wittFrobeniusMulVec r b K x = x) :
    x ∈ Set.range ((Localization.awayNatCastMap p
      (WittVector.map (algebraMap k K))).compLeft ι) := by
  -- the image of `x` over the algebraic closure `E` of `K` is defined over `k`
  let E := AlgebraicClosure K
  have := charP_of_injective_algebraMap (algebraMap K E).injective p
  let i := IsScalarTower.toAlgHom k K E
  have hinj : Function.Injective ((Localization.awayNatCastMap p
      (WittVector.map (p := p) (i : K →+* E))).compLeft ι) :=
    (Localization.awayNatCastMap_injective p
      (WittVector.map_injective _ (i : K →+* E).injective)).comp_left
  obtain ⟨y, hy⟩ := mem_range_compLeft_of_wittFrobeniusMulVec_eq_of_perfectRing hr E (b := b)
    (x := (Localization.awayNatCastMap p (WittVector.map (i : K →+* E))).compLeft ι x)
    (by rw [← compLeft_wittFrobeniusMulVec, hx])
  refine ⟨y, hinj ?_⟩
  rw [← Localization.compLeft_awayNatCastMap_comp_apply, ← WittVector.map_comp,
    i.comp_algebraMap, hy]

/-- The case of a perfect field `K` of
`TauCeti.ADLV.mem_range_wittMapGL_of_twistedConjugate_eq`. -/
private theorem mem_range_wittMapGL_of_twistedConjugate_eq_of_perfectRing [PerfectRing K p]
    {g : GL ι (Localization.Away (p : 𝕎 K))}
    (hg : (wittFrobeniusGL p ι r K).twistedConjugate (wittMapGL K b) g = wittMapGL K b') :
    g ∈ (wittMapGL K : GL ι (Localization.Away (p : 𝕎 k)) →* _).range := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  let := IsFractionRing.toField (𝕎 k) (K := Localization.Away (p : 𝕎 k))
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  simp only [wittMapGL_def, wittFrobeniusGL_def] at hg ⊢
  have hp : Irreducible (p : 𝕎 K) := WittVector.irreducible p
  have hs (c : GL ι (Localization.Away (p : 𝕎 k))) :=
    WittVector.iSup_slopeSpace_eq_top hr (Localization.awayNatCastMap_algebraMap p _)
      (mulVecSemilinear_injective (RingHom.injective _) (mulVec_injective_of_isUnit c.isUnit))
  refine GeneralLinearGroup.mem_range_map_of_twistedConjugate_eq (fun x ↦ ?_) (by simp)
    (TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible (π := (p : 𝕎 K))
      (Localization.awayNatCastMap_algebraMap p _) (by rwa [map_natCast]))
    ?_ ?_ (WittVector.periodicPts_awayNatCastMap_frobenius_pow_subset_range _ hr) (hs b) (hs b') hg
  · rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← Localization.awayNatCastMap_comp,
      ← Localization.awayNatCastMap_comp, WittVector.map_comp_frobenius_pow]
  · exact WittVector.natCast_p_away_ne_zero p k
  · rw [map_natCast]
    exact (WittVector.isUniformizer_natCast_p_away p K).val_lt_one.ne

/-- **Conjugating matrices are defined over the small field.** Let `K` be an extension field of the
algebraically closed field `k` of characteristic `p`, and let `σ` be the `r`-th power of the
Frobenius, `r ≠ 0`. If `b` and `b'` lie in `GL_n(W(k)[1/p])` and `g⁻¹ b σ(g) = b'` for a matrix `g`
in `GL_n(W(K)[1/p])`, then `g` comes from `GL_n(W(k)[1/p])`. -/
theorem mem_range_wittMapGL_of_twistedConjugate_eq {g : GL ι (Localization.Away (p : 𝕎 K))}
    (hg : (wittFrobeniusGL p ι r K).twistedConjugate (wittMapGL K b) g = wittMapGL K b') :
    g ∈ (wittMapGL K : GL ι (Localization.Away (p : 𝕎 k)) →* _).range := by
  -- the image of `g` over the algebraic closure of `K` is defined over `k`
  have := charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  obtain ⟨h, hh⟩ := mem_range_wittMapGL_of_twistedConjugate_eq_of_perfectRing hr
    (AlgebraicClosure K) (b := b) (b' := b') (g := wittMapGL (AlgebraicClosure K) g) <| by
      rw [← wittMapGL_wittMapGL (S := K) _ b, ← wittMapGL_wittMapGL (S := K) _ b', ← hg,
        twistedConjugate_wittMapGL]
  exact ⟨h, wittMapGL_injective (AlgebraicClosure K) (by rw [wittMapGL_wittMapGL, hh])⟩

/-- **The `σ`-centralizer is the same over the large field.** Let `K` be an extension field of the
algebraically closed field `k` of characteristic `p`, and let `σ` be the `r`-th power of the
Frobenius, `r ≠ 0`. The `σ`-centralizer in `GL_n(W(K)[1/p])` of an element `b` of `GL_n(W(k)[1/p])`
is the image of its `σ`-centralizer in `GL_n(W(k)[1/p])`. -/
theorem map_wittMapGL_stabilizer_twistedConjAction :
    (@MulAction.stabilizer _ _ _ (wittFrobeniusGL p ι r k).twistedConjAction b).map (wittMapGL K) =
      @MulAction.stabilizer _ _ _ (wittFrobeniusGL p ι r K).twistedConjAction (wittMapGL K b) :=
  map_stabilizer_twistedConjAction (MonoidHom.ext (wittMapGL_wittFrobeniusGL K r))
    (wittMapGL_injective K) fun _ ↦ mem_range_wittMapGL_of_twistedConjugate_eq hr K

omit hr in
/-- **`σ`-conjugacy is the same over the large field.** Let `K` be an extension field of the
algebraically closed field `k` of characteristic `p`, and let `σ` be a power of the Frobenius. For
`σ = id` this is about ordinary conjugacy. Two elements of `GL_n(W(k)[1/p])` are `σ`-conjugate in
`GL_n(W(K)[1/p])` if and only if they are `σ`-conjugate in `GL_n(W(k)[1/p])`. -/
theorem twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff :
    TwistedConjClasses.mk (wittFrobeniusGL p ι r K) (wittMapGL K b) = .mk _ (wittMapGL K b') ↔
      TwistedConjClasses.mk (wittFrobeniusGL p ι r k) b = .mk _ b' := by
  rcases eq_or_ne r 0 with rfl | hr
  · have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
    let := IsFractionRing.toField (𝕎 k) (K := Localization.Away (p : 𝕎 k))
    have := (IsFractionRing.isDomain (𝕎 K) (K := Localization.Away (p : 𝕎 K))).toNontrivial
    let := (Localization.awayNatCastMap p (WittVector.map (p := p) (algebraMap k K))).toAlgebra
    rw [wittFrobeniusGL_zero, wittFrobeniusGL_zero, TwistedConjClasses.mk_id_eq_mk_id_iff,
      TwistedConjClasses.mk_id_eq_mk_id_iff, wittMapGL_def]
    exact GeneralLinearGroup.isConj_map_iff
  · exact TwistedConjClasses.mk_apply_eq_mk_apply_iff
      (MonoidHom.ext (wittMapGL_wittFrobeniusGL K r)) (wittMapGL_injective K)
      fun _ ↦ mem_range_wittMapGL_of_twistedConjugate_eq hr K

omit hr [IsAlgClosed k] in
/-- **`σ`-conjugacy over algebraically closed fields does not depend on the field.** Let `K` and
`K'` be algebraically closed extension fields of a field `k` of characteristic `p`, and let `σ` be a
power of the Frobenius. Two elements of `GL_n(W(k)[1/p])` are `σ`-conjugate over `K` if and only if
they are `σ`-conjugate over `K'`. -/
theorem twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff_of_isAlgClosed (K K' : Type*) [Field K]
    [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [Algebra k K] [Algebra k K'] [CharP k p]
    {b b' : GL ι (Localization.Away (p : WittVector p k))} :
    TwistedConjClasses.mk (wittFrobeniusGL p ι r K) (wittMapGL K b) = .mk _ (wittMapGL K b') ↔
      TwistedConjClasses.mk (wittFrobeniusGL p ι r K') (wittMapGL K' b) =
        .mk _ (wittMapGL K' b') := by
  -- compare both with the algebraic closure `E` of `k` in `K`, which embeds in `K'`
  let E := algebraicClosure k K
  have : IsAlgClosed E := (algebraicClosure.isAlgClosure k K).isAlgClosed
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  have := charP_of_injective_algebraMap (algebraMap k K').injective p
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  let i : E →ₐ[k] K' := IsAlgClosed.lift
  let := i.toAlgebra
  have : IsScalarTower k E K' := .of_algebraMap_eq' i.comp_algebraMap.symm
  have hE := twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff (r := r) K (b := wittMapGL E b)
    (b' := wittMapGL E b')
  have hE' := twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff (r := r) K' (b := wittMapGL E b)
    (b' := wittMapGL E b')
  rw [wittMapGL_wittMapGL, wittMapGL_wittMapGL] at hE hE'
  exact hE.trans hE'.symm

open ProjectiveLattice in
/-- The case of an algebraically closed field `K` of
`TauCeti.ADLV.exists_wittMapGL_smul_standard_eq`. -/
private theorem exists_wittMapGL_smul_standard_eq_of_isAlgClosed [IsAlgClosed K]
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (ι → Localization.Away (p : 𝕎 K))} (hΛ : wittFrobeniusTwist r (wittMapGL K b) Λ = Λ) :
    ∃ g : GL ι (Localization.Away (p : 𝕎 k)),
      wittMapGL K g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι = Λ := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) Λ
  rw [wittFrobeniusTwist_smul_standard, eq_comm, smul_standard_eq_smul_standard_iff, ← mul_assoc,
    ← twistedConjugate_apply] at hΛ
  -- By Lang's theorem over `W(K)`, `(g h)⁻¹ b σ(g h) = 1` for some integral matrix `h`.
  have hσ (x : GL ι (𝕎 K)) : wittFrobeniusGL p ι r K (GeneralLinearGroup.map (algebraMap _ _) x) =
      GeneralLinearGroup.map (algebraMap _ _)
        (GeneralLinearGroup.map ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r) x) := by
    ext i j
    simp [wittFrobeniusGL_def, Localization.awayNatCastMap_algebraMap]
  obtain ⟨h, hh, hgh⟩ := exists_twistedConjugate_eq_one_of_surjOn
    (surjOn_inv_mul_map_range _ _ _ hσ
      (IsLocalRing.surjective_commutatorMap_generalLinearGroup_map ι (IsNoetherian.noetherian _) hr
        (WittVector.residue_frobenius_pow r))) (by rwa [doubleCoset_one_self])
  rw [twistedConjugate_twistedConjugate] at hgh
  obtain ⟨g', hg'⟩ := mem_range_wittMapGL_of_twistedConjugate_eq hr K (k := k) (b := b) (b' := 1)
    (g := g * h) (by rw [map_one, hgh])
  refine ⟨g', ?_⟩
  rwa [hg', eq_comm, smul_standard_eq_smul_standard_iff, inv_mul_cancel_left]

open ProjectiveLattice in
/-- **Lattices fixed by `bσ` are defined over the small field.** Let `K` be a perfect extension
field of the algebraically closed field `k` of characteristic `p`, let `σ` be the `r`-th power of
the Frobenius, `r ≠ 0`, and let `b` be a matrix in `GL_n(W(k)[1/p])`. Every lattice over `K` with
`bσ(Λ) = Λ` is the translate of the standard lattice by a matrix over `k`. -/
theorem exists_wittMapGL_smul_standard_eq [PerfectRing K p]
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (ι → Localization.Away (p : 𝕎 K))} (hΛ : wittFrobeniusTwist r (wittMapGL K b) Λ = Λ) :
    ∃ g : GL ι (Localization.Away (p : 𝕎 k)),
      wittMapGL K g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι = Λ := by
  let E := AlgebraicClosure K
  have := charP_of_injective_algebraMap (algebraMap K E).injective p
  -- The base change of `Λ` to the algebraic closure of `K` is a translate by a matrix over `k`.
  obtain ⟨g, hg⟩ := exists_wittMapGL_smul_standard_eq_of_isAlgClosed hr E (b := b)
    (Λ := Λ.awayNatCastBaseChange (WittVector.map (algebraMap K E))) (by
      conv_rhs => rw [← hΛ, awayNatCastBaseChange_wittFrobeniusTwist, ← wittMapGL_def,
        wittMapGL_wittMapGL])
  refine ⟨g, awayNatCastBaseChange_injective (WittVector.map (algebraMap K E))
    (fun _ ↦ (WittVector.natCast_dvd_map_iff (CharP.cast_eq_zero K p)
      (algebraMap K E).injective).1) ?_⟩
  rw [← hg, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard, ← wittMapGL_def,
    wittMapGL_wittMapGL]

end TauCeti.ADLV
