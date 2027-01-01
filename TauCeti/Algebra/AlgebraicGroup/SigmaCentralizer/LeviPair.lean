/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.ClosedSubgroup
public import TauCeti.GroupTheory.FixedSubgroup.Orbit.Fiber

/-!
# Conjugacy classes of pairs of closed subgroups of the twisted centralizer

Let `G` be an affine group over a field `K`, let `σ` be an automorphism of a field extension `L / K`
with fixed field `K`, and let `b ∈ G(L)`. Let `J_b` be the twisted centralizer of `b`, an affine
group over `K` with a closed embedding `(J_b)_L → G_L`.

Let `M ⊆ P` be closed subgroups of `G` over `K`; the case to keep in mind is a parabolic subgroup
and a Levi subgroup of it. This file classifies the pairs `(P', M')` of closed subgroups of `J_b`
over `K` whose images in `G_L` are `(y P_L y⁻¹, y M_L y⁻¹)` for some `y ∈ G(L)`, up to conjugation
by `J_b(K)`. Assume that `(J_b)_L → G_L` is an isomorphism, and that a point of `G(L)` normalizing
both `P_L` and `M_L` lies in `M(L)`. Then `t = y⁻¹ b σ(y)` lies in `M(L)`, and sending `(P', M')`
to the class of `t` is a bijection from the conjugacy classes of these pairs to the `σ`-conjugacy
classes of `M(L)` that map to the class of `b` in `G(L)`.

The proof views the pairs as the fixed points of `Ad(b) ∘ σ` in the orbit of `(P_L, M_L)` and uses
the general classification `TauCeti.MulActionHom.fixedPointsFiberEquiv` of orbits of fixed points.

## Main definitions

* `TauCeti.CommHopfAlgCat.twistedCentralizerPairs`: the pairs of closed subgroups of `J_b` of type
  `(P, M)`, with the action of `J_b(K)` by conjugation.
* `TauCeti.CommHopfAlgCat.twistedCentralizerPairsEquiv`: the classification of their conjugacy
  classes.

## Main results

* `TauCeti.CommHopfAlgCat.exists_mapDomain_mkQuotient_eq`: the element `y⁻¹ b σ(y)` lies in `M(L)`.
* `TauCeti.CommHopfAlgCat.coe_twistedCentralizerPairsEquiv_mk`,
  `TauCeti.CommHopfAlgCat.twistedCentralizerPairsEquiv_symm_mk`: the values of the bijection and of
  its inverse.
* `TauCeti.CommHopfAlgCat.nonempty_twistedCentralizerPairs_iff`: there is a pair of type `(P, M)` if
  and only if `b` is `σ`-conjugate in `G(L)` to an element of `M(L)`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
-/

public section

open CategoryTheory WithConv
open TauCeti.AlgHom (baseChangePointsMulEquiv)
open _root_.AlgHom (mapValue)
open _root_.CommHopfAlgCat (quotient mkQuotient mkQuotient_surjective)
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]

section Pairs

variable {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
  (b : WithConv (H →ₐ[K] L)) (P M : HopfIdeal K H)

/-- **The pairs of closed subgroups of `J_b` of type `(P, M)`**: the pairs whose images in `G_L` are
`y P_L y⁻¹` and `y M_L y⁻¹` for one point `y ∈ G(L)`. The group `J_b(K)` acts on them by
conjugation. -/
def twistedCentralizerPairs :
    SubMulAction (WithConv (twistedCentralizer hσ b →ₐ[K] K))
      (HopfIdeal K (twistedCentralizer hσ b) × HopfIdeal K (twistedCentralizer hσ b)) where
  carrier := {p | ∃ y : WithConv (H →ₐ[K] L),
    twistedCentralizerImage hσ b p.1 = y • baseChangeHopfIdeal (K := L) (H := .of K H) P ∧
      twistedCentralizerImage hσ b p.2 = y • baseChangeHopfIdeal (K := L) (H := .of K H) M}
  smul_mem' x p := fun ⟨y, hP, hM⟩ ↦
    ⟨twistedCentralizerRationalPointsMulEquiv hσ b x * y, by
      rw [Prod.smul_fst, HopfIdeal.smul_eq_conjugate, twistedCentralizerImage_conjugate, hP,
        mul_smul], by
      rw [Prod.smul_snd, HopfIdeal.smul_eq_conjugate, twistedCentralizerImage_conjugate, hM,
        mul_smul]⟩

variable {b P M} in
/-- A pair of closed subgroups of `J_b` is of type `(P, M)` exactly when its images in `G_L` are
conjugate to `P_L` and `M_L` by one point of `G(L)`. -/
theorem mem_twistedCentralizerPairs_iff
    {p : HopfIdeal K (twistedCentralizer hσ b) × HopfIdeal K (twistedCentralizer hσ b)} :
    p ∈ twistedCentralizerPairs hσ b P M ↔ ∃ y : WithConv (H →ₐ[K] L),
      twistedCentralizerImage hσ b p.1 = y • baseChangeHopfIdeal (K := L) (H := .of K H) P ∧
        twistedCentralizerImage hσ b p.2 = y • baseChangeHopfIdeal (K := L) (H := .of K H) M :=
  Iff.rfl

end Pairs

section Classification

variable {σ : L ≃ₐ[K] L}
  (hσ : ∀ x, (σ : L →ₐ[K] L) x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L))
  (P M : HopfIdeal K H)

/-- The pair `(P_L, M_L)`. -/
private noncomputable abbrev basePair :
    HopfIdeal L (baseChange (K := L) (.of K H)) × HopfIdeal L (baseChange (K := L) (.of K H)) :=
  (baseChangeHopfIdeal (K := L) (H := .of K H) P, baseChangeHopfIdeal (K := L) (H := .of K H) M)

variable (H) in
/-- The action of `σ` on pairs of closed subgroups of `G_L`. -/
private noncomputable abbrev pairHom (σ : L ≃ₐ[K] L) :
    HopfIdeal L (baseChange (K := L) (.of K H)) × HopfIdeal L (baseChange (K := L) (.of K H))
      →ₑ[mapValue (H := H) (σ : L →ₐ[K] L)]
    HopfIdeal L (baseChange (K := L) (.of K H)) × HopfIdeal L (baseChange (K := L) (.of K H)) :=
  (mapBaseChangeHopfIdealHom σ).prodMap (mapBaseChangeHopfIdealHom σ)

private theorem pairHom_basePair : pairHom H σ (basePair P M) = basePair (L := L) P M :=
  Prod.ext
    ((mapBaseChangeHopfIdealHom_apply σ _).trans
      (mapBaseChangeHopfIdeal_baseChangeHopfIdeal (H := .of K H) σ P))
    ((mapBaseChangeHopfIdealHom_apply σ _).trans
      (mapBaseChangeHopfIdeal_baseChangeHopfIdeal (H := .of K H) σ M))

/-- The rational points of `J_b` as the fixed subgroup of the inner twist of `σ`. -/
private noncomputable def rationalPointsEquivFixed :
    WithConv (twistedCentralizer hσ b →ₐ[K] K) ≃*
      fixedSubgroup ((MulAut.conj b).toMonoidHom.comp (mapValue (σ : L →ₐ[K] L))) :=
  (twistedCentralizerRationalPointsMulEquiv hσ b).trans <| MulEquiv.subgroupCongr <| by
    rw [AlgHom.twistedCentralizer_eq_fixedSubgroup, MulEquiv.toMonoidHom_eq_coe]

private theorem coe_rationalPointsEquivFixed (x : WithConv (twistedCentralizer hσ b →ₐ[K] K)) :
    (rationalPointsEquivFixed hσ b x : WithConv (H →ₐ[K] L)) =
      twistedCentralizerRationalPointsMulEquiv hσ b x := by
  rw [rationalPointsEquivFixed, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]

/-- The pair of images in `G_L` of two closed subgroups of `J_b` is fixed by `Ad(b) ∘ σ`. -/
private theorem image_mem_fixedPoints (I J : HopfIdeal K (twistedCentralizer hσ b)) :
    (twistedCentralizerImage hσ b I, twistedCentralizerImage hσ b J) ∈
      ((pairHom H σ).innerTwist b).fixedPoints := by
  have h (I : HopfIdeal K (twistedCentralizer hσ b)) :=
    ((mem_range_twistedCentralizerImage_iff hσ b).mp ⟨I, rfl⟩).2
  rw [MulActionHom.mem_fixedPoints, MulActionHom.innerTwist_apply]
  exact Prod.ext ((congrArg (b • ·) (mapBaseChangeHopfIdealHom_apply σ _)).trans (h I))
    ((congrArg (b • ·) (mapBaseChangeHopfIdealHom_apply σ _)).trans (h J))

/-- A pair of closed subgroups of `J_b` gives a pair of closed subgroups of `G_L` that is fixed by
`Ad(b) ∘ σ`. -/
private noncomputable def pairsToFixed :
    twistedCentralizerPairs hσ b P M →ₑ[rationalPointsEquivFixed hσ b]
      ((pairHom H σ).innerTwist b).fixedPoints where
  toFun p := ⟨_, image_mem_fixedPoints hσ b p.val.1 p.val.2⟩
  map_smul' x p := Subtype.ext <| by
    rw [SubMulAction.val_smul, SubMulAction.val_smul, Subgroup.smul_def,
      coe_rationalPointsEquivFixed]
    exact Prod.ext (twistedCentralizerImage_conjugate hσ b _ x)
      (twistedCentralizerImage_conjugate hσ b _ x)

private theorem coe_pairsToFixed (p : twistedCentralizerPairs hσ b P M) :
    (pairsToFixed hσ b P M p : _ × _) =
      (twistedCentralizerImage hσ b p.val.1, twistedCentralizerImage hσ b p.val.2) :=
  rfl

private theorem pairsToFixed_injective : Function.Injective (pairsToFixed hσ b P M) :=
  fun p q h ↦ by
    have h := congrArg Subtype.val h
    rw [coe_pairsToFixed, coe_pairsToFixed, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)

variable {P M} (hPM : P ≤ M)
  (hstab : ∀ g : WithConv (H →ₐ[K] L),
    g • baseChangeHopfIdeal (K := L) (H := .of K H) P =
      baseChangeHopfIdeal (K := L) (H := .of K H) P →
    g • baseChangeHopfIdeal (K := L) (H := .of K H) M =
      baseChangeHopfIdeal (K := L) (H := .of K H) M →
    g ∈ quotientPointsSubgroup (.of K H) M (CommAlgCat.of K L))

include hPM hstab in
/-- The stabilizer of the pair `(P_L, M_L)` in `G(L)` is `M(L)`. -/
private theorem range_mapDomain_eq_stabilizer :
    (BialgHom.mapDomain (A := L) (mkQuotient (.of K H) M).hom).range =
      MulAction.stabilizer (WithConv (H →ₐ[K] L)) (basePair (L := L) P M) := by
  ext g
  have hM : g ∈ (BialgHom.mapDomain (A := L) (mkQuotient (.of K H) M).hom).range ↔
      g ∈ quotientPointsSubgroup (.of K H) M (CommAlgCat.of K L) :=
    Set.ext_iff.mp (_root_.CommHopfAlgCat.range_mapDomain_mkQuotient (.of K H) M) g
  rw [hM, MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]
  refine ⟨fun hg ↦ ?_, fun hg ↦ hstab g hg.1 hg.2⟩
  have h {I : HopfIdeal K H} (hI : I ≤ M) : g • baseChangeHopfIdeal (K := L) (H := .of K H) I =
      baseChangeHopfIdeal (K := L) (H := .of K H) I := by
    rw [smul_hopfIdeal_def]
    exact HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _
      ((mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (H := .of K H) (R := L) I g).mp
        (quotientPointsSubgroup_le_of_le _ hI _ hg))
  exact ⟨h hPM, h le_rfl⟩

include hstab in
/-- **The element `b_M` of a pair of closed subgroups.** If closed subgroups of `J_b` have the
images `y P_L y⁻¹` and `y M_L y⁻¹` in `G_L`, then `y⁻¹ b σ(y)` lies in `M(L)`. -/
theorem exists_mapDomain_mkQuotient_eq {I J : HopfIdeal K (twistedCentralizer hσ b)}
    {y : WithConv (H →ₐ[K] L)}
    (hI : twistedCentralizerImage hσ b I = y • baseChangeHopfIdeal (K := L) (H := .of K H) P)
    (hJ : twistedCentralizerImage hσ b J = y • baseChangeHopfIdeal (K := L) (H := .of K H) M) :
    ∃ t, BialgHom.mapDomain (mkQuotient (.of K H) M).hom t =
      y⁻¹ * b * mapValue (σ : L →ₐ[K] L) y := by
  have h := (MulActionHom.smul_mem_fixedPoints_innerTwist_iff (b := b) (pairHom_basePair P M) y).mp
    (by rw [Prod.smul_mk, ← hI, ← hJ]; exact image_mem_fixedPoints hσ b I J)
  rw [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq] at h
  exact (Set.ext_iff.mp (_root_.CommHopfAlgCat.range_mapDomain_mkQuotient (.of K H) M) _).mpr
    (hstab _ h.1 h.2)

variable (hT : Function.Injective (toBaseChangeTwistedCentralizer hσ b).hom)

include hT in
/-- If `(J_b)_L = G_L`, every pair fixed by `Ad(b) ∘ σ` in the orbit of `(P_L, M_L)` comes from a
pair of closed subgroups of `J_b`. -/
private theorem exists_pairsToFixed_eq (q : ((pairHom H σ).innerTwist b).fixedPoints)
    {y : WithConv (H →ₐ[K] L)} (hq : q.val = y • basePair P M) :
    ∃ p, pairsToFixed hσ b P M p = q := by
  have hq' := (MulActionHom.mem_fixedPoints _).mp q.property
  rw [MulActionHom.innerTwist_apply, Prod.ext_iff] at hq'
  have h {I : HopfIdeal L (baseChange (K := L) (.of K H))}
      (hI : b • mapBaseChangeHopfIdeal σ I = I) : ∃ J, twistedCentralizerImage hσ b J = I :=
    (mem_range_twistedCentralizerImage_iff hσ b).mpr
      ⟨((HopfIdeal.kerOfSurjective_eq_bot_iff _ _).mpr hT).trans_le bot_le, hI⟩
  obtain ⟨I, hI⟩ := h ((congrArg (b • ·) (mapBaseChangeHopfIdealHom_apply σ _)).symm.trans hq'.1)
  obtain ⟨J, hJ⟩ := h ((congrArg (b • ·) (mapBaseChangeHopfIdealHom_apply σ _)).symm.trans hq'.2)
  rw [Prod.ext_iff] at hq
  exact ⟨⟨(I, J), y, hI.trans hq.1, hJ.trans hq.2⟩, Subtype.ext (Prod.ext hI hJ)⟩

/-- The conjugacy classes of pairs of closed subgroups of `J_b` as orbits of fixed points. -/
private noncomputable def pairsOrbitEquiv :
    MulAction.orbitRel.Quotient (WithConv (twistedCentralizer hσ b →ₐ[K] K))
        (twistedCentralizerPairs hσ b P M) ≃
      {q : MulAction.orbitRel.Quotient
          (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp (mapValue (σ : L →ₐ[K] L))))
          ((pairHom H σ).innerTwist b).fixedPoints //
        SubMulAction.orbitRelQuotientMap _ q =
          Quotient.mk (MulAction.orbitRel (WithConv (H →ₐ[K] L)) _) (basePair P M)} :=
  (Equiv.ofInjective _ ((pairsToFixed hσ b P M).orbitRelQuotientMap_injective
    (pairsToFixed_injective hσ b P M) (rationalPointsEquivFixed hσ b).surjective)).trans <|
      Equiv.subtypeEquivRight fun q ↦ by
        induction q using Quotient.inductionOn with | h q =>
        rw [MulActionHom.range_orbitRelQuotientMap, SubMulAction.orbitRelQuotientMap_mk]
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, hp⟩
          obtain ⟨y, hI, hJ⟩ := p.property
          have hp := congrArg (SubMulAction.orbitRelQuotientMap _) hp
          rw [SubMulAction.orbitRelQuotientMap_mk, SubMulAction.orbitRelQuotientMap_mk] at hp
          rw [← hp, coe_pairsToFixed, hI, hJ, ← Prod.smul_mk]
          exact MulAction.orbitRel.Quotient.quotient_smul_eq
        · intro h
          obtain ⟨y, hy⟩ := MulAction.mem_orbit_iff.mp
            (MulAction.orbitRel_apply.mp (Quotient.exact h))
          exact ⟨q, exists_pairsToFixed_eq hσ b hT q hy.symm, rfl⟩

private theorem coe_pairsOrbitEquiv_mk (p : twistedCentralizerPairs hσ b P M) :
    (pairsOrbitEquiv hσ b hT (Quotient.mk _ p)).val = Quotient.mk _ (pairsToFixed hσ b P M p) := by
  rw [pairsOrbitEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    Equiv.ofInjective_apply]
  exact MulActionHom.orbitRelQuotientMap_mk _ p

/-- **Conjugacy classes of pairs of closed subgroups of `J_b`.** Let `M ⊆ P` be closed subgroups of
`G` over `K` such that every point of `G(L)` normalizing `P_L` and `M_L` lies in `M(L)`, and assume
that `(J_b)_L → G_L` is an isomorphism. The `J_b(K)`-conjugacy classes of pairs of closed subgroups
of `J_b` of type `(P, M)` correspond to the `σ`-conjugacy classes of `M(L)` that map to the class of
`b`. A pair with the images `y P_L y⁻¹` and `y M_L y⁻¹` corresponds to the class of `y⁻¹ b σ(y)`
(`coe_twistedCentralizerPairsEquiv_mk`). -/
noncomputable def twistedCentralizerPairsEquiv :
    MulAction.orbitRel.Quotient (WithConv (twistedCentralizer hσ b →ₐ[K] K))
        (twistedCentralizerPairs hσ b P M) ≃
      {c : (σ : L →ₐ[K] L).TwistedConjClasses (quotient (.of K H) M) //
        AlgHom.TwistedConjClasses.mapDomain _ (mkQuotient (.of K H) M).hom c =
          .mk (mapValue (σ : L →ₐ[K] L)) b} :=
  (pairsOrbitEquiv hσ b hT).trans <|
    (MulActionHom.fixedPointsFiberEquiv (pairHom_basePair P M)
      (BialgHom.mapValue_mapDomain (mkQuotient (.of K H) M).hom (σ : L →ₐ[K] L))
      (BialgHom.mapDomain_injective_of_surjective _ (mkQuotient_surjective (.of K H) M))
      (range_mapDomain_eq_stabilizer hPM hstab) b).trans <|
        Equiv.subtypeEquivRight fun c ↦ by rw [AlgHom.TwistedConjClasses.mapDomain_eq_map]

/-- The bijection `twistedCentralizerPairsEquiv` sends the class of a pair with the images
`y P_L y⁻¹` and `y M_L y⁻¹` to the class of `y⁻¹ b σ(y)`, for every such `y`. -/
theorem coe_twistedCentralizerPairsEquiv_mk {p : twistedCentralizerPairs hσ b P M}
    {y : WithConv (H →ₐ[K] L)}
    (hP : twistedCentralizerImage hσ b p.val.1 = y • baseChangeHopfIdeal (K := L) (H := .of K H) P)
    (hM : twistedCentralizerImage hσ b p.val.2 = y • baseChangeHopfIdeal (K := L) (H := .of K H) M)
    {t : WithConv (quotient (.of K H) M →ₐ[K] L)}
    (ht : BialgHom.mapDomain (mkQuotient (.of K H) M).hom t =
      y⁻¹ * b * mapValue (σ : L →ₐ[K] L) y) :
    (twistedCentralizerPairsEquiv hσ b hPM hstab hT (Quotient.mk _ p)).val =
      .mk (mapValue (σ : L →ₐ[K] L)) t := by
  have hp : (pairsToFixed hσ b P M p).val = y • basePair P M := by
    rw [coe_pairsToFixed, hP, hM, Prod.smul_mk]
  have h := (pairsOrbitEquiv hσ b hT (Quotient.mk _ p)).property
  rw [coe_pairsOrbitEquiv_mk] at h
  rw [twistedCentralizerPairsEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply_coe,
    show pairsOrbitEquiv hσ b hT (Quotient.mk _ p) = ⟨_, h⟩ from
      Subtype.ext (coe_pairsOrbitEquiv_mk hσ b hT p)]
  exact MulActionHom.coe_fixedPointsFiberEquiv_mk (pairHom_basePair P M) _ _
    (range_mapDomain_eq_stabilizer hPM hstab) hp ht h

/-- The inverse of `twistedCentralizerPairsEquiv` sends the class of `t` to the class of the pairs
with the images `y P_L y⁻¹` and `y M_L y⁻¹`, for every `y` with `t = y⁻¹ b σ(y)`. -/
theorem twistedCentralizerPairsEquiv_symm_mk {p : twistedCentralizerPairs hσ b P M}
    {y : WithConv (H →ₐ[K] L)}
    (hP : twistedCentralizerImage hσ b p.val.1 = y • baseChangeHopfIdeal (K := L) (H := .of K H) P)
    (hM : twistedCentralizerImage hσ b p.val.2 = y • baseChangeHopfIdeal (K := L) (H := .of K H) M)
    {t : WithConv (quotient (.of K H) M →ₐ[K] L)}
    (ht : BialgHom.mapDomain (mkQuotient (.of K H) M).hom t =
      y⁻¹ * b * mapValue (σ : L →ₐ[K] L) y)
    (h : AlgHom.TwistedConjClasses.mapDomain _ (mkQuotient (.of K H) M).hom
      (.mk (mapValue (σ : L →ₐ[K] L)) t) = .mk (mapValue (σ : L →ₐ[K] L)) b) :
    (twistedCentralizerPairsEquiv hσ b hPM hstab hT).symm ⟨.mk _ t, h⟩ = Quotient.mk _ p :=
  (Equiv.symm_apply_eq _).mpr <| Subtype.ext
    (coe_twistedCentralizerPairsEquiv_mk hσ b hPM hstab hT hP hM ht).symm

include hPM hstab hT in
/-- **Existence of pairs.** There is a pair of closed subgroups of `J_b` of type `(P, M)` if and
only if the class of `b` is the image of a `σ`-conjugacy class of `M(L)`. -/
theorem nonempty_twistedCentralizerPairs_iff :
    Nonempty (twistedCentralizerPairs hσ b P M) ↔
      .mk (mapValue (σ : L →ₐ[K] L)) b ∈ Set.range (AlgHom.TwistedConjClasses.mapDomain
        (σ : L →ₐ[K] L) (mkQuotient (.of K H) M).hom) := by
  exact (nonempty_quotient_iff _).symm.trans
    ((twistedCentralizerPairsEquiv hσ b hPM hstab hT).nonempty_congr.trans nonempty_subtype)

end Classification

end TauCeti.CommHopfAlgCat
