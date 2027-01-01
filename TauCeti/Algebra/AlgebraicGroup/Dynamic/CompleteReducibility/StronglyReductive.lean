/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Relative
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility.Levi
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.AlgebraicGroup.Torus.Product
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.FieldTheory.IsSepClosed

/-!
# Strongly reductive subgroups

Let `G` be an affine group of finite type over a field `k`, and let `Γ` be a subgroup of `G(k)`. For
a torus `S` of `G` that is maximal among the tori whose rational points centralize `Γ`, let `Z_G(S)`
be its centralizer. Following Richardson, `Γ` is **strongly reductive** if it lies in no proper
parabolic subgroup of `Z_G(S)`. As for complete reducibility, the parabolic subgroups here are the
dynamic ones `P(λ)` for the cocharacters `λ` of `Z_G(S)`.

This file proves that strong reductivity is invariant under conjugation, and that a completely
reducible subgroup is strongly reductive if `k` is separably closed. The group `G` need not be
smooth, connected or reductive.

The definition quantifies over every `S`. For algebraically closed `k`, all such `S` are conjugate
under the centralizer of `Γ`, so in that case one `S` is enough; this file does not prove that. The
condition has its usual meaning when `k` is algebraically closed and `G` is connected and reductive:
then `Z_G(S)` is connected and reductive, and its parabolic subgroups are exactly the `P(λ)`.

## Proof that a completely reducible subgroup is strongly reductive

Since `k` is separably closed, `S` is split, and `Z_G(S)` is the centralizer `Z(μ)` of one
cocharacter `μ` of `S`, as one sees for a closed embedding of `G` in some `GLₙ`. By
`Subgroup.IsGCompletelyReducible.of_map_of_isCentralPoint`, the subgroup `Γ` is completely reducible
in `Z_G(S)`. So if `Γ` lies in `P(λ)` for a cocharacter `λ` of `Z_G(S)`, then it centralizes a
conjugate `λ'` of `λ` by a point of `P(λ)`. The images of `S` and `λ'` generate a torus whose points
centralize `Γ`, and by maximality of `S` this torus is `S`. Hence `λ'` takes values in `S`, which is
central in `Z_G(S)`, and `P(λ) = P(λ') = Z_G(S)`.

## Main definitions

* `Subgroup.IsStronglyReductive`: strong reductivity of a subgroup of `G(k)`.

## Main results

* `Subgroup.isStronglyReductive_iff_forall_cocharacter`: the definition in terms of the cocharacters
  of `G`, with the simpler form `Subgroup.isStronglyReductive_iff_forall_le_parabolic` over an
  infinite field.
* `Subgroup.isStronglyReductive_map_conj_iff`: invariance under conjugation.
* `Subgroup.isStronglyReductive_of_isCocomm`: each subgroup of a commutative group is strongly
  reductive.
* `Subgroup.isStronglyReductive_bot`: the trivial subgroup is strongly reductive.
* `Subgroup.IsGCompletelyReducible.isStronglyReductive`: completely reducible subgroups are strongly
  reductive.

## References

* R. W. Richardson, *Conjugacy classes of n-tuples in Lie algebras and algebraic groups*, Duke Math.
  J. 57 (1988), §16.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), Theorem 3.1.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, *G-hat local systems on smooth projective curves are
  potentially automorphic*, [arXiv:1609.03491](https://arxiv.org/abs/1609.03491), §3.
-/

public section

open CategoryTheory WithConv BialgHom TauCeti TauCeti.Cocharacter TensorProduct
open TauCeti.Bialgebra.TensorProduct TauCeti.AffineGroup.Product

universe u

/-- The dynamic parabolic subgroup of a central cocharacter is the whole group. -/
private theorem TauCeti.HopfIdeal.parabolicDefiningHopfIdeal_eq_bot_of_isCentralPoint
    {k L : Type*} [CommRing k] [CommRing L] [HopfAlgebra k L] {l : L →ₐc[k] LaurentPolynomial k}
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) : parabolicDefiningHopfIdeal l = ⊥ :=
  le_bot_iff.mp <| (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
    ((leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint _).mpr hl).le

namespace Subgroup

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A subgroup `Γ` of `G(k)` is **strongly reductive** if it lies in no proper parabolic subgroup of
`Z_G(S)`, for each torus `S` of `G` that is maximal among those whose rational points centralize
`Γ`. In coordinates, `I` defines `S`, and for each cocharacter `l` of `Z_G(S)` such that `P(l)`
contains the elements of `Γ` in `Z_G(S)(k)`, the subgroup `P(l)` is the whole of `Z_G(S)`. Over an
infinite field, `Z_G(S)(k)` contains `Γ`
(`TauCeti.HopfIdeal.IsMaximalTorusIn.subset_centralizerPoints`). -/
def IsStronglyReductive (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ I : HopfIdeal k H,
    HopfIdeal.IsMaximalTorusIn H (Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k)))) I →
    ∀ l : H ⧸ (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal
        →ₐc[k] LaurentPolynomial k,
      Γ.comap (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal
        (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal)) ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥

/-- The definition of strong reductivity, as an equivalence. -/
theorem isStronglyReductive_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsStronglyReductive Γ ↔ ∀ I : HopfIdeal k H,
      HopfIdeal.IsMaximalTorusIn H (Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k)))) I →
      ∀ l : H ⧸ (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal
          →ₐc[k] LaurentPolynomial k,
        Γ.comap (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal
          (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal)) ≤ parabolic k l →
        parabolicDefiningHopfIdeal l = ⊥ :=
  Iff.rfl

/-- Let `J` define a closed subgroup `L` of `G`. The condition that `P(l) = L` for each cocharacter
`l` of `L` with `Γ ∩ L(k) ≤ P(l)` is a condition on the cocharacters of `G` with values in `L`. -/
private theorem forall_cocharacter_quotient_iff {J : HopfIdeal k H}
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    (∀ l : H ⧸ J.toIdeal →ₐc[k] LaurentPolynomial k,
      Γ.comap (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)) ≤
        parabolic k l → parabolicDefiningHopfIdeal l = ⊥) ↔
    ∀ l : H →ₐc[k] LaurentPolynomial k, J.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom →
      (∀ g ∈ Γ, J.toIdeal ≤ RingHom.ker g.ofConv.toRingHom → g ∈ parabolic k l) →
        parabolicDefiningHopfIdeal l ≤ J := by
  let q := Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
  have hP (l : H ⧸ J.toIdeal →ₐc[k] LaurentPolynomial k) :
      parabolicDefiningHopfIdeal l = ⊥ ↔ parabolicDefiningHopfIdeal (l.comp q) ≤ J := by
    rw [parabolicDefiningHopfIdeal_eq_map_of_surjective q hq,
      HopfIdeal.map_eq_bot_iff_le_ker _ _ hq, HopfIdeal.kerOfSurjective_mkBialgHom]
  have hΓ (l : H ⧸ J.toIdeal →ₐc[k] LaurentPolynomial k) :
      Γ.comap (mapDomain (A := k) q) ≤ parabolic k l ↔
        ∀ g ∈ Γ, J.toIdeal ≤ RingHom.ker g.ofConv.toRingHom → g ∈ parabolic k (l.comp q) := by
    refine ⟨fun h g hg hgJ ↦ ?_, fun h x hx ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff J).mpr hgJ
      exact mapDomain_mem_parabolic q l (h hg)
    · exact (mem_parabolic_iff_of_surjective q hq l x).mpr
        (h _ hx ((HopfIdeal.mem_range_mapDomain_mkBialgHom_iff J).mp ⟨x, rfl⟩))
  refine ⟨fun h l hl hg ↦ ?_, fun h l hl ↦ (hP l).mpr (h _ ?_ ((hΓ l).mp hl))⟩
  · let l' := Bialgebra.Quotient.liftBialgHom J.toIdeal l fun x hx ↦ RingHom.mem_ker.mp (hl hx)
    have hl' : l'.comp q = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
    rw [← hl', ← hP]
    exact h l' ((hΓ l').mpr (by rwa [hl']))
  · intro x hx
    exact (congrArg l (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero l)

/-- **Strong reductivity through the cocharacters of `G`.** A subgroup `Γ` is strongly reductive
exactly when, for each torus `S` of `G` that is maximal among those whose rational points centralize
`Γ` and each cocharacter `l` of `G` with values in `Z_G(S)` such that `P(l)` contains the elements
of `Γ` that centralize `S`, the subgroup `P(l)` contains `Z_G(S)`. -/
theorem isStronglyReductive_iff_forall_cocharacter {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsStronglyReductive Γ ↔ ∀ I : HopfIdeal k H,
      HopfIdeal.IsMaximalTorusIn H (Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k)))) I →
      ∀ l : H →ₐc[k] LaurentPolynomial k,
        (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal ≤
          RingHom.ker l.toAlgHom.toRingHom →
        Γ ⊓ I.centralizerPoints ≤ parabolic k l →
        parabolicDefiningHopfIdeal l ≤
          centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal) := by
  refine forall₂_congr fun I _ ↦ forall_cocharacter_quotient_iff.trans <|
    forall₂_congr fun l _ ↦ imp_congr_left ?_
  simp only [IsMemLE.le_iff_mem_imp_mem, Subgroup.mem_inf, and_imp,
    HopfIdeal.mem_centralizerPoints_iff_centralizerHopfIdeal_le_ker, AlgHom.toRingHom_eq_coe]

/-- Over an infinite field, `Γ` is strongly reductive exactly when, for each torus `S`
of `G` that is maximal among those whose rational points centralize `Γ` and each cocharacter `l` of
`G` with values in `Z_G(S)` and `Γ ≤ P(l)`, the subgroup `P(l)` contains `Z_G(S)`. -/
theorem isStronglyReductive_iff_forall_le_parabolic [Infinite k]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsStronglyReductive Γ ↔ ∀ I : HopfIdeal k H,
      HopfIdeal.IsMaximalTorusIn H (Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k)))) I →
      ∀ l : H →ₐc[k] LaurentPolynomial k,
        (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal ≤
          RingHom.ker l.toAlgHom.toRingHom →
        Γ ≤ parabolic k l →
        parabolicDefiningHopfIdeal l ≤
          centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal) := by
  rw [isStronglyReductive_iff_forall_cocharacter]
  refine forall₂_congr fun I hI ↦ ?_
  rw [inf_eq_left.mpr (SetLike.coe_subset_coe.mp hI.subset_centralizerPoints)]

/-- Each subgroup of a commutative affine group is strongly reductive. -/
theorem isStronglyReductive_of_isCocomm [Coalgebra.IsCocomm k H]
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) : IsStronglyReductive Γ :=
  fun I _ _ _ ↦
    have := TauCeti.Coalgebra.IsCocomm.of_surjective
      (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal
        (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal)
      (Bialgebra.Quotient.mkBialgHom_surjective _)
    HopfIdeal.parabolicDefiningHopfIdeal_eq_bot_of_isCentralPoint
      (HopfAlgebra.isCentralPoint_of_isCocomm _)

/-- A conjugate of a strongly reductive subgroup is strongly reductive. -/
theorem IsStronglyReductive.map_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsStronglyReductive Γ) (g : WithConv (H →ₐ[k] k)) :
    IsStronglyReductive (Γ.map (MulAut.conj g).toMonoidHom) := by
  rw [isStronglyReductive_iff_forall_cocharacter] at h ⊢
  intro I hI l hl hΓ
  obtain ⟨I, rfl⟩ : ∃ J : HopfIdeal k H, I = J.conjugate g :=
    ⟨_, (HopfIdeal.conjugate_conjugate_inv I g).symm⟩
  rw [HopfIdeal.centralizerHopfIdeal_mkBialgHom_conjugate] at hl ⊢
  have hI' : HopfIdeal.IsMaximalTorusIn H
      (Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k)))) I :=
    (HopfIdeal.isMaximalTorusIn_conjugate_iff g fun x ↦ by
      simp only [← MulAut.conj_apply, SetLike.mem_coe, Subgroup.mem_centralizer_iff,
        Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        MulEquiv.coe_toMonoidHom, ← map_mul, EmbeddingLike.apply_eq_iff_eq]).mp hI
  have key := h I hI' (l.conjCocharacter g⁻¹) (fun x hx ↦ ?_) ?_
  · rwa [parabolicDefiningHopfIdeal_conjCocharacter, HopfIdeal.conjugate_le_iff_le_conjugate_inv,
      inv_inv] at key
  · refine (conjCocharacter_apply l g⁻¹ x).trans (hl (HopfIdeal.mem_conjugate.mpr ?_))
    rwa [HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]
  · rintro x ⟨hx, hxI⟩
    rw [mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem, inv_inv]
    exact hΓ ⟨⟨x, hx, rfl⟩, HopfIdeal.conj_mem_centralizerPoints_conjugate_iff.mpr hxI⟩

/-- **Strong reductivity is invariant under conjugation.** -/
@[simp]
theorem isStronglyReductive_map_conj_iff (Γ : Subgroup (WithConv (H →ₐ[k] k)))
    (g : WithConv (H →ₐ[k] k)) :
    IsStronglyReductive (Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k))) ↔
      IsStronglyReductive Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_conj g⟩
  have h' := h.map_conj g⁻¹
  -- The automorphism `1` is the identity map by definition.
  rwa [← MulEquiv.toMonoidHom_eq_coe, Subgroup.map_conj_map_conj, inv_mul_cancel, map_one,
    show (1 : MulAut (WithConv (H →ₐ[k] k))).toMonoidHom = MonoidHom.id _ from rfl,
    Subgroup.map_id] at h'

end Subgroup

namespace TauCeti.HopfIdeal

/-- A homomorphism `C' → C → G` has central image if `C → G` has. -/
private theorem isCentralPoint_comp {k L C C' : Type*} [CommRing k] [CommRing L] [CommRing C]
    [CommRing C'] [Bialgebra k L] [Bialgebra k C] [Bialgebra k C'] {f : L →ₐc[k] C}
    (hf : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom)) (g : C →ₐc[k] C') :
    HopfAlgebra.IsCentralPoint (toConv (g.comp f).toAlgHom) := by
  rw [← BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv]
  exact hf.mapValue _

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}
  {L : Type u} [CommRing L] [HopfAlgebra k L] {q : H →ₐc[k] L} {f : L →ₐc[k] H ⧸ I.toIdeal}

/-- A rational point that commutes with a homomorphism `F` centralizes its image. -/
private theorem mem_centralizerPoints_ker_of_commute {C : Type*} [CommRing C] [HopfAlgebra k C]
    {F : H →ₐc[k] C} {g : WithConv (H →ₐ[k] k)}
    (h : Commute (AlgHom.mapValue (Algebra.ofId k C) g) (toConv F.toAlgHom)) :
    g ∈ (HopfIdeal.ker F).centralizerPoints := by
  have h' := HopfAlgebra.comp_pointConjugationAlgHom g (toConv F.toAlgHom)
  rw [h.eq, mul_inv_cancel_right] at h'
  refine mem_centralizerPoints_iff.mpr fun x ↦ (HopfIdeal.mem_ker F).mpr ?_
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (toConv_injective h') x

/-- Let `L` be a group over `G` in which the torus `S` of `G` is central, and let `l` be a
cocharacter of `L`. The image of `S × 𝔾ₘ` in `G` is a torus that contains `S` and the image of `l`.
Each point of `G` that centralizes `S` and `l` centralizes it. -/
private theorem exists_torus_of_isCentralPoint
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hf : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom))
    (hfq : f.comp q = Bialgebra.Quotient.mkBialgHom I.toIdeal) (l : L →ₐc[k] LaurentPolynomial k) :
    ∃ D : HopfIdeal k H, torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H D) ∧
      D ≤ I ∧ (∀ x ∈ D, l (q x) = 0) ∧
      I.centralizerPoints ⊓ levi k (l.comp q) ≤ D.centralizerPoints := by
  have hc := commute_includeLeft_includeRight_of_isCentralPoint_left hf l
  let F := (liftOfCommute f l hc).comp q
  have hF₁ : projectLeft.comp F = Bialgebra.Quotient.mkBialgHom I.toIdeal := by
    rw [← BialgHom.comp_assoc, projectLeft_comp_liftOfCommute, hfq]
  have hF₂ : projectRight.comp F = l.comp q := by
    rw [← BialgHom.comp_assoc, projectRight_comp_liftOfCommute]
  let T := FiniteTypeCommHopfAlgCat.tensorProduct (FiniteTypeCommHopfAlgCat.quotient H I)
    (FiniteTypeCommHopfAlgCat.of k (LaurentPolynomial k))
  let φ : H.obj ⟶ T.obj := CommHopfAlgCat.ofHom F
  refine ⟨HopfIdeal.ker F, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · exact (torusCommHopfAlgProperty.tensorProduct k _ _ hI
      (splitTorusCommHopfAlgProperty.torus k _
        (splitTorusCommHopfAlgProperty_laurentPolynomial k))).of_injective
      (ObjectProperty.homMk (CommHopfAlgCat.imageι φ)) (CommHopfAlgCat.imageι_injective φ)
  · have h := DFunLike.congr_fun hF₁ x
    rw [BialgHom.comp_apply, (HopfIdeal.mem_ker F).mp hx, map_zero] at h
    exact HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp h.symm)
  · have h := DFunLike.congr_fun hF₂ x
    rw [BialgHom.comp_apply, (HopfIdeal.mem_ker F).mp hx, map_zero] at h
    exact h.symm
  · rintro g ⟨hg, hgl⟩
    have hF : toConv F.toAlgHom =
        toConv (includeLeft.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal)).toAlgHom *
          toConv (includeRight.comp (l.comp q)).toAlgHom := by
      rw [← BialgHom.mapDomain_toConv_toAlgHom, toConv_toAlgHom_liftOfCommute, map_mul,
        BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv_toAlgHom,
        BialgHom.comp_assoc, BialgHom.comp_assoc, hfq]
    let j : H ⧸ I.toIdeal →ₐc[k] (H ⧸ I.toIdeal) ⊗[k] LaurentPolynomial k := includeLeft
    have h₁ : Commute (AlgHom.mapValue (Algebra.ofId k _) g)
        (toConv (j.comp (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toAlgHom) :=
      commute_mapValue_of_mem_centralizerPoints hg <|
        (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun y hy ↦
          (congrArg j (Ideal.Quotient.eq_zero_iff_mem.mpr hy)).trans (map_zero j)
    let j' : LaurentPolynomial k →ₐc[k] (H ⧸ I.toIdeal) ⊗[k] LaurentPolynomial k := includeRight
    have h₂ : Commute (AlgHom.mapValue (Algebra.ofId k _) g)
        (toConv (j'.comp (l.comp q)).toAlgHom) := by
      have h := commute_pointsHom_of_mem_levi (l.comp q) (levi_le_comap (Algebra.ofId k _) hgl)
        (laurentEvalEquiv.symm j'.toAlgHom)
      rwa [pointsHom_apply, laurentEval_laurentEvalEquiv_symm,
        BialgHom.mapDomain_toConv_toAlgHom] at h
    exact mem_centralizerPoints_ker_of_commute (hF ▸ h₁.mul_right h₂)

/-- Let `L` be a closed subgroup of `G` in which the torus `S` is central, and let `l` be a
cocharacter of `L`. Suppose that `S` is maximal among the tori whose rational points centralize `Γ`,
and that `Γ` centralizes `S` and `l`. Then `l` is central in `L`, because it takes values in `S`. -/
private theorem isCentralPoint_of_isMaximalTorusIn {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hI : IsMaximalTorusIn H (Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k)))) I)
    (hq : Function.Surjective q) (hf : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom))
    (hfq : f.comp q = Bialgebra.Quotient.mkBialgHom I.toIdeal) {l : L →ₐc[k] LaurentPolynomial k}
    (hΓI : Γ ≤ I.centralizerPoints) (hΓ : Γ ≤ levi k (l.comp q)) :
    HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) := by
  obtain ⟨D, hD, hDI, hDl, hDc⟩ := exists_torus_of_isCentralPoint hI.torus hf hfq l
  have hID : I = D := (isMaximalTorusIn_iff.mp hI).2.2 D hD
    (fun t ht ↦ Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
      have h := commute_mapValue_of_mem_centralizerPoints (A := k) (hDc ⟨hΓI hg, hΓ hg⟩) ht
      rwa [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at h) hDI
  -- So `l` is the composite of `f` with a cocharacter of `S`.
  let l' := Bialgebra.Quotient.liftBialgHom I.toIdeal (l.comp q)
    fun x hx ↦ hDl x (hID.le (HopfIdeal.mem_toIdeal.mp hx))
  have hl : l = l'.comp f := by
    refine BialgHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hq y
    have h : (l'.comp f).comp q = l.comp q := by
      rw [BialgHom.comp_assoc, hfq]
      exact Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
    exact (DFunLike.congr_fun h x).symm
  rw [hl]
  exact isCentralPoint_comp hf l'

end TauCeti.HopfIdeal

namespace Subgroup

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Let `Γ` be completely reducible in `G`, and let `T → G` be a homomorphism from a split torus
whose centralizer contains `Γ`. Then `Γ` is completely reducible in the centralizer of `T`. -/
private theorem IsGCompletelyReducible.comap_centralizer {C : Type u} [CommRing C] [HopfAlgebra k C]
    [Coalgebra.IsCocomm k C] {r : ℕ}
    (e : C ≃ₐc[k] MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r))))
    {π : H →ₐc[k] C} {Γ : Subgroup (WithConv (H →ₐ[k] k))} (h : IsGCompletelyReducible Γ)
    (hΓ : Γ ≤ (mapDomain (A := k)
      (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal π).toIdeal)).range) :
    IsGCompletelyReducible (H := H ⧸ (centralizerHopfIdeal π).toIdeal) (Γ.comap (mapDomain
      (Bialgebra.Quotient.mkBialgHom (centralizerHopfIdeal π).toIdeal))) := by
  -- Embed `G` in some `GLₙ`. A regular cocharacter of `T` there has the same centralizer as `T`.
  obtain ⟨n, φ, hφ⟩ :=
    Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective (k := k) (H := H)
  obtain ⟨ψ, hψ⟩ :=
    ((e.toBialgHom.comp π).comp φ).exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  refine .of_map_of_isCentralPoint (m := (e.toBialgHom.comp (toCentralizer π)).cocharacter ψ)
    (Bialgebra.Quotient.mkBialgHom_surjective _) ?_ (fun g hg ↦ ?_)
    (by rwa [Subgroup.map_comap_eq_self hΓ])
  · rw [← cocharacter_id_comp, ← BialgHom.comp_assoc]
    exact HopfIdeal.isCentralPoint_comp π.isCentralPoint_toCentralizer _
  · rw [cocharacter_comp, BialgHom.comp_assoc, toCentralizer_comp_mkBialgHom] at hg
    have hg' := mapDomain_mem_levi φ _ hg
    rw [cocharacter_comp, mem_levi_iff_toIdeal_le_ker,
      leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ, BialgHom.comp_assoc,
      centralizerHopfIdeal_comp_eq_of_isPure _ e.toBialgHom
        e.toAlgEquiv.toLinearEquiv.isPure] at hg'
    exact (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).mpr
      ((centralizerHopfIdeal_comp_le_ker_iff φ hφ π g).mp hg')

/-- The trivial subgroup is strongly reductive. -/
@[simp]
theorem isStronglyReductive_bot :
    IsStronglyReductive (⊥ : Subgroup (WithConv (H →ₐ[k] k))) := fun I hI l _ ↦ by
  have : Coalgebra.IsCocomm k (H ⧸ I.toIdeal) := hI.torus.isCocomm k _
  exact HopfIdeal.parabolicDefiningHopfIdeal_eq_bot_of_isCentralPoint <|
    HopfIdeal.isCentralPoint_of_isMaximalTorusIn hI (Bialgebra.Quotient.mkBialgHom_surjective _)
      (isCentralPoint_toCentralizer _) (toCentralizer_comp_mkBialgHom _) bot_le bot_le

/-- **A completely reducible subgroup is strongly reductive**, for an affine group of finite type
over a separably closed field. -/
theorem IsGCompletelyReducible.isStronglyReductive [IsSepClosed k]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} (h : IsGCompletelyReducible Γ) :
    IsStronglyReductive Γ := by
  intro I hI l hl
  have : Coalgebra.IsCocomm k (H ⧸ I.toIdeal) := hI.torus.isCocomm k _
  obtain ⟨r, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).mp (hI.torus.split_of_isSepClosed)
  let e : (H ⧸ I.toIdeal) ≃ₐc[k] MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
    CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i).symm
  have hΓI : Γ ≤ I.centralizerPoints := hI.subset_centralizerPoints
  have hrange : Γ ≤ (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k)
      (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal)).range :=
    fun g hg ↦ (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).mpr
      (HopfIdeal.mem_centralizerPoints_iff_centralizerHopfIdeal_le_ker.mp (hΓI hg))
  obtain ⟨p, hp, hpl⟩ := isGCompletelyReducible_iff.mp (h.comap_centralizer e hrange) l hl
  -- The conjugate of `l` by `p` is central in `Z_G(S)`, so its parabolic subgroup is `Z_G(S)`.
  rw [← parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp]
  refine HopfIdeal.parabolicDefiningHopfIdeal_eq_bot_of_isCentralPoint <|
    HopfIdeal.isCentralPoint_of_isMaximalTorusIn hI (Bialgebra.Quotient.mkBialgHom_surjective _)
      (isCentralPoint_toCentralizer _) (toCentralizer_comp_mkBialgHom _) hΓI ?_
  rw [← Subgroup.map_comap_eq_self hrange]
  rintro _ ⟨x, hx, rfl⟩
  exact mapDomain_mem_levi _ _ (hpl hx)

end Subgroup
