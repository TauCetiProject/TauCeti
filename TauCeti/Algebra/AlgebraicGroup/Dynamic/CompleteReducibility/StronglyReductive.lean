/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Centralized
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility.Levi
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Torus.SeparablyClosed
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Strongly reductive subgroups

Let `G` be an affine group of finite type over a field `k`, and let `Γ` be a subgroup of `G(k)`. Let
`S` be a torus of `G` that is maximal among the tori centralized by `Γ`, and let `Z_G(S)` be its
centralizer, so that `Γ` lies in `Z_G(S)(k)`. Following Richardson, `Γ` is **strongly reductive** if
it lies in no proper parabolic subgroup of `Z_G(S)`. As for complete reducibility, the parabolic
subgroups here are the dynamic ones `P(λ)` for the cocharacters `λ` of `Z_G(S)`.

The condition on `S` is `TauCeti.HopfIdeal.IsMaximalTorusCentralizedBy`. That `Γ` centralizes `S` is
a condition on `S` as a group scheme, which over a finite field can be stronger than the condition
that `Γ` commutes with the rational points of `S`. Such a torus `S` always exists, by
`TauCeti.HopfIdeal.exists_isMaximalTorusCentralizedBy`.

This file proves that strong reductivity is invariant under conjugation, and that a completely
reducible subgroup is strongly reductive if `k` is separably closed. The group `G` need not be
smooth, connected or reductive.

The definition quantifies over every `S`. For algebraically closed `k`, all such `S` are conjugate
under the centralizer of `Γ`, so in that case one `S` is enough; this file does not prove that. The
condition has its usual meaning when `k` is algebraically closed and `G` is connected and reductive:
then `Z_G(S)` is connected and reductive, and its parabolic subgroups are exactly the `P(λ)`.

## Proof that a completely reducible subgroup is strongly reductive

Since `k` is separably closed, `S` is split. By
`Subgroup.IsGCompletelyReducible.comap_centralizer`, the subgroup `Γ` is completely reducible in
`Z_G(S)`. So if `Γ` lies in `P(λ)` for a cocharacter `λ` of `Z_G(S)`, then it centralizes a
conjugate `λ'` of `λ` by a point of `P(λ)`. The images of `S` and `λ'` generate a torus that `Γ`
centralizes, and by maximality of `S` this torus is `S`. Hence `λ'` takes values in `S`, which is
central in `Z_G(S)` (`TauCeti.HopfIdeal.IsMaximalTorusCentralizedBy.isCentralPoint`), and
`P(λ) = P(λ') = Z_G(S)`.

## Main definitions

* `Subgroup.IsStronglyReductive`: strong reductivity of a subgroup of `G(k)`.

## Main results

* `Subgroup.isStronglyReductive_iff_forall_cocharacter`: the definition in terms of the cocharacters
  of `G`.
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

open CategoryTheory WithConv BialgHom TauCeti TauCeti.Cocharacter

universe u

namespace Subgroup

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A subgroup `Γ` of `G(k)` is **strongly reductive** if it lies in no proper parabolic subgroup of
`Z_G(S)`, for each torus `S` of `G` that is maximal among the tori centralized by `Γ`. In
coordinates, `I` defines `S`, so that `Γ` lies in `Z_G(S)(k)`, and for each cocharacter `l` of
`Z_G(S)` with `Γ ≤ P(l)`, the subgroup `P(l)` is the whole of `Z_G(S)`. -/
def IsStronglyReductive (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ I : HopfIdeal k H, HopfIdeal.IsMaximalTorusCentralizedBy Γ I →
    ∀ l : H ⧸ (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal
        →ₐc[k] LaurentPolynomial k,
      Γ.comap (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal
        (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal)) ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥

/-- The definition of strong reductivity, as an equivalence. -/
theorem isStronglyReductive_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsStronglyReductive Γ ↔ ∀ I : HopfIdeal k H, HopfIdeal.IsMaximalTorusCentralizedBy Γ I →
      ∀ l : H ⧸ (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal
          →ₐc[k] LaurentPolynomial k,
        Γ.comap (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal
          (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal)) ≤ parabolic k l →
        parabolicDefiningHopfIdeal l = ⊥ :=
  Iff.rfl

/-- Let `J` define a closed subgroup `L` of `G` with `Γ ≤ L(k)`. The condition that `P(l) = L` for
each cocharacter `l` of `L` with `Γ ≤ P(l)` is a condition on the cocharacters of `G` with values in
`L`. -/
private theorem forall_cocharacter_quotient_iff {J : HopfIdeal k H}
    {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓJ : Γ ≤ (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)).range) :
    (∀ l : H ⧸ J.toIdeal →ₐc[k] LaurentPolynomial k,
      Γ.comap (mapDomain (A := k) (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)) ≤
        parabolic k l → parabolicDefiningHopfIdeal l = ⊥) ↔
    ∀ l : H →ₐc[k] LaurentPolynomial k, J.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom →
      Γ ≤ parabolic k l → parabolicDefiningHopfIdeal l ≤ J := by
  let q := Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
  have hP (l : H ⧸ J.toIdeal →ₐc[k] LaurentPolynomial k) :
      parabolicDefiningHopfIdeal l = ⊥ ↔ parabolicDefiningHopfIdeal (l.comp q) ≤ J := by
    rw [parabolicDefiningHopfIdeal_eq_map_of_surjective q hq,
      HopfIdeal.map_eq_bot_iff_le_ker _ _ hq, HopfIdeal.kerOfSurjective_mkBialgHom]
  have hΓ (l : H ⧸ J.toIdeal →ₐc[k] LaurentPolynomial k) :
      Γ.comap (mapDomain (A := k) q) ≤ parabolic k l ↔ Γ ≤ parabolic k (l.comp q) := by
    refine ⟨fun h g hg ↦ ?_, fun h x hx ↦ (mem_parabolic_iff_of_surjective q hq l x).mpr (h hx)⟩
    obtain ⟨x, rfl⟩ := hΓJ hg
    exact mapDomain_mem_parabolic q l (h hg)
  refine ⟨fun h l hl hg ↦ ?_, fun h l hl ↦ (hP l).mpr (h _ ?_ ((hΓ l).mp hl))⟩
  · let l' := Bialgebra.Quotient.liftBialgHom J.toIdeal l hl
    have hl' : l'.comp q = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
    rw [← hl', ← hP]
    exact h l' ((hΓ l').mpr (by rwa [hl']))
  · intro x hx
    simp [q, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]

/-- **Strong reductivity through the cocharacters of `G`.** A subgroup `Γ` is strongly reductive
exactly when, for each torus `S` of `G` that is maximal among the tori centralized by `Γ` and each
cocharacter `l` of `G` with values in `Z_G(S)` and `Γ ≤ P(l)`, the subgroup `P(l)` contains
`Z_G(S)`. -/
theorem isStronglyReductive_iff_forall_cocharacter {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsStronglyReductive Γ ↔ ∀ I : HopfIdeal k H, HopfIdeal.IsMaximalTorusCentralizedBy Γ I →
      ∀ l : H →ₐc[k] LaurentPolynomial k,
        (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal ≤
          RingHom.ker l.toAlgHom.toRingHom →
        Γ ≤ parabolic k l →
        parabolicDefiningHopfIdeal l ≤
          centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal) :=
  forall₂_congr fun _ hI ↦
    forall_cocharacter_quotient_iff <|
      hI.le_centralizerPoints.trans_eq (HopfIdeal.centralizerPoints_eq_range_mapDomain _)

/-- Each subgroup of a commutative affine group is strongly reductive. -/
theorem isStronglyReductive_of_isCocomm [Coalgebra.IsCocomm k H]
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) : IsStronglyReductive Γ :=
  fun I _ _ _ ↦
    have := TauCeti.Coalgebra.IsCocomm.of_surjective
      (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal
        (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal)
      (Bialgebra.Quotient.mkBialgHom_surjective _)
    BialgHom.parabolicDefiningHopfIdeal_eq_bot _

/-- A conjugate of a strongly reductive subgroup is strongly reductive. -/
theorem IsStronglyReductive.map_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsStronglyReductive Γ) (g : WithConv (H →ₐ[k] k)) :
    IsStronglyReductive (Γ.map (MulAut.conj g).toMonoidHom) := by
  rw [isStronglyReductive_iff_forall_cocharacter] at h ⊢
  intro I hI l hl hΓ
  obtain ⟨I, rfl⟩ : ∃ J : HopfIdeal k H, I = J.conjugate g :=
    ⟨_, (HopfIdeal.conjugate_conjugate_inv I g).symm⟩
  rw [HopfIdeal.centralizerHopfIdeal_mkBialgHom_conjugate] at hl ⊢
  have key := h I ((HopfIdeal.isMaximalTorusCentralizedBy_map_conj_conjugate_iff g).mp hI)
    (l.conjCocharacter g⁻¹) (fun x hx ↦ ?_) ?_
  · rwa [parabolicDefiningHopfIdeal_conjCocharacter, HopfIdeal.conjugate_le_iff_le_conjugate_inv,
      inv_inv] at key
  · have hx' := hl (x := HopfAlgebra.pointConjugationAlgHom g⁻¹ x) <|
      HopfIdeal.mem_toIdeal.mpr <| HopfIdeal.mem_conjugate.mpr <| by
        rwa [HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]
    simpa [RingHom.mem_ker] using hx'
  · intro x hx
    rw [mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem, inv_inv]
    exact hΓ ⟨x, hx, rfl⟩

/-- **Strong reductivity is invariant under conjugation.** -/
@[simp]
theorem isStronglyReductive_map_conj_iff (Γ : Subgroup (WithConv (H →ₐ[k] k)))
    (g : WithConv (H →ₐ[k] k)) :
    IsStronglyReductive (Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k))) ↔
      IsStronglyReductive Γ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_conj g⟩
  have h' := h.map_conj g⁻¹
  rw [Subgroup.map_conj_map_conj, inv_mul_cancel, map_one] at h'
  simpa [MulAut.one_def] using h'

/-- Let `S` be a torus that is maximal among those centralized by `Γ`. If `Γ` centralizes a
cocharacter `l` of `Z_G(S)`, then `P(l)` is the whole of `Z_G(S)`, because `l` is central. -/
private theorem parabolicDefiningHopfIdeal_eq_bot_of_le_levi {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    {I : HopfIdeal k H} (hI : HopfIdeal.IsMaximalTorusCentralizedBy Γ I)
    {l : H ⧸ (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal
      →ₐc[k] LaurentPolynomial k}
    (hΓ : Γ ≤ levi k (l.comp (Bialgebra.Quotient.mkBialgHom (centralizerHopfIdeal
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toIdeal))) :
    parabolicDefiningHopfIdeal l = ⊥ :=
  have : Coalgebra.IsCocomm k (H ⧸ I.toIdeal) := hI.torus.isCocomm k _
  parabolicDefiningHopfIdeal_eq_bot_of_isCentralPoint <|
    hI.isCentralPoint (Bialgebra.Quotient.mkBialgHom_surjective _)
      (isCentralPoint_toCentralizer _) (toCentralizer_comp_mkBialgHom _) hΓ

/-- The trivial subgroup is strongly reductive. -/
@[simp]
theorem isStronglyReductive_bot :
    IsStronglyReductive (⊥ : Subgroup (WithConv (H →ₐ[k] k))) :=
  fun _ hI _ _ ↦ parabolicDefiningHopfIdeal_eq_bot_of_le_levi hI bot_le

/-- **A completely reducible subgroup is strongly reductive**, for an affine group of finite type
over a separably closed field. -/
theorem IsGCompletelyReducible.isStronglyReductive [IsSepClosed k]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} (h : IsGCompletelyReducible Γ) :
    IsStronglyReductive Γ := by
  intro I hI l hl
  obtain ⟨r, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).mp (hI.torus.split k _)
  let e : (H ⧸ I.toIdeal) ≃ₐc[k] MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
    CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i).symm
  have hrange :=
    hI.le_centralizerPoints.trans_eq (HopfIdeal.centralizerPoints_eq_range_mapDomain I)
  obtain ⟨p, hp, hpl⟩ := isGCompletelyReducible_iff.mp (h.comap_centralizer e hrange) l hl
  -- The conjugate of `l` by `p` is central in `Z_G(S)`, so its parabolic subgroup is `Z_G(S)`.
  rw [← parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp]
  refine parabolicDefiningHopfIdeal_eq_bot_of_le_levi hI ?_
  rw [← Subgroup.map_comap_eq_self hrange]
  rintro _ ⟨x, hx, rfl⟩
  exact mapDomain_mem_levi _ _ (hpl hx)

end Subgroup
