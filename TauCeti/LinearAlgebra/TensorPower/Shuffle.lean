/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import TauCeti.LinearAlgebra.TensorPower.Symmetric
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Perm.Subgroup
import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

/-!
# Shuffle multiplication of symmetric tensors

The product of two invariant tensors is the sum of their concatenations over the left cosets
of the subgroup that preserves the two blocks. Each coset contributes once, including in
positive characteristic. Equivalently, its representatives can be taken to be the
permutations increasing separately on each block. In a triple product, the two successive
coset sums combine into a sum over permutations modulo the three block subgroups. Rotating
the blocks compares the two associations and gives the graded commutative algebra on the
direct sum of the invariant tensor powers.

The construction follows [N. Roby, *Lois polynomes et lois formelles en théorie des modules*,
Chapter III, §5][Rob63]. It uses the block-permutation quotient `Equiv.Perm.ModSumCongr` from
Mathlib's `AlternatingMap.domCoprod` and Tau Ceti's relative norm to obtain invariant outputs.
-/

public noncomputable section

open Equiv PiTensorProduct
open scoped TensorProduct

namespace TensorPower

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private abbrev blockSubgroup (ι κ : Type*) : Subgroup (Perm (ι ⊕ κ)) :=
  (Perm.sumCongrHom ι κ).range

/-- The concatenation of two tensors reindexed to a specified disjoint union of their factors. -/
private def shuffleTerm {ι κ ω : Type*} (e : ι ⊕ κ ≃ ω)
    (x : ⨂[R] _ : ι, M) (y : ⨂[R] _ : κ, M) : ⨂[R] _ : ω, M :=
  reindex R (fun _ ↦ M) e (tmulEquiv R M (x ⊗ₜ[R] y))

private theorem reindex_shuffleTerm {ι κ ω ω' : Type*} (e : ι ⊕ κ ≃ ω) (f : ω ≃ ω')
    (x : ⨂[R] _ : ι, M) (y : ⨂[R] _ : κ, M) :
    reindex R (fun _ ↦ M) f (shuffleTerm e x y) = shuffleTerm (e.trans f) x y :=
  reindex_reindex e f _

private theorem shuffleTerm_sumCongr {ι κ ι' κ' ω : Type*} (e : ι' ⊕ κ' ≃ ω)
    (f : ι ≃ ι') (g : κ ≃ κ') (x : ⨂[R] _ : ι, M) (y : ⨂[R] _ : κ, M) :
    shuffleTerm e (reindex R (fun _ ↦ M) f x) (reindex R (fun _ ↦ M) g y) =
      shuffleTerm ((sumCongr f g).trans e) x y := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb =>
    simp only [shuffleTerm, map_add, TensorProduct.add_tmul] at ha hb ⊢
    rw [ha, hb]
  | smul_tprod r a =>
    simp only [shuffleTerm, map_smul, ← TensorProduct.smul_tmul']
    apply congrArg (r • ·)
    induction y using PiTensorProduct.induction_on with
    | add b c hb hc => simp only [map_add, TensorProduct.tmul_add, hb, hc]
    | smul_tprod s b =>
      simp only [reindex_tprod, map_smul, TensorProduct.tmul_smul, tmulEquiv_apply]
      apply congrArg (s • ·)
      apply congrArg (tprod R)
      funext i
      cases he : e.symm i <;> simp [he]

private theorem shuffleTerm_fixed {ι κ : Type*}
    {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y)
    (σ : blockSubgroup ι κ) :
    reindexRepresentation R M (ι ⊕ κ) σ (tmulEquiv R M (x ⊗ₜ[R] y)) =
      tmulEquiv R M (x ⊗ₜ[R] y) := by
  obtain ⟨⟨p, q⟩, hpq⟩ := σ.property
  simp only [reindexRepresentation_apply, LinearEquiv.coe_toLinearMap, ← hpq,
    Perm.sumCongrHom_apply]
  have h := shuffleTerm_sumCongr (Equiv.refl (ι ⊕ κ)) p q x y
  simpa only [hx, hy, Equiv.trans_refl, shuffleTerm, reindex_refl, LinearEquiv.refl_apply]
    using h.symm

private def shuffleLinear {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (⨂[R] _ : ι, M) ⊗[R] (⨂[R] _ : κ, M) →ₗ[R] (⨂[R] _ : ι ⊕ κ, M) :=
  (Representation.relNorm (reindexRepresentation R M (ι ⊕ κ)) (blockSubgroup ι κ)).comp
    (tmulEquiv R M).toLinearMap

private theorem reindex_shuffleLinear_tmul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y) (σ : Perm (ι ⊕ κ)) :
    reindex R (fun _ ↦ M) σ (shuffleLinear (x ⊗ₜ[R] y)) = shuffleLinear (x ⊗ₜ[R] y) := by
  simpa only [shuffleLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    reindexRepresentation_apply] using
    Representation.relNorm_apply_eq_self _ (shuffleTerm_fixed hx hy) σ

private theorem reindex_fixed {α β : Type*} (a : α ≃ β) {t : ⨂[R] _ : α, M}
    (ht : ∀ p : Perm α, reindex R (fun _ ↦ M) p t = t) (p : Perm β) :
    reindex R (fun _ ↦ M) p (reindex R (fun _ ↦ M) a t) = reindex R (fun _ ↦ M) a t := by
  have h : a.trans p = (a.symm.permCongr p).trans a := by
    ext i
    simp [Equiv.permCongr_apply]
  exact (reindex_reindex a p t).trans <|
    (congrArg (fun b ↦ reindex R (fun _ ↦ M) b t) h).trans <|
      (reindex_reindex (a.symm.permCongr p) a t).symm.trans (congrArg _ (ht _))

/-- The graded shuffle product of two invariant tensors. It is bilinear over the base semiring. -/
noncomputable def shuffleMul {m n : ℕ} :
    symmetricTensors R M m →ₗ[R] symmetricTensors R M n →ₗ[R] symmetricTensors R M (m + n) :=
  let f := (reindex R (fun _ ↦ M) finSumFinEquiv).toLinearMap.comp shuffleLinear
  (TensorProduct.mk R _ _).compr₂ <|
    (f.comp (TensorProduct.map (symmetricTensors R M m).subtype
      (symmetricTensors R M n).subtype)).codRestrict _ <| by
        intro z
        induction z using TensorProduct.inductionOn with
        | add a b ha hb =>
          simpa only [map_add] using (symmetricTensors R M (m + n)).add_mem ha hb
        | tmul a b =>
          have hx := mem_symmetricTensors.mp a.property
          have hy := mem_symmetricTensors.mp b.property
          refine mem_symmetricTensors.mpr fun σ ↦ ?_
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.subtype_apply,
            f, LinearEquiv.coe_toLinearMap]
          exact reindex_fixed finSumFinEquiv (reindex_shuffleLinear_tmul hx hy) σ

private theorem coe_shuffleMul_eq_reindex {m n : ℕ} (x : symmetricTensors R M m)
    (y : symmetricTensors R M n) :
    (shuffleMul x y : ⨂[R]^(m + n) M) =
      reindex R (fun _ ↦ M) finSumFinEquiv
        (shuffleLinear ((x : ⨂[R]^m M) ⊗ₜ[R] (y : ⨂[R]^n M))) :=
  (rfl)

/-- In the ambient tensor power, the product is a sum of reindexed concatenations, with one term
for each coset of the block-permutation subgroup. -/
theorem coe_shuffleMul_apply {m n : ℕ} (x : symmetricTensors R M m)
    (y : symmetricTensors R M n) :
    (shuffleMul x y : ⨂[R]^(m + n) M) =
      ∑ q : Perm.ModSumCongr (Fin m) (Fin n),
        reindex R (fun _ ↦ M) (q.out.trans finSumFinEquiv)
          (tmulEquiv R M ((x : ⨂[R]^m M) ⊗ₜ[R] (y : ⨂[R]^n M))) := by
  simp only [coe_shuffleMul_eq_reindex, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, shuffleLinear,
    Representation.relNorm_apply, reindexRepresentation_apply, map_sum]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun q ↦ reindex_reindex q.out finSumFinEquiv _

private theorem sum_reindex_eq_of_transversal {ι α : Type*} [Fintype α]
    {H : Subgroup (Perm ι)} [Fintype (Perm ι ⧸ H)] {t : ⨂[R] _ : ι, M}
    (ht : ∀ σ : H, reindex R (fun _ ↦ M) (σ : Perm ι) t = t)
    (s : α → Perm ι) (hs : Function.Bijective (fun a ↦ (s a : Perm ι ⧸ H))) :
    ∑ q : Perm ι ⧸ H, reindex R (fun _ ↦ M) q.out t =
      ∑ a, reindex R (fun _ ↦ M) (s a) t := by
  refine (Fintype.sum_equiv (Equiv.ofBijective _ hs) _ _ fun a ↦ ?_).symm
  simpa only [Equiv.ofBijective_apply, reindexRepresentation_apply, LinearEquiv.coe_toLinearMap]
    using (reindexRepresentation R M ι).apply_eq_apply_of_quotientGroup_mk_eq
      (by simpa only [reindexRepresentation_apply, LinearEquiv.coe_toLinearMap] using ht)
      (QuotientGroup.out_eq' (s a : Perm ι ⧸ H)).symm

/-- The shuffle product can be evaluated with any choice of representatives of the cosets of
the block-permutation subgroup. -/
theorem coe_shuffleMul_eq_sum {m n : ℕ} {α : Type*} [Fintype α]
    (x : symmetricTensors R M m) (y : symmetricTensors R M n)
    (s : α → Perm (Fin m ⊕ Fin n))
    (hs : Function.Bijective (fun a ↦ (s a : Perm.ModSumCongr (Fin m) (Fin n)))) :
    (shuffleMul x y : ⨂[R]^(m + n) M) =
      ∑ a, reindex R (fun _ ↦ M) ((s a).trans finSumFinEquiv)
        (tmulEquiv R M ((x : ⨂[R]^m M) ⊗ₜ[R] (y : ⨂[R]^n M))) := by
  rw [coe_shuffleMul_apply]
  have hx := mem_symmetricTensors.mp x.property
  have hy := mem_symmetricTensors.mp y.property
  have h := congrArg (reindex R (fun _ ↦ M) (finSumFinEquiv (m := m) (n := n))) <|
    sum_reindex_eq_of_transversal
      (by simpa only [reindexRepresentation_apply, LinearEquiv.coe_toLinearMap] using
        shuffleTerm_fixed hx hy) s hs
  simp only [map_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun q ↦ (reindex_reindex q.out finSumFinEquiv _).symm
  · exact Finset.sum_congr rfl fun a _ ↦ reindex_reindex (s a) finSumFinEquiv _

open scoped Classical in
/-- The coset sum can be indexed by the shuffles that are increasing on each of the two blocks
in the standard order of `Fin (m + n)`. -/
theorem coe_shuffleMul_eq_sum_shuffles {m n : ℕ} (x : symmetricTensors R M m)
    (y : symmetricTensors R M n) :
    (shuffleMul x y : ⨂[R]^(m + n) M) =
      ∑ q : {σ : Perm (Fin m ⊕ Fin n) //
          StrictMono (finSumFinEquiv ∘ σ ∘ Sum.inl) ∧
            StrictMono (finSumFinEquiv ∘ σ ∘ Sum.inr)},
        reindex R (fun _ ↦ M) (q.val.trans finSumFinEquiv)
          (tmulEquiv R M ((x : ⨂[R]^m M) ⊗ₜ[R] (y : ⨂[R]^n M))) :=
  coe_shuffleMul_eq_sum x y Subtype.val (Subgroup.isComplement_subgroup_right_iff_bijective.mp
    (Perm.isComplement_setOf_strictMono_sumCongrHom_range finSumFinEquiv.injective))

private theorem shuffleLinear_tmul_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x : ⨂[R] _ : ι, M) (y : ⨂[R] _ : κ, M) :
    shuffleLinear (x ⊗ₜ[R] y) = ∑ q : Perm.ModSumCongr ι κ, shuffleTerm q.out x y := by
  simp only [shuffleLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Representation.relNorm_apply, reindexRepresentation_apply, shuffleTerm]

private theorem reindex_shuffleLinear_tmul_eq {ι κ ω : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y) (f g : ι ⊕ κ ≃ ω) :
    reindex R (fun _ ↦ M) f (shuffleLinear (x ⊗ₜ[R] y)) =
      reindex R (fun _ ↦ M) g (shuffleLinear (x ⊗ₜ[R] y)) := by
  have he : (f.trans g.symm).trans g = f := by
    ext i
    simp
  rw [← he]
  -- Factor the change of numbering as a permutation of the original slots.
  exact (reindex_reindex (f.trans g.symm) g _).symm.trans
    (congrArg (reindex R (fun _ ↦ M) g) (reindex_shuffleLinear_tmul hx hy _))

private theorem shuffleTerm_comm {ι κ ω : Type*} (e : ι ⊕ κ ≃ ω)
    (x : ⨂[R] _ : ι, M) (y : ⨂[R] _ : κ, M) :
    shuffleTerm e x y = shuffleTerm ((sumComm κ ι).trans e) y x := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb =>
    simp only [shuffleTerm, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at ha hb ⊢
    rw [ha, hb]
  | smul_tprod r a =>
    simp only [shuffleTerm, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul]
    apply congrArg (r • ·)
    induction y using PiTensorProduct.induction_on with
    | add b c hb hc => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hb, hc]
    | smul_tprod s b =>
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
        tmulEquiv_apply, reindex_tprod]
      apply congrArg (s • ·)
      apply congrArg (tprod R)
      funext i
      cases he : e.symm i <;> simp [he]

private theorem permCongr_sumComm_mem_blockSubgroup {ι κ : Type*} (p : Perm (ι ⊕ κ)) :
    (sumComm ι κ).permCongrHom p ∈ blockSubgroup κ ι ↔ p ∈ blockSubgroup ι κ := by
  have he (a : Perm ι) (b : Perm κ) :
      (sumComm ι κ).permCongrHom ((Perm.sumCongrHom ι κ) (a, b)) =
        (Perm.sumCongrHom κ ι) (b, a) := by
    ext (i | j) <;> rfl
  constructor
  · rintro ⟨⟨b, a⟩, hp⟩
    exact ⟨(a, b), (sumComm ι κ).permCongrHom.injective ((he a b).trans hp)⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨(b, a), (he a b).symm⟩

private theorem reindex_sumComm_shuffleLinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y) :
    reindex R (fun _ ↦ M) (sumComm ι κ) (shuffleLinear (x ⊗ₜ[R] y)) =
      shuffleLinear (y ⊗ₜ[R] x) := by
  rw [shuffleLinear_tmul_eq_sum, shuffleLinear_tmul_eq_sum, map_sum]
  simp_rw [reindex_shuffleTerm, shuffleTerm_comm (x := x) (y := y)]
  have he (q : Perm.ModSumCongr ι κ) :
      (sumComm κ ι).trans (q.out.trans (sumComm ι κ)) =
        (sumComm ι κ).permCongrHom q.out := rfl
  simp_rw [he, shuffleTerm]
  exact (sum_reindex_eq_of_transversal
    (by simpa only [reindexRepresentation_apply, LinearEquiv.coe_toLinearMap] using
      shuffleTerm_fixed hy hx)
    (fun q : Perm.ModSumCongr ι κ ↦ (sumComm ι κ).permCongrHom q.out)
    (Subgroup.mk_mulEquiv_out_bijective _ permCongr_sumComm_mem_blockSubgroup)).symm

/-- Swapping the factors of a shuffle product preserves it up to the degree identification. -/
theorem cast_shuffleMul_comm {m n : ℕ} (x : symmetricTensors R M m) (y : symmetricTensors R M n) :
    TensorPower.cast R M (Nat.add_comm m n) (shuffleMul x y : ⨂[R]^(m + n) M) =
      (shuffleMul y x : ⨂[R]^(n + m) M) := by
  have hx := mem_symmetricTensors.mp x.property
  have hy := mem_symmetricTensors.mp y.property
  simp only [coe_shuffleMul_eq_reindex, TensorPower.cast]
  calc
    _ = reindex R (fun _ ↦ M) (finSumFinEquiv.trans (finCongr (Nat.add_comm m n)))
        (shuffleLinear (_ ⊗ₜ[R] _)) := reindex_reindex _ _ _
    _ = reindex R (fun _ ↦ M) ((sumComm _ _).trans finSumFinEquiv)
        (shuffleLinear (_ ⊗ₜ[R] _)) := reindex_shuffleLinear_tmul_eq hx hy _ _
    _ = _ := (reindex_reindex (sumComm _ _) finSumFinEquiv _).symm.trans <|
      congrArg (reindex R (fun _ ↦ M) finSumFinEquiv) (reindex_sumComm_shuffleLinear hx hy)

private abbrev threeBlockSubgroup (ι κ η : Type*) : Subgroup (Perm ((ι ⊕ κ) ⊕ η)) :=
  ((Perm.sumCongrHom (ι ⊕ κ) η).comp
    ((Perm.sumCongrHom ι κ).prodMap (MonoidHom.id (Perm η)))).range

private theorem mem_threeBlockSubgroup {ι κ η : Type*} (g : Perm ((ι ⊕ κ) ⊕ η)) :
    g ∈ threeBlockSubgroup ι κ η ↔
      ∃ (a : Perm ι) (b : Perm κ) (c : Perm η), Perm.sumCongr (Perm.sumCongr a b) c = g := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, hc⟩
    exact ⟨a, b, c, hc⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨((a, b), c), rfl⟩

private theorem threeBlockSubgroup_le (ι κ η : Type*) :
    threeBlockSubgroup ι κ η ≤ blockSubgroup (ι ⊕ κ) η := by
  intro g hg
  obtain ⟨a, b, c, rfl⟩ := (mem_threeBlockSubgroup g).1 hg
  exact ⟨(Perm.sumCongr a b, c), rfl⟩

private theorem sumCongr_mem_threeBlockSubgroup {ι κ η : Type*}
    (p : Perm (ι ⊕ κ)) (q : Perm η) :
    Perm.sumCongr p q ∈ threeBlockSubgroup ι κ η ↔ p ∈ blockSubgroup ι κ := by
  rw [mem_threeBlockSubgroup]
  constructor
  · rintro ⟨a, b, c, hc⟩
    have he' : ((Perm.sumCongr a b, c) : Perm (ι ⊕ κ) × Perm η) = (p, q) :=
      Perm.sumCongrHom_injective hc
    exact ⟨(a, b), congrArg Prod.fst he'⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨a, b, q, rfl⟩

private theorem threeBlock_bijective {ι κ η : Type*} :
    Function.Bijective (fun pq : Perm.ModSumCongr (ι ⊕ κ) η × Perm.ModSumCongr ι κ ↦
      (((pq.1.out * Perm.sumCongr pq.2.out (1 : Perm η)) : Perm ((ι ⊕ κ) ⊕ η)) :
        Perm ((ι ⊕ κ) ⊕ η) ⧸ threeBlockSubgroup ι κ η)) := by
  constructor
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h
    have hp : p = p' := by
      have he := congrArg (Subgroup.quotientMapOfLE (threeBlockSubgroup_le ι κ η)) h
      have hmem (a : Perm (ι ⊕ κ)) :
          Perm.sumCongr a (1 : Perm η) ∈ blockSubgroup (ι ⊕ κ) η := ⟨(a, 1), rfl⟩
      simpa only [Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.mk_mul_of_mem _
        (hmem _), QuotientGroup.out_eq'] using he
    subst p'
    refine Prod.ext rfl (QuotientGroup.out_eq' q ▸ QuotientGroup.out_eq' q' ▸ ?_)
    rw [QuotientGroup.mk_mul_left_cancel_iff, QuotientGroup.eq] at h
    apply QuotientGroup.eq.mpr
    have he : (Perm.sumCongr q.out (1 : Perm η))⁻¹ * Perm.sumCongr q'.out 1 =
        Perm.sumCongr (q.out⁻¹ * q'.out) 1 := by
      ext (i | j) <;> rfl
    exact (sumCongr_mem_threeBlockSubgroup _ _).1 (he ▸ h)
  · refine QuotientGroup.forall_mk.2 fun g ↦ ?_
    let p : Perm.ModSumCongr (ι ⊕ κ) η := g
    obtain ⟨⟨a, b⟩, hab⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' p)
    let q : Perm.ModSumCongr ι κ := a
    refine ⟨(p, q), QuotientGroup.eq.mpr ?_⟩
    have hq := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    rw [mul_inv_rev, _root_.mul_assoc, ← hab]
    have he : (Perm.sumCongr q.out (1 : Perm η))⁻¹ * (Perm.sumCongrHom (ι ⊕ κ) η) (a, b) =
        Perm.sumCongr (q.out⁻¹ * a) b := by
      ext (i | j) <;> rfl
    rw [he, sumCongr_mem_threeBlockSubgroup]
    exact hq

private theorem threeBlock_fixed {ι κ η : Type*}
    {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M} {z : ⨂[R] _ : η, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y)
    (hz : ∀ σ : Perm η, reindex R (fun _ ↦ M) σ z = z)
    (g : threeBlockSubgroup ι κ η) :
    reindex R (fun _ ↦ M) (g : Perm ((ι ⊕ κ) ⊕ η))
        (tmulEquiv R M (tmulEquiv R M (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      tmulEquiv R M (tmulEquiv R M (x ⊗ₜ[R] y) ⊗ₜ[R] z) := by
  obtain ⟨a, b, c, hg⟩ := (mem_threeBlockSubgroup _).1 g.property
  have hinner : reindex R (fun _ ↦ M) (Perm.sumCongr a b) (tmulEquiv R M (x ⊗ₜ[R] y)) =
      tmulEquiv R M (x ⊗ₜ[R] y) := by
    simpa only [reindexRepresentation_apply, LinearEquiv.coe_toLinearMap] using
      shuffleTerm_fixed hx hy ⟨Perm.sumCongr a b, ⟨(a, b), rfl⟩⟩
  have h := shuffleTerm_sumCongr (Equiv.refl ((ι ⊕ κ) ⊕ η)) (Perm.sumCongr a b) c
    (tmulEquiv R M (x ⊗ₜ[R] y)) z
  simpa only [hinner, hz, hg, shuffleTerm, Equiv.trans_refl, reindex_refl, LinearEquiv.refl_apply]
    using h.symm

private abbrev threeBlockFintype {ι κ η : Type*} [Finite ι] [Finite κ] [Finite η] :
    Fintype (Perm ((ι ⊕ κ) ⊕ η) ⧸ threeBlockSubgroup ι κ η) :=
  Fintype.ofFinite _

attribute [local instance] threeBlockFintype

private theorem shuffleLinear_shuffleLinear_left {ι κ η : Type*}
    [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
    {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M} {z : ⨂[R] _ : η, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y)
    (hz : ∀ σ : Perm η, reindex R (fun _ ↦ M) σ z = z) :
    shuffleLinear (shuffleLinear (x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      ∑ q : Perm ((ι ⊕ κ) ⊕ η) ⧸ threeBlockSubgroup ι κ η,
        reindex R (fun _ ↦ M) q.out (tmulEquiv R M (tmulEquiv R M (x ⊗ₜ[R] y) ⊗ₜ[R] z)) := by
  classical
  rw [shuffleLinear_tmul_eq_sum, shuffleLinear_tmul_eq_sum]
  rw [sum_reindex_eq_of_transversal (threeBlock_fixed hx hy hz) _ threeBlock_bijective,
    Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun p ↦ ?_
  simp only [shuffleTerm, TensorProduct.sum_tmul, map_sum]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun q ↦ ?_
  have h := shuffleTerm_sumCongr p.out q.out (Equiv.refl η) (tmulEquiv R M (x ⊗ₜ[R] y)) z
  simpa only [reindex_refl, LinearEquiv.refl_apply, shuffleTerm, Perm.mul_def, Equiv.refl_apply,
    Perm.one_def] using h

private theorem permCongr_sumCongr_mem_blockSubgroup {ι κ ι' κ' : Type*}
    (f : ι ≃ ι') (g : κ ≃ κ') (p : Perm (ι ⊕ κ)) :
    (sumCongr f g).permCongrHom p ∈ blockSubgroup ι' κ' ↔ p ∈ blockSubgroup ι κ := by
  have he (a : Perm ι) (b : Perm κ) :
      (sumCongr f g).permCongrHom ((Perm.sumCongrHom ι κ) (a, b)) =
        (Perm.sumCongrHom ι' κ') (f.permCongrHom a, g.permCongrHom b) := by
    ext (i | j) <;> rfl
  constructor
  · rintro ⟨⟨a, b⟩, hp⟩
    obtain ⟨a, rfl⟩ := f.permCongrHom.surjective a
    obtain ⟨b, rfl⟩ := g.permCongrHom.surjective b
    exact ⟨(a, b), (sumCongr f g).permCongrHom.injective ((he a b).trans hp)⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨(f.permCongrHom a, g.permCongrHom b), (he a b).symm⟩

private theorem reindex_sumCongr_shuffleLinear {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    (f : ι ≃ ι') (g : κ ≃ κ') {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y) :
    reindex R (fun _ ↦ M) (sumCongr f g) (shuffleLinear (x ⊗ₜ[R] y)) =
      shuffleLinear (reindex R (fun _ ↦ M) f x ⊗ₜ[R] reindex R (fun _ ↦ M) g y) := by
  rw [shuffleLinear_tmul_eq_sum, shuffleLinear_tmul_eq_sum, map_sum]
  simp only [reindex_shuffleTerm]
  let e := sumCongr f g
  have he (q : Perm.ModSumCongr ι κ) : e.trans (e.permCongrHom q.out) = q.out.trans e := by
    ext i
    simp [e, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  calc
    _ = ∑ q : Perm.ModSumCongr ι κ, shuffleTerm (e.permCongrHom q.out)
          (reindex R (fun _ ↦ M) f x) (reindex R (fun _ ↦ M) g y) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [shuffleTerm_sumCongr, he]
    _ = _ := (sum_reindex_eq_of_transversal
      (by simpa only [reindexRepresentation_apply, LinearEquiv.coe_toLinearMap] using
        shuffleTerm_fixed (reindex_fixed f hx) (reindex_fixed g hy))
      (fun q : Perm.ModSumCongr ι κ ↦ e.permCongrHom q.out)
      (Subgroup.mk_mulEquiv_out_bijective _ (permCongr_sumCongr_mem_blockSubgroup f g))).symm

private abbrev rotateBlocks (ι κ η : Type*) : (ι ⊕ κ) ⊕ η ≃ (κ ⊕ η) ⊕ ι :=
  (sumAssoc ι κ η).trans (sumComm ι (κ ⊕ η))

private theorem permCongr_rotate_mem_threeBlockSubgroup {ι κ η : Type*}
    (g : Perm ((ι ⊕ κ) ⊕ η)) :
    (rotateBlocks ι κ η).permCongrHom g ∈ threeBlockSubgroup κ η ι ↔
      g ∈ threeBlockSubgroup ι κ η := by
  have he (a : Perm ι) (b : Perm κ) (c : Perm η) :
      (rotateBlocks ι κ η).permCongrHom (Perm.sumCongr (Perm.sumCongr a b) c) =
        Perm.sumCongr (Perm.sumCongr b c) a := by
    ext ((i | j) | k) <;> rfl
  simp only [mem_threeBlockSubgroup]
  constructor
  · rintro ⟨b, c, a, h⟩
    exact ⟨a, b, c, (rotateBlocks ι κ η).permCongrHom.injective ((he a b c).trans h)⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨b, c, a, (he a b c).symm⟩

private theorem rotate_tmulEquiv {ι κ η : Type*} (x : ⨂[R] _ : ι, M)
    (y : ⨂[R] _ : κ, M) (z : ⨂[R] _ : η, M) :
    reindex R (fun _ ↦ M) (rotateBlocks ι κ η)
      (tmulEquiv R M (tmulEquiv R M (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      tmulEquiv R M (tmulEquiv R M (y ⊗ₜ[R] z) ⊗ₜ[R] x) := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at ha hb ⊢
    rw [ha, hb]
  | smul_tprod r a =>
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul]
    apply congrArg (r • ·)
    induction y using PiTensorProduct.induction_on with
    | add a b ha hb =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at ha hb ⊢
      rw [ha, hb]
    | smul_tprod s b =>
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul]
      apply congrArg (s • ·)
      induction z using PiTensorProduct.induction_on with
      | add a b ha hb =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at ha hb ⊢
        rw [ha, hb]
      | smul_tprod t c =>
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          map_smul, tmulEquiv_apply, reindex_tprod]
        apply congrArg (t • ·)
        apply congrArg (tprod R)
        funext i
        rcases i with (i | j) | k <;> rfl

private theorem reindex_rotate_shuffleLinear {ι κ η : Type*}
    [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
    {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M} {z : ⨂[R] _ : η, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y)
    (hz : ∀ σ : Perm η, reindex R (fun _ ↦ M) σ z = z) :
    reindex R (fun _ ↦ M) (rotateBlocks ι κ η)
        (shuffleLinear (shuffleLinear (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      shuffleLinear (shuffleLinear (y ⊗ₜ[R] z) ⊗ₜ[R] x) := by
  rw [shuffleLinear_shuffleLinear_left hx hy hz, shuffleLinear_shuffleLinear_left hy hz hx,
    map_sum]
  let e := rotateBlocks ι κ η
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
    (sum_reindex_eq_of_transversal (threeBlock_fixed hy hz hx)
      (fun q : Perm ((ι ⊕ κ) ⊕ η) ⧸ threeBlockSubgroup ι κ η ↦ e.permCongrHom q.out)
      (Subgroup.mk_mulEquiv_out_bijective _ permCongr_rotate_mem_threeBlockSubgroup)).symm
  have he : q.out.trans e = e.trans (e.permCongrHom q.out) := by
    ext i
    simp [e, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  exact (reindex_reindex q.out e _).trans <| by
    rw [he]
    exact (reindex_reindex e (e.permCongrHom q.out) _).symm.trans
      (congrArg (reindex R (fun _ ↦ M) (e.permCongrHom q.out)) (rotate_tmulEquiv x y z))

private theorem reindex_shuffleLinear_assoc {ι κ η : Type*}
    [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
    {x : ⨂[R] _ : ι, M} {y : ⨂[R] _ : κ, M} {z : ⨂[R] _ : η, M}
    (hx : ∀ σ : Perm ι, reindex R (fun _ ↦ M) σ x = x)
    (hy : ∀ σ : Perm κ, reindex R (fun _ ↦ M) σ y = y)
    (hz : ∀ σ : Perm η, reindex R (fun _ ↦ M) σ z = z) :
    reindex R (fun _ ↦ M) (sumAssoc ι κ η)
        (shuffleLinear (shuffleLinear (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      shuffleLinear (x ⊗ₜ[R] shuffleLinear (y ⊗ₜ[R] z)) := by
  apply (reindex R (fun _ ↦ M) (sumComm ι (κ ⊕ η))).injective
  exact (reindex_reindex (sumAssoc ι κ η) (sumComm ι (κ ⊕ η)) _).trans <|
    (reindex_rotate_shuffleLinear hx hy hz).trans
      (reindex_sumComm_shuffleLinear hx (reindex_shuffleLinear_tmul hy hz)).symm

/-- The shuffle product is associative after identifying the two sums of three degrees. -/
theorem cast_shuffleMul_assoc {m n k : ℕ} (x : symmetricTensors R M m)
    (y : symmetricTensors R M n) (z : symmetricTensors R M k) :
    TensorPower.cast R M (Nat.add_assoc m n k)
        (shuffleMul (shuffleMul x y) z : ⨂[R]^(m + n + k) M) =
      (shuffleMul x (shuffleMul y z) : ⨂[R]^(m + (n + k)) M) := by
  have hx := mem_symmetricTensors.mp x.property
  have hy := mem_symmetricTensors.mp y.property
  have hz := mem_symmetricTensors.mp z.property
  let f : (Fin m ⊕ Fin n) ⊕ Fin k ≃ Fin (m + (n + k)) :=
    (sumCongr finSumFinEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_assoc m n k)))
  let g : Fin m ⊕ (Fin n ⊕ Fin k) ≃ Fin (m + (n + k)) :=
    (sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  have hl := reindex_sumCongr_shuffleLinear finSumFinEquiv (Equiv.refl (Fin k))
    (reindex_shuffleLinear_tmul hx hy) hz
  have hr := reindex_sumCongr_shuffleLinear (Equiv.refl (Fin m)) finSumFinEquiv
    hx (reindex_shuffleLinear_tmul hy hz)
  simp only [reindex_refl, LinearEquiv.refl_apply] at hl hr
  simp only [coe_shuffleMul_eq_reindex, TensorPower.cast]
  rw [← hl, ← hr]
  calc
    _ = reindex R (fun _ ↦ M) f
        (shuffleLinear (shuffleLinear ((x : ⨂[R]^m M) ⊗ₜ[R] (y : ⨂[R]^n M)) ⊗ₜ[R]
          (z : ⨂[R]^k M))) := by
      exact (congrArg (reindex R (fun _ ↦ M) (finCongr (Nat.add_assoc m n k)))
        (reindex_reindex (sumCongr finSumFinEquiv (Equiv.refl (Fin k))) finSumFinEquiv _)).trans
          (reindex_reindex _ _ _)
    _ = reindex R (fun _ ↦ M) ((sumAssoc _ _ _).trans g) _ :=
      reindex_shuffleLinear_tmul_eq (reindex_shuffleLinear_tmul hx hy) hz _ _
    _ = reindex R (fun _ ↦ M) g
        (shuffleLinear ((x : ⨂[R]^m M) ⊗ₜ[R] shuffleLinear
          ((y : ⨂[R]^n M) ⊗ₜ[R] (z : ⨂[R]^k M)))) :=
      (reindex_reindex (sumAssoc _ _ _) g _).symm.trans <|
        congrArg (reindex R (fun _ ↦ M) g) (reindex_shuffleLinear_assoc hx hy hz)
    _ = _ := (reindex_reindex _ _ _).symm

private theorem card_shuffleCosets (m n : ℕ) :
    Fintype.card (Perm.ModSumCongr (Fin m) (Fin n)) = (m + n).choose m := by
  let H := blockSubgroup (Fin m) (Fin n)
  have hc : Nat.card H = m.factorial * n.factorial := by
    rw [← Nat.card_congr (MonoidHom.ofInjective Perm.sumCongrHom_injective).toEquiv]
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  have h := H.index_mul_card
  rw [hc, Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos n)) ?_
  rw [h, ← Nat.mul_assoc]
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)).symm

/-- The diagonal invariant tensor with `n` copies of a single vector. -/
def symmetricTensorsDiagonal (n : ℕ) (v : M) : symmetricTensors R M n :=
  ⟨tprod R fun _ ↦ v, tprod_const_mem_symmetricTensors v⟩

/-- The underlying tensor of a diagonal invariant tensor is the constant pure tensor. -/
@[simp]
theorem coe_symmetricTensorsDiagonal (n : ℕ) (v : M) :
    (symmetricTensorsDiagonal (R := R) n v : ⨂[R]^n M) = tprod R (fun _ ↦ v) :=
  (rfl)

/-- The shuffle product of two diagonal tensors on the same vector has binomial coefficient
`(m + n).choose m` as a natural scalar. -/
theorem shuffleMul_diagonal (m n : ℕ) (v : M) :
    shuffleMul (symmetricTensorsDiagonal (R := R) m v) (symmetricTensorsDiagonal n v) =
      (m + n).choose m • symmetricTensorsDiagonal (m + n) v := by
  apply Subtype.ext
  rw [coe_shuffleMul_apply, Submodule.coe_smul_of_tower, coe_symmetricTensorsDiagonal]
  simp only [coe_symmetricTensorsDiagonal, tmulEquiv_apply, reindex_tprod]
  have h (i : Fin m ⊕ Fin n) : Sum.elim (fun _ ↦ v) (fun _ ↦ v) i = v := by
    cases i <;> rfl
  simp only [h, Finset.sum_const, Finset.card_univ, card_shuffleCosets]

private def twoSingletonShuffles (b : Bool) : Perm (Fin 1 ⊕ Fin 1) :=
  if b then sumComm _ _ else 1

private theorem twoSingletonShuffles_bijective :
    Function.Bijective (fun b ↦ (twoSingletonShuffles b : Perm.ModSumCongr (Fin 1) (Fin 1))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro b c h
    have hrel := QuotientGroup.eq.mp h
    obtain ⟨⟨a, a'⟩, ha⟩ := hrel
    have he : (twoSingletonShuffles b)⁻¹ * twoSingletonShuffles c = 1 := by
      rw [← ha, Perm.sumCongrHom_apply, Subsingleton.elim a 1, Subsingleton.elim a' 1]
      exact Perm.sumCongr_one
    have hp := inv_mul_eq_one.mp he
    cases b <;> cases c <;> try rfl
    all_goals
      have h := DFunLike.congr_fun hp (Sum.inl (0 : Fin 1))
      simp [twoSingletonShuffles] at h
  · rw [card_shuffleCosets]
    decide

/-- The degree-one product comprises the two concatenations, in opposite orders. -/
theorem coe_shuffleMul_diagonal_one_one (u v : M) :
    (shuffleMul (symmetricTensorsDiagonal (R := R) 1 u) (symmetricTensorsDiagonal 1 v) :
      ⨂[R]^2 M) =
      mulEquiv (tprod R (fun _ : Fin 1 ↦ u) ⊗ₜ[R] tprod R (fun _ : Fin 1 ↦ v)) +
      mulEquiv (tprod R (fun _ : Fin 1 ↦ v) ⊗ₜ[R] tprod R (fun _ : Fin 1 ↦ u)) := by
  rw [coe_shuffleMul_eq_sum _ _ twoSingletonShuffles twoSingletonShuffles_bijective]
  simp only [Fintype.sum_bool, twoSingletonShuffles, Bool.false_eq_true, ↓reduceIte,
    Perm.one_def, Equiv.refl_trans, coe_symmetricTensorsDiagonal, mulEquiv, LinearEquiv.trans_apply]
  refine (add_comm (_ : ⨂[R]^2 M) _).trans ?_
  exact congrArg (shuffleTerm finSumFinEquiv
    (tprod R fun _ : Fin 1 ↦ u) (tprod R fun _ : Fin 1 ↦ v) + ·)
    (shuffleTerm_comm finSumFinEquiv
      (tprod R fun _ : Fin 1 ↦ v) (tprod R fun _ : Fin 1 ↦ u)).symm

private theorem mulEquiv_diagonal_one_one (u : M) :
    mulEquiv (tprod R (fun _ : Fin 1 ↦ u) ⊗ₜ[R] tprod R (fun _ : Fin 1 ↦ u)) =
      tprod R (fun _ : Fin 2 ↦ u) := by
  rw [← gMul_def, tprod_mul_tprod]
  have h : Fin.append (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ u) = (fun _ : Fin 2 ↦ u) :=
    Fin.append_castAdd_natAdd (m := 1) (n := 1) (f := fun _ : Fin 2 ↦ u)
  exact congrArg (fun f : Fin 2 → M ↦ tprod R f) h

/-- The diagonal divided square of a sum has one mixed shuffle term. -/
theorem symmetricTensorsDiagonal_two_add (u v : M) :
    symmetricTensorsDiagonal (R := R) 2 (u + v) =
      symmetricTensorsDiagonal 2 u + shuffleMul (symmetricTensorsDiagonal 1 u)
        (symmetricTensorsDiagonal 1 v) + symmetricTensorsDiagonal 2 v := by
  apply Subtype.ext
  simp only [Submodule.coe_add, coe_symmetricTensorsDiagonal, coe_shuffleMul_diagonal_one_one,
    ← mulEquiv_diagonal_one_one, ← TauCeti.TensorPower.oneEquiv_symm_apply,
    map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
  ac_rfl

private theorem shuffleCosets_zero_left_bijective (n : ℕ) :
    Function.Bijective
      (fun _ : Unit ↦ ((1 : Perm (Fin 0 ⊕ Fin n)) : Perm.ModSumCongr (Fin 0) (Fin n))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b _ ↦ Subsingleton.elim a b, ?_⟩
  rw [Fintype.card_unit, card_shuffleCosets, Nat.choose_zero_right]

/-- A degree-zero coefficient acts by scalar multiplication under the empty tensor equivalence. -/
@[simp]
theorem cast_shuffleMul_zero_left {n : ℕ} (r : R) (x : symmetricTensors R M n) :
    TensorPower.cast R M (Nat.zero_add n)
        (shuffleMul ((symmetricTensorsZeroEquiv R M).symm r) x : ⨂[R]^(0 + n) M) =
      r • (x : ⨂[R]^n M) := by
  rw [coe_shuffleMul_eq_sum _ _ (fun _ : Unit ↦ 1) (shuffleCosets_zero_left_bijective n)]
  simpa only [Fintype.sum_unique, Perm.one_def, Equiv.refl_trans,
    coe_symmetricTensorsZeroEquiv_symm_apply, gMul_def, mulEquiv, LinearEquiv.trans_apply] using
    algebraMap₀_mul r (x : ⨂[R]^n M)

/-- A degree-zero coefficient acts by scalar multiplication on the right as well. -/
@[simp]
theorem coe_shuffleMul_zero_right {n : ℕ} (x : symmetricTensors R M n) (r : R) :
    (shuffleMul x ((symmetricTensorsZeroEquiv R M).symm r) : ⨂[R]^n M) =
      r • (x : ⨂[R]^n M) := by
  rw [← cast_shuffleMul_comm ((symmetricTensorsZeroEquiv R M).symm r) x]
  exact cast_shuffleMul_zero_left r x

open scoped DirectSum

private theorem symmetricTensors_graded_eq {m n : ℕ} {x : symmetricTensors R M m}
    {y : symmetricTensors R M n} (h : m = n)
    (hxy : TensorPower.cast R M h (x : ⨂[R]^m M) = (y : ⨂[R]^n M)) :
    GradedMonoid.mk (A := fun i ↦ ↥(symmetricTensors R M i)) m x = GradedMonoid.mk n y := by
  subst n
  apply congrArg (GradedMonoid.mk (A := fun i ↦ ↥(symmetricTensors R M i)) m)
  exact Subtype.ext (by simpa only [cast_refl, LinearEquiv.refl_apply] using hxy)

/-- The homogeneous unit is the empty tensor with coefficient one. -/
noncomputable instance symmetricTensorsGOne :
    GradedMonoid.GOne (fun i ↦ ↥(symmetricTensors R M i)) where
  one := (symmetricTensorsZeroEquiv R M).symm 1

/-- Homogeneous multiplication uses the shuffle product. -/
noncomputable instance symmetricTensorsGMul :
    GradedMonoid.GMul (fun i ↦ ↥(symmetricTensors R M i)) where
  mul := fun x y ↦ shuffleMul x y

/-- Shuffle multiplication and the empty tensor make the invariant powers a graded commutative
semiring. -/
noncomputable instance symmetricTensorsGCommSemiring :
    DirectSum.GCommSemiring (fun i ↦ ↥(symmetricTensors R M i)) where
  __ := symmetricTensorsGOne
  __ := symmetricTensorsGMul
  one_mul := by
    rintro ⟨n, x⟩
    have h := cast_shuffleMul_zero_left (1 : R) x
    rw [one_smul] at h
    exact symmetricTensors_graded_eq (Nat.zero_add n) h
  mul_one := by
    rintro ⟨n, x⟩
    have h := coe_shuffleMul_zero_right x (1 : R)
    rw [one_smul] at h
    refine symmetricTensors_graded_eq (Nat.add_zero n) ?_
    rw [cast_refl, LinearEquiv.refl_apply]
    exact h
  mul_comm := by
    rintro ⟨m, x⟩ ⟨n, y⟩
    exact symmetricTensors_graded_eq (Nat.add_comm m n) (cast_shuffleMul_comm x y)
  mul_assoc := by
    rintro ⟨m, x⟩ ⟨n, y⟩ ⟨k, z⟩
    exact symmetricTensors_graded_eq (Nat.add_assoc m n k) (cast_shuffleMul_assoc x y z)
  mul_zero := fun _ ↦ map_zero _
  zero_mul := fun _ ↦ LinearMap.map_zero₂ _ _
  mul_add := fun _ _ _ ↦ map_add _ _ _
  add_mul := fun _ _ _ ↦ LinearMap.map_add₂ _ _ _ _
  natCast := fun n ↦ (symmetricTensorsZeroEquiv R M).symm (n : R)
  natCast_zero := by simp
  natCast_succ n := by
    simp only [Nat.cast_succ, map_add]
    rfl

/-- The coefficient semiring acts on the shuffle algebra by the degree-zero inclusion. -/
noncomputable instance symmetricTensorsGAlgebra :
    DirectSum.GAlgebra R (fun i ↦ ↥(symmetricTensors R M i)) where
  toFun := (symmetricTensorsZeroEquiv R M).symm.toAddEquiv.toAddMonoidHom
  map_one := rfl
  map_mul r s := by
    apply Eq.symm
    refine symmetricTensors_graded_eq (Nat.zero_add 0) ((cast_shuffleMul_zero_left r _).trans ?_)
    -- Both degree-zero tensors here are obtained by the same scalar equivalence.
    exact congrArg (fun t : symmetricTensors R M 0 ↦ (t : ⨂[R]^0 M))
      (((symmetricTensorsZeroEquiv R M).symm.map_smul r s).symm.trans
        (congrArg (symmetricTensorsZeroEquiv R M).symm (smul_eq_mul r s)))
  commutes _ _ := _root_.mul_comm _ _
  smul_def r := by
    rintro ⟨n, x⟩
    exact (symmetricTensors_graded_eq (Nat.zero_add n) (cast_shuffleMul_zero_left r x)).symm

/-- The product of homogeneous summands in the shuffle algebra is their homogeneous shuffle
product. -/
@[simp]
theorem of_mul_of_shuffleMul {m n : ℕ} (x : symmetricTensors R M m)
    (y : symmetricTensors R M n) :
    DirectSum.of (fun i ↦ ↥(symmetricTensors R M i)) m x *
        DirectSum.of (fun i ↦ ↥(symmetricTensors R M i)) n y =
      DirectSum.of (fun i ↦ ↥(symmetricTensors R M i)) (m + n) (shuffleMul x y) :=
  DirectSum.of_mul_of (A := fun i ↦ ↥(symmetricTensors R M i)) x y

/-- The base semiring maps into the degree-zero summand of the shuffle algebra. -/
theorem algebraMap_eq_of_symmetricTensorsZeroEquiv_symm (r : R) :
    algebraMap R (⨁ n : ℕ, symmetricTensors R M n) r =
      DirectSum.of (fun i ↦ ↥(symmetricTensors R M i)) 0 ((symmetricTensorsZeroEquiv R M).symm r) :=
  (rfl)

/-- The degree-zero diagonal tensor is the empty tensor of coefficient one. -/
@[simp]
theorem symmetricTensorsDiagonal_zero (v : M) :
    symmetricTensorsDiagonal (R := R) 0 v = (symmetricTensorsZeroEquiv R M).symm 1 := by
  apply Subtype.ext
  rw [coe_symmetricTensorsDiagonal, coe_symmetricTensorsZeroEquiv_symm_apply,
    algebraMap₀_one, gOne_def]
  congr 1
  exact funext fun i ↦ i.elim0

/-- The `n`th shuffle power of the degree-one tensor on `v` is `n!` times the degree-`n`
diagonal tensor on `v`. -/
theorem of_symmetricTensorsDiagonal_one_pow (v : M) (n : ℕ) :
    (DirectSum.of (fun i ↦ ↥(symmetricTensors R M i)) 1 (symmetricTensorsDiagonal 1 v)) ^ n =
      n.factorial •
        DirectSum.of (fun i ↦ ↥(symmetricTensors R M i)) n (symmetricTensorsDiagonal n v) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, one_nsmul, symmetricTensorsDiagonal_zero,
      ← algebraMap_eq_of_symmetricTensorsZeroEquiv_symm, map_one]
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, of_mul_of_shuffleMul, shuffleMul_diagonal, map_nsmul,
      smul_smul, Nat.choose_succ_self_right, Nat.factorial_succ, Nat.mul_comm]

end TensorPower
