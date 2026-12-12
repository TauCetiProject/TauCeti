/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.NormalizedDecalage.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.QuotSMulTop

/-!
# The Bockstein complex and the reduction of the normalized décalage

Let `p` be a natural number and `M` a `ℤ`-graded cochain complex of abelian groups on whose terms
multiplication by `p` is injective. The **Bockstein map** `β : Hⁿ(M / p) ⟶ Hⁿ⁺¹(M / p)` is the
connecting map of the short exact sequence `0 ⟶ M / p ⟶ M / p² ⟶ M / p ⟶ 0`. On classes, if
`d x = p y` in `M` then `β [x] = [y]`; since then `p d y = d d x = 0`, `y` is a cocycle of `M`,
so `β ∘ β = 0`. The groups `Hⁿ(M / p)` with the differential `β` form the **Bockstein complex**
`(H*(M / p), β)`.

The normalized décalage `E_p(M)`, whose degree-`n` term is `{x ∈ Mⁿ | d x ∈ p Mⁿ⁺¹}` with
differential `x ↦ d x / p`, recovers the Bockstein complex after reduction modulo `p`: sending `x`
to the class of its reduction is a cochain map `E_p(M) / p ⟶ (H*(M / p), β)`, and it is a
quasi-isomorphism, natural in `M`. So `E_p(M)`, whose terms are again `p`-torsion-free, has
reduction modulo `p` quasi-isomorphic to the Bockstein complex of `M`.

This comparison is what makes décalage tractable modulo `p`. A cochain map between complexes with
`p`-torsion-free terms that is a quasi-isomorphism modulo `p` induces an isomorphism of Bockstein
complexes, hence remains a quasi-isomorphism modulo `p` after applying `E_p`. This is the step in
the Cartier criterion for the saturation of a Dieudonné complex (Bhatt–Lurie–Mathew, §2.4).

## Main definitions

* `CochainComplex.bockstein`: the Bockstein map `β : Hⁿ(M / p) ⟶ Hⁿ⁺¹(M / p)`.
* `CochainComplex.normalizedDecalageToCycles`: the map sending `x ∈ E_p(M)ⁿ` to the cocycle of
  `M / p` given by its reduction.
* `CochainComplex.bocksteinComplex`: the Bockstein complex `(H*(M / p), β)`.
* `CochainComplex.bocksteinComplexMap`: the cochain map of Bockstein complexes induced by a cochain
  map `M ⟶ N`.
* `CochainComplex.toBocksteinComplex`: the cochain map `E_p(M) ⟶ (H*(M / p), β)`, `x ↦ [x]`.
* `CochainComplex.quotSMulTopToBocksteinComplex`: the induced cochain map
  `E_p(M) / p ⟶ (H*(M / p), β)`.

## Main results

* `CochainComplex.bockstein_homologyπ`: if `d x = p y`, then `β [x] = [y]`.
* `CochainComplex.bockstein_comp_bockstein`: `β ∘ β = 0`.
* `CochainComplex.homologyMap_comp_bockstein`: `β` is natural in `M`.
* `CochainComplex.quasiIso_quotSMulTopToBocksteinComplex`: `E_p(M) / p ⟶ (H*(M / p), β)` is a
  quasi-isomorphism.
* `CochainComplex.quotSMulTopMap_comp_quotSMulTopToBocksteinComplex`: it is natural in `M`.
* `CochainComplex.quasiIso_quotSMulTopMap_normalizedDecalageMap`: if `φ : M ⟶ N` is a
  quasi-isomorphism modulo `p`, then so is `E_p(φ)`.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, Construction 2.4.4, Proposition 2.4.5 and Corollary 2.4.6.
-/

public section

open CategoryTheory HomologicalComplex

universe u

namespace CochainComplex

variable {M : CochainComplex AddCommGrpCat.{u} ℤ} {p : ℕ} (hM : ∀ n, IsSMulRegular (M.X n) p)

section Bockstein

variable (p) in
/-- The **Bockstein map** `β : Hⁿ(M / p) ⟶ Hⁿ⁺¹(M / p)`, the connecting map of the short exact
sequence `0 ⟶ M / p ⟶ M / p² ⟶ M / p ⟶ 0` whose maps are multiplication by `p` and the
projection. -/
noncomputable def bockstein (n : ℤ) :
    (M.quotSMulTop p).homology n ⟶ (M.quotSMulTop p).homology (n + 1) :=
  (M.quotSMulTopShortComplex_shortExact (sq p).symm hM).δ n (n + 1) rfl

/-- **The Bockstein map on classes.** If `x ∈ Mⁿ` and `y ∈ Mⁿ⁺¹` satisfy `d x = p y`, then the
Bockstein map sends the class of the reduction of `x` to the class of the reduction of `y`. -/
lemma bockstein_homologyπ {n : ℤ} (z : (M.quotSMulTop p).cycles n) (x : M.X n)
    (hx : ((M.toQuotSMulTop p).f n).hom x = ((M.quotSMulTop p).iCycles n).hom z)
    (w : (M.quotSMulTop p).cycles (n + 1)) (y : M.X (n + 1))
    (hy : ((M.toQuotSMulTop p).f (n + 1)).hom y = ((M.quotSMulTop p).iCycles (n + 1)).hom w)
    (hxy : (M.d n (n + 1)).hom x = p • y) :
    (M.bockstein p hM n).hom (((M.quotSMulTop p).homologyπ n).hom z) =
      ((M.quotSMulTop p).homologyπ (n + 1)).hom w := by
  refine (M.quotSMulTopShortComplex_shortExact (sq p).symm hM).addCommGrpCat_δ_homologyπ n (n + 1)
    rfl z (((M.toQuotSMulTop (p ^ 2)).f n).hom x) ?_ w ?_
  · -- The short complex unfolds to its components only up to definitional equality.
    exact (M.quotSMulTopProj_f_apply (sq p).symm x).trans hx
  · have h := M.quotSMulTopSMul_f_apply (sq p).symm y
    rw [hy, ← hxy] at h
    exact h.trans (quotSMulTop_d_toQuotSMulTop_f_apply x).symm

variable (p) in
/-- An element `x` of the normalized décalage `E_p(M)ⁿ` reduces to a cocycle of `M / p`, since
`d x ∈ p Mⁿ⁺¹`. -/
noncomputable def normalizedDecalageToCycles (n : ℤ) :
    (M.normalizedDecalage p hM).X n ⟶ (M.quotSMulTop p).cycles n :=
  (M.quotSMulTop p).liftCycles
    (AddCommGrpCat.ofHom (M.decalageAddSubgroup p n).subtype ≫ (M.toQuotSMulTop p).f n) (n + 1)
    (by simp) (by
      ext x
      obtain ⟨y, hy⟩ := (M.mem_decalageAddSubgroup_iff p).1 x.property
      simp [← hy])

/-- The cocycle `normalizedDecalageToCycles p hM n x` of `M / p` is the reduction of `x`. -/
@[simp]
lemma iCycles_normalizedDecalageToCycles_apply {n : ℤ} (x : (M.normalizedDecalage p hM).X n) :
    ((M.quotSMulTop p).iCycles n).hom ((M.normalizedDecalageToCycles p hM n).hom x) =
      ((M.toQuotSMulTop p).f n).hom (Subtype.val x) := by
  rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, normalizedDecalageToCycles,
    liftCycles_i, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
    AddSubgroup.coe_subtype]

/-- Every cocycle of `M / p` is the reduction of an element of `E_p(M)`. -/
lemma normalizedDecalageToCycles_surjective (n : ℤ) :
    Function.Surjective (M.normalizedDecalageToCycles p hM n).hom := by
  intro z
  obtain ⟨x, hx, t, ht⟩ := exists_toQuotSMulTop_eq_iCycles (n + 1) z
  refine ⟨⟨x, (M.mem_decalageAddSubgroup_iff p).2 ⟨t, ht⟩⟩, ?_⟩
  exact (M.quotSMulTop p).addCommGrpCat_iCycles_injective n
    ((M.iCycles_normalizedDecalageToCycles_apply hM _).trans hx)

/-- The reductions modulo `p` are killed by `p`. -/
@[simp]
lemma nsmul_normalizedDecalageToCycles_apply {n : ℤ} (x : (M.normalizedDecalage p hM).X n) :
    p • (M.normalizedDecalageToCycles p hM n).hom x = 0 :=
  (M.quotSMulTop p).addCommGrpCat_iCycles_injective n (by
    rw [map_nsmul, iCycles_normalizedDecalageToCycles_apply, smul_toQuotSMulTop_f_apply, map_zero])

/-- **The Bockstein map on `E_p(M)`.** For `x ∈ E_p(M)ⁿ`, the Bockstein map sends the class of
`x` modulo `p` to the class of `d x / p` modulo `p`. -/
lemma bockstein_homologyπ_normalizedDecalageToCycles_apply {n : ℤ}
    (x : (M.normalizedDecalage p hM).X n) :
    (M.bockstein p hM n).hom (((M.quotSMulTop p).homologyπ n).hom
        ((M.normalizedDecalageToCycles p hM n).hom x)) =
      ((M.quotSMulTop p).homologyπ (n + 1)).hom
        ((M.normalizedDecalageToCycles p hM (n + 1)).hom (decalageD hM n x)) :=
  M.bockstein_homologyπ hM _ x (M.iCycles_normalizedDecalageToCycles_apply hM x).symm _ _
    (M.iCycles_normalizedDecalageToCycles_apply hM _).symm (smul_decalageD hM n x).symm

/-- **The Bockstein map squares to zero.** If `d x = p y`, then `p d y = d d x = 0`, so `y` is a
cocycle of `M` and `β [y] = 0`. -/
@[reassoc (attr := simp)]
lemma bockstein_comp_bockstein (n : ℤ) :
    M.bockstein p hM n ≫ M.bockstein p hM (n + 1) = 0 := by
  ext c
  obtain ⟨z, rfl⟩ := (M.quotSMulTop p).addCommGrpCat_homologyπ_surjective n c
  obtain ⟨x, rfl⟩ := M.normalizedDecalageToCycles_surjective hM n z
  have h : decalageD hM (n + 1) (decalageD hM n x) = 0 :=
    DFunLike.congr_fun (decalageD_comp_decalageD hM n) x
  rw [AddCommGrpCat.comp_apply, bockstein_homologyπ_normalizedDecalageToCycles_apply,
    bockstein_homologyπ_normalizedDecalageToCycles_apply, h, map_zero, map_zero,
    AddCommGrpCat.zero_apply]

section Naturality

variable {N : CochainComplex AddCommGrpCat.{u} ℤ} (hN : ∀ n, IsSMulRegular (N.X n) p)

/-- The Bockstein map is natural in `M`. -/
@[reassoc (attr := simp)]
lemma homologyMap_comp_bockstein (φ : M ⟶ N) (n : ℤ) :
    homologyMap (quotSMulTopMap p φ) n ≫ N.bockstein p hN n =
      M.bockstein p hM n ≫ homologyMap (quotSMulTopMap p φ) (n + 1) :=
  (HomologySequence.δ_naturality (quotSMulTopShortComplexMap (sq p).symm φ)
    (M.quotSMulTopShortComplex_shortExact (sq p).symm hM)
    (N.quotSMulTopShortComplex_shortExact (sq p).symm hN) n (n + 1) rfl).symm

/-- The reduction of elements of the normalized décalage is natural in `M`. -/
@[reassoc]
lemma normalizedDecalageToCycles_comp_cyclesMap (φ : M ⟶ N) (n : ℤ) :
    M.normalizedDecalageToCycles p hM n ≫ cyclesMap (quotSMulTopMap p φ) n =
      (normalizedDecalageMap hM hN φ).f n ≫ N.normalizedDecalageToCycles p hN n := by
  ext x
  refine (N.quotSMulTop p).addCommGrpCat_iCycles_injective n ?_
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    addCommGrpCat_iCycles_cyclesMap_apply]
  rw [iCycles_normalizedDecalageToCycles_apply, iCycles_normalizedDecalageToCycles_apply,
    quotSMulTopMap_f_apply, normalizedDecalageMap_f_apply]

end Naturality

end Bockstein

section BocksteinComplex

variable (M p) in
/-- The **Bockstein complex** `(H*(M / p), β)`: the cohomology groups of `M / p`, with the
Bockstein map as differential. -/
noncomputable abbrev bocksteinComplex : CochainComplex AddCommGrpCat.{u} ℤ :=
  CochainComplex.of (fun n ↦ (M.quotSMulTop p).homology n) (M.bockstein p hM)
    (M.bockstein_comp_bockstein hM)

lemma bocksteinComplex_d (n : ℤ) :
    (M.bocksteinComplex p hM).d n (n + 1) = M.bockstein p hM n :=
  CochainComplex.of_d (fun n ↦ (M.quotSMulTop p).homology n) (M.bockstein p hM) n

variable {N : CochainComplex AddCommGrpCat.{u} ℤ} (hN : ∀ n, IsSMulRegular (N.X n) p)

/-- The cochain map `(H*(M / p), β) ⟶ (H*(N / p), β)` induced by a cochain map `φ : M ⟶ N`: in
degree `n` it is the map induced by `φ` on `Hⁿ(M / p)`. -/
noncomputable def bocksteinComplexMap (φ : M ⟶ N) :
    M.bocksteinComplex p hM ⟶ N.bocksteinComplex p hN :=
  CochainComplex.ofHom (fun n ↦ homologyMap (quotSMulTopMap p φ) n) fun n ↦ by
    rw [bocksteinComplex_d, bocksteinComplex_d, homologyMap_comp_bockstein]

@[simp]
lemma bocksteinComplexMap_f (φ : M ⟶ N) (n : ℤ) :
    (bocksteinComplexMap hM hN φ).f n = homologyMap (quotSMulTopMap p φ) n :=
  (rfl)

@[simp]
lemma bocksteinComplexMap_id : bocksteinComplexMap hM hM (𝟙 M) = 𝟙 _ := by
  ext n : 1
  simp

@[simp]
lemma bocksteinComplexMap_comp {K : CochainComplex AddCommGrpCat.{u} ℤ}
    (hK : ∀ n, IsSMulRegular (K.X n) p) (φ : M ⟶ N) (ψ : N ⟶ K) :
    bocksteinComplexMap hM hK (φ ≫ ψ) =
      bocksteinComplexMap hM hN φ ≫ bocksteinComplexMap hN hK ψ := by
  ext n : 1
  simp [homologyMap_comp]

end BocksteinComplex

section Comparison

/-- The cochain map `E_p(M) ⟶ (H*(M / p), β)` sending `x ∈ E_p(M)ⁿ` to the class of its reduction
in `Hⁿ(M / p)`. It is a cochain map because `β [x] = [d x / p]`. -/
noncomputable def toBocksteinComplex : M.normalizedDecalage p hM ⟶ M.bocksteinComplex p hM :=
  CochainComplex.ofHom
    (fun n ↦ M.normalizedDecalageToCycles p hM n ≫ (M.quotSMulTop p).homologyπ n) fun n ↦ by
      rw [bocksteinComplex_d]
      ext x
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
      rw [bockstein_homologyπ_normalizedDecalageToCycles_apply, normalizedDecalage_d_apply]

@[simp]
lemma toBocksteinComplex_f_apply {n : ℤ} (x : (M.normalizedDecalage p hM).X n) :
    ((M.toBocksteinComplex hM).f n).hom x =
      ((M.quotSMulTop p).homologyπ n).hom ((M.normalizedDecalageToCycles p hM n).hom x) :=
  (rfl)

/-- The cochain map `E_p(M) / p ⟶ (H*(M / p), β)` sending the class of `x ∈ E_p(M)ⁿ` to the class
of its reduction in `Hⁿ(M / p)`. It is a quasi-isomorphism
(`CochainComplex.quasiIso_quotSMulTopToBocksteinComplex`). -/
noncomputable def quotSMulTopToBocksteinComplex :
    (M.normalizedDecalage p hM).quotSMulTop p ⟶ M.bocksteinComplex p hM :=
  quotSMulTopDesc (M.toBocksteinComplex hM) fun n x ↦ by
    rw [toBocksteinComplex_f_apply, map_nsmul, nsmul_normalizedDecalageToCycles_apply, map_zero]

@[simp]
lemma quotSMulTopToBocksteinComplex_f_apply {n : ℤ} (x : (M.normalizedDecalage p hM).X n) :
    ((M.quotSMulTopToBocksteinComplex hM).f n).hom
        ((((M.normalizedDecalage p hM).toQuotSMulTop p).f n).hom x) =
      ((M.quotSMulTop p).homologyπ n).hom ((M.normalizedDecalageToCycles p hM n).hom x) :=
  quotSMulTopDesc_f_apply _ _ x

@[reassoc (attr := simp)]
lemma toQuotSMulTop_comp_quotSMulTopToBocksteinComplex :
    (M.normalizedDecalage p hM).toQuotSMulTop p ≫ M.quotSMulTopToBocksteinComplex hM =
      M.toBocksteinComplex hM :=
  toQuotSMulTop_comp_quotSMulTopDesc _ _

/-- The element `p • w` of `E_p(M)ⁿ`, for any `w ∈ Mⁿ`. -/
private abbrev nsmulDecalage {n : ℤ} (w : M.X n) : M.decalageAddSubgroup p n :=
  ⟨p • w, M.nsmul_mem_decalageAddSubgroup p w⟩

/-- The differential of `E_p(M)` sends `p • w` to `d w`. -/
private lemma decalageD_nsmulDecalage {n : ℤ} (w : M.X n) :
    (decalageD hM n (nsmulDecalage w) : M.X (n + 1)) = (M.d n (n + 1)).hom w :=
  (decalageD_eq_iff hM).2 (map_nsmul _ p w).symm

/-- The reduction of `p • w` is zero. -/
private lemma normalizedDecalageToCycles_nsmulDecalage {n : ℤ} (w : M.X n) :
    (M.normalizedDecalageToCycles p hM n).hom (nsmulDecalage w) = 0 :=
  (M.quotSMulTop p).addCommGrpCat_iCycles_injective n (by
    rw [iCycles_normalizedDecalageToCycles_apply, map_zero]
    exact (map_nsmul _ p w).trans (smul_toQuotSMulTop_f_apply w))

/-- `E_p(M) / p ⟶ (H*(M / p), β)` is surjective on cohomology. A cocycle of the Bockstein complex
is the class `[x]` of some `x ∈ E_p(M)ⁿ` with `β [x] = [d x / p] = 0`, so `d x / p = d w + p t`.
Then `x - p w ∈ E_p(M)ⁿ` has the same reduction and `d_E (x - p w) = p t`, where `t` is a cocycle
of `M`; so `x - p w` is a cocycle of `E_p(M) / p` lifting `[x]`. -/
private lemma surjective_homologyMap_quotSMulTopToBocksteinComplex (n : ℤ) :
    Function.Surjective (homologyMap (M.quotSMulTopToBocksteinComplex hM) n).hom := by
  set E := M.normalizedDecalage p hM
  set B := M.bocksteinComplex p hM
  intro y
  obtain ⟨z, rfl⟩ := B.addCommGrpCat_homologyπ_surjective n y
  obtain ⟨c, hc⟩ := (M.quotSMulTop p).addCommGrpCat_homologyπ_surjective n ((B.iCycles n).hom z)
  obtain ⟨x, rfl⟩ := M.normalizedDecalageToCycles_surjective hM n c
  -- `β [x] = 0`, so `d x / p` is congruent to a coboundary `d w` modulo `p`.
  have hβ : (M.bockstein p hM n).hom ((B.iCycles n).hom z) = 0 := by
    rw [← bocksteinComplex_d hM]
    exact B.addCommGrpCat_d_iCycles_apply n (n + 1) z
  rw [← hc, bockstein_homologyπ_normalizedDecalageToCycles_apply,
    addCommGrpCat_homologyπ_eq_zero_iff _ (by simp : (ComplexShape.up ℤ).prev (n + 1) = n)] at hβ
  obtain ⟨w', hw'⟩ := hβ
  obtain ⟨w, rfl⟩ := M.toQuotSMulTop_f_surjective p n w'
  rw [quotSMulTop_d_toQuotSMulTop_f_apply, iCycles_normalizedDecalageToCycles_apply, eq_comm,
    toQuotSMulTop_f_apply_eq_iff] at hw'
  obtain ⟨t, ht⟩ := hw'
  -- The cocycle `x - p w` of `E_p(M) / p`: its differential is `p t`, and `d t = 0`.
  have hx' : p • t = (decalageD hM n (x - nsmulDecalage w) : M.X (n + 1)) := by
    rw [ht, map_sub, AddSubgroup.coe_sub, decalageD_nsmulDecalage]
  have ht' : t ∈ M.decalageAddSubgroup p (n + 1) := by
    refine M.mem_decalageAddSubgroup_of_d_eq_zero p (hM (n + 1 + 1) ?_)
    beta_reduce
    rw [smul_zero, ← map_nsmul, hx', d_decalageD]
  have hcyc : ((E.quotSMulTop p).d n (n + 1)).hom
      (((E.toQuotSMulTop p).f n).hom (x - nsmulDecalage w)) = 0 := by
    rw [quotSMulTop_d_toQuotSMulTop_f_apply, toQuotSMulTop_f_apply_eq_zero_iff,
      normalizedDecalage_d_apply]
    exact ⟨⟨t, ht'⟩, Subtype.ext ((AddSubgroup.coe_nsmul _ _ _).trans hx')⟩
  obtain ⟨c', hc'⟩ := addCommGrpCat_exists_iCycles_eq _ (CochainComplex.next ℤ n) _ hcyc
  refine ⟨((E.quotSMulTop p).homologyπ n).hom c', ?_⟩
  rw [addCommGrpCat_homologyMap_homologyπ_apply]
  refine congrArg _ (B.addCommGrpCat_iCycles_injective n ?_)
  rw [addCommGrpCat_iCycles_cyclesMap_apply, hc', quotSMulTopToBocksteinComplex_f_apply, ← hc,
    map_sub, normalizedDecalageToCycles_nsmulDecalage, sub_zero]

/-- `E_p(M) / p ⟶ (H*(M / p), β)` is injective on cohomology. Let `x ∈ E_p(M)ⁿ⁺¹` represent a
cocycle of `E_p(M) / p`, so `d x / p = p t`, whose image `[x]` is a Bockstein coboundary
`β [u] = [d u / p]` with `u ∈ E_p(M)ⁿ`. Then `x = d u / p + d w + p s`, and `s ∈ E_p(M)ⁿ⁺¹`
since `p d s = d x = p² t`; so `x ≡ d_E (u + p w)` modulo `p E_p(M)`. -/
private lemma injective_homologyMap_quotSMulTopToBocksteinComplex (n : ℤ) :
    Function.Injective (homologyMap (M.quotSMulTopToBocksteinComplex hM) (n + 1)).hom := by
  set E := M.normalizedDecalage p hM
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨c, rfl⟩ := (E.quotSMulTop p).addCommGrpCat_homologyπ_surjective (n + 1) y
  obtain ⟨x, hx, t, ht⟩ := exists_toQuotSMulTop_eq_iCycles (n + 1 + 1) c
  rw [normalizedDecalage_d_apply] at ht
  -- `[x]` is the Bockstein of the class of some `u ∈ E_p(M)ⁿ`.
  rw [addCommGrpCat_homologyMap_homologyπ_apply,
    addCommGrpCat_homologyπ_eq_zero_iff _ (by simp : (ComplexShape.up ℤ).prev (n + 1) = n),
    addCommGrpCat_iCycles_cyclesMap_apply, ← hx, quotSMulTopToBocksteinComplex_f_apply] at hy
  obtain ⟨b, hb⟩ := hy
  obtain ⟨b', rfl⟩ := (M.quotSMulTop p).addCommGrpCat_homologyπ_surjective n b
  obtain ⟨u, rfl⟩ := M.normalizedDecalageToCycles_surjective hM n b'
  rw [bocksteinComplex_d, bockstein_homologyπ_normalizedDecalageToCycles_apply, ← sub_eq_zero,
    ← map_sub,
    addCommGrpCat_homologyπ_eq_zero_iff _ (by simp : (ComplexShape.up ℤ).prev (n + 1) = n)] at hb
  -- `d u / p - x` is congruent to a coboundary `d w` modulo `p`: `x = d u / p + d w + p s`.
  obtain ⟨w', hw'⟩ := hb
  obtain ⟨w, rfl⟩ := M.toQuotSMulTop_f_surjective p n w'
  rw [quotSMulTop_d_toQuotSMulTop_f_apply, map_sub ((M.quotSMulTop p).iCycles (n + 1)).hom,
    iCycles_normalizedDecalageToCycles_apply, iCycles_normalizedDecalageToCycles_apply, ← map_sub,
    eq_comm,
    toQuotSMulTop_f_apply_eq_iff] at hw'
  obtain ⟨s, hs⟩ := hw'
  -- `s ∈ E_p(M)ⁿ⁺¹`, since `p d s = - d x = - p (d x / p) = - p² t`.
  have hsE : s ∈ M.decalageAddSubgroup p (n + 1) := by
    refine (M.mem_decalageAddSubgroup_iff p).2 ⟨-Subtype.val t, hM (n + 1 + 1) ?_⟩
    beta_reduce
    rw [← map_nsmul _ p s, hs, map_sub, map_sub, d_decalageD, addCommGrpCat_d_comp_d_apply,
      ← smul_decalageD hM, ← ht, AddSubgroup.coe_nsmul]
    simp
  -- `x = d_E (u - p w) - p s`.
  refine ((E.quotSMulTop p).addCommGrpCat_homologyπ_eq_zero_iff
    (by simp : (ComplexShape.up ℤ).prev (n + 1) = n) _).2
    ⟨((E.toQuotSMulTop p).f n).hom (u - nsmulDecalage w), ?_⟩
  rw [quotSMulTop_d_toQuotSMulTop_f_apply, ← hx, toQuotSMulTop_f_apply_eq_iff,
    normalizedDecalage_d_apply]
  refine ⟨⟨s, hsE⟩, Subtype.ext ?_⟩
  rw [AddSubgroup.coe_nsmul, hs, map_sub, AddSubgroup.coe_sub, AddSubgroup.coe_sub,
    decalageD_nsmulDecalage]
  abel

/-- **The Bockstein comparison** (Bhatt–Lurie–Mathew, Proposition 2.4.5). For a cochain complex
`M` with `p`-torsion-free terms, the map `E_p(M) / p ⟶ (H*(M / p), β)` sending the class of
`x ∈ E_p(M)ⁿ` to the class of its reduction in `Hⁿ(M / p)` is a quasi-isomorphism. -/
instance quasiIso_quotSMulTopToBocksteinComplex :
    QuasiIso (M.quotSMulTopToBocksteinComplex hM) where
  quasiIsoAt n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
    exact ⟨M.injective_homologyMap_quotSMulTopToBocksteinComplex hM m,
      M.surjective_homologyMap_quotSMulTopToBocksteinComplex hM (m + 1)⟩

variable {N : CochainComplex AddCommGrpCat.{u} ℤ} (hN : ∀ n, IsSMulRegular (N.X n) p)

/-- The Bockstein comparison `E_p(M) / p ⟶ (H*(M / p), β)` is natural in `M`. -/
@[reassoc]
lemma quotSMulTopMap_comp_quotSMulTopToBocksteinComplex (φ : M ⟶ N) :
    quotSMulTopMap p (normalizedDecalageMap hM hN φ) ≫ N.quotSMulTopToBocksteinComplex hN =
      M.quotSMulTopToBocksteinComplex hM ≫ bocksteinComplexMap hM hN φ := by
  refine quotSMulTop_hom_ext ?_
  ext n x
  simp only [toQuotSMulTop_comp_quotSMulTopMap_assoc,
    toQuotSMulTop_comp_quotSMulTopToBocksteinComplex,
    toQuotSMulTop_comp_quotSMulTopToBocksteinComplex_assoc, HomologicalComplex.comp_f,
    AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, bocksteinComplexMap_f]
  rw [toBocksteinComplex_f_apply, toBocksteinComplex_f_apply,
    addCommGrpCat_homologyMap_homologyπ_apply]
  exact congrArg _ (ConcreteCategory.congr_hom
    (normalizedDecalageToCycles_comp_cyclesMap hM hN φ n) x).symm

/-- A cochain map `φ : M ⟶ N` that induces an isomorphism `Hⁿ(M / p) ≅ Hⁿ(N / p)` in every degree
induces an isomorphism of Bockstein complexes. -/
instance isIso_bocksteinComplexMap (φ : M ⟶ N) [QuasiIso (quotSMulTopMap p φ)] :
    IsIso (bocksteinComplexMap hM hN φ) := by
  have (n : ℤ) : IsIso ((bocksteinComplexMap hM hN φ).f n) := by
    rw [bocksteinComplexMap_f, ← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **The normalized décalage preserves quasi-isomorphisms modulo `p`** (Bhatt–Lurie–Mathew,
Corollary 2.4.6). If a cochain map `φ : M ⟶ N` between complexes with `p`-torsion-free terms
induces a quasi-isomorphism `M / p ⟶ N / p`, then `E_p(φ)` induces a quasi-isomorphism
`E_p(M) / p ⟶ E_p(N) / p`. -/
instance quasiIso_quotSMulTopMap_normalizedDecalageMap (φ : M ⟶ N)
    [QuasiIso (quotSMulTopMap p φ)] :
    QuasiIso (quotSMulTopMap p (normalizedDecalageMap hM hN φ)) := by
  rw [← quasiIso_iff_comp_right _ (N.quotSMulTopToBocksteinComplex hN),
    quotSMulTopMap_comp_quotSMulTopToBocksteinComplex]
  infer_instance

end Comparison

end CochainComplex
