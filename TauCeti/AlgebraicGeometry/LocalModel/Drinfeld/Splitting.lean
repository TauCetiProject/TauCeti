/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CyclicAlgebra.Splitting
public import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.AlgebraicGeometry.LocalModel.Naive.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.LiftEquiv
import TauCeti.RingTheory.Grassmannian.Isotypic

/-!
# The Drinfeld local model splits into the Iwahori local model of `GL_n`

Let `O' / O` be a finite étale torsor under a cyclic group of order `n` with generator `g`, and let
`D` be the order `O' ⊕ O' Π ⊕ ⋯ ⊕ O' Π ^ (n - 1)` with `Π c = g(c) Π` and `Π ^ n = π`. This file
proves that the base change to `O'` of the Drinfeld local model of `D`
(`TauCeti.AlgebraicGeometry.drinfeldDatum`) is the incidence scheme
`TauCeti.AlgebraicGeometry.standardChainScheme` of the complete periodic lattice chain in `O' ^ n`,
in quotient rank one: the Iwahori local model of `GL_n` for the cocharacter `(1, 0, …, 0)`.

For an `O'`-algebra `A` the coordinates `TauCeti.CyclicAlgebraPresentation.splitCoords` decompose
`A ⊗[O] D` into `n` copies of `A ^ n`, one for each embedding `gⁱ` of `O'`. A submodule stable
under `O'` is a family of submodules `P i` of `A ^ n`, and the determinant condition says that each
quotient by `P i` has rank one. This is the rank condition for the Drinfeld rank function,
read after the étale base change to `O'`. Stability under `Π` is the compatibility of the family
with the transitions of the chain.

The rank condition is not a consequence of the total rank `n` as soon as `n ≥ 3`. Over a field in
which `π = 0`, the stable families include one with quotients of ranks `0, 2, 1` for `n = 3`. The
ranks are locally constant, and they are all equal to `1` where `π` is invertible. So for `n = 3`,
if `O` is a discrete valuation ring with uniformizer `π`, the scheme without the condition is not
flat.

## Main definitions

* `TauCeti.AlgebraicGeometry.drinfeldSplittingHom`: the projection from the incidence scheme of the
  complete chain over `O'` to the Drinfeld local model over `O`.

## Main results

* `TauCeti.AlgebraicGeometry.isPoint_drinfeldDatum_iff_exists`: the points of the Drinfeld datum
  over an `O'`-algebra are the families of points of quotient rank one compatible with the
  transitions of the complete chain.
* `TauCeti.AlgebraicGeometry.isPullback_drinfeldSplittingHom`: the incidence scheme of the complete
  chain over `O'` is the base change of the Drinfeld local model.
* `TauCeti.AlgebraicGeometry.cancelBaseChange_mem_homEquiv_iff_of_comp_drinfeldSplittingHom`:
  the projection on points.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definition 3.3 and §5 of [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), §21.7.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian MvPolynomial
open scoped Module.Grassmannian Matrix.Module

namespace TauCeti.AlgebraicGeometry

variable {O O' D : Type u} [CommRing O] [CommRing O'] [Algebra O O'] [Ring D] [Algebra O D]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G O'] [SMulCommClass G O O']
  [Algebra.IsFiniteEtaleTorsor G O O'] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  {π : O} {n : ℕ} [NeZero n] (hn : orderOf g = n)
  (h : CyclicAlgebraPresentation (MulSemiringAction.toAlgHom O O' g) π n D)
  {κ : Type*} [Fintype κ] (b : κ → O')

/-- The splitting coordinates, as coordinates for the calculus of isotypic points: the algebra
`O' ⊗[O] O' ≃ ∏ i, O'` is a product of `n` matrix algebras of size one. -/
private noncomputable def splitCoords : O' ⊗[O] D ≃ₗ[O'] (Fin n → Fin 1 → Fin n → O') :=
  (h.splitCoords hg hn).trans
    (LinearEquiv.piCongrRight fun _ ↦ (LinearEquiv.funUnique (Fin 1) O' (Fin n → O')).symm)

private theorem splitCoords_apply (x : O' ⊗[O] D) (i : Fin n) (a : Fin 1) :
    splitCoords hg hn h x i a = h.splitCoords hg hn x i := by
  simp [splitCoords]

/-- The action of the coefficients on the summands of the splitting. -/
private def splitAct (g : G) (n : ℕ) (k : κ) (i : Fin n) : Matrix (Fin 1) (Fin 1) O' :=
  Matrix.of fun _ _ ↦ g ^ (i : ℕ) • b k

omit [Fintype κ] in
private theorem splitCoords_mulLeft_ι (k : κ) (x : O' ⊗[O] D) :
    splitCoords hg hn h ((LinearMap.mulLeft O (h.ι (b k))).baseChange O' x) =
      splitAct b g n k • splitCoords hg hn h x := by
  ext i a l
  simp [splitCoords_apply, h.splitCoords_mulLeft_ι hg hn, splitAct]

private theorem splitCoords_mulLeft_gen (x : O' ⊗[O] D) (i : Fin n) (a : Fin 1) :
    splitCoords hg hn h ((LinearMap.mulLeft O h.gen).baseChange O' x) i a =
      standardChainTransition O' (algebraMap O O' π) id i
        (splitCoords hg hn h x (finRotate n i) a) := by
  ext k
  rw [splitCoords_apply, h.splitCoords_mulLeft_gen hg hn, standardChainTransition_apply,
    splitCoords_apply, finRotate_apply]
  split_ifs with hk <;> simp [hk]

include hg hn in
omit [Fintype κ] [NeZero n] in
/-- The families `(b_k)` generating `O'` generate the split algebra. -/
private theorem span_range_splitAct {b : κ → O'} (hb : Submodule.span O (Set.range b) = ⊤) :
    Submodule.span O' (Set.range (splitAct b g n)) = ⊤ := by
  have : NeZero n := ⟨hn ▸ (orderOf_pos g).ne'⟩
  let e : O' ⊗[O] O' ≃ₗ[O'] (∀ _ : Fin n, Matrix (Fin 1) (Fin 1) O') :=
    (Algebra.IsFiniteEtaleTorsor.cyclicGaloisMap O O' hg hn).toLinearEquiv.trans
      (LinearEquiv.piCongrRight fun _ ↦ Matrix.uniqueLinearEquiv.symm)
  have he : Set.range (splitAct b g n) = e '' (TensorProduct.mk O O' O' 1 '' Set.range b) := by
    rw [← Set.range_comp, ← Set.range_comp]
    refine congrArg _ (funext fun k ↦ funext fun i ↦ ?_)
    ext a c
    simp [e, splitAct]
  rw [he, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, ← Submodule.baseChange_span, hb,
    Submodule.baseChange_top, Submodule.map_top, LinearEquiv.range]

include hg hn in
omit [NeZero n] in
/-- The norm form of `O'` splits over `O'` as the product of the conjugate linear forms. -/
private theorem map_detPoly_eq [Module.Finite O O'] [Module.Projective O O'] :
    MvPolynomial.map (algebraMap O O') (drinfeldDatum h b).detPoly =
      ∏ i, (∑ k, (X k : MvPolynomial κ O') • (splitAct b g n k i).map C).det ^ 1 := by
  have : NeZero n := ⟨hn ▸ (orderOf_pos g).ne'⟩
  let e : O' ⊗[O] O' ≃ₗ[O'] (∀ _ : Fin n, Fin 1 → O') :=
    (Algebra.IsFiniteEtaleTorsor.cyclicGaloisMap O O' hg hn).toLinearEquiv.trans
      (LinearEquiv.piCongrRight fun _ ↦ (LinearEquiv.funUnique (Fin 1) O' O').symm)
  have h1 := LinearMap.projectiveDetPoly_lsmul_pi_matrix (A := O') (Q := fun _ : Fin n ↦ O')
    (d := fun _ ↦ 1) (splitAct b g n) fun _ p ↦ by
      have := p.nontrivial
      simp
  rw [Algebra.algebraMap_self, MvPolynomial.map_id] at h1
  rw [← h1]
  refine (LinearMap.projectiveDetPoly_baseChange O' _).symm.trans
    (LinearMap.projectiveDetPoly_congr e fun k x ↦ ?_)
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c d =>
    ext i a
    simp [e, splitAct, smul_mul', mul_left_comm, Matrix.Module.smul_apply]

section Points

variable {b} (hb : Submodule.span O (Set.range b) = ⊤)
  {A : Type u} [CommRing A] [Algebra O' A]

omit [NeZero n] in
private theorem rank_eq : n = ∑ _ : Fin n, Fintype.card (Fin 1) * 1 := by simp

private theorem isotypicCoords_mulLeft_gen (x : A ⊗[O'] (O' ⊗[O] D)) (i : Fin n) (a : Fin 1) :
    isotypicCoords (splitCoords hg hn h) A
        (((LinearMap.mulLeft O h.gen).baseChange O').baseChange A x) i a =
      (standardChainTransition O' (algebraMap O O' π) id i).baseChange A
        (isotypicCoords (splitCoords hg hn h) A x (finRotate n i) a) := by
  induction x with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul c x => simp [splitCoords_mulLeft_gen]

/-- Stability under `Π` is the compatibility with the transitions of the chain. -/
private theorem map_gen_isotypicPoint_le_iff (P : Fin n → G(1, A ⊗[O'] (Fin n → O'); A)) :
    (isotypicPoint (splitCoords hg hn h) rank_eq P).toSubmodule.map
        (((LinearMap.mulLeft O h.gen).baseChange O').baseChange A) ≤
      (isotypicPoint (splitCoords hg hn h) rank_eq P).toSubmodule ↔
    ∀ i, (P (finRotate n i)).toSubmodule.map
      ((standardChainTransition O' (algebraMap O O' π) id i).baseChange A) ≤
        (P i).toSubmodule := by
  simp only [Submodule.map_le_iff_le_comap]
  refine ⟨fun H i y hy ↦ ?_, fun H x hx ↦ ?_⟩
  · -- lift a vector of the summand `i + 1` to the whole module
    let z : Fin n → Fin 1 → A ⊗[O'] (Fin n → O') := Pi.single (finRotate n i) fun _ ↦ y
    have hz : (isotypicCoords (splitCoords hg hn h) A).symm z ∈
        (isotypicPoint (splitCoords hg hn h) rank_eq P).toSubmodule := by
      rw [mem_isotypicPoint_iff, LinearEquiv.apply_symm_apply]
      intro j a
      rcases eq_or_ne j (finRotate n i) with rfl | hj
      · simpa only [z, Pi.single_eq_same] using hy
      · simp only [z, Pi.single_eq_of_ne hj, Pi.zero_apply, zero_mem]
    have h' := (mem_isotypicPoint_iff rank_eq).1 (H hz) i 0
    rw [isotypicCoords_mulLeft_gen, LinearEquiv.apply_symm_apply] at h'
    simpa [z] using h'
  · rw [mem_isotypicPoint_iff] at hx
    rw [Submodule.mem_comap, mem_isotypicPoint_iff]
    intro i a
    rw [isotypicCoords_mulLeft_gen]
    exact H i (hx _ a)

variable [Module.Finite O O'] [Module.Projective O O']

include hb in
/-- The points of the split Drinfeld datum are the isotypic points of the points of the chain. -/
private theorem isPoint_iff (N : Fin 1 → G(n, A ⊗[O'] (O' ⊗[O] D); A)) :
    ((drinfeldDatum h b).baseChange O').IsPoint N ↔
      ∃ P : Fin n → G(1, A ⊗[O'] (Fin n → O'); A),
        (∀ i, (P (finRotate n i)).toSubmodule.map
          ((standardChainTransition O' (algebraMap O O' π) id i).baseChange A) ≤
            (P i).toSubmodule) ∧
        isotypicPoint (splitCoords hg hn h) rank_eq P = N 0 := by
  have key := exists_isotypicPoint_eq_iff (A := A) (d := fun _ ↦ 1) (rank_eq (n := n))
    (splitCoords_mulLeft_ι hg hn h b) (span_range_splitAct hg hn hb) (N 0)
  rw [← map_detPoly_eq hg hn h b] at key
  constructor
  · intro H
    obtain ⟨P, hP⟩ := key.2 ⟨H.mem_invtSubmodule 0, H.quotientDetPoly_eq 0⟩
    refine ⟨P, (map_gen_isotypicPoint_le_iff hg hn h P).1 ?_, hP⟩
    rw [hP]
    exact H.map_trans_le ()
  · rintro ⟨P, hP, hN⟩
    obtain ⟨hstab, hdet⟩ := key.1 ⟨P, hN⟩
    refine ⟨fun _ ↦ ?_, fun i ↦ ?_, fun a ↦ a.elim, fun i ↦ ?_⟩
    · have := (map_gen_isotypicPoint_le_iff hg hn h P).2 hP
      rwa [hN] at this
    · rw [Subsingleton.elim i 0]
      exact hstab
    · obtain rfl := Subsingleton.elim i 0
      exact hdet

omit [Module.Finite O O'] [Module.Projective O O'] in
/-- Membership in the image of an isotypic point in `A ⊗[O] D`, in the splitting coordinates. -/
private theorem cancelBaseChange_mem_baseChangeEquiv_iff [Algebra O A] [IsScalarTower O O' A]
    (P : Fin n → G(1, A ⊗[O'] (Fin n → O'); A)) (v : A ⊗[O'] (O' ⊗[O] D)) :
    AlgebraTensorModule.cancelBaseChange O O' A A D v ∈
        (baseChangeEquiv O' (isotypicPoint (splitCoords hg hn h) rank_eq P)).toSubmodule ↔
      ∀ i, (LinearMap.proj i ∘ₗ (h.splitCoords hg hn).toLinearMap).baseChange A v ∈
        (P i).toSubmodule := by
  have hv (i : Fin n) (a : Fin 1) : isotypicCoords (splitCoords hg hn h) A v i a =
      (LinearMap.proj i ∘ₗ (h.splitCoords hg hn).toLinearMap).baseChange A v := by
    induction v with
    | add v w hv hw => simp only [map_add, Pi.add_apply, hv, hw]
    | tmul c w => simp [splitCoords_apply]
  rw [toSubmodule_baseChangeEquiv, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    mem_isotypicPoint_iff]
  simp only [hv, forall_const]

include hb in
/-- **The rank condition over the coefficients.** Let `A` be an `O'`-algebra. A submodule `N` of
`A ⊗[O] D` satisfies the conditions of the Drinfeld datum exactly when, in the splitting coordinates
`TauCeti.CyclicAlgebraPresentation.splitCoords`, it is the direct sum over the embeddings `gⁱ` of
`O'` of submodules `P i` of `A ⊗[O'] O' ^ n` with quotients of rank one, compatible with the
transitions of the complete periodic lattice chain. -/
theorem isPoint_drinfeldDatum_iff_exists [Algebra O A] [IsScalarTower O O' A]
    (N : Fin 1 → G(n, A ⊗[O] D; A)) :
    (drinfeldDatum h b).IsPoint N ↔
      ∃ P : Fin n → G(1, A ⊗[O'] (Fin n → O'); A),
        (∀ i, (P (finRotate n i)).toSubmodule.map
          ((standardChainTransition O' (algebraMap O O' π) id i).baseChange A) ≤
            (P i).toSubmodule) ∧
        ∀ v, AlgebraTensorModule.cancelBaseChange O O' A A D v ∈ (N 0).toSubmodule ↔
          ∀ i, (LinearMap.proj i ∘ₗ (h.splitCoords hg hn).toLinearMap).baseChange A v ∈
            (P i).toSubmodule := by
  obtain ⟨N', rfl⟩ : ∃ N' : Fin 1 → G(n, A ⊗[O'] (O' ⊗[O] D); A),
      N = fun i ↦ baseChangeEquiv O' (N' i) :=
    ⟨fun i ↦ (baseChangeEquiv O').symm (N i), by simp⟩
  rw [← (drinfeldDatum h b).isPoint_baseChange_iff O', isPoint_iff hg hn h hb]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  simp only [← cancelBaseChange_mem_baseChangeEquiv_iff hg hn h]
  refine ⟨fun hP v ↦ by rw [hP], fun hP ↦ (baseChangeEquiv O').injective (Module.Grassmannian.ext
    (Submodule.ext fun w ↦ ?_))⟩
  obtain ⟨v, rfl⟩ := (AlgebraTensorModule.cancelBaseChange O O' A A D).surjective w
  exact (hP v).symm

/-- The points of the complete chain over an `O'`-algebra are the points of the Drinfeld datum. -/
private noncomputable def pointsEquiv :
    {P : ∀ _ : Fin n, G(1, A ⊗[O'] (Fin n → O'); A) //
      ∀ i, (P (finRotate n i)).toSubmodule.map
        ((standardChainTransition O' (algebraMap O O' π) id i).baseChange A) ≤
          (P (id i)).toSubmodule} ≃
      {N : Fin 1 → G(n, A ⊗[O'] (O' ⊗[O] D); A) // ((drinfeldDatum h b).baseChange O').IsPoint N} :=
  .ofBijective (fun P ↦ ⟨fun _ ↦ isotypicPoint (splitCoords hg hn h) rank_eq P.val,
    (isPoint_iff hg hn h hb _).2 ⟨P.val, P.property, rfl⟩⟩)
    ⟨fun P P' hP ↦ Subtype.ext
      (isotypicPoint_injective _ (congrFun (congrArg Subtype.val hP) 0)), fun ⟨N, hN⟩ ↦ by
      obtain ⟨P, hP, hPN⟩ := (isPoint_iff hg hn h hb N).1 hN
      exact ⟨⟨P, hP⟩, Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hPN)⟩⟩

private theorem pointsEquiv_apply_val (P : {P : ∀ _ : Fin n, G(1, A ⊗[O'] (Fin n → O'); A) //
      ∀ i, (P (finRotate n i)).toSubmodule.map
        ((standardChainTransition O' (algebraMap O O' π) id i).baseChange A) ≤
          (P (id i)).toSubmodule}) (i : Fin 1) :
    (pointsEquiv hg hn h hb P).val i =
      isotypicPoint (splitCoords hg hn h) rank_eq P.val := rfl

/-- The points of the complete chain are the points of the split Drinfeld model. -/
private noncomputable def schemePointsEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O' A))) ⟶
        standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)) ≃
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O' A))) ⟶
        ((drinfeldDatum h b).baseChange O').scheme) :=
  transitionSchemeHomEquiv.trans ((pointsEquiv hg hn h hb).trans
    (NaiveModelDatum.homEquiv (D := (drinfeldDatum h b).baseChange O')).symm)

@[reassoc]
private theorem schemePointsEquiv_left_schemeπ
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O' A))) ⟶
        standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)) (i : Fin 1) :
    (schemePointsEquiv hg hn h hb x).left ≫ ((drinfeldDatum h b).baseChange O').schemeπ i =
      toSchemeHom
        (isotypicPoint (splitCoords hg hn h) rank_eq (transitionSchemeHomEquiv x).val) := by
  simp only [schemePointsEquiv, Equiv.trans_apply, NaiveModelDatum.homEquiv_symm_apply_schemeπ,
    pointsEquiv_apply_val]

/-- The points of the complete chain classify those of the split Drinfeld model. -/
private noncomputable def affineLiftEquiv :
    AffineLiftEquiv (standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n))
      ((drinfeldDatum h b).baseChange O').scheme.hom (𝟙 _) where
  equiv B _ _ := (schemePointsEquiv hg hn h hb).trans
    { toFun x := ⟨x.left, (Over.w x).trans (Category.comp_id _).symm⟩
      invFun x := Over.homMk x.val (x.property.trans (Category.comp_id _))
      left_inv x := by simp only [Over.homMk_eta]
      right_inv x := by simp only [Over.homMk_left] }
  naturality B C _ _ _ _ φ x y hxy := by
    refine NaiveModelDatum.hom_ext ?_ fun i ↦ ?_
    · simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Category.assoc, Over.w, Over.mk_hom]
      exact (Spec.map_algHom_comp_map_algebraMap φ).symm
    · simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Category.assoc,
        schemePointsEquiv_left_schemeπ]
      rw [← toSchemeHom_map]
      congr 1
      refine Eq.trans ?_ (map_isotypicPoint (e := splitCoords hg hn h) rank_eq φ _).symm
      exact congrArg _ (funext fun i ↦ transitionSchemeHomEquiv_apply_of_comp φ x y hxy i)

end Points

section Splitting

variable [Module.Finite O O'] [Module.Projective O O'] {b}
  (hb : Submodule.span O (Set.range b) = ⊤)

/-- **The splitting of the Drinfeld local model.** The projection to the Drinfeld local model over
`O` from the incidence scheme of the complete periodic lattice chain in `O' ^ n`, in quotient rank
one. On points it is described by
`TauCeti.AlgebraicGeometry.cancelBaseChange_mem_homEquiv_iff_of_comp_drinfeldSplittingHom`. -/
noncomputable def drinfeldSplittingHom :
    (standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)).left ⟶
      (drinfeldDatum h b).scheme.left :=
  (affineLiftEquiv hg hn h hb).lift ≫ (drinfeldDatum h b).baseChangeHom O'

/-- **The Drinfeld local model becomes the Iwahori local model of `GL_n` over `O'`.** The incidence
scheme of the complete periodic lattice chain in `O' ^ n`, in quotient rank one, is the base change
of the Drinfeld local model along `Spec O' ⟶ Spec O`. -/
theorem isPullback_drinfeldSplittingHom :
    IsPullback (drinfeldSplittingHom hg hn h hb)
      (standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)).hom
      (drinfeldDatum h b).scheme.hom (Spec.algebraMap O O') := by
  rw [drinfeldSplittingHom]
  simpa using (affineLiftEquiv hg hn h hb).isPullback_lift.paste_horiz
    ((drinfeldDatum h b).isPullback_baseChangeHom O')

/-- **The splitting on points.** Let `x` be a point of the incidence scheme of the complete chain
with values in an `O'`-algebra `A`, given by the submodules `P i` of `A ⊗[O'] O' ^ n`. The submodule
of `A ⊗[O] D` classified by its projection to the Drinfeld local model consists of the vectors
whose `i`th splitting coordinate lies in `P i` for every `i`. -/
theorem cancelBaseChange_mem_homEquiv_iff_of_comp_drinfeldSplittingHom {A : Type u}
    [CommRing A] [Algebra O A] [Algebra O' A] [IsScalarTower O O' A]
    {x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O' A))) ⟶
      standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)}
    {y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ (drinfeldDatum h b).scheme}
    (hxy : x.left ≫ drinfeldSplittingHom hg hn h hb = y.left) (v : A ⊗[O'] (O' ⊗[O] D)) :
    AlgebraTensorModule.cancelBaseChange O O' A A D v ∈
        ((NaiveModelDatum.homEquiv y).val 0).toSubmodule ↔
      ∀ i, (LinearMap.proj i ∘ₗ (h.splitCoords hg hn).toLinearMap).baseChange A v ∈
        ((transitionSchemeHomEquiv x).val i).toSubmodule := by
  have key : (NaiveModelDatum.homEquiv y).val 0 = baseChangeEquiv O'
      (isotypicPoint (splitCoords hg hn h) rank_eq (transitionSchemeHomEquiv x).val) := by
    apply toSchemeHom_injective
    rw [NaiveModelDatum.toSchemeHom_homEquiv_apply, ← hxy, drinfeldSplittingHom, Category.assoc,
      Category.assoc, NaiveModelDatum.baseChangeHom_schemeπ, AffineLiftEquiv.comp_lift_assoc]
    simp only [affineLiftEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [schemePointsEquiv_left_schemeπ_assoc, toSchemeHom_comp_baseChangeHom]
  rw [key, cancelBaseChange_mem_baseChangeEquiv_iff]

end Splitting

end TauCeti.AlgebraicGeometry
