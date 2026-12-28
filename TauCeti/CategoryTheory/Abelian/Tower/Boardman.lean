/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Tower.ImageTower
public import TauCeti.CategoryTheory.Abelian.Tower.SixTerm
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Boardman's double-tower sequence

Let `A : ℕᵒᵖ ⥤ C` be a tower `A⁰ ← A¹ ← ⋯` in an abelian category with countable products in which
countable products are exact (`CountableAB4Star`). With `Im^r A^s` the image of
`i^r : A^{s+r} ⟶ A^s`, Boardman's towers are `Q^s = lim_r Im^r A^s` and `RQ^s = lim¹_r Im^r A^s`
(`CategoryTheory.Functor.boardmanQ`, `CategoryTheory.Functor.boardmanRQ`). We prove that the
sequence
`0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0`
is short exact (`CategoryTheory.Functor.boardmanShortComplex_shortExact`), its first map induced by
the inclusions `Q^s ⟶ A^s` (`CategoryTheory.Functor.boardmanQι`).

## The argument

For each `s`, the six-term sequence of the short exact sequence of towers
`0 ⟶ (r ↦ Im^r A^s) ⟶ (r ↦ A^s) ⟶ (r ↦ A^s / Im^r A^s) ⟶ 0`, whose middle tower is constant, is
the exact sequence `0 ⟶ Q^s ⟶ A^s ⟶ Â^s ⟶ RQ^s ⟶ 0` with `Â^s = lim_r A^s / Im^r A^s`. Its maps
are natural in `s`, by the naturality of the connecting morphism
(`CategoryTheory.ShortComplex.ShortExact.towerLimδ_naturality`), so with `K = ker(Â ⟶ RQ)` it gives
short exact sequences of towers `0 ⟶ Q ⟶ A ⟶ K ⟶ 0` and `0 ⟶ K ⟶ Â ⟶ RQ ⟶ 0`.

For fixed `r`, the tower `s ↦ A^s / Im^r A^s` is pro-zero: `A^{s+r} ⟶ A^s` lands in `Im^r A^s`.
Hence the tower `s ↦ Â^s` has invertible product–difference map
(`CategoryTheory.Functor.isIso_towerDifference_comp_towerLimFunctor`), so `lim_s Â^s` and
`lim¹_s Â^s` vanish. The six-term sequence of `0 ⟶ K ⟶ Â ⟶ RQ ⟶ 0` then gives `lim_s K^s = 0` and
an isomorphism `lim_s RQ^s ≅ lim¹_s K^s`, and that of `0 ⟶ Q ⟶ A ⟶ K ⟶ 0` gives the short exact
sequence `0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim¹_s K^s ⟶ 0`. The second map of Boardman's sequence is
`lim¹_s A^s ⟶ lim¹_s K^s` followed by the inverse of that isomorphism. Only the exactness of
countable products is used.

On representatives, the second map sends the class of `(a_t)_t ∈ ∏_t A^t` to the element of
`lim_s RQ^s` whose component at `s` is minus the class of `(i^r a_{s+r})_r ∈ ∏_r Im^r A^s`
(`CategoryTheory.Functor.π_towerLimOneToTowerLimBoardmanRQ_ι_π`). The proof lifts the class to
`lim_s Â^s` through the partial sums `∑_{k < r} i^k a_{s+k}`.

## References

* J. M. Boardman, *Conditionally convergent spectral sequences*, Contemp. Math. 239 (1999), 3.4(b).
* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), the sequence (3.1).
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open Limits Opposite

variable {C : Type*} [Category* C] [Abelian C] (A : ℕᵒᵖ ⥤ C)

section Bitower

/-- The inclusions of the image towers into the constant towers `r ↦ A^s`. -/
private def imageBitowerι : A.imageBitower ⟶ A ⋙ Functor.const ℕᵒᵖ :=
  NatTrans.ofOpSequence (fun s ↦ A.imageTowerι s) fun s ↦ by
    rw [imageBitower_map_succ]
    exact A.imageTowerMap_comp_imageTowerι s

/-- The components of `imageBitowerι` are the inclusions `imageTowerι`. -/
@[simp]
private lemma imageBitowerι_app (s : ℕ) : (imageBitowerι A).app (op s) = A.imageTowerι s :=
  NatTrans.ofOpSequence_app _ _ _

private instance : Mono (imageBitowerι A) :=
  have (s : ℕᵒᵖ) : Mono ((imageBitowerι A).app s) := by
    rw [← op_unop s, imageBitowerι_app]
    exact A.mono_imageTowerι s.unop
  NatTrans.mono_of_mono_app _

/-- The short exact sequence of towers of towers
`0 ⟶ (r ↦ Im^r A^s) ⟶ (r ↦ A^s) ⟶ (r ↦ A^s / Im^r A^s) ⟶ 0`. -/
private abbrev bitowerSequence : ShortComplex (ℕᵒᵖ ⥤ ℕᵒᵖ ⥤ C) :=
  ShortComplex.cokernelSequence (imageBitowerι A)

private lemma bitowerSequence_shortExact : (bitowerSequence A).ShortExact :=
  TauCeti.cokernelSequence_shortExact _

/-- The short exact sequence of towers `0 ⟶ (r ↦ Im^r A^s) ⟶ (r ↦ A^s) ⟶ (r ↦ A^s / Im^r A^s) ⟶ 0`
at the index `s`. -/
private abbrev levelSequence (s : ℕᵒᵖ) : ShortComplex (ℕᵒᵖ ⥤ C) :=
  (bitowerSequence A).map ((evaluation ℕᵒᵖ (ℕᵒᵖ ⥤ C)).obj s)

private lemma levelSequence_shortExact (s : ℕᵒᵖ) : (levelSequence A s).ShortExact :=
  (bitowerSequence_shortExact A).map_of_exact _

/-- The composite transition `i^r : A^{s+r} ⟶ A^s` is killed by the projection
`A^s ⟶ A^s / Im^r A^s`: it factors through `Im^r A^s`. -/
private lemma towerIter_comp_cokernel_π_app_app (s r : ℕ) :
    A.towerIter s r ≫ ((cokernel.π (imageBitowerι A)).app (op s)).app (op r) = 0 := by
  have h := congr_app (congr_app (cokernel.condition (imageBitowerι A)) (op s)) (op r)
  rw [NatTrans.comp_app, NatTrans.comp_app, zero_app, zero_app] at h
  rw [imageBitowerι_app, imageTowerι_app] at h
  rw [← imageSubobject_arrow_comp (A.towerIter s r), Category.assoc]
  -- The source of the projection is `Im^r A^s` only after unfolding `imageBitower`, so `rw [h]`
  -- fails on a motive that is not type correct; `h` is applied as a term instead.
  exact (congrArg _ h).trans comp_zero

/-- The projections `A^s ⟶ A^s / Im^r A^s` are compatible with the transitions of
`r ↦ A^s / Im^r A^s`. -/
@[reassoc]
private lemma cokernel_π_app_app_comp_map (s r : ℕ) :
    ((cokernel.π (imageBitowerι A)).app (op s)).app (op (r + 1)) ≫
      ((cokernel (imageBitowerι A)).obj (op s)).map (homOfLE (Nat.le_add_right r 1)).op =
    ((cokernel.π (imageBitowerι A)).app (op s)).app (op r) :=
  -- The transition of the constant tower `r ↦ A^s` is the identity only after unfolding
  -- `Functor.const`, so `Category.id_comp` is applied as a term.
  (((cokernel.π (imageBitowerι A)).app (op s)).naturality _).symm.trans (Category.id_comp _)

/-- For fixed `r`, the tower `s ↦ A^s / Im^r A^s` is pro-zero: the composite transition
`A^{s+r} ⟶ A^s` factors through `Im^r A^s`. -/
private lemma isProZero_cokernel_flip (r : ℕ) :
    ((cokernel (imageBitowerι A)).flip.obj (op r)).IsProZero := by
  refine (isProZero_iff_forall_exists_le _).2 fun s ↦ ⟨s + r, Nat.le_add_right s r, ?_⟩
  have := (levelSequence_shortExact A (op (s + r))).epi_g
  rw [flip_obj_map, ← cancel_epi (((cokernel.π (imageBitowerι A)).app (op (s + r))).app (op r)),
    comp_zero, ← NatTrans.comp_app, ← NatTrans.naturality, NatTrans.comp_app, Functor.comp_map,
    Functor.const_map_app]
  -- This transition is `i^r`, whose image is `Im^r A^s`.
  exact A.towerIter_comp_cokernel_π_app_app s r

end Bitower

section Comparison

variable [HasCountableProducts C]

/-- The morphism of towers `Q ⟶ (s ↦ lim_r A^s)` induced by the inclusions of the image towers. -/
private abbrev boardmanQLimι : A.boardmanQ ⟶ (A ⋙ Functor.const ℕᵒᵖ) ⋙ towerLimFunctor C :=
  whiskerRight (imageBitowerι A) (towerLimFunctor C)

/-- The tower `s ↦ lim_r A^s` of limits of constant towers is isomorphic to `A`. -/
private def constTowerLimIso : (A ⋙ Functor.const ℕᵒᵖ) ⋙ towerLimFunctor C ≅ A :=
  Functor.associator _ _ _ ≪≫ isoWhiskerLeft A (constCompTowerLimFunctorIso C) ≪≫ A.rightUnitor

/-- The inclusion `Q ⟶ A` is `lim_r` of the inclusions of the image towers, followed by the
isomorphism `lim_r A^s ≅ A^s`. -/
private lemma boardmanQLimι_comp_constTowerLimIso_hom :
    boardmanQLimι A ≫ (constTowerLimIso A).hom = A.boardmanQι := by
  ext ⟨s⟩
  simp [constTowerLimIso]

end Comparison

section Sequences

variable [HasCountableProducts C] [CountableAB4Star C]

/-- The tower `s ↦ Â^s = lim_r A^s / Im^r A^s`. -/
private abbrev completionTower : ℕᵒᵖ ⥤ C :=
  cokernel (imageBitowerι A) ⋙ towerLimFunctor C

omit [CountableAB4Star C] in
/-- The tower `s ↦ Â^s` has invertible product–difference map. -/
private lemma isIso_towerDifference_completionTower :
    IsIso (completionTower A).towerDifference :=
  isIso_towerDifference_comp_towerLimFunctor fun r ↦
    (isProZero_cokernel_flip A r).isIso_towerDifference

/-- The connecting morphisms `Â^s ⟶ RQ^s`, as a morphism of towers. -/
private def completionTowerδ : completionTower A ⟶ A.boardmanRQ where
  app s := (levelSequence_shortExact A s).towerLimδ
  naturality s s' f :=
    ((levelSequence_shortExact A s).towerLimδ_naturality (levelSequence_shortExact A s')
      ((bitowerSequence A).mapNatTrans ((evaluation ℕᵒᵖ (ℕᵒᵖ ⥤ C)).map f))).symm

private instance : Epi (completionTowerδ A) :=
  have (s : ℕᵒᵖ) : Epi ((completionTowerδ A).app s) :=
    (levelSequence_shortExact A s).towerLimδ_towerLimOneMap_exact.epi_f
      ((isZero_towerLimOne_const _).eq_of_tgt _ _)
  NatTrans.epi_of_epi_app _

/-- The exact sequence of towers `Q ⟶ A ⟶ Â`, with `A` written as `s ↦ lim_r A^s`. -/
private abbrev limSequence : ShortComplex (ℕᵒᵖ ⥤ C) :=
  ShortComplex.mk (boardmanQLimι A)
    (whiskerRight (cokernel.π (imageBitowerι A)) (towerLimFunctor C))
    (by ext s; exact (levelSequence A s).towerLim.zero)

/-- The exact sequence of towers `A ⟶ Â ⟶ RQ`. -/
private abbrev completionSequence : ShortComplex (ℕᵒᵖ ⥤ C) :=
  ShortComplex.mk (whiskerRight (cokernel.π (imageBitowerι A)) (towerLimFunctor C))
    (completionTowerδ A) (by ext s; exact (levelSequence_shortExact A s).towerLimMap_comp_towerLimδ)

private lemma completionSequence_exact : (completionSequence A).Exact :=
  ShortComplex.exact_of_forall_evaluation _ fun s ↦
    (levelSequence_shortExact A s).towerLimMap_towerLimδ_exact

/-- The towers `K^s`, the kernel of `Â ⟶ RQ`. -/
private abbrev kernelTower : ℕᵒᵖ ⥤ C := Limits.kernel (completionTowerδ A)

/-- The short exact sequence of towers `0 ⟶ Q ⟶ A ⟶ K ⟶ 0`, with `A` written as `s ↦ lim_r A^s`. -/
private abbrev firstSequence : ShortComplex (ℕᵒᵖ ⥤ C) :=
  ShortComplex.mk (boardmanQLimι A)
    (kernel.lift _ _ (completionSequence A).zero) (by
      refine (cancel_mono (kernel.ι (completionTowerδ A))).1 ?_
      rw [Category.assoc, kernel.lift_ι, zero_comp]
      exact (limSequence A).zero)

private lemma firstSequence_shortExact : (firstSequence A).ShortExact := by
  have : Mono (firstSequence A).f :=
    have (s : ℕᵒᵖ) : Mono ((firstSequence A).f.app s) :=
      (levelSequence_shortExact A s).mono_towerLimMap
    NatTrans.mono_of_mono_app _
  have : Epi (firstSequence A).g := (completionSequence_exact A).epi_kernelLift
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    ({ τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι (completionTowerδ A) } :
      firstSequence A ⟶ limSequence A)).2 ?_
  exact ShortComplex.exact_of_forall_evaluation _ fun s ↦
    (levelSequence_shortExact A s).towerLim_exact

/-- The short exact sequence of towers `0 ⟶ K ⟶ Â ⟶ RQ ⟶ 0`. -/
private lemma kernelSequence_shortExact :
    (ShortComplex.kernelSequence (completionTowerδ A)).ShortExact :=
  TauCeti.kernelSequence_shortExact _

private lemma isZero_towerLim_kernelTower : IsZero (kernelTower A).towerLim := by
  have := isIso_towerDifference_completionTower A
  have := (kernelSequence_shortExact A).mono_towerLimMap
  exact IsZero.of_mono (towerLimMap (kernel.ι (completionTowerδ A)))
    (isZero_kernel_of_mono (completionTower A).towerDifference)

private lemma isIso_kernelSequence_towerLimδ : IsIso (kernelSequence_shortExact A).towerLimδ := by
  have := isIso_towerDifference_completionTower A
  have h₁ : IsZero (completionTower A).towerLim := isZero_kernel_of_mono _
  have h₂ : IsZero (completionTower A).towerLimOne := isZero_cokernel_of_epi _
  have := (kernelSequence_shortExact A).towerLimMap_towerLimδ_exact.mono_g (h₁.eq_of_src _ _)
  have := (kernelSequence_shortExact A).towerLimδ_towerLimOneMap_exact.epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The connecting isomorphism `lim_s RQ^s ≅ lim¹_s K^s` of `0 ⟶ K ⟶ Â ⟶ RQ ⟶ 0`. -/
private def kernelTowerConnectingIso : A.boardmanRQ.towerLim ≅ (kernelTower A).towerLimOne :=
  @asIso _ _ _ _ _ (isIso_kernelSequence_towerLimδ A)

end Sequences

/-! ### Partial sums -/

section PartialSum

variable [HasCountableProducts C]

/-- The partial sums `∑_{k < r} i^k a_{s+k}` of a family `(a_t)_t ∈ ∏_t A^t`. -/
private def partialSum (s r : ℕ) : (∏ᶜ fun t : ℕ ↦ A.obj (op t)) ⟶ A.obj (op s) :=
  ∑ k ∈ Finset.range r, Pi.π _ (s + k) ≫ A.towerIter s k

private lemma partialSum_succ (s r : ℕ) :
    partialSum A s (r + 1) = partialSum A s r + Pi.π _ (s + r) ≫ A.towerIter s r := by
  rw [partialSum, partialSum, Finset.sum_range_succ]

private lemma partialSum_sub_partialSum_comp (s r : ℕ) :
    partialSum A s r - partialSum A (s + 1) r ≫ A.map (homOfLE (Nat.le_succ s)).op =
      Pi.π _ s - Pi.π _ (s + r) ≫ A.towerIter s r := by
  have h : partialSum A (s + 1) r ≫ A.map (homOfLE (Nat.le_succ s)).op =
      ∑ k ∈ Finset.range r, Pi.π _ (s + (k + 1)) ≫ A.towerIter s (k + 1) := by
    rw [partialSum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Category.assoc, map_homOfLE_op_comp_map_homOfLE_op]
    exact A.π_comp_map_homOfLE_op_congr (by lia) _ _
  have h₀ : Pi.π (fun t : ℕ ↦ A.obj (op t)) (s + 0) ≫ A.towerIter s 0 = Pi.π _ s := by
    refine (A.π_comp_map_homOfLE_op_congr (Nat.add_zero s) (Nat.le_add_right s 0) le_rfl).trans ?_
    simp
  have h' := Finset.sum_range_succ' (fun k ↦ Pi.π (fun t : ℕ ↦ A.obj (op t)) (s + k) ≫
    A.towerIter s k) r
  rw [h₀] at h'
  have h'' : ∑ k ∈ Finset.range r, Pi.π (fun t : ℕ ↦ A.obj (op t)) (s + (k + 1)) ≫
      A.towerIter s (k + 1) = partialSum A s (r + 1) - Pi.π _ s :=
    eq_sub_of_add_eq h'.symm
  rw [h, h'', partialSum_succ]
  abel

end PartialSum

/-! ### Boardman's sequence -/

variable [HasCountableProducts C] [CountableAB4Star C]

/-- The second map `lim¹_s A^s ⟶ lim_s RQ^s` of Boardman's double-tower sequence. Let `K^s` be the
kernel of the connecting morphism `lim_r A^s / Im^r A^s ⟶ RQ^s`: the map is
`lim¹_s A^s ⟶ lim¹_s K^s`, induced by `A^s ⟶ K^s`, followed by the inverse of the connecting
isomorphism `lim_s RQ^s ≅ lim¹_s K^s` of the short exact sequence of towers
`0 ⟶ K ⟶ (s ↦ lim_r A^s / Im^r A^s) ⟶ RQ ⟶ 0`. It is computed on representatives by
`CategoryTheory.Functor.π_towerLimOneToTowerLimBoardmanRQ_ι_π`. -/
def towerLimOneToTowerLimBoardmanRQ : A.towerLimOne ⟶ A.boardmanRQ.towerLim :=
  towerLimOneMap ((constTowerLimIso A).inv ≫ (firstSequence A).g) ≫
    (kernelTowerConnectingIso A).inv

private lemma boardmanQι_comp_constTowerLimIso_inv :
    A.boardmanQι ≫ (constTowerLimIso A).inv = (firstSequence A).f := by
  rw [← boardmanQLimι_comp_constTowerLimIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

@[reassoc (attr := simp)]
theorem towerLimOneMap_boardmanQι_comp_towerLimOneToTowerLimBoardmanRQ :
    towerLimOneMap A.boardmanQι ≫ A.towerLimOneToTowerLimBoardmanRQ = 0 := by
  rw [towerLimOneToTowerLimBoardmanRQ, ← Category.assoc, towerLimOneMap_comp_eq_zero, zero_comp]
  rw [← Category.assoc, boardmanQι_comp_constTowerLimIso_inv, (firstSequence A).zero]

/-- **Boardman's double-tower sequence** `lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s`, for
`Q^s = lim_r Im^r A^s` and `RQ^s = lim¹_r Im^r A^s`. The first map is induced by the inclusion
`Q ⟶ A` (`CategoryTheory.Functor.boardmanQι`), the second is
`CategoryTheory.Functor.towerLimOneToTowerLimBoardmanRQ`. -/
@[expose, simps]
def boardmanShortComplex : ShortComplex C :=
  ShortComplex.mk (towerLimOneMap A.boardmanQι) A.towerLimOneToTowerLimBoardmanRQ
    (towerLimOneMap_boardmanQι_comp_towerLimOneToTowerLimBoardmanRQ A)

/-- **Boardman's double-tower sequence** (Boardman, Contemp. Math. 239 (1999), 3.4(b)): the
sequence `0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0` is short exact. -/
theorem boardmanShortComplex_shortExact : (boardmanShortComplex A).ShortExact := by
  have hS := firstSequence_shortExact A
  have : Mono (firstSequence A).towerLimOne.f :=
    hS.mono_towerLimOneMap_of_isZero_towerLim (isZero_towerLim_kernelTower A)
  have : Epi (firstSequence A).towerLimOne.g := hS.epi_towerLimOneMap
  have hS' : (firstSequence A).towerLimOne.ShortExact :=
    ShortComplex.ShortExact.mk' hS.towerLimOne_exact inferInstance inferInstance
  refine ShortComplex.shortExact_of_iso (S₁ := (firstSequence A).towerLimOne)
    (ShortComplex.isoMk (Iso.refl _) (towerLimOneMapIso (constTowerLimIso A))
      (kernelTowerConnectingIso A).symm ?_ ?_) hS'
  -- In both squares the objects of `firstSequence A` and of `boardmanShortComplex A` agree only
  -- after unfolding `boardmanQ`, so `rw` with `Category.id_comp` or `towerLimOneMap_comp` fails on
  -- goals that are ill-typed at reducible transparency; the steps are composed as terms instead.
  · rw [Iso.refl_hom, ShortComplex.towerLimOne_f, towerLimOneMapIso_hom, boardmanShortComplex_f]
    exact (Category.id_comp _).trans ((congrArg towerLimOneMap
      (boardmanQLimι_comp_constTowerLimIso_hom A)).symm.trans (towerLimOneMap_comp _ _))
  · rw [ShortComplex.towerLimOne_g, towerLimOneMapIso_hom, Iso.symm_hom, boardmanShortComplex_g,
      towerLimOneToTowerLimBoardmanRQ]
    exact (towerLimOneMap_comp_assoc _ _ _).symm.trans
      (congrArg (towerLimOneMap · ≫ _) (Iso.hom_inv_id_assoc _ _))

/-! ### The second map on representatives -/

section Representatives

/-- The element `(∑_{k < r} i^k a_{s+k} mod Im^r A^s)_r` of `Â^s = lim_r A^s / Im^r A^s`. -/
private def partialSumLift (s : ℕ) :
    (∏ᶜ fun t : ℕ ↦ A.obj (op t)) ⟶ (completionTower A).obj (op s) :=
  kernel.lift _ (Pi.lift fun r ↦ partialSum A s r ≫
      ((cokernel.π (imageBitowerι A)).app (op s)).app (op r)) <| by
    refine (comp_towerDifference_eq_zero_iff _ _).2 fun r ↦ ?_
    -- The transitions of `r ↦ A^s / Im^r A^s` are induced by the identity of `A^s`, and the
    -- partial sums at `r + 1` and `r` differ by `i^r a_{s+r}`, which lies in `Im^r A^s`.
    rw [Pi.lift_comp_π_assoc, Pi.lift_comp_π, Category.assoc, cokernel_π_app_app_comp_map,
      partialSum_succ, Preadditive.add_comp, Category.assoc, towerIter_comp_cokernel_π_app_app,
      comp_zero, add_zero]

/-- The family `(i^r a_{s+r})_r ∈ ∏_r Im^r A^s`, with `Im^r A^s` written as the first term of
`levelSequence`. -/
private def imageFamily (s : ℕ) :
    (∏ᶜ fun t : ℕ ↦ A.obj (op t)) ⟶ ∏ᶜ fun r : ℕ ↦ (levelSequence A (op s)).X₁.obj (op r) :=
  Pi.lift fun r ↦ Pi.π _ (s + r) ≫ factorThruImageSubobject (A.towerIter s r)

/-- The partial sums, as a family in `∏_r A^s`, written as the middle term of `levelSequence`. -/
private def partialSumFamily (s : ℕ) :
    (∏ᶜ fun t : ℕ ↦ A.obj (op t)) ⟶ ∏ᶜ fun r : ℕ ↦ (levelSequence A (op s)).X₂.obj (op r) :=
  Pi.lift fun r ↦ partialSum A s r

/-- The connecting morphism `Â^s ⟶ RQ^s` sends `partialSumLift` to minus the class of
`imageFamily`. -/
private lemma partialSumLift_comp_completionTowerδ_app (s : ℕ) :
    partialSumLift A s ≫ (completionTowerδ A).app (op s) =
      -(imageFamily A s ≫ cokernel.π (levelSequence A (op s)).X₁.towerDifference) := by
  refine ((levelSequence_shortExact A (op s)).towerLimδ_eq (partialSumLift A s)
    (partialSumFamily A s) (-imageFamily A s) ?_ ?_).trans (Preadditive.neg_comp _ _)
  -- The objects of `levelSequence A (op s)` are the image tower, the constant tower on `A^s` and
  -- the quotient tower only after unfolding `levelSequence`, so `rw` fails on these goals, and the
  -- steps are composed as terms; the components of its maps are `(Im^r A^s).arrow` and the
  -- projections `A^s ⟶ A^s / Im^r A^s`, and the transitions of the constant tower are identities.
  · refine Pi.hom_ext _ _ fun r ↦ ?_
    have hL : (partialSumFamily A s ≫
        Limits.Pi.map fun n ↦ (levelSequence A (op s)).g.app (op n)) ≫ Pi.π _ r =
          partialSum A s r ≫ (levelSequence A (op s)).g.app (op r) := by
      rw [Category.assoc, Limits.Pi.map_π]
      exact Pi.lift_comp_π_assoc _ r _
    have hR : (partialSumLift A s ≫
        kernel.ι ((cokernel (imageBitowerι A)).obj (op s)).towerDifference) ≫ Pi.π _ r =
          partialSum A s r ≫ ((cokernel.π (imageBitowerι A)).app (op s)).app (op r) := by
      rw [partialSumLift, kernel.lift_ι, Pi.lift_comp_π]
    exact hL.trans hR.symm
  · refine Pi.hom_ext _ _ fun r ↦ ?_
    have e₁ : partialSum A s r - partialSum A s (r + 1) = -(Pi.π _ (s + r) ≫ A.towerIter s r) := by
      rw [partialSum_succ]
      abel
    have e₂ : (Pi.π (fun t : ℕ ↦ A.obj (op t)) (s + r) ≫
        factorThruImageSubobject (A.towerIter s r)) ≫ (A.towerImage s r).arrow =
          Pi.π _ (s + r) ≫ A.towerIter s r := by
      rw [Category.assoc, imageSubobject_arrow_comp]
    have hL : ((-imageFamily A s) ≫
        Limits.Pi.map fun n ↦ (levelSequence A (op s)).f.app (op n)) ≫ Pi.π _ r =
          -(Pi.π _ (s + r) ≫ A.towerIter s r) := by
      have hf : (levelSequence A (op s)).f.app (op r) = (A.towerImage s r).arrow :=
        (NatTrans.congr_app (imageBitowerι_app A s) (op r)).trans (A.imageTowerι_app s (op r))
      rw [Category.assoc, Limits.Pi.map_π, hf]
      exact (Preadditive.neg_comp _ _).trans
        (congrArg Neg.neg ((Pi.lift_comp_π_assoc _ r _).trans e₂))
    have hR : (partialSumFamily A s ≫ (levelSequence A (op s)).X₂.towerDifference) ≫ Pi.π _ r =
        partialSum A s r - partialSum A s (r + 1) := by
      rw [Category.assoc, towerDifference_π, Preadditive.comp_sub]
      exact congrArg₂ (· - ·) (Pi.lift_comp_π _ r)
        ((Pi.lift_comp_π_assoc _ (r + 1) _).trans (Category.comp_id _))
    exact hL.trans (e₁.symm.trans hR.symm)

omit [CountableAB4Star C] in
@[reassoc]
private lemma partialSumLift_ι_π (s r : ℕ) :
    partialSumLift A s ≫ kernel.ι ((cokernel (imageBitowerι A)).obj (op s)).towerDifference ≫
      Pi.π _ r = partialSum A s r ≫ ((cokernel.π (imageBitowerι A)).app (op s)).app (op r) := by
  rw [partialSumLift, kernel.lift_ι_assoc, Pi.lift_comp_π]

/-- The morphism `A ⟶ Â` induced by the projections `A^s ⟶ A^s / Im^r A^s`. -/
private abbrev completionι : A ⟶ completionTower A :=
  (constTowerLimIso A).inv ≫ whiskerRight (cokernel.π (imageBitowerι A)) (towerLimFunctor C)

omit [CountableAB4Star C] in
private lemma completionι_app_ι_π (s r : ℕ) :
    (completionι A).app (op s) ≫
      kernel.ι ((cokernel (imageBitowerι A)).obj (op s)).towerDifference ≫ Pi.π _ r =
        ((cokernel.π (imageBitowerι A)).app (op s)).app (op r) := by
  simpa [constTowerLimIso] using towerLimConstIso_inv_ι_π (A.obj (op s)) r =≫
    ((cokernel.π (imageBitowerι A)).app (op s)).app (op r)

omit [CountableAB4Star C] in
/-- The partial sums lift `A ⟶ Â` through the product–difference map of `Â`. -/
private lemma partialSumLifts_comp_towerDifference :
    (Pi.lift fun s ↦ partialSumLift A s) ≫ (completionTower A).towerDifference =
      Limits.Pi.map fun s ↦ (completionι A).app (op s) := by
  refine Pi.hom_ext _ _ fun s ↦ (cancel_mono
    (kernel.ι ((cokernel (imageBitowerι A)).obj (op s)).towerDifference)).1
    (Pi.hom_ext _ _ fun r ↦ ?_)
  have hn : ((cokernel.π (imageBitowerι A)).app (op (s + 1))).app (op r) ≫
      ((cokernel (imageBitowerι A)).map (homOfLE (Nat.le_add_right s 1)).op).app (op r) =
        A.map (homOfLE (Nat.le_add_right s 1)).op ≫
          ((cokernel.π (imageBitowerι A)).app (op s)).app (op r) :=
    (NatTrans.congr_app ((cokernel.π (imageBitowerι A)).naturality _) (op r)).symm
  have hd : ((Pi.lift fun s ↦ partialSumLift A s) ≫ (completionTower A).towerDifference) ≫
      Pi.π _ s = partialSumLift A s -
        partialSumLift A (s + 1) ≫ (completionTower A).map (homOfLE (Nat.le_add_right s 1)).op := by
    rw [Category.assoc, towerDifference_π, Preadditive.comp_sub, Pi.lift_comp_π,
      Pi.lift_comp_π_assoc]
  have hm : (completionTower A).map (homOfLE (Nat.le_add_right s 1)).op ≫
      kernel.ι ((cokernel (imageBitowerι A)).obj (op s)).towerDifference ≫ Pi.π _ r =
        kernel.ι ((cokernel (imageBitowerι A)).obj (op (s + 1))).towerDifference ≫ Pi.π _ r ≫
          ((cokernel (imageBitowerι A)).map (homOfLE (Nat.le_add_right s 1)).op).app (op r) :=
    towerLimMap_ι_π _ r
  rw [Category.assoc, hd, Preadditive.sub_comp, Category.assoc, hm,
    partialSumLift_ι_π, partialSumLift_ι_π_assoc, hn, ← Category.assoc, ← Preadditive.sub_comp,
    partialSum_sub_partialSum_comp, Preadditive.sub_comp, Category.assoc,
    towerIter_comp_cokernel_π_app_app, comp_zero, sub_zero, Limits.Pi.map_π, Category.assoc,
    Category.assoc, completionι_app_ι_π]

/-- The element of `lim_s RQ^s` whose component at `s` is the image of `partialSumLift A s` under
the connecting morphism `Â^s ⟶ RQ^s`. -/
private def boardmanRQLift : (∏ᶜ fun t : ℕ ↦ A.obj (op t)) ⟶ A.boardmanRQ.towerLim :=
  kernel.lift _ (Pi.lift fun s ↦ partialSumLift A s ≫ (completionTowerδ A).app (op s)) <| by
    have h : (Pi.lift fun s ↦ partialSumLift A s ≫ (completionTowerδ A).app (op s)) =
        (Pi.lift fun s ↦ partialSumLift A s) ≫
          Limits.Pi.map fun s ↦ (completionTowerδ A).app (op s) :=
      Pi.hom_ext _ _ fun s ↦ by
        rw [Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc]
    have hz : completionι A ≫ completionTowerδ A = 0 := by
      rw [Category.assoc, (completionSequence A).zero, comp_zero]
    rw [h, Category.assoc, ← towerDifference_naturality, ← Category.assoc,
      partialSumLifts_comp_towerDifference, Limits.Pi.map_comp_map]
    refine Pi.hom_ext _ _ fun s ↦ ?_
    rw [Limits.Pi.map_π, ← NatTrans.comp_app, hz, zero_app, comp_zero, zero_comp]

/-- The connecting morphism `lim_s RQ^s ⟶ lim¹_s K^s` sends `boardmanRQLift` to the class of the
image of `(a_t)_t` in `∏_s K^s`. -/
private lemma boardmanRQLift_comp_towerLimδ :
    boardmanRQLift A ≫ (kernelSequence_shortExact A).towerLimδ =
      Limits.Pi.map (fun s ↦ ((constTowerLimIso A).inv ≫ (firstSequence A).g).app (op s)) ≫
        cokernel.π (kernelTower A).towerDifference := by
  refine (kernelSequence_shortExact A).towerLimδ_eq _ (Pi.lift fun s ↦ partialSumLift A s) _ ?_ ?_
  · refine Pi.hom_ext _ _ fun s ↦ ?_
    have hL : ((Pi.lift fun s ↦ partialSumLift A s) ≫
        Limits.Pi.map fun s ↦ (completionTowerδ A).app (op s)) ≫ Pi.π _ s =
          partialSumLift A s ≫ (completionTowerδ A).app (op s) := by
      rw [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc]
    have hR : (boardmanRQLift A ≫ kernel.ι A.boardmanRQ.towerDifference) ≫ Pi.π _ s =
        partialSumLift A s ≫ (completionTowerδ A).app (op s) := by
      rw [boardmanRQLift, kernel.lift_ι, Pi.lift_comp_π]
    -- The second map of `ShortComplex.kernelSequence` is `completionTowerδ A` by definition.
    exact hL.trans hR.symm
  · have hψ : ((constTowerLimIso A).inv ≫ (firstSequence A).g) ≫
        kernel.ι (completionTowerδ A) = completionι A := by
      rw [Category.assoc, kernel.lift_ι]
    have hL : (Limits.Pi.map fun s ↦ ((constTowerLimIso A).inv ≫ (firstSequence A).g).app (op s)) ≫
        (Limits.Pi.map fun s ↦ (kernel.ι (completionTowerδ A)).app (op s)) =
          Limits.Pi.map fun s ↦ (completionι A).app (op s) := by
      rw [Limits.Pi.map_comp_map]
      simp only [← NatTrans.comp_app, hψ]
    -- The first map of `ShortComplex.kernelSequence` is `kernel.ι` by definition.
    exact hL.trans (partialSumLifts_comp_towerDifference A).symm

private lemma kernelTowerConnectingIso_hom :
    (kernelTowerConnectingIso A).hom = (kernelSequence_shortExact A).towerLimδ :=
  @asIso_hom _ _ _ _ _ (isIso_kernelSequence_towerLimδ A)

end Representatives

/-- **The second map of Boardman's sequence on representatives.** The class in `lim¹_s A^s` of a
family `(a_t)_t ∈ ∏_t A^t` is sent to the element of `lim_s RQ^s` whose component in
`RQ^s = lim¹_r Im^r A^s` is minus the class of `(i^r a_{s+r})_r ∈ ∏_r Im^r A^s`. -/
theorem π_towerLimOneToTowerLimBoardmanRQ_ι_π (s : ℕ) :
    cokernel.π A.towerDifference ≫ A.towerLimOneToTowerLimBoardmanRQ ≫
        kernel.ι A.boardmanRQ.towerDifference ≫ Pi.π _ s =
      -(Pi.lift (f := fun r ↦ (A.imageTower s).obj (op r))
          (fun r ↦ Pi.π _ (s + r) ≫ factorThruImageSubobject (A.towerIter s r)) ≫
        cokernel.π (A.imageTower s).towerDifference) := by
  have h : cokernel.π A.towerDifference ≫ A.towerLimOneToTowerLimBoardmanRQ = boardmanRQLift A := by
    rw [towerLimOneToTowerLimBoardmanRQ, ← Category.assoc, π_towerLimOneMap,
      ← boardmanRQLift_comp_towerLimδ, ← kernelTowerConnectingIso_hom]
    -- The terms of `ShortComplex.kernelSequence` are `kernelTower A` and `A.boardmanRQ` only after
    -- unfolding it, so `rw` with `Category.assoc` fails here; the step is composed as a term.
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (kernelTowerConnectingIso A).hom_inv_id).trans (Category.comp_id _))
  rw [← Category.assoc, h, boardmanRQLift, kernel.lift_ι_assoc, Pi.lift_comp_π,
    partialSumLift_comp_completionTowerδ_app]
  -- `imageFamily A s` is this family, and the first term of `levelSequence A (op s)` is the image
  -- tower at `s` by definition.
  rfl

end CategoryTheory.Functor
