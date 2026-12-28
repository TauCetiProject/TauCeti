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

/-- For fixed `r`, the tower `s ↦ A^s / Im^r A^s` is pro-zero: the composite transition
`A^{s+r} ⟶ A^s` factors through `Im^r A^s`. -/
private lemma isProZero_cokernel_flip (r : ℕ) :
    ((cokernel (imageBitowerι A)).flip.obj (op r)).IsProZero := by
  refine (isProZero_iff_forall_exists_le _).2 fun s ↦ ⟨s + r, Nat.le_add_right s r, ?_⟩
  have := (levelSequence_shortExact A (op (s + r))).epi_g
  rw [flip_obj_map, ← cancel_epi (((cokernel.π (imageBitowerι A)).app (op (s + r))).app (op r)),
    comp_zero, ← NatTrans.comp_app, ← NatTrans.naturality]
  -- The transition `A^{s+r} ⟶ A^s` is `i^r`, which factors through `Im^r A^s`, and the inclusion of
  -- `Im^r A^s` is killed by the projection to the cokernel.
  have h := congr_app (congr_app (cokernel.condition (imageBitowerι A)) (op s)) (op r)
  rw [NatTrans.comp_app, NatTrans.comp_app, zero_app, zero_app] at h
  rw [imageBitowerι_app, imageTowerι_app] at h
  rw [NatTrans.comp_app, Functor.comp_map, Functor.const_map_app]
  -- This transition is `i^r`, whose image is `Im^r A^s`.
  rw [← imageSubobject_arrow_comp (A.map (homOfLE (Nat.le_add_right s r)).op), Category.assoc]
  -- The source of the projection is `Im^r A^s` only after unfolding `imageBitower`, so `rw [h]`
  -- fails on a motive that is not type correct; `h` is applied as a term instead.
  exact (congrArg _ h).trans comp_zero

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

/-! ### Boardman's sequence -/

variable [HasCountableProducts C] [CountableAB4Star C]

/-- The second map `lim¹_s A^s ⟶ lim_s RQ^s` of Boardman's double-tower sequence. Let `K^s` be the
kernel of the connecting morphism `lim_r A^s / Im^r A^s ⟶ RQ^s`: the map is
`lim¹_s A^s ⟶ lim¹_s K^s`, induced by `A^s ⟶ K^s`, followed by the inverse of the connecting
isomorphism `lim_s RQ^s ≅ lim¹_s K^s` of the short exact sequence of towers
`0 ⟶ K ⟶ (s ↦ lim_r A^s / Im^r A^s) ⟶ RQ ⟶ 0`. -/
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

end CategoryTheory.Functor
