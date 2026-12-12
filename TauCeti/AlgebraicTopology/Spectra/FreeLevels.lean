/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.Free
public import TauCeti.CategoryTheory.Limits.Shapes.Products
import all TauCeti.AlgebraicTopology.Spectra.Free

/-!
# Wedges in levels of Day products and free spectra

In a convolution `X ⊗ Gₙ K`, a generator in level `m` selects `n` ordered coordinates of
`Fin m`. Its complement is the shuffle block belonging to `X`. Thus the level is a wedge
of `X_(m-n) ∧ K` indexed by injections `Fin n ↪ Fin m`.

For the free spectrum on an `n`-sphere, the map to the sphere spectrum which extends the
identification of the generator with `Sⁿ` identifies each summand with `Sᵐ`. In these
coordinates the map is the fold, and permutations act both on the injections and on the
sphere coordinates. The same argument for the Day square of a strong monoidal symmetric
sequence uses subsets in place of injections.

## Main statements

* `SymmetricSequence.tensorFreeLevelIso` computes all levels of `X ⊗ Gₙ K`.
* `SymmetricSequence.daySquareLevelIso` identifies the shuffle summands of the Day square.
  For the sphere at level two, the empty set and the full set give one summand each, and
  the two singletons give the two summands of bidegree `(1,1)`.
* `SymmetricSpectrum.freeSphereLevelIso` computes `Fₙ Sⁿ` equivariantly.
  At `n = 1`, `SymmetricSpectrum.freeCircleLevelIso` gives a wedge of `m` copies of `Sᵐ`.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Sections 2.1–2.2 and Example 3.1.10.
-/

public section

universe u

open CategoryTheory MonoidalCategory Limits
open scoped DayFunctor

namespace CategoryTheory.Limits.Cofan.IsColimit

variable {C : Type*} [Category* C] {I J : Type*} {A : I → C} {c : Cofan A}
  (hc : IsColimit c) {Y : C} (p : c.pt ⟶ Y) (h : ∀ i, IsIso (c.inj i ≫ p))
  (e : J ≃ I)
  [HasCoproduct (fun _ : J ↦ Y)]

/-- If `p` identifies each summand with `Y`, the coproduct is a coproduct of copies of `Y`.
The equivalence `e` permits reindexing at the same time. -/
noncomputable def foldIso : (∐ fun _ : J ↦ Y) ≅ c.pt :=
  letI : ∀ i, IsIso (c.inj i ≫ p) := h
  (coproductIsCoproduct _).coconePointUniqueUpToIso
    (Cofan.isColimitOfEquiv c hc e fun j ↦ (asIso (c.inj (e j) ≫ p)).symm)

/-- The normalized summand first inverts its identification with `Y` and then includes
the original summand. -/
lemma ι_foldIso_hom (j : J) :
    Sigma.ι (fun _ : J ↦ Y) j ≫ (foldIso hc p h e).hom =
      @inv _ _ _ _ _ (h (e j)) ≫ c.inj (e j) := by
  let : ∀ i, IsIso (c.inj i ≫ p) := h
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _)
    (Cofan.isColimitOfEquiv c hc e fun k ↦ (asIso (c.inj (e k) ≫ p)).symm) (Discrete.mk j)

/-- In the coordinates given by `foldIso`, the map identifying each summand with `Y` is the
fold map. -/
@[reassoc (attr := simp)]
lemma ι_foldIso_hom_comp (j : J) :
    Sigma.ι (fun _ : J ↦ Y) j ≫ (foldIso hc p h e).hom ≫ p = 𝟙 Y := by
  let : ∀ i, IsIso (c.inj i ≫ p) := h
  rw [← Category.assoc, ι_foldIso_hom, Category.assoc, IsIso.inv_hom_id]

/-- The original coproduct injection factors through the corresponding copy of `Y`
by its identification with that copy. -/
@[reassoc]
lemma inj_comp_foldIso (i : I) :
    c.inj i ≫ p ≫ Sigma.ι (fun _ : J ↦ Y) (e.symm i) ≫ (foldIso hc p h e).hom = c.inj i := by
  obtain ⟨j, rfl⟩ := e.surjective i
  have := h (e j)
  rw [Equiv.symm_apply_apply, ← Category.assoc _ p, ι_foldIso_hom, IsIso.hom_inv_id_assoc]

/-- A commuting square respecting a pair of summands acts between the corresponding
normalized copies by the map of targets. -/
lemma ι_foldIso_hom_naturality {I' J' : Type*} {A' : I' → C} {c' : Cofan A'}
    (hc' : IsColimit c') {Y' : C} (p' : c'.pt ⟶ Y') (h' : ∀ i, IsIso (c'.inj i ≫ p'))
    (e' : J' ≃ I') [HasCoproduct (fun _ : J' ↦ Y')]
    {i : I} {i' : I'} {f : c.pt ⟶ c'.pt} {g : Y ⟶ Y'} (w : f ≫ p' = p ≫ g)
    {t : A i ⟶ A' i'} (ht : c.inj i ≫ f = t ≫ c'.inj i') :
    Sigma.ι (fun _ : J ↦ Y) (e.symm i) ≫ (foldIso hc p h e).hom ≫ f =
      g ≫ Sigma.ι (fun _ : J' ↦ Y') (e'.symm i') ≫ (foldIso hc' p' h' e').hom := by
  have := h i
  apply (cancel_epi (c.inj i ≫ p)).1
  rw [Category.assoc, inj_comp_foldIso_assoc, Category.assoc, ← reassoc_of% w,
    reassoc_of% ht, inj_comp_foldIso, ht]

end CategoryTheory.Limits.Cofan.IsColimit

namespace TauCeti

namespace FiniteBijection

/-- A choice of shuffle block and a bijection from the generator coordinates to its complement
give an injection into the output coordinates. -/
def complementEmbedding {n m : ℕ} (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) :
    Fin n ↪ Fin m :=
  σ.toEquiv.toEmbedding.trans (Sᶜ.orderEmbOfFin rfl).toEmbedding

/-- The selected coordinates are exactly the complement of the shuffle block. -/
@[simp]
lemma map_complementEmbedding {n m : ℕ} (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) :
    Finset.univ.map (complementEmbedding S σ) = Sᶜ := by
  ext i
  rw [Finset.mem_map]
  refine ⟨fun ⟨j, _, hj⟩ ↦ hj ▸ Sᶜ.orderEmbOfFin_mem rfl (σ.toEquiv j), fun hi ↦ ?_⟩
  let e := Sᶜ.orderIsoOfFin rfl
  refine ⟨σ.toEquiv.symm (e.symm ⟨i, hi⟩), Finset.mem_univ _, ?_⟩
  change (e (σ.toEquiv (σ.toEquiv.symm (e.symm ⟨i, hi⟩)))).val = i
  rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]

/-- An injection selects the generator coordinates of a free summand. Its complement gives the
shuffle block occupied by the left symmetric sequence. -/
noncomputable def complementEmbeddingEquiv (n m : ℕ) :
    (Σ S : Finset (Fin m), mk n ⟶ mk Sᶜ.card) ≃ (Fin n ↪ Fin m) :=
  Equiv.ofBijective (fun p ↦ complementEmbedding p.fst p.snd) (by
    constructor
    · rintro ⟨S, σ⟩ ⟨T, τ⟩ h
      change complementEmbedding S σ = complementEmbedding T τ at h
      have hs := congrArg (Finset.univ.map ·) h
      rw [map_complementEmbedding, map_complementEmbedding] at hs
      have : S = T := compl_injective hs
      subst T
      congr 1
      exact hom_ext fun i ↦ (Sᶜ.orderEmbOfFin rfl).injective (DFunLike.congr_fun h i)
    · intro f
      let S := (Finset.univ.map f)ᶜ
      have hs : Sᶜ = Finset.univ.map f := compl_compl _
      have hmem (i : Fin n) : f i ∈ Sᶜ := by
        rw [hs]
        exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
      let u : Fin n → ↥Sᶜ := fun i ↦ ⟨f i, hmem i⟩
      have hu : Function.Bijective u := by
        refine ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), ?_⟩
        rintro ⟨j, hj⟩
        rw [hs] at hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
        exact ⟨i, rfl⟩
      let e := Sᶜ.orderIsoOfFin rfl
      refine ⟨⟨S, ⟨(Equiv.ofBijective u hu).trans e.toEquiv.symm⟩⟩, ?_⟩
      refine Function.Embedding.ext fun i ↦ ?_
      change (e (e.symm (u i))).val = f i
      rw [OrderIso.apply_symm_apply])

/-- Permuting the output coordinates postcomposes the injection of generator coordinates. -/
lemma complementEmbedding_blockRight {n m l : ℕ} (S : Finset (Fin m))
    (σ : mk n ⟶ mk Sᶜ.card) (τ : mk m ⟶ mk l) :
    complementEmbedding (blockImage (shuffle S ≫ τ)) (σ ≫ blockRight (shuffle S ≫ τ)) =
      (complementEmbedding S σ).trans τ.toEquiv.toEmbedding := by
  refine Function.Embedding.ext fun i ↦ ?_
  change (blockImage (shuffle S ≫ τ))ᶜ.orderEmbOfFin rfl
    ((blockRight (shuffle S ≫ τ)).toEquiv (σ.toEquiv i)) =
    τ.toEquiv (Sᶜ.orderEmbOfFin rfl (σ.toEquiv i))
  rw [orderEmbOfFin_blockRight, toEquiv_comp, Equiv.trans_apply, toEquiv_shuffle_natAdd]

/-- The non-generator coordinates of a free summand number exactly `m - n`. -/
lemma card_complementEmbeddingEquiv_symm_fst {n m : ℕ} (f : Fin n ↪ Fin m) :
    ((complementEmbeddingEquiv n m).symm f).fst.card = m - n := by
  obtain ⟨⟨S, σ⟩, rfl⟩ := (complementEmbeddingEquiv n m).surjective f
  rw [Equiv.symm_apply_apply]
  have h : n = Sᶜ.card := congrArg FiniteBijection.len (FiniteBijection.eq_of_hom σ)
  have hc : S.card + Sᶜ.card = m := S.card_add_card_compl.trans (Fintype.card_fin m)
  dsimp only
  omega

end FiniteBijection

namespace SymmetricSequence

open FiniteBijection

/-- The summand indexed by `(S, σ)` of `(X ⊗ Gₙ K)ₘ`: insert the generator into the
`σ`-summand on the complement, then apply the shuffle of `S`. -/
noncomputable def tensorFreeShuffleι (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m : ℕ} (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) :
    X.functor.obj (mk S.card) ⊗ K ⟶ (X ⊗ (free n).obj K).functor.obj (mk m) :=
  X.functor.obj (mk S.card) ◁ (freeι n K ≫ ((free n).obj K).functor.map σ) ≫
    (DayFunctor.shuffleCofan X ((free n).obj K) (mk m)).inj S

/-- The shuffle summands with their individual generator coordinates give a coproduct
presentation of `X ⊗ Gₙ K` in level `m`. -/
noncomputable def isColimitTensorFreeShuffle (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    (n m : ℕ) :
    IsColimit (Cofan.mk (f := fun p : Σ S : Finset (Fin m), mk n ⟶ mk Sᶜ.card ↦
      X.functor.obj (mk p.fst.card) ⊗ K) ((X ⊗ (free n).obj K).functor.obj (mk m))
        fun p ↦ tensorFreeShuffleι X K p.fst p.snd) := by
  let c := DayFunctor.shuffleCofan X ((free n).obj K) (mk m)
  let π := fun (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) ↦
    X.functor.obj (mk S.card) ◁ (freeι n K ≫ ((free n).obj K).functor.map σ)
  have hc : IsColimit c := DayFunctor.isColimitShuffleCofan _ _ _
  refine Cofan.isColimitTrans c hc (β := fun S ↦ mk n ⟶ mk Sᶜ.card)
    (Y := fun S _ ↦ X.functor.obj (mk S.card) ⊗ K) π fun S ↦ ?_
  exact isColimitCofanMkObjOfIsColimit (tensorLeft (X.functor.obj (mk S.card)))
    (fun _ : mk n ⟶ mk Sᶜ.card ↦ K)
    (fun σ ↦ freeι n K ≫ ((free n).obj K).functor.map σ)
    (IsColimit.ofIsoColimit (coproductIsCoproduct _)
      (Cofan.ext (freeLevelIso n Sᶜ.card K).symm fun σ ↦ ι_comp_freeLevelIso_inv _ _ _ σ))

/-- A map out of the free symmetric sequence acts on a shuffle summand by evaluating its
generator, applying the chosen bijection and inserting into the corresponding target summand. -/
@[reassoc]
lemma tensorFreeShuffleι_comp_whiskerLeft (X : SymmetricSequence.{0}) {Y : SymmetricSequence.{0}}
    {K : PointedSSet.{0}} {n m : ℕ} (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card)
    (g : (free n).obj K ⟶ Y) :
    tensorFreeShuffleι X K S σ ≫ (X ◁ g).natTrans.app (mk m) =
      X.functor.obj (mk S.card) ◁ (freeι n K ≫ g.natTrans.app (mk n) ≫ Y.functor.map σ) ≫
        (DayFunctor.shuffleCofan X Y (mk m)).inj S := by
  erw [tensorFreeShuffleι, DayFunctor.shuffleCofan_inj, DayFunctor.shuffleCofan_inj,
    Category.assoc, Category.assoc, NatTrans.naturality,
    DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, NatTrans.naturality]
  rfl

/-- A bijection of output coordinates permutes the shuffle summands of the convolution with
a free sequence. Its left block acts on the symmetric sequence and its right block transports
the chosen generator. -/
@[reassoc]
lemma tensorFreeShuffleι_comp_map (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m l : ℕ} (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) (τ : mk m ⟶ mk l) :
    tensorFreeShuffleι X K S σ ≫ (X ⊗ (free n).obj K).functor.map τ =
      X.functor.map (blockLeft (shuffle S ≫ τ)) ▷ K ≫
        tensorFreeShuffleι X K (blockImage (shuffle S ≫ τ)) (σ ≫ blockRight (shuffle S ≫ τ)) := by
  erw [tensorFreeShuffleι, DayFunctor.shuffleCofan_inj, Category.assoc, Category.assoc,
    ← Functor.map_comp, DayFunctor.η_app_comp_map_eq_tensorHom_comp_shuffleCofan_inj,
    MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc, tensorFreeShuffleι,
    ← whiskerLeft_comp_assoc, Category.assoc, Functor.map_comp]

/-- The level formula for convolution with a free sequence. The summands are indexed by
injections `Fin n ↪ Fin m`, whose images specify the generator coordinates. -/
noncomputable def tensorFreeLevelIso (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    (n m : ℕ) :
    (∐ fun _ : Fin n ↪ Fin m ↦ X.functor.obj (mk (m - n)) ⊗ K) ≅
      (X ⊗ (free n).obj K).functor.obj (mk m) :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso
    (Cofan.isColimitOfEquiv _ (isColimitTensorFreeShuffle X K n m)
      (complementEmbeddingEquiv n m).symm fun f ↦
        eqToIso (by rw [card_complementEmbeddingEquiv_symm_fst]))

/-! ### The Day square of a strong monoidal symmetric sequence -/

section

variable (X : SymmetricSequence.{u})

/-- Multiplication on the shuffle summand of the Day square is the monoidal comparison
followed by the action of the shuffle. -/
lemma shuffleCofan_inj_comp_mul [X.functor.LaxMonoidal] (m : ℕ) (S : Finset (Fin m)) :
    (DayFunctor.shuffleCofan X X (mk m)).inj S ≫
      (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m) =
        Functor.LaxMonoidal.μ X.functor (mk S.card) (mk Sᶜ.card) ≫
          X.functor.map (shuffle S) := by
  erw [DayFunctor.shuffleCofan_inj, Category.assoc, NatTrans.naturality,
    DayFunctor.η_app_comp_mul_natTrans_app_assoc]

/-- A shuffle summand maps isomorphically to the output level if the corresponding
monoidal comparison is invertible. -/
lemma isIso_shuffleCofan_inj_comp_mul [X.functor.LaxMonoidal] (m : ℕ) (S : Finset (Fin m))
    [IsIso (Functor.LaxMonoidal.μ X.functor (mk S.card) (mk Sᶜ.card))] :
    IsIso ((DayFunctor.shuffleCofan X X (mk m)).inj S ≫
      (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m)) := by
  rw [shuffleCofan_inj_comp_mul]
  infer_instance

variable [X.functor.Monoidal]

/-- Level `m` of the Day square is a wedge of copies of `Xₘ`, one for every subset
of the `m` coordinates, with each summand identified by multiplication. -/
noncomputable def daySquareLevelIso (m : ℕ) :
    (∐ fun _ : Finset (Fin m) ↦ X.functor.obj (mk m)) ≅ (X ⊗ X).functor.obj (mk m) :=
  Cofan.IsColimit.foldIso (DayFunctor.isColimitShuffleCofan X X (mk m))
    ((MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m))
    (fun S ↦ isIso_shuffleCofan_inj_comp_mul X m S) (Equiv.refl _)

/-- In the wedge coordinates of `daySquareLevelIso`, the multiplication is the fold map. -/
@[reassoc (attr := simp)]
lemma ι_daySquareLevelIso_hom_mul (m : ℕ) (S : Finset (Fin m)) :
    Sigma.ι (fun _ : Finset (Fin m) ↦ X.functor.obj (mk m)) S ≫
        (daySquareLevelIso X m).hom ≫ (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m) =
      𝟙 _ :=
  Cofan.IsColimit.ι_foldIso_hom_comp (DayFunctor.isColimitShuffleCofan X X (mk m))
    ((MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m))
    (fun s ↦ isIso_shuffleCofan_inj_comp_mul X m s) (Equiv.refl _) S

/-- A permutation transports the summand of `S` to that of its image and acts on the
corresponding copy by the original action of the symmetric sequence. -/
@[reassoc]
lemma ι_daySquareLevelIso_hom_map {m l : ℕ} (S : Finset (Fin m)) (τ : mk m ⟶ mk l) :
    Sigma.ι (fun _ : Finset (Fin m) ↦ X.functor.obj (mk m)) S ≫
        (daySquareLevelIso X m).hom ≫ (X ⊗ X).functor.map τ =
      X.functor.map τ ≫
        Sigma.ι (fun _ : Finset (Fin l) ↦ X.functor.obj (mk l)) (S.map τ.toEquiv.toEmbedding) ≫
          (daySquareLevelIso X l).hom := by
  let μ := (MonObj.mul : X ⊗ X ⟶ X).natTrans
  let a := shuffle S ≫ τ
  have ht : (DayFunctor.shuffleCofan X X (mk m)).inj S ≫ (X ⊗ X).functor.map τ =
      (X.functor.map (blockLeft a) ⊗ₘ X.functor.map (blockRight a)) ≫
        (DayFunctor.shuffleCofan X X (mk l)).inj (blockImage a) := by
    erw [DayFunctor.shuffleCofan_inj, Category.assoc, ← Functor.map_comp]
    exact DayFunctor.η_app_comp_map_eq_tensorHom_comp_shuffleCofan_inj X X a
  rw [← blockImage_shuffle_comp S τ]
  exact Cofan.IsColimit.ι_foldIso_hom_naturality
    (DayFunctor.isColimitShuffleCofan X X (mk m)) (μ.app (mk m))
    (fun s ↦ isIso_shuffleCofan_inj_comp_mul X m s) (Equiv.refl _)
    (DayFunctor.isColimitShuffleCofan X X (mk l)) (μ.app (mk l))
    (fun s ↦ isIso_shuffleCofan_inj_comp_mul X l s) (Equiv.refl _)
    (μ.naturality τ) ht

end

/-- If the generator and monoidal comparison are invertible, a free summand maps
isomorphically to the output level after extending by multiplication. -/
lemma isIso_tensorFreeShuffleι_comp_mul (X : SymmetricSequence.{0}) [X.functor.LaxMonoidal]
    {n m : ℕ} {K : PointedSSet.{0}}
    (g : (free n).obj K ⟶ X) [IsIso (freeι n K ≫ g.natTrans.app (mk n))]
    (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card)
    [IsIso (Functor.LaxMonoidal.μ X.functor (mk S.card) (mk Sᶜ.card))] :
    IsIso (tensorFreeShuffleι X K S σ ≫ (X ◁ g).natTrans.app (mk m) ≫
      (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m)) := by
  rw [tensorFreeShuffleι_comp_whiskerLeft_assoc, ← Category.assoc _ _ (X.functor.map σ)]
  erw [Category.assoc _ _ ((MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m))]
  exact IsIso.comp_isIso' inferInstance (isIso_shuffleCofan_inj_comp_mul X m S)

/-- The Day square of the sphere in degree `m` is a wedge of `2^m` copies of `Sᵐ`, in
particular four `2`-spheres in degree two. For the indexing by subsets and the permutation
action, use `daySquareLevelIso` and `ι_daySquareLevelIso_hom_map`. -/
noncomputable def sphereDaySquareLevelIso (m : ℕ) :
    (∐ fun _ : Fin (2 ^ m) ↦ PointedSSet.circle.smashPow (Fin m)) ≅
      (sphere ⊗ sphere).functor.obj (mk m) :=
  Sigma.reindex
    (Fintype.equivFinOfCardEq (α := Finset (Fin m)) (n := 2 ^ m) (by simp)).symm
    (fun _ : Finset (Fin m) ↦ PointedSSet.circle.smashPow (Fin m)) ≪≫
      daySquareLevelIso sphere m

end SymmetricSequence

namespace SymmetricSpectrum

open FiniteBijection PointedSSet

/-- On the sphere spectrum, extension from a free generator first extends to a map of
symmetric sequences and then multiplies the sphere coordinates. -/
lemma freeDesc_unit_hom {n : ℕ} {K : PointedSSet.{0}}
    (f : K ⟶ (evaluation n).obj (𝟙_ SymmetricSpectrum)) :
    (freeDesc (𝟙_ SymmetricSpectrum) f).hom =
      SymmetricSequence.sphere ◁
        ((SymmetricSequence.freeEvaluationAdjunction n).homEquiv K
          SymmetricSequence.sphere).symm f ≫ MonObj.mul := by
  erw [freeDesc, freeEvaluationAdjunction, Adjunction.comp_homEquiv, Equiv.symm_trans_apply,
    freeModAdjunction_homEquiv, freeModHomEquiv_symm_apply, freeModDesc_hom]
  rfl

/-- A map from a free spectrum to the sphere which is an isomorphism on the generator
restricts to an isomorphism on every shuffle summand. -/
lemma isIso_tensorFreeShuffleι_freeDesc_unit {n m : ℕ} {K : PointedSSet.{0}}
    (e : K ≅ (evaluation n).obj (𝟙_ SymmetricSpectrum))
    (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) :
    IsIso (SymmetricSequence.tensorFreeShuffleι SymmetricSequence.sphere K S σ ≫
      (evaluation m).map (freeDesc (𝟙_ SymmetricSpectrum) e.hom)) := by
  let g := ((SymmetricSequence.freeEvaluationAdjunction n).homEquiv K
    SymmetricSequence.sphere).symm e.hom
  have : IsIso (SymmetricSequence.freeι n K ≫ g.natTrans.app (mk n)) := by
    have h : SymmetricSequence.freeι n K ≫ g.natTrans.app (mk n) = e.hom :=
      SymmetricSequence.freeι_comp_homEquiv_symm n (Y := SymmetricSequence.sphere) e.hom
    erw [h]
    exact e.isIso_hom
  change IsIso (SymmetricSequence.tensorFreeShuffleι SymmetricSequence.sphere K S σ ≫
    (freeDesc (𝟙_ SymmetricSpectrum) e.hom).hom.natTrans.app (mk m))
  rw [freeDesc_unit_hom]
  exact SymmetricSequence.isIso_tensorFreeShuffleι_comp_mul SymmetricSequence.sphere g S σ

/-- For any `K ≅ Sⁿ`, the level `m` of `Fₙ K` is a wedge of copies of `Sᵐ` indexed
by injections from `Fin n` to `Fin m`. Each copy is identified by the map to the sphere
spectrum which extends the given isomorphism. -/
noncomputable def freeSphereLevelIso {n : ℕ} {K : PointedSSet.{0}}
    (e : K ≅ (evaluation n).obj (𝟙_ SymmetricSpectrum)) (m : ℕ) :
    (∐ fun _ : Fin n ↪ Fin m ↦ circle.smashPow (Fin m)) ≅
      (evaluation m).obj ((free n).obj K) := by
  let c := SymmetricSequence.isColimitTensorFreeShuffle SymmetricSequence.sphere K n m
  let p := (evaluation m).map (freeDesc (𝟙_ SymmetricSpectrum) e.hom)
  exact Cofan.IsColimit.foldIso c p
    (fun i ↦ isIso_tensorFreeShuffleι_freeDesc_unit e i.fst i.snd)
    (complementEmbeddingEquiv n m).symm

/-- Extending an isomorphism `K ≅ Sⁿ` to a map of spectra `Fₙ K ⟶ S` gives the fold map
in each level. -/
@[reassoc (attr := simp)]
lemma ι_freeSphereLevelIso_hom_freeDesc {n : ℕ} {K : PointedSSet.{0}}
    (e : K ≅ (evaluation n).obj (𝟙_ SymmetricSpectrum)) (m : ℕ) (f : Fin n ↪ Fin m) :
    Sigma.ι (fun _ : Fin n ↪ Fin m ↦ circle.smashPow (Fin m)) f ≫
      (freeSphereLevelIso e m).hom ≫ (evaluation m).map (freeDesc (𝟙_ SymmetricSpectrum) e.hom) =
      𝟙 _ := by
  let c := SymmetricSequence.isColimitTensorFreeShuffle SymmetricSequence.sphere K n m
  let p := (evaluation m).map (freeDesc (𝟙_ SymmetricSpectrum) e.hom)
  exact Cofan.IsColimit.ι_foldIso_hom_comp c p
    (fun i ↦ isIso_tensorFreeShuffleι_freeDesc_unit e i.fst i.snd)
    (complementEmbeddingEquiv n m).symm f

/-- In free sphere wedge coordinates, a bijection acts on the sphere and postcomposes
the injection which labels the summand. -/
@[reassoc]
lemma ι_freeSphereLevelIso_hom_map {n m l : ℕ} {K : PointedSSet.{0}}
    (e : K ≅ (evaluation n).obj (𝟙_ SymmetricSpectrum))
    (f : Fin n ↪ Fin m) (τ : mk m ⟶ mk l) :
    Sigma.ι (fun _ : Fin n ↪ Fin m ↦ circle.smashPow (Fin m)) f ≫
        (freeSphereLevelIso e m).hom ≫ ((free n).obj K).X.functor.map τ =
      circle.smashPowReindex τ.toEquiv ≫
        Sigma.ι (fun _ : Fin n ↪ Fin l ↦ circle.smashPow (Fin l))
          (f.trans τ.toEquiv.toEmbedding) ≫ (freeSphereLevelIso e l).hom := by
  obtain ⟨⟨S, σ⟩, rfl⟩ := (complementEmbeddingEquiv n m).surjective f
  let p := (freeDesc (𝟙_ SymmetricSpectrum) e.hom).hom.natTrans
  have ht := SymmetricSequence.tensorFreeShuffleι_comp_map SymmetricSequence.sphere K S σ τ
  have h := Cofan.IsColimit.ι_foldIso_hom_naturality
    (SymmetricSequence.isColimitTensorFreeShuffle SymmetricSequence.sphere K n m)
    (p.app (mk m)) (fun i ↦ isIso_tensorFreeShuffleι_freeDesc_unit e i.fst i.snd)
    (complementEmbeddingEquiv n m).symm
    (SymmetricSequence.isColimitTensorFreeShuffle SymmetricSequence.sphere K n l)
    (p.app (mk l)) (fun i ↦ isIso_tensorFreeShuffleι_freeDesc_unit e i.fst i.snd)
    (complementEmbeddingEquiv n l).symm
    (i := ⟨S, σ⟩) (i' := ⟨blockImage (shuffle S ≫ τ), σ ≫ blockRight (shuffle S ≫ τ)⟩)
    (p.naturality τ) ht
  change _ = _ ≫
    Sigma.ι (fun _ : Fin n ↪ Fin l ↦ circle.smashPow (Fin l))
      ((complementEmbedding S σ).trans τ.toEquiv.toEmbedding) ≫ _
  rw [← complementEmbedding_blockRight]
  exact h

/-- In particular, level `m` of `F₁ S¹` is a wedge of `m` copies of `Sᵐ`. -/
noncomputable def freeCircleLevelIso (m : ℕ) :
    (∐ fun _ : Fin m ↦ circle.smashPow (Fin m)) ≅ (evaluation m).obj ((free 1).obj circle) :=
  Sigma.reindex (Equiv.embeddingUnique (α := Fin 1)).symm
    (fun _ : Fin 1 ↪ Fin m ↦ circle.smashPow (Fin m)) ≪≫
      freeSphereLevelIso (n := 1) (smashPowUniqueIso circle (Fin 1)).symm m

/-- The map `F₁ S¹ ⟶ S` adjoint to the identity of the circle is the fold on the `m`
copies of `Sᵐ`. -/
@[reassoc (attr := simp)]
lemma ι_freeCircleLevelIso_hom_freeDesc (m : ℕ) (i : Fin m) :
    Sigma.ι (fun _ : Fin m ↦ circle.smashPow (Fin m)) i ≫
        (freeCircleLevelIso m).hom ≫ (evaluation m).map
          (freeDesc (n := 1) (𝟙_ SymmetricSpectrum) (smashPowUniqueIso circle (Fin 1)).inv) =
      𝟙 _ := by
  let e := (Equiv.embeddingUnique (α := Fin 1) (β := Fin m)).symm
  erw [freeCircleLevelIso, Iso.trans_hom, Category.assoc]
  refine Eq.trans (Sigma.ι_reindex_hom_assoc e
    (fun _ : Fin 1 ↪ Fin m ↦ circle.smashPow (Fin m)) i _) ?_
  exact ι_freeSphereLevelIso_hom_freeDesc (n := 1) (smashPowUniqueIso circle (Fin 1)).symm m (e i)

end SymmetricSpectrum

end TauCeti
