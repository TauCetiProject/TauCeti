/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.Free.Basic
public import TauCeti.AlgebraicTopology.Spectra.DaySquare

/-!
# Wedges in levels of Day products and free spectra

In a convolution `X ⊗ Gₙ K`, a generator in level `m` selects `n` ordered coordinates of
`Fin m`. Its complement is the shuffle block belonging to `X`. Thus the level is a wedge
of `X_(m-n) ∧ K` indexed by injections `Fin n ↪ Fin m`.

For the free spectrum on an `n`-sphere, the map to the sphere spectrum which extends the
identification of the generator with `Sⁿ` identifies each summand with `Sᵐ`. In these
coordinates the map is the fold, and permutations act both on the injections and on the
sphere coordinates.

## Main statements

* `SymmetricSequence.tensorFreeLevelIso` computes all levels of `X ⊗ Gₙ K`.
* `SymmetricSpectrum.freeSphereLevelIso` computes `Fₙ Sⁿ` equivariantly.
  At `n = 1`, `SymmetricSpectrum.freeCircleLevelIso` gives a wedge of `m` copies of `Sᵐ`.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Sections 2.1–2.2 and Example 3.1.10.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped DayFunctor

namespace TauCeti

namespace SymmetricSequence

open FiniteBijection

/-- The summand indexed by `(S, σ)` of `(X ⊗ Gₙ K)ₘ`: insert the generator into the
`σ`-summand on the complement, then apply the shuffle of `S`. -/
noncomputable def tensorFreeShuffleι (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m : ℕ} (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) :
    X.functor.obj (mk S.card) ⊗ K ⟶ (X ⊗ (free n).obj K).functor.obj (mk m) :=
  X.functor.obj (mk S.card) ◁ (freeι n K ≫ ((free n).obj K).functor.map σ) ≫
    (DayFunctor.shuffleCofan X ((free n).obj K) (mk m)).inj S

/-- The shuffle injection first acts on the generator and then includes the cofan leg. -/
lemma tensorFreeShuffleι_def (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m : ℕ} (S : Finset (Fin m)) (σ : mk n ⟶ mk Sᶜ.card) :
    tensorFreeShuffleι X K S σ =
      X.functor.obj (mk S.card) ◁ (freeι n K ≫ ((free n).obj K).functor.map σ) ≫
        (DayFunctor.shuffleCofan X ((free n).obj K) (mk m)).inj S :=
  (rfl)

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
  have h := DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc X g (mk S.card)
    (mk Sᶜ.card) ((X ⊗ Y).functor.map (shuffle S))
  rw [← NatTrans.naturality, ← Category.assoc] at h
  -- Express the square with cofan legs. Their codomains are the Day levels by
  -- `DayFunctor.shuffleCofan_pt`, and the legs compute by `DayFunctor.shuffleCofan_inj`.
  have leg : (DayFunctor.shuffleCofan X ((free n).obj K) (mk m)).inj S ≫
      (X ◁ g).natTrans.app (mk m) = X.functor.obj (mk S.card) ◁ g.natTrans.app (mk Sᶜ.card) ≫
        (DayFunctor.shuffleCofan X Y (mk m)).inj S := by
    dsimp only [DayFunctor.shuffleCofan_inj, DayFunctor.shuffleCofan_pt]
    exact h
  -- The shuffle cofan point reduces to the corresponding Day convolution level.
  erw [tensorFreeShuffleι_def, Category.assoc, leg, ← whiskerLeft_comp_assoc,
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
  -- The shuffle cofan point reduces to the corresponding Day convolution level.
  erw [tensorFreeShuffleι_def, tensorFreeShuffleι_def, Category.assoc,
    DayFunctor.shuffleCofan_inj_comp_map, ← Category.assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc, whisker_exchange, Category.assoc,
    ← whiskerLeft_comp, Category.assoc, Functor.map_comp]

/-- The level formula for convolution with a free sequence. The summands are indexed by
injections `Fin n ↪ Fin m`, whose images specify the generator coordinates. -/
noncomputable def tensorFreeLevelIso (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    (n m : ℕ) :
    (∐ fun _ : Fin n ↪ Fin m ↦ X.functor.obj (mk (m - n)) ⊗ K) ≅
      (X ⊗ (free n).obj K).functor.obj (mk m) :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso
    (Cofan.isColimitOfEquiv (Q := fun _ : Fin n ↪ Fin m ↦ X.functor.obj (mk (m - n)) ⊗ K)
      _ (isColimitTensorFreeShuffle X K n m)
      (complementEmbeddingEquiv n m).symm fun f ↦
        eqToIso (by rw [card_complementEmbeddingEquiv_symm_fst]))

/-- The summand labelled by an injection is included using the complementary shuffle,
transporting the size of its left block along the cardinality formula. -/
@[reassoc]
lemma ι_tensorFreeLevelIso_hom (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m : ℕ} (f : Fin n ↪ Fin m) :
    Sigma.ι (fun _ : Fin n ↪ Fin m ↦ X.functor.obj (mk (m - n)) ⊗ K) f ≫
        (tensorFreeLevelIso X K n m).hom =
      eqToHom (by rw [card_complementEmbeddingEquiv_symm_fst]) ≫
        tensorFreeShuffleι X K ((complementEmbeddingEquiv n m).symm f).1
          ((complementEmbeddingEquiv n m).symm f).2 :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _)
    (Cofan.isColimitOfEquiv (Q := fun _ : Fin n ↪ Fin m ↦ X.functor.obj (mk (m - n)) ⊗ K)
      _ (isColimitTensorFreeShuffle X K n m)
      (complementEmbeddingEquiv n m).symm fun g ↦
        eqToIso (by rw [card_complementEmbeddingEquiv_symm_fst])) (Discrete.mk f)

/-- Recover a shuffle leg in the wedge indexed by injections, given the identification
of the injection with its block and generator bijection. -/
lemma tensorFreeShuffleι_eq (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m : ℕ} (f : Fin n ↪ Fin m) (p : Σ S : Finset (Fin m), mk n ⟶ mk Sᶜ.card)
    (hp : (complementEmbeddingEquiv n m).symm f = p) :
    tensorFreeShuffleι X K p.1 p.2 =
      eqToHom (congrArg (fun r ↦ X.functor.obj (mk r) ⊗ K)
        (card_eq_sub_of_compl_bijection p.1 p.2)) ≫
        Sigma.ι (fun _ : Fin n ↪ Fin m ↦ X.functor.obj (mk (m - n)) ⊗ K) f ≫
          (tensorFreeLevelIso X K n m).hom := by
  subst p
  rw [ι_tensorFreeLevelIso_hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A bijection carries the injection summand to the shuffle for the postcomposed
injection. On its complement it acts by the corresponding left block. -/
@[reassoc]
lemma ι_tensorFreeLevelIso_hom_map (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m l : ℕ} (f : Fin n ↪ Fin m) (τ : mk m ⟶ mk l) :
    Sigma.ι (fun _ : Fin n ↪ Fin m ↦ X.functor.obj (mk (m - n)) ⊗ K) f ≫
        (tensorFreeLevelIso X K n m).hom ≫ (X ⊗ (free n).obj K).functor.map τ =
      eqToHom (by rw [card_complementEmbeddingEquiv_symm_fst]) ≫
        X.functor.map (blockLeft (shuffle ((complementEmbeddingEquiv n m).symm f).1 ≫ τ)) ▷ K ≫
          eqToHom (congrArg (fun r ↦ X.functor.obj (mk r) ⊗ K)
            (card_eq_sub_of_compl_bijection
              (blockImage (shuffle ((complementEmbeddingEquiv n m).symm f).1 ≫ τ))
              (((complementEmbeddingEquiv n m).symm f).2 ≫
                blockRight (shuffle ((complementEmbeddingEquiv n m).symm f).1 ≫ τ)))) ≫
            Sigma.ι (fun _ : Fin n ↪ Fin l ↦ X.functor.obj (mk (l - n)) ⊗ K)
              (f.trans τ.toEquiv.toEmbedding) ≫ (tensorFreeLevelIso X K n l).hom := by
  let p := (complementEmbeddingEquiv n m).symm f
  let a := shuffle p.1 ≫ τ
  have hp : (complementEmbeddingEquiv n l).symm (f.trans τ.toEquiv.toEmbedding) =
      ⟨blockImage a, p.2 ≫ blockRight a⟩ := by
    apply (complementEmbeddingEquiv n l).injective
    rw [Equiv.apply_symm_apply, complementEmbeddingEquiv_apply]
    dsimp only [a, p]
    rw [complementEmbedding_blockRight, complementEmbedding_complementEmbeddingEquiv_symm]
  rw [ι_tensorFreeLevelIso_hom_assoc, tensorFreeShuffleι_comp_map, tensorFreeShuffleι_eq X K _ _ hp]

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
  -- Reassociate at the cofan point so that the last two factors form the fold leg.
  refine (congrArg IsIso (Category.assoc _ _ _)).mpr ?_
  exact IsIso.comp_isIso' inferInstance (isIso_shuffleCofan_inj_comp_mul X m S)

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
  rw [freeDesc_hom]
  exact congrArg (_ ≫ ·) (ModObj.smul_eq_mul SymmetricSequence.sphere)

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
    exact (congrArg IsIso h).mpr e.isIso_hom
  rw [evaluation_map, freeDesc_unit_hom]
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
  simp only [Equiv.symm_symm, complementEmbeddingEquiv_apply] at h
  rw [complementEmbeddingEquiv_apply, ← complementEmbedding_blockRight]
  exact h

/-- In particular, level `m` of `F₁ S¹` is a wedge of `m` copies of `Sᵐ`. -/
noncomputable def freeCircleLevelIso (m : ℕ) :
    (∐ fun _ : Fin m ↦ circle.smashPow (Fin m)) ≅ (evaluation m).obj ((free 1).obj circle) :=
  Sigma.reindex (Equiv.embeddingUnique (α := Fin 1)).symm
    (fun _ : Fin 1 ↪ Fin m ↦ circle.smashPow (Fin m)) ≪≫
      freeSphereLevelIso (n := 1) (smashPowUniqueIso circle (Fin 1)).symm m

/-- The circle summand of a coordinate is the free sphere summand indexed by
the injection selecting that coordinate. -/
@[reassoc]
lemma ι_freeCircleLevelIso_hom (m : ℕ) (i : Fin m) :
    Sigma.ι (fun _ : Fin m ↦ circle.smashPow (Fin m)) i ≫ (freeCircleLevelIso m).hom =
      Sigma.ι (fun _ : Fin 1 ↪ Fin m ↦ circle.smashPow (Fin m))
        ((Equiv.embeddingUnique (α := Fin 1)).symm i) ≫
          (freeSphereLevelIso (n := 1) (smashPowUniqueIso circle (Fin 1)).symm m).hom := by
  rw [freeCircleLevelIso, Iso.trans_hom]
  exact Sigma.ι_reindex_hom_assoc (Equiv.embeddingUnique (α := Fin 1)).symm
    (fun _ : Fin 1 ↪ Fin m ↦ circle.smashPow (Fin m)) i
    (freeSphereLevelIso (n := 1) (smashPowUniqueIso circle (Fin 1)).symm m).hom

/-- The map `F₁ S¹ ⟶ S` adjoint to the identity of the circle is the fold on the `m`
copies of `Sᵐ`. -/
@[reassoc (attr := simp)]
lemma ι_freeCircleLevelIso_hom_freeDesc (m : ℕ) (i : Fin m) :
    Sigma.ι (fun _ : Fin m ↦ circle.smashPow (Fin m)) i ≫
        (freeCircleLevelIso m).hom ≫ (evaluation m).map
          (freeDesc (n := 1) (𝟙_ SymmetricSpectrum) (smashPowUniqueIso circle (Fin 1)).inv) =
      𝟙 _ := by
  rw [ι_freeCircleLevelIso_hom_assoc]
  exact ι_freeSphereLevelIso_hom_freeDesc (n := 1) (smashPowUniqueIso circle (Fin 1)).symm m _

/-- A bijection acts on the circle summands through its action on coordinates
and on each summand through the permutation of the sphere factors. -/
@[reassoc]
lemma ι_freeCircleLevelIso_hom_map {m l : ℕ} (i : Fin m) (τ : mk m ⟶ mk l) :
    Sigma.ι (fun _ : Fin m ↦ circle.smashPow (Fin m)) i ≫
        (freeCircleLevelIso m).hom ≫ ((free 1).obj circle).X.functor.map τ =
      circle.smashPowReindex τ.toEquiv ≫
        Sigma.ι (fun _ : Fin l ↦ circle.smashPow (Fin l)) (τ.toEquiv i) ≫
          (freeCircleLevelIso l).hom := by
  rw [ι_freeCircleLevelIso_hom_assoc, ι_freeCircleLevelIso_hom]
  exact ι_freeSphereLevelIso_hom_map (n := 1) (smashPowUniqueIso circle (Fin 1)).symm
    ((Equiv.embeddingUnique (α := Fin 1)).symm i) τ

end SymmetricSpectrum

end TauCeti
