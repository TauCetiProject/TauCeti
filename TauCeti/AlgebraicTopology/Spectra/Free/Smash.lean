/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.PullbackHom

/-!
# Smash products of free symmetric spectra

The Day convolution of two free symmetric sequences represents the choice of a map on
the smash of their generators in the sum of their degrees. Extension of scalars to the
sphere then computes the smash product of two free spectra.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial DayFunctor ExternalProduct

namespace TauCeti.SymmetricSequence

/-- The bijection translates of a level generator exhibit the level as a coproduct. -/
noncomputable def isColimitFreeLevel (n : ℕ) (K : PointedSSet.{0}) (p : FiniteBijection) :
    IsColimit (Cofan.mk (((free n).obj K).functor.obj p)
      (fun σ : FiniteBijection.mk n ⟶ p ↦ freeι n K ≫ ((free n).obj K).functor.map σ)) := by
  refine Cofan.IsColimit.mk _
    (fun s ↦ (freeLevelIso n p.len K).hom ≫ Limits.Sigma.desc s.inj) ?_ ?_
  · intro s σ
    change (freeι n K ≫ ((free n).obj K).functor.map σ) ≫ _ = _
    erw [Category.assoc, freeι_comp_map_comp_freeLevelIso_hom_assoc, Limits.Sigma.ι_comp_desc]
  · intro s f h
    apply free_level_hom_ext
    intro σ
    erw [freeι_comp_map_comp_freeLevelIso_hom_assoc, Limits.Sigma.ι_comp_desc]
    exact (Category.assoc _ _ _).symm.trans (h σ)

/-- Pairs of translates generate the tensor product of two free levels. -/
noncomputable def isColimitFreeLevelTensor (n m : ℕ) (K L : PointedSSet.{0})
    (p q : FiniteBijection) :
    IsColimit (Cofan.mk (((free n).obj K).functor.obj p ⊗ ((free m).obj L).functor.obj q)
      (fun στ : (FiniteBijection.mk n ⟶ p) × (FiniteBijection.mk m ⟶ q) ↦
        (freeι n K ≫ ((free n).obj K).functor.map στ.1) ⊗ₘ
          (freeι m L ≫ ((free m).obj L).functor.map στ.2))) := by
  let c := isColimitCofanMkObjOfIsColimit
    (tensorRight (((free m).obj L).functor.obj q)) _ _ (isColimitFreeLevel n K p)
  let d := isColimitCofanMkObjOfIsColimit (tensorLeft K) _ _ (isColimitFreeLevel m L q)
  let desc (s : Cofan fun _ : (FiniteBijection.mk n ⟶ p) × (FiniteBijection.mk m ⟶ q) ↦
      K ⊗ L) :=
    Cofan.IsColimit.desc c (fun σ ↦ Cofan.IsColimit.desc d (fun τ ↦ s.inj (σ, τ)))
  have fac (s : Cofan fun _ : (FiniteBijection.mk n ⟶ p) × (FiniteBijection.mk m ⟶ q) ↦
      K ⊗ L) (σ : FiniteBijection.mk n ⟶ p) (τ : FiniteBijection.mk m ⟶ q) :
      ((freeι n K ≫ ((free n).obj K).functor.map σ) ⊗ₘ
        (freeι m L ≫ ((free m).obj L).functor.map τ)) ≫ desc s = s.inj (σ, τ) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc]
    exact (congrArg (_ ≫ ·) (Cofan.IsColimit.fac c
      (fun a ↦ Cofan.IsColimit.desc d (fun b ↦ s.inj (a, b))) σ)).trans
      (Cofan.IsColimit.fac d (fun b ↦ s.inj (σ, b)) τ)
  refine Cofan.IsColimit.mk _ desc (fun s στ ↦ fac s στ.1 στ.2) ?_
  intro s f h
  refine Cofan.IsColimit.hom_ext c _ _ fun σ ↦ Cofan.IsColimit.hom_ext d _ _ fun τ ↦ ?_
  have he := (h (σ, τ)).trans (fac s σ τ).symm
  dsimp only [cofan_mk_inj] at he
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc] at he
  exact he

variable {n m : ℕ} {K L : PointedSSet.{0}} {Z : SymmetricSequence.{0}}

/-- Extend a map on the two generators by the block action. -/
private noncomputable def freePairDesc
    (f : K ⊗ L ⟶ Z.functor.obj (FiniteBijection.mk n ⊗ FiniteBijection.mk m)) :
    ((free n).obj K).functor ⊠ ((free m).obj L).functor ⟶
      tensor FiniteBijection ⋙ Z.functor where
  app x := Cofan.IsColimit.desc (isColimitFreeLevelTensor n m K L x.1 x.2)
    (fun στ ↦ f ≫ Z.functor.map (στ.1 ⊗ₘ στ.2))
  naturality := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ g
    apply Cofan.IsColimit.hom_ext (isColimitFreeLevelTensor n m K L p q)
    rintro ⟨σ, τ⟩
    let h (p q : FiniteBijection) (a : FiniteBijection.mk n ⟶ p)
        (b : FiniteBijection.mk m ⟶ q) :=
      Cofan.IsColimit.fac (isColimitFreeLevelTensor n m K L p q)
        (fun στ ↦ f ≫ Z.functor.map (στ.1 ⊗ₘ στ.2)) (a, b)
    dsimp only [cofan_mk_inj, externalProductBifunctor_obj_map, Functor.comp_map, tensor_map]
    rw [← MonoidalCategory.tensorHom_def, ← Category.assoc, tensorHom_comp_tensorHom,
      Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    have h₁ := h _ _ (σ ≫ g.1) (τ ≫ g.2)
    have h₂ := h _ _ σ τ
    dsimp only [cofan_mk_inj] at h₁ h₂
    rw [h₁, ← Category.assoc, h₂, Category.assoc, ← CategoryTheory.Functor.map_comp,
      tensorHom_comp_tensorHom]

/-- The universal bilinear generator at the sum of the two generating degrees. -/
noncomputable def freeTensorι (n m : ℕ) (K L : PointedSSet.{0}) :
    K ⊗ L ⟶ (((free n).obj K ⊗ (free m).obj L).functor.obj (FiniteBijection.mk (n + m))) :=
  (freeι n K ⊗ₘ freeι m L) ≫ (DayFunctor.η _ _).app (FiniteBijection.mk n, FiniteBijection.mk m)

private lemma freeTensorι_desc
    (f : K ⊗ L ⟶ Z.functor.obj (FiniteBijection.mk n ⊗ FiniteBijection.mk m)) :
    freeTensorι n m K L ≫
      (DayFunctor.tensorDesc (freePairDesc (Z := Z) (n := n) (m := m) f)).natTrans.app
      (FiniteBijection.mk (n + m)) = f := by
  unfold freeTensorι
  erw [Category.assoc, DayFunctor.η_comp_tensorDesc_app]
  have h := Cofan.IsColimit.fac
    (isColimitFreeLevelTensor n m K L (FiniteBijection.mk n) (FiniteBijection.mk m))
    (fun στ ↦ f ≫ Z.functor.map (στ.1 ⊗ₘ στ.2)) (𝟙 _, 𝟙 _)
  dsimp only [cofan_mk_inj] at h
  simp only [CategoryTheory.Functor.map_id, Category.comp_id,
    MonoidalCategory.tensorHom_def (𝟙 _) (𝟙 _), whiskerLeft_id, id_whiskerRight] at h
  exact h

private lemma pair_fac (α : ((free n).obj K ⊗ (free m).obj L) ⟶ Z)
    {p q : FiniteBijection} (σ : FiniteBijection.mk n ⟶ p) (τ : FiniteBijection.mk m ⟶ q) :
    ((freeι n K ≫ ((free n).obj K).functor.map σ) ⊗ₘ
      (freeι m L ≫ ((free m).obj L).functor.map τ)) ≫
      (DayFunctor.η _ _).app (p, q) ≫ α.natTrans.app (p ⊗ q) =
      (freeTensorι n m K L ≫ α.natTrans.app (FiniteBijection.mk (n + m))) ≫
        Z.functor.map (σ ⊗ₘ τ) := by
  let δ := DayFunctor.η ((free n).obj K) ((free m).obj L) ≫
    Functor.whiskerLeft (tensor FiniteBijection) α.natTrans
  rw [← tensorHom_comp_tensorHom, Category.assoc]
  conv_rhs =>
    unfold freeTensorι
    erw [Category.assoc, Category.assoc]
  apply congrArg ((freeι n K ⊗ₘ freeι m L) ≫ ·)
  simpa only [δ, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
    externalProductBifunctor_obj_map, Functor.comp_map, tensor_map, tensor_obj,
    MonoidalCategory.tensorHom_def] using! δ.naturality (CategoryTheory.Prod.mkHom σ τ)

/-- A map out of the product of two free sequences is determined on one generator. -/
lemma freeTensor_hom_ext {α β : ((free n).obj K ⊗ (free m).obj L) ⟶ Z}
    (h : freeTensorι n m K L ≫ α.natTrans.app (FiniteBijection.mk (n + m)) =
      freeTensorι n m K L ≫ β.natTrans.app (FiniteBijection.mk (n + m))) : α = β := by
  apply DayFunctor.tensor_hom_ext
  intro p q
  apply Cofan.IsColimit.hom_ext (isColimitFreeLevelTensor n m K L p q)
  rintro ⟨σ, τ⟩
  exact (pair_fac α σ τ).trans
    ((congrArg (· ≫ Z.functor.map (σ ⊗ₘ τ)) h).trans (pair_fac β σ τ).symm)

/-- The Day product of free sequences adds degrees and smashes generators. -/
noncomputable def freeTensorFreeIso (n m : ℕ) (K L : PointedSSet.{0}) :
    ((free n).obj K ⊗ (free m).obj L) ≅ (free (n + m)).obj (K ⊗ L) where
  hom := DayFunctor.tensorDesc (freePairDesc (n := n) (m := m)
    (Z := (free (n + m)).obj (K ⊗ L)) (freeι (n + m) (K ⊗ L)))
  inv := ((freeEvaluationAdjunction (n + m)).homEquiv _ _).symm (freeTensorι n m K L)
  hom_inv_id := by
    apply freeTensor_hom_ext
    rw [DayFunctor.comp_natTrans, NatTrans.comp_app, ← Category.assoc, freeTensorι_desc,
      freeι_comp_homEquiv_symm, DayFunctor.id_natTrans, NatTrans.id_app, Category.comp_id]
  inv_hom_id := by
    apply free_hom_ext
    rw [DayFunctor.comp_natTrans, NatTrans.comp_app, ← Category.assoc, freeι_comp_homEquiv_symm,
      freeTensorι_desc, DayFunctor.id_natTrans, NatTrans.id_app, Category.comp_id]

/-- The free product comparison takes the bilinear generator to the free generator. -/
@[reassoc]
lemma freeTensorι_comp_freeTensorFreeIso_hom (n m : ℕ) (K L : PointedSSet.{0}) :
    freeTensorι n m K L ≫ (freeTensorFreeIso n m K L).hom.natTrans.app
      (FiniteBijection.mk (n + m)) = freeι (n + m) (K ⊗ L) :=
  freeTensorι_desc (n := n) (m := m) (Z := (free (n + m)).obj (K ⊗ L))
    (freeι (n + m) (K ⊗ L))

/-- The free tensor identification is natural in both generators. -/
@[reassoc]
lemma freeTensorFreeIso_naturality (n m : ℕ) {K' L' : PointedSSet.{0}}
    (f : K ⟶ K') (g : L ⟶ L') :
    ((free n).map f ⊗ₘ (free m).map g) ≫ (freeTensorFreeIso n m K' L').hom =
      (freeTensorFreeIso n m K L).hom ≫ (free (n + m)).map (f ⊗ₘ g) := by
  apply freeTensor_hom_ext
  rw [DayFunctor.comp_natTrans, NatTrans.comp_app, DayFunctor.comp_natTrans, NatTrans.comp_app,
    freeTensorι_comp_freeTensorFreeIso_hom_assoc, ← freeι_naturality]
  rw [← freeTensorι_comp_freeTensorFreeIso_hom n m K' L', freeTensorι, freeTensorι]
  erw [Category.assoc, DayFunctor.η_app_comp_tensorHom_natTrans_app_assoc,
    ← Category.assoc, tensorHom_comp_tensorHom, ← freeι_naturality, ← freeι_naturality,
    ← tensorHom_comp_tensorHom, Category.assoc]

end TauCeti.SymmetricSequence

namespace TauCeti.SymmetricSpectrum

/-- The smash product of free symmetric spectra is free in the sum of their degrees. -/
noncomputable def freeSmashFreeIso (n m : ℕ) (K L : PointedSSet.{0}) :
    ((free n).obj K ⊗ (free m).obj L) ≅ (free (n + m)).obj (K ⊗ L) :=
  (Mod.tensorFreeIso ((free n).obj K)).app ((SymmetricSequence.free m).obj L) ≪≫
    (Mod.tensorLeftFreeIso (A := SymmetricSequence.sphere)
      ((SymmetricSequence.free n).obj K)).app ((SymmetricSequence.free m).obj L) ≪≫
    (freeMod SymmetricSequence.sphere).mapIso (SymmetricSequence.freeTensorFreeIso n m K L)

end TauCeti.SymmetricSpectrum
