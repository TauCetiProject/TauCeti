/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct

/-!
# Splitting the Picard group along a section

A section `s : T ⟶ Y` of `p : Y ⟶ T` decomposes a line-bundle class on `Y` into its
restriction to `T` and a class rigidified along `s`. The rigidified factor is obtained
by tensoring with the inverse of the pullback of the restriction. The splitting
commutes with pullback in compatible squares, in particular with change of test scheme
for the relative Picard functor.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* The Stacks Project, Tag 0B9N.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {T Y T' Y' : Scheme.{u}} {s : T ⟶ Y} {p : Y ⟶ T}
  {s' : T' ⟶ Y'} {p' : Y' ⟶ T'} {g : T' ⟶ T} {h : Y' ⟶ Y}

/-- Normalize `L` along a section `s` of `p` by tensoring with `p^*(s^*L)^∨`. The
rigidification is evaluation after identifying `s^*p^*(s^*L)^∨` with `(s^*L)^∨`. -/
def RigidifiedLineBundle.normalize (hs : s ≫ p = 𝟙 T) (L : InvertibleSheaf Y) :
    RigidifiedLineBundle s :=
  let K := (InvertibleSheaf.pullback s).obj L
  let D := (InvertibleSheaf.pullback p).obj K.dual
  let e := (Scheme.Modules.pullbackCompIsoId hs).app K.dual.obj
  { lineBundle := L.tensorProduct D
    rigidification := (Scheme.Modules.pullback s).mapIso
        (InvertibleSheaf.tensorProductObjIso L D) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) L.obj D.obj) ≪≫
      (Iso.refl _ ⊗ᵢ e) ≪≫ InvertibleSheaf.evaluationDualIso K }

/-- The normalized bundle is the tensor product with the pulled-back dual restriction. -/
@[simp]
theorem RigidifiedLineBundle.normalize_lineBundle (hs : s ≫ p = 𝟙 T) (L : InvertibleSheaf Y) :
    (normalize hs L).lineBundle =
      L.tensorProduct
        ((InvertibleSheaf.pullback p).obj ((InvertibleSheaf.pullback s).obj L).dual) :=
  (rfl)

/-- After identifying the underlying bundle of the normalization, its rigidification is the
evaluation of the restriction against its dual. -/
theorem RigidifiedLineBundle.normalize_rigidification (hs : s ≫ p = 𝟙 T)
    (L : InvertibleSheaf Y) :
    let K := (InvertibleSheaf.pullback s).obj L
    let D := (InvertibleSheaf.pullback p).obj K.dual
    let e := (Scheme.Modules.pullbackCompIsoId hs).app K.dual.obj
    eqToIso (congrArg (fun B ↦ (Scheme.Modules.pullback s).obj B.obj)
        (normalize_lineBundle hs L).symm) ≪≫ (normalize hs L).rigidification =
      (Scheme.Modules.pullback s).mapIso (InvertibleSheaf.tensorProductObjIso L D) ≪≫
        asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) L.obj D.obj) ≪≫
        (Iso.refl _ ⊗ᵢ e) ≪≫ InvertibleSheaf.evaluationDualIso K :=
  -- `normalize` chooses this composite as its rigidification. The transport from
  -- `normalize_lineBundle` is the identity because that equality is reflexivity.
  Iso.refl_trans _

namespace RigidifiedLineBundleClass

private def splitInvHom (s : T ⟶ Y) (p : Y ⟶ T) :
    LineBundleClass T × RigidifiedLineBundleClass s →* LineBundleClass Y :=
  ((LineBundleClass.pullbackHom p).comp (MonoidHom.fst _ _)) *
    (toLineBundleClassHom.comp (MonoidHom.snd _ _))

private theorem splitInvHom_apply (a : LineBundleClass T) (b : RigidifiedLineBundleClass s) :
    splitInvHom s p (a, b) = LineBundleClass.pullback p a * toLineBundleClass b := by
  simp [splitInvHom]

private theorem splitInvHom_bijective (hs : s ≫ p = 𝟙 T) :
    Function.Bijective (splitInvHom s p) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    rw [splitInvHom_apply, splitInvHom_apply] at hab
    have ha := congrArg (LineBundleClass.pullback s) hab
    simp only [lineBundleClassPullback_lineBundleClassPullback_mul_toLineBundleClass hs] at ha
    subst a'
    exact Prod.ext rfl
      (toLineBundleClass_injective_of_comp_eq_id hs (mul_left_cancel hab))
  · intro c
    let a := LineBundleClass.pullback s c
    obtain ⟨b, hb⟩ :=
      div_lineBundleClassPullback_lineBundleClassPullback_mem_range_toLineBundleClass hs c
    refine ⟨(a, b), ?_⟩
    rw [splitInvHom_apply, hb, mul_comm, div_mul_cancel]

/-- A section of `p` splits the Picard group of its source as the product of the Picard group of
the base and the group of classes rigidified along the section. -/
def lineBundleClassMulEquivProd (hs : s ≫ p = 𝟙 T) :
    LineBundleClass Y ≃* LineBundleClass T × RigidifiedLineBundleClass s :=
  (MulEquiv.ofBijective (splitInvHom s p) (splitInvHom_bijective hs)).symm

/-- Gluing the two factors tensors the rigidified bundle with the pullback of the base factor. -/
@[simp]
theorem lineBundleClassMulEquivProd_symm_apply (hs : s ≫ p = 𝟙 T)
    (a : LineBundleClass T) (b : RigidifiedLineBundleClass s) :
    (lineBundleClassMulEquivProd hs).symm (a, b) =
      LineBundleClass.pullback p a * toLineBundleClass b :=
  splitInvHom_apply a b

/-- The first factor of the splitting is pullback along the section. -/
@[simp]
theorem lineBundleClassMulEquivProd_apply_fst (hs : s ≫ p = 𝟙 T) (c : LineBundleClass Y) :
    (lineBundleClassMulEquivProd hs c).1 = LineBundleClass.pullback s c := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (lineBundleClassMulEquivProd hs).symm.surjective c
  rw [MulEquiv.apply_symm_apply, lineBundleClassMulEquivProd_symm_apply]
  exact (lineBundleClassPullback_lineBundleClassPullback_mul_toLineBundleClass hs a b).symm

/-- The second factor has underlying class obtained by dividing by the pullback of the
restriction along the section. -/
@[simp↓]
theorem toLineBundleClass_lineBundleClassMulEquivProd_apply_snd (hs : s ≫ p = 𝟙 T)
    (c : LineBundleClass Y) :
    toLineBundleClass (lineBundleClassMulEquivProd hs c).2 =
      c / LineBundleClass.pullback p (LineBundleClass.pullback s c) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (lineBundleClassMulEquivProd hs).symm.surjective c
  rw [MulEquiv.apply_symm_apply, lineBundleClassMulEquivProd_symm_apply]
  simp [LineBundleClass.pullback_pullback_of_comp_eq_id hs]

/-- The rigidified factor of a line bundle's class is represented by its normalized bundle. -/
@[simp]
theorem lineBundleClassMulEquivProd_mk_snd (hs : s ≫ p = 𝟙 T) (L : InvertibleSheaf Y) :
    (lineBundleClassMulEquivProd hs (LineBundleClass.mk L)).2 =
      mk (RigidifiedLineBundle.normalize hs L) := by
  apply toLineBundleClass_injective_of_comp_eq_id hs
  simp only [toLineBundleClass_lineBundleClassMulEquivProd_apply_snd, toLineBundleClass_mk,
    RigidifiedLineBundle.normalize_lineBundle, LineBundleClass.mk_tensorProduct, div_eq_mul_inv]
  rw [← LineBundleClass.pullback_inv]
  simp only [LineBundleClass.pullback_mk, LineBundleClass.inv_mk]

/-- A class pulled back from the base has trivial rigidified factor. -/
@[simp]
theorem lineBundleClassMulEquivProd_lineBundleClassPullback
    (hs : s ≫ p = 𝟙 T) (a : LineBundleClass T) :
    lineBundleClassMulEquivProd hs (LineBundleClass.pullback p a) = (a, 1) := by
  apply (lineBundleClassMulEquivProd hs).symm.injective
  simp

/-- Tensoring by a line bundle pulled back from the base preserves the normalized class. -/
@[simp]
theorem mk_normalize_tensorProduct_pullback (hs : s ≫ p = 𝟙 T)
    (L : InvertibleSheaf Y) (M : InvertibleSheaf T) :
    mk (RigidifiedLineBundle.normalize hs (L.tensorProduct ((InvertibleSheaf.pullback p).obj M))) =
      mk (RigidifiedLineBundle.normalize hs L) := by
  simp only [← lineBundleClassMulEquivProd_mk_snd, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.pullback_mk, map_mul, lineBundleClassMulEquivProd_lineBundleClassPullback,
    Prod.snd_mul, mul_one]

/-- The underlying class of a rigidified class splits into the trivial base class and
the original rigidified class. -/
@[simp↓]
theorem lineBundleClassMulEquivProd_toLineBundleClass (hs : s ≫ p = 𝟙 T)
    (b : RigidifiedLineBundleClass s) :
    lineBundleClassMulEquivProd hs (toLineBundleClass b) = (1, b) := by
  apply (lineBundleClassMulEquivProd hs).symm.injective
  simp

/-- The splitting is natural in commuting squares of morphisms with sections. -/
theorem lineBundleClassMulEquivProd_naturality (hs : s ≫ p = 𝟙 T) (hs' : s' ≫ p' = 𝟙 T')
    (w : s' ≫ h = g ≫ s) (w' : h ≫ p = p' ≫ g) (c : LineBundleClass Y) :
    lineBundleClassMulEquivProd hs' (LineBundleClass.pullback h c) =
      (LineBundleClass.pullback g (lineBundleClassMulEquivProd hs c).1,
        pullback w (lineBundleClassMulEquivProd hs c).2) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (lineBundleClassMulEquivProd hs).symm.surjective c
  rw [MulEquiv.apply_symm_apply]
  apply (lineBundleClassMulEquivProd hs').symm.injective
  simp only [MulEquiv.symm_apply_apply,
    lineBundleClassMulEquivProd_symm_apply, LineBundleClass.pullback_mul,
    toLineBundleClass_pullback, LineBundleClass.pullback_comp, w']

end RigidifiedLineBundleClass

end

end AlgebraicGeometry

end TauCeti
