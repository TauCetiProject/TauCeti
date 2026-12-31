/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.FrobeniusCover.ExternalProduct
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.CategoryTheory.Galois.GaloisObjects
import Mathlib.Algebra.Group.Pi.Lemmas
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.AlgebraicGeometry.FiniteEtale.NormalProduct
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Invariant
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.CategoryTheory.Limits.MorphismProperty

/-!
# Drinfeld's lemma: covers of a product are quotients of external products

Let `k` be a finite field and let `P` be a product over `k` of finitely many schemes `X i` which are
smooth and geometrically connected over `k`. This file proves the splitting statement in Drinfeld's
lemma for several factors: for every finite étale cover `T` of `P` with partial Frobenius maps in
the factors `X i`, there are Galois covers `U i` of the `X i` such that the images of the morphisms
from the external product of the `U i` to `T` which commute with the partial Frobenius maps cover
`T`. If `T` is connected, in the sense that it is nonempty and its only open and closed subsets
stable under the partial Frobenius maps are the trivial ones, it is a quotient of the external
product.

## Implementation notes

The proof is by induction on the number of factors. For the empty family `P` is `Spec k`, and the
Frobenius of `T` is the identity, so that the points of `T` are defined over `k`. In general one
splits off a factor `X i₀`, so that `P = X i₀ ×_k Y` with `Y` the product of the other factors. The
product of the partial Frobenius maps of `T` in the factors of `Y` is a map over `id × Frob_Y`, and
the case of two factors
(`TauCeti.FiniteEtaleScheme.Equivariant.exists_isGalois_forall_exists_isPullback`) gives a Galois
cover `U` of `X i₀` and a cover `V` of `Y` such that the base change of `T` to `U` is `U ×_k V`. The
partial Frobenius maps of `T` in the factors of `Y` act on `U ×_k V` through the identity of `U`,
and so descend to `V`
(`AlgebraicGeometry.Scheme.existsUnique_snd_comp_eq_of_partialFrobenius_comp_eq`). The induction
hypothesis applies to `V` with these maps. The cover `V` need not be connected even if `T` is, which
is why the statement which is proved by induction does not assume this.

## Main results

* `TauCeti.FiniteEtaleScheme.FrobeniusCover.exists_isGalois_forall_exists_mem_range`: a cover with
  partial Frobenius maps is covered by the images of an external product of Galois covers.
* `TauCeti.FiniteEtaleScheme.FrobeniusCover.exists_isGalois_exists_surjective`: a connected cover
  with partial Frobenius maps is a quotient of an external product of Galois covers.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemma 8.11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {ha : Nat.card k = p ^ a} {ι : Type*} {X : ι → Over (Spec (.of k))} {c : Fan X}
  {hc : IsLimit c}

namespace FrobeniusCover

section SplitAt

variable [Finite ι] [DecidableEq ι] (T : FrobeniusCover ha hc) (i₀ : ι)
  {c' : Fan fun i : {i // i ≠ i₀} ↦ X i} (hc' : IsLimit c')

/-- If the factor `X i₀` is split off, a cover with partial Frobenius maps is equivariant for the
partial Frobenius in the product of the other factors. -/
private noncomputable def toEquivariantSplitAt :
    Equivariant (Scheme.partialFrobenius (Over.isPullback_proj_lift_left hc i₀ hc') ha) where
  cover := T.cover
  act := (T.act (Function.update (fun _ ↦ .ofAdd 1) i₀ 1)).asHom
  isPullback := Scheme.partialFrobeniusPi_update_one_left ha hc i₀ hc' ▸ T.isPullback_act _

section Descent

variable {T i₀} {U : FiniteEtaleScheme (X i₀).left} {V : FiniteEtaleScheme c'.pt.left}
  {S : Scheme.{u}} {pr₁ : S ⟶ U.obj.left} {pr₂ : S ⟶ V.obj.left}
  (hS : IsPullback pr₁ pr₂ (U.obj.hom ≫ (X i₀).hom) (V.obj.hom ≫ c'.pt.hom))
  {β : S ⟶ T.cover.obj.left}
  (hβ₂ : β ≫ T.cover.obj.hom ≫ (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left = pr₂ ≫ V.obj.hom)
  (hβ₁ : IsPullback β pr₁ (T.cover.obj.hom ≫ (c.proj i₀).left) U.obj.hom)
  (hβ : Scheme.partialFrobenius hS ha ≫ β =
    β ≫ (T.act (Function.update (fun _ ↦ .ofAdd 1) i₀ 1)).asHom)

omit [Finite ι] in
include hβ₁ hβ₂ hβ in
/-- Let the product `S = U ×_k V` split a cover `T` with partial Frobenius maps over `U`. The action
on `S` through the identity of `U` and the action on `T` of a tuple `n` descends to `V`. -/
private theorem existsUnique_snd_comp_eq [ConnectedSpace U.obj.left] {n : ι → Multiplicative ℕ}
    {γ : S ⟶ S} (hγ₁ : γ ≫ pr₁ = pr₁) (hγ : γ ≫ β = β ≫ (T.act n).asHom) :
    ∃! v : V.obj.left ⟶ V.obj.left, v ≫ V.obj.hom =
      V.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc' (n ∘ Subtype.val)).asHom.left ∧
        pr₂ ≫ v = γ ≫ pr₂ := by
  refine Scheme.existsUnique_snd_comp_eq_of_partialFrobenius_comp_eq hS ha V.obj.hom _ _
    (z := V.obj.hom ≫ c'.pt.hom) ?_ ?_
  · rw [Category.assoc, ← hβ₂, reassoc_of% hγ, act_hom_assoc, ← Over.comp_left,
      Scheme.partialFrobeniusPi_comp_lift ha hc Subtype.val hc', Over.comp_left, reassoc_of% hβ₂]
  · have hF : Scheme.partialFrobenius hS ha ≫ γ = γ ≫ Scheme.partialFrobenius hS ha := by
      apply hβ₁.hom_ext
      · rw [Category.assoc, Category.assoc, hγ, reassoc_of% hβ, hβ, reassoc_of% hγ,
          ← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm]
      · rw [Category.assoc, Category.assoc, hγ₁, Scheme.partialFrobenius_fst, hγ₁]
    rw [reassoc_of% hF, Scheme.partialFrobenius_snd, Category.assoc]

omit [Finite ι] in
include hβ₁ hβ₂ hβ in
/-- The second factor `V` of a product `S = U ×_k V` which splits a cover `T` with partial Frobenius
maps over `U` inherits partial Frobenius maps in the factors `X i` with `i ≠ i₀` from `T`. -/
private theorem exists_act_of_isPullback [ConnectedSpace U.obj.left] :
    ∃ ν : ({i // i ≠ i₀} → Multiplicative ℕ) →* End V.obj.left,
      (∀ n, (ν n).asHom ≫ V.obj.hom =
        V.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc' n).asHom.left) ∧
      (ν fun _ ↦ .ofAdd 1).asHom = Scheme.qPowerFrobenius k (V.obj.hom ≫ c'.pt.hom) a ha ∧
      ∀ n, ∃ γ : S ⟶ S, γ ≫ pr₁ = pr₁ ∧ γ ≫ pr₂ = pr₂ ≫ (ν n).asHom ∧
        γ ≫ β = β ≫ (T.act (Function.ExtendByOne.hom _ Subtype.val n)).asHom := by
  let j : ({i // i ≠ i₀} → Multiplicative ℕ) →* (ι → Multiplicative ℕ) :=
    Function.ExtendByOne.hom _ Subtype.val
  have hj' (n) : j n = Function.extend Subtype.val n 1 :=
    funext (Function.ExtendByOne.hom_apply _ _ n)
  have hj₀ (n) : j n i₀ = 1 := by
    rw [hj', Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ i.property hi, Pi.one_apply]
  have hj (n) : j n ∘ Subtype.val = n := by rw [hj', Function.extend_comp Subtype.val_injective]
  have hj₁ : j (fun _ ↦ .ofAdd 1) = Function.update (fun _ ↦ .ofAdd 1) i₀ 1 := by
    ext i : 1
    obtain rfl | hi := eq_or_ne i i₀
    · rw [hj₀, Function.update_self]
    · rw [Function.update_of_ne hi]
      exact congrFun (hj _) ⟨i, hi⟩
  -- The tuples `j n` act on `S`, through their action on `T` and the identity of `U`.
  have hA (n) : (T.act (j n)).asHom ≫ T.cover.obj.hom ≫ (c.proj i₀).left =
      T.cover.obj.hom ≫ (c.proj i₀).left := by
    rw [act_hom_assoc, ← Over.comp_left, Scheme.partialFrobeniusPi_proj, hj₀]
    simp
  let γ (n) : S ⟶ S := hβ₁.lift (β ≫ (T.act (j n)).asHom) pr₁ (by rw [Category.assoc, hA, hβ₁.w])
  have hγ (n) : γ n ≫ β = β ≫ (T.act (j n)).asHom := hβ₁.lift_fst ..
  have hγ₁ (n) : γ n ≫ pr₁ = pr₁ := hβ₁.lift_snd ..
  choose ν hν hνγ using fun n ↦
    (existsUnique_snd_comp_eq hc' hS hβ₂ hβ₁ hβ (hγ₁ n) (hγ n)).exists
  have : IsFpqcCover pr₂ := MorphismProperty.of_isPullback hS inferInstance
  refine ⟨⟨⟨fun n ↦ .of (ν n), ?_⟩, fun m n ↦ ?_⟩, fun n ↦ (hν n).trans (by rw [hj]), ?_,
    fun n ↦ ⟨γ n, hγ₁ n, (hνγ n).symm, hγ n⟩⟩
  · have : γ 1 = 𝟙 S := hβ₁.hom_ext (by simp [hγ]) (by simp [hγ₁])
    ext : 1
    rw [End.one_asHom, ← cancel_epi pr₂, hνγ, this, Category.id_comp, Category.comp_id]
  · have : γ (m * n) = γ n ≫ γ m := hβ₁.hom_ext (by simp [hγ, reassoc_of% hγ]) (by simp [hγ₁])
    ext : 1
    rw [End.mul_asHom, ← cancel_epi pr₂, hνγ, this, reassoc_of% hνγ n, hνγ, Category.assoc]
  · have : γ (fun _ ↦ .ofAdd 1) = Scheme.partialFrobenius hS ha := hβ₁.hom_ext
      (by rw [hγ, hj₁, hβ]) (by rw [hγ₁, Scheme.partialFrobenius_fst])
    exact (cancel_epi pr₂).mp ((hνγ _).trans (by rw [this, Scheme.partialFrobenius_snd]))

include hβ₁ hβ₂ hβ in
/-- The partial Frobenius maps in the factor `X i₀` are compatible with a product `S = U ×_k V`
which splits a cover `T` with partial Frobenius maps over `U`. -/
private theorem partialFrobenius_flip_comp : Scheme.partialFrobenius hS.flip ha ≫ β =
    β ≫ (T.act (Pi.mulSingle i₀ (.ofAdd 1))).asHom := by
  have h := Over.isPullback_proj_lift_left hc i₀ hc'
  have hP : β ≫ T.cover.obj.hom ≫ (c.proj i₀).left = pr₁ ≫ U.obj.hom := hβ₁.w
  apply (toEquivariantSplitAt T i₀ hc').isPullback.hom_ext
  · -- After the partial Frobenius in the other factors, both sides are the `q`-power Frobenius.
    have h₁ : Function.update (fun _ ↦ .ofAdd 1 : ι → Multiplicative ℕ) i₀ 1 *
        Pi.mulSingle i₀ (.ofAdd 1) = fun _ ↦ .ofAdd 1 := by
      ext i : 1
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [hi]
    -- By definition, the endomorphism of `toEquivariantSplitAt` is the action of this tuple.
    change (_ ≫ β) ≫ (T.act _).asHom = (β ≫ _) ≫ (T.act _).asHom
    rw [Category.assoc, ← hβ, Scheme.partialFrobenius_comp_partialFrobenius_flip_assoc hS.flip,
      Category.assoc, ← End.mul_asHom, ← map_mul, h₁, act_const_ofAdd_one,
      Scheme.qPowerFrobenius_naturality]
  · -- By definition, the cover underlying `toEquivariantSplitAt` is that of `T`.
    change (_ ≫ β) ≫ T.cover.obj.hom = (β ≫ _) ≫ T.cover.obj.hom
    rw [Category.assoc, Category.assoc, act_hom,
      Scheme.partialFrobeniusPi_mulSingle_ofAdd_one_left ha hc i₀ hc', ← Category.assoc β]
    exact Scheme.partialFrobenius_naturality h.flip ha hS.flip ((Category.assoc _ _ _).trans hβ₂)
      ((Category.assoc _ _ _).trans hP)

end Descent

section ExternalProduct

variable {T i₀} {S : Scheme.{u}} {β : S ⟶ T.cover.obj.left}
  (U : ∀ i, FiniteEtaleScheme (X i).left) (T' : FrobeniusCover ha hc')
  {pr₁ : S ⟶ (U i₀).obj.left} {pr₂ : S ⟶ T'.cover.obj.left}
  (hS : IsPullback pr₁ pr₂ ((U i₀).obj.hom ≫ (X i₀).hom) (T'.cover.obj.hom ≫ c'.pt.hom))
  (hβ : Scheme.partialFrobenius hS.flip ha ≫ β = β ≫ (T.act (Pi.mulSingle i₀ (.ofAdd 1))).asHom)
  (hγ : ∀ n, ∃ γ : S ⟶ S, γ ≫ pr₁ = pr₁ ∧ γ ≫ pr₂ = pr₂ ≫ (T'.act n).asHom ∧
    γ ≫ β = β ≫ (T.act (Function.ExtendByOne.hom _ Subtype.val n)).asHom)
  (β' : externalProductPi ha hc' (fun i ↦ U i.val) ⟶ T')

include hβ hγ in
/-- Let `S = U i₀ ×_k T'` map to `T` compatibly with partial Frobenius maps, and let `β'` be a
morphism from the external product of the other covers `U i` to `T'`. Then the morphism to `T` from
the external product of all `U i` given by `β'` commutes with partial Frobenius maps. -/
private theorem act_mulSingle_comp_eq {θ : (externalProductPi ha hc U).cover.obj.left ⟶ S}
    (hθ₁ : θ ≫ pr₁ = externalProductPiProj ha hc U i₀)
    (hθ₂ : θ ≫ pr₂ = externalProductPiSplitAt ha hc U i₀ hc' ≫ β'.hom.hom.left) (i : ι) :
    ((externalProductPi ha hc U).act (Pi.mulSingle i (.ofAdd 1))).asHom ≫ θ ≫ β =
      (θ ≫ β) ≫ (T.act (Pi.mulSingle i (.ofAdd 1))).asHom := by
  obtain rfl | hi := eq_or_ne i i₀
  · rw [externalProductPi_act_mulSingle_ofAdd_one ha hc U i hc',
      Scheme.partialFrobenius_naturality_assoc hS.flip ha _ hθ₂
        (hθ₁.trans (Category.comp_id _).symm), hβ, Category.assoc]
  · obtain ⟨γ, hγ₁, hγ₂, hγ⟩ := hγ (Pi.mulSingle ⟨i, hi⟩ (.ofAdd 1))
    have h₁ : ((externalProductPi ha hc U).act (Pi.mulSingle i (.ofAdd 1))).asHom ≫ θ = θ ≫ γ := by
      apply hS.hom_ext
      · rw [Category.assoc, Category.assoc, hγ₁, hθ₁,
          externalProductPi_act_mulSingle_proj_of_ne ha hc U hi.symm]
      · rw [Category.assoc, Category.assoc, hγ₂, hθ₂, reassoc_of% hθ₂, ← β'.comm]
        exact externalProductPi_act_mulSingle_comp_splitAt_assoc ha hc U i₀ hc' ⟨i, hi⟩ _ _
    have h₂ : Function.ExtendByOne.hom _ Subtype.val
        (Pi.mulSingle (⟨i, hi⟩ : {i // i ≠ i₀}) (.ofAdd 1)) =
          (Pi.mulSingle i (.ofAdd 1) : ι → Multiplicative ℕ) :=
      (funext (Function.ExtendByOne.hom_apply _ _ _)).trans
        (Subtype.val_injective.extend_mulSingle _ _)
    rw [reassoc_of% h₁, hγ, h₂, Category.assoc]

include hβ hγ in
/-- Let `S = U i₀ ×_k T'` map to `T` compatibly with partial Frobenius maps, and let `β'` be a
morphism from the external product of the other covers `U i` to `T'`. The image of the points of `S`
whose image in `T'` is in the image of `β'` is in the image of a morphism from the external product
of all `U i` to `T`. -/
private theorem exists_mem_range_of_splitAt
    (hβ₁ : β ≫ T.cover.obj.hom ≫ (c.proj i₀).left = pr₁ ≫ (U i₀).obj.hom)
    (hβ₂ : β ≫ T.cover.obj.hom ≫ (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left =
      pr₂ ≫ T'.cover.obj.hom) (s : S) (hs : pr₂ s ∈ Set.range β'.hom.hom.left) :
    ∃ α : externalProductPi ha hc U ⟶ T, β s ∈ Set.range α.hom.hom.left := by
  -- The external product `E` of all `U i` is the product of `U i₀` and of the external product `E'`
  -- of the other covers over `k`, and hence the product of `S` and `E'` over `T'`.
  have hE := isPullback_externalProductPiSplitAt ha hc U i₀ hc'
  have hb : β'.hom.hom.left ≫ T'.cover.obj.hom = _ := Over.w β'.hom.hom
  let θ : (externalProductPi ha hc U).cover.obj.left ⟶ S :=
    hS.lift (externalProductPiProj ha hc U i₀)
      (externalProductPiSplitAt ha hc U i₀ hc' ≫ β'.hom.hom.left)
      (by rw [Category.assoc, reassoc_of% hb, hE.w])
  have hθ₁ : θ ≫ pr₁ = _ := hS.lift_fst ..
  have hθ₂ : θ ≫ pr₂ = _ := hS.lift_snd ..
  have hθ : IsPullback (externalProductPiSplitAt ha hc U i₀ hc') θ β'.hom.hom.left pr₂ := by
    refine .of_bot (v₂₁ := pr₁) (v₂₂ := T'.cover.obj.hom ≫ c'.pt.hom) ?_ hθ₂.symm hS.flip
    rw [hθ₁, reassoc_of% hb]
    exact hE.flip
  have hα : (θ ≫ β) ≫ T.cover.obj.hom = (externalProductPi ha hc U).cover.obj.hom := by
    apply (Over.isPullback_proj_lift_left hc i₀ hc').hom_ext
    · rw [Category.assoc, Category.assoc, hβ₁, reassoc_of% hθ₁, externalProductPiProj_hom]
    · rw [Category.assoc, Category.assoc, hβ₂, reassoc_of% hθ₂, hb, externalProductPiSplitAt_hom]
  obtain ⟨e', he'⟩ := hs
  obtain ⟨e, -, rfl⟩ := Scheme.exists_preimage_of_isPullback hθ e' s he'
  refine ⟨homMk (ObjectProperty.homMk (Over.homMk (θ ≫ β) hα))
    (act_mulSingle_comp_eq hc' U T' hS hβ hγ β' hθ₁ hθ₂), e, ?_⟩
  simp

end ExternalProduct

end SplitAt

/-- The case of the empty family. -/
private theorem exists_mem_range_of_isEmpty [IsEmpty ι] (T : FrobeniusCover ha hc)
    (U : ∀ i, FiniteEtaleScheme (X i).left) (t : T.cover.obj.left) :
    ∃ β : externalProductPi ha hc U ⟶ T, t ∈ Set.range β.hom.hom.left := by
  classical
  have := Over.isIso_hom_of_isLimit_fan_of_isEmpty hc
  let x := T.cover.obj.left.fromSpecResidueField t
  let s := T.cover.obj.hom ≫ c.pt.hom
  -- The Frobenius of `T` is trivial, so the point `x` of `T` is defined over `k`.
  have hT : Scheme.qPowerFrobenius k s a ha = 𝟙 _ := by
    rw [← T.act_const_ofAdd_one, Subsingleton.elim (fun _ ↦ .ofAdd 1 : ι → Multiplicative ℕ) 1,
      map_one, End.one_asHom]
  have h : IsPullback (x ≫ s) (𝟙 _) (𝟙 _) (x ≫ s) := .id_vert _
  obtain ⟨v, ⟨hv, hxv⟩, -⟩ := Scheme.existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq_self h ha
    s (𝟙 _) x (Category.comp_id _).symm (by
      have := Scheme.partialFrobenius_snd h ha
      rw [Category.comp_id, Category.id_comp] at this
      rw [this, Scheme.qPowerFrobenius_naturality k (x ≫ s) s x, hT, Category.comp_id])
  let E := externalProductPi ha hc U
  have : IsIso (E.cover.obj.hom ≫ c.pt.hom) :=
    Over.isIso_hom_of_isLimit_fan_of_isEmpty (isLimitExternalProductPiFan hc U)
  let β : E ⟶ T := homMk (ObjectProperty.homMk (Over.homMk (E.cover.obj.hom ≫ c.pt.hom ≫ v) (by
    rw [← cancel_mono c.pt.hom]
    simp only [Category.assoc]
    rw [hv, Category.comp_id]))) fun i ↦ isEmptyElim i
  refine ⟨β, ?_⟩
  obtain ⟨y, hy⟩ := (E.cover.obj.hom ≫ c.pt.hom).surjective ((x ≫ s) default)
  have hx : x default = t := T.cover.obj.left.fromSpecResidueField_apply t _
  have hβv : β.hom.hom.left = (E.cover.obj.hom ≫ c.pt.hom) ≫ v := by
    simp [β]
  exact ⟨y, by rw [hβv, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, hxv, hx]⟩

/-- **Drinfeld's lemma: covers are split by external products.** Let the `X i` be finitely many
connected schemes, smooth and geometrically connected over a finite field `k`, and let `T` be a
finite étale cover of their product with partial Frobenius maps. There are Galois covers `U i` of
the `X i` such that every point of `T` is in the image of a morphism from the external product of
the `U i` to `T` which commutes with the partial Frobenius maps. -/
theorem exists_isGalois_forall_exists_mem_range [Finite ι] [∀ i, Smooth (X i).hom]
    [∀ i, GeometricallyConnected (X i).hom] [∀ i, ConnectedSpace (X i).left]
    (T : FrobeniusCover ha hc) :
    ∃ U : ∀ i, FiniteEtaleScheme (X i).left, (∀ i, PreGaloisCategory.IsGalois (U i)) ∧
      ∀ t : T.cover.obj.left, ∃ β : externalProductPi ha hc U ⟶ T,
        t ∈ Set.range β.hom.hom.left := by
  classical
  have := Over.ConstructProducts.over_finiteProducts_of_finiteWidePullbacks (B := Spec (.of k))
  -- The motive is given explicitly, as the statement depends on the instance `Finite ι`.
  refine Fan.IsLimit.induction_splitAt (motive := fun {ι X c} hc ↦
    ∀ [Finite ι] [∀ i, Smooth (X i).hom] [∀ i, GeometricallyConnected (X i).hom]
      [∀ i, ConnectedSpace (X i).left] (T : FrobeniusCover ha hc),
      ∃ U : ∀ i, FiniteEtaleScheme (X i).left, (∀ i, PreGaloisCategory.IsGalois (U i)) ∧
        ∀ t : T.cover.obj.left, ∃ β : externalProductPi ha hc U ⟶ T,
          t ∈ Set.range β.hom.hom.left) ?_ ?_ hc T
  · intro ι _ X c hc _ _ _ _ T
    exact ⟨isEmptyElim, isEmptyElim, exists_mem_range_of_isEmpty T _⟩
  · intro ι _ X c hc i₀ c' hc' ih _ _ _ _ T
    have h := Over.isPullback_proj_lift_left hc i₀ hc'
    -- The product of the other factors is integral and normal, so that the case of two factors
    -- applies to the factor `X i₀` and this product.
    have : MorphismProperty.IsMultiplicative @Smooth.{u} := { id_mem _ := inferInstance }
    have : Smooth c'.pt.hom :=
      MorphismProperty.pt_hom_mem_of_isLimit_fan @Smooth hc' fun _ ↦ inferInstance
    have : GeometricallyConnected c'.pt.hom := .of_isLimit_fan hc'
    have : IsNormalScheme c'.pt.left := .of_smooth c'.pt.hom
    have : ConnectedSpace c'.pt.left :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := c'.pt.hom)
    have : IsIntegral c'.pt.left := Smooth.isIntegral_of_connectedSpace c'.pt.hom
    obtain ⟨U₀, V, hU₀, hUV⟩ :=
      (toEquivariantSplitAt T i₀ hc').exists_isGalois_forall_exists_isPullback h ha
    have hS := IsPullback.of_hasPullback (U₀.obj.hom ≫ (X i₀).hom) (V.obj.hom ≫ c'.pt.hom)
    obtain ⟨β, hβ₂, hβ₁, hβ⟩ := hUV hS
    have : ConnectedSpace U₀.obj.left :=
      (FiniteEtaleScheme.isConnected_iff_connectedSpace U₀).mp inferInstance
    have : Surjective β := MorphismProperty.of_isPullback hβ₁.flip (surjective_hom U₀)
    obtain ⟨ν, hν, hν₁, hγ⟩ := exists_act_of_isPullback hc' hS hβ₂ hβ₁ hβ
    let T' : FrobeniusCover ha hc' := ⟨V, ν, hν, hν₁⟩
    obtain ⟨U', hU', hT'⟩ := ih T'
    obtain ⟨U, rfl, rfl⟩ : ∃ U : ∀ i, FiniteEtaleScheme (X i).left,
        U i₀ = U₀ ∧ (fun i : {i // i ≠ i₀} ↦ U i.val) = U' :=
      ⟨(Equiv.piSplitAt i₀ _).symm (U₀, U'), by simp, funext fun i ↦ by simp [i.property]⟩
    refine ⟨U, fun i ↦ ?_, fun t ↦ ?_⟩
    · obtain rfl | hi := eq_or_ne i i₀
      exacts [hU₀, hU' ⟨i, hi⟩]
    · obtain ⟨s, rfl⟩ := β.surjective t
      obtain ⟨β', hs⟩ := hT' ((Limits.pullback.snd _ _ : _ ⟶ V.obj.left) s)
      exact exists_mem_range_of_splitAt hc' U T' hS
        (partialFrobenius_flip_comp hc' hS hβ₂ hβ₁ hβ) hγ β' hβ₁.w hβ₂ s hs

/-- **Drinfeld's lemma: connected covers are quotients of external products.** Let the `X i` be
finitely many connected schemes, smooth and geometrically connected over a finite field `k`, and let
`T` be a nonempty finite étale cover of their product with partial Frobenius maps. If the only open
and closed subsets of `T` stable under these maps are the trivial ones, then there are Galois covers
`U i` of the `X i` and a surjective morphism from their external product to `T` which commutes with
the partial Frobenius maps. -/
theorem exists_isGalois_exists_surjective [Finite ι] [DecidableEq ι] [∀ i, Smooth (X i).hom]
    [∀ i, GeometricallyConnected (X i).hom] [∀ i, ConnectedSpace (X i).left]
    (T : FrobeniusCover ha hc) [Nonempty T.cover.obj.left]
    (hT : ∀ W : Set T.cover.obj.left, IsClopen W →
      (∀ i, (T.act (Pi.mulSingle i (.ofAdd 1))).asHom ⁻¹' W = W) → W = ∅ ∨ W = Set.univ) :
    ∃ U : ∀ i, FiniteEtaleScheme (X i).left, (∀ i, PreGaloisCategory.IsGalois (U i)) ∧
      ∃ β : externalProductPi ha hc U ⟶ T, Surjective β.hom.hom.left := by
  obtain ⟨U, hU, hUT⟩ := T.exists_isGalois_forall_exists_mem_range
  obtain ⟨β, hβ⟩ := hUT (Classical.arbitrary _)
  refine ⟨U, hU, β, ⟨Set.range_eq_univ.mp ((hT _ ⟨?_, ?_⟩ fun i ↦ ?_).resolve_left ?_)⟩⟩
  · exact β.hom.hom.left.isClosedMap.isClosed_range
  · exact β.hom.hom.left.isOpenMap.isOpen_range
  · rw [← Set.image_univ, ← Scheme.image_preimage_eq_of_isPullback (isPullback_hom_left β _),
      Set.preimage_univ]
  · exact Set.Nonempty.ne_empty ⟨_, hβ⟩

end FrobeniusCover

end TauCeti.FiniteEtaleScheme
