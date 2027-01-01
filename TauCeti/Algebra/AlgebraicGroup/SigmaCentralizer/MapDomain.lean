/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
import TauCeti.RingTheory.TensorProduct.Injective

/-!
# Functoriality of the `σ`-centralizer in the group

Let `L / K` be an extension of fields and let `σ` be an endomorphism of `L` over `K` whose fixed
elements lie in `K`. Let `G → G'` be a homomorphism of affine groups over `K` which maps
`b ∈ G(L)` to `b' ∈ G'(L)`. If `g b = b σ(g)`, then the image `g'` of `g` satisfies
`g' b' = b' σ(g')`. So there is a homomorphism `J_b → J_{b'}` of affine groups over `K`. Over `L` it
is the restriction of `G_L → G'_L` to the closed subgroups `(J_b)_L` and `(J_{b'})_L`.

If `G → G'` is a closed immersion, then so is `J_b → J_{b'}`, and `J_b(A)` is the intersection of
`J_{b'}(A)` and `G(A ⊗[K] L)` in `G'(A ⊗[K] L)` for every commutative `K`-algebra `A`. We show that
`J_b → J_{b'}` is an isomorphism if and only if the subgroup `(J_{b'})_L` of `G'_L` is contained in
`G_L`. This allows one to replace `G'` by a subgroup which contains `(J_{b'})_L`, for instance by
the centralizer of a Newton morphism.

## Main definitions

* `TauCeti.CommHopfAlgCat.twistedCentralizerMap`: the homomorphism `J_b → J_{b'}`.

## Main results

* `TauCeti.CommHopfAlgCat.coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap`:
  its effect on points.
* `TauCeti.CommHopfAlgCat.toBaseChangeTwistedCentralizer_comp_baseChangeMap_twistedCentralizerMap`:
  over `L` it is the restriction of `G_L → G'_L`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerMap_surjective`: it is a closed immersion if `G → G'`
  is.
* `TauCeti.CommHopfAlgCat.isIso_twistedCentralizerMap_iff`: for a closed immersion `G → G'` it is an
  isomorphism if and only if `(J_{b'})_L` is contained in `G_L`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

section Ring

variable {K H H' H'' L : Type u} [Field K] [Ring H] [HopfAlgebra K H] [Ring H'] [HopfAlgebra K H']
  [Ring H''] [HopfAlgebra K H''] [Field L] [Algebra K L] {σ : L →ₐ[K] L}
  (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (f : H' →ₐc[K] H)
  {b : WithConv (H →ₐ[K] L)} {b' : WithConv (H' →ₐ[K] L)} (h : BialgHom.mapDomain f b = b')

/-- **Functoriality of the `σ`-centralizer in the group.** Let `f` be the coordinate map of a
homomorphism `G → G'` of affine groups over `K` which maps `b ∈ G(L)` to `b' ∈ G'(L)`. This is the
coordinate map of the induced homomorphism `J_b → J_{b'}`. On points it sends `g` to the image of
`g` under `G → G'` (`coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap`). -/
noncomputable def twistedCentralizerMap :
    twistedCentralizer hσ b' ⟶ twistedCentralizer hσ b :=
  homOfPointsMap ((twistedCentralizerPointsIso hσ b).hom ≫
    AlgHom.twistedCentralizerFunctorMapDomain σ f h ≫ (twistedCentralizerPointsIso hσ b').inv)

/-- `twistedCentralizerMap hσ f h` is the coordinate map of the morphism of functors
`AlgHom.twistedCentralizerFunctorMapDomain σ f h`. -/
theorem twistedCentralizerMap_def : twistedCentralizerMap hσ f h =
    homOfPointsMap ((twistedCentralizerPointsIso hσ b).hom ≫
      AlgHom.twistedCentralizerFunctorMapDomain σ f h ≫ (twistedCentralizerPointsIso hσ b').inv) :=
  (rfl)

variable {A : Type u} [CommRing A] [Algebra K A]

/-- **The homomorphism `J_b → J_{b'}` on points** sends the point that corresponds to
`g ∈ J_b(A)` to the point that corresponds to the image of `g` under `G → G'`. -/
-- `simp↓`: use this before `BialgHom.mapDomain_apply` rewrites the inner `BialgHom.mapDomain`.
@[simp↓]
theorem coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap
    (x : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    (twistedCentralizerPointsMulEquiv hσ b' A
        (BialgHom.mapDomain (twistedCentralizerMap hσ f h).hom x) :
          WithConv (H' →ₐ[K] A ⊗[K] L)) =
      BialgHom.mapDomain f
        (twistedCentralizerPointsMulEquiv hσ b A x : WithConv (H →ₐ[K] A ⊗[K] L)) := by
  rw [← AlgHom.coe_twistedCentralizerBaseChangeMapDomain_apply σ f h]
  refine congrArg Subtype.val ?_
  rw [twistedCentralizerMap_def, ← Category.assoc,
    ← twistedCentralizerPointsIso_hom_app_apply hσ b' (.of K A),
    ← twistedCentralizerPointsIso_hom_app_apply hσ b (.of K A)]
  refine ((twistedCentralizerPointsIso hσ b').hom_app_mapDomain_homOfPointsMap_comp_inv
    ((twistedCentralizerPointsIso hσ b).hom ≫ AlgHom.twistedCentralizerFunctorMapDomain σ f h)
    (.of K A) x).trans ?_
  rw [NatTrans.comp_app, AlgHom.twistedCentralizerFunctorMapDomain_app]
  -- Both sides are now the value of a composite of group homomorphisms at `x`.
  rfl

/-- The homomorphism `J_b → J_{b'}` maps the universal point of `J_b` to the image under `G → G'`.
In coordinates, `twistedCentralizerMap hσ f h ⊗ id` maps the universal point of `J_{b'}` to the
image under `G → G'` of the universal point of `J_b`. -/
theorem mapValue_map_twistedCentralizerMap_twistedCentralizerPoint :
    AlgHom.mapValue (Algebra.TensorProduct.map (twistedCentralizerMap hσ f h).hom.toAlgHom
        (.id K L)) (twistedCentralizerPoint hσ b') =
      BialgHom.mapDomain f (twistedCentralizerPoint hσ b) := by
  have key := coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap hσ f h
    (toConv (.id K _))
  rw [coe_twistedCentralizerPointsMulEquiv hσ b'] at key
  simpa only [coe_twistedCentralizerPointsMulEquiv, BialgHom.mapDomain_apply, ofConv_toConv,
    AlgHom.id_comp, Algebra.TensorProduct.map_id, AlgHom.mapValue_id, MonoidHom.id_apply] using key

/-- The coordinate map of `J_b → J_{b'}` on the coordinates of the universal points: the value of
the universal point of `J_{b'}` at a function `x` on `G'` is mapped to the value of the universal
point of `J_b` at the restriction of `x` to `G`. -/
theorem map_twistedCentralizerMap_twistedCentralizerPoint (x : H') :
    Algebra.TensorProduct.map (twistedCentralizerMap hσ f h).hom.toAlgHom (.id K L)
        ((twistedCentralizerPoint hσ b').ofConv x) =
      (twistedCentralizerPoint hσ b).ofConv (f x) := by
  have := congr(($(mapValue_map_twistedCentralizerMap_twistedCentralizerPoint hσ f h)).ofConv x)
  rwa [AlgHom.mapValue_apply, BialgHom.mapDomain_apply_apply] at this

/-- The identity of `G` induces the identity of `J_b`. -/
@[simp]
theorem twistedCentralizerMap_id (h : BialgHom.mapDomain (.id K H) b = b) :
    twistedCentralizerMap hσ (.id K H) h = 𝟙 _ :=
  twistedCentralizer_hom_ext hσ fun A _ _ x ↦ Subtype.ext <| by
    simp only [coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap,
      hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The homomorphism `J_b → J_{b''}` for a composite `G → G' → G''` is the composite of the
homomorphisms `J_b → J_{b'}` and `J_{b'} → J_{b''}`. -/
@[reassoc]
theorem twistedCentralizerMap_comp (f' : H'' →ₐc[K] H') {b'' : WithConv (H'' →ₐ[K] L)}
    (h' : BialgHom.mapDomain f' b' = b'') (h'' : BialgHom.mapDomain (f.comp f') b = b'') :
    twistedCentralizerMap hσ (f.comp f') h'' =
      twistedCentralizerMap hσ f' h' ≫ twistedCentralizerMap hσ f h :=
  twistedCentralizer_hom_ext hσ fun A _ _ x ↦ Subtype.ext <| by
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap]

/-- **Closed immersions.** If `G → G'` is a closed immersion, then so is `J_b → J_{b'}`. -/
theorem twistedCentralizerMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (twistedCentralizerMap hσ f h).hom := by
  let φ := (twistedCentralizerMap hσ f h).hom.toAlgHom
  have hφ : Algebra.TensorProduct.map φ (.id K L) =
      (Algebra.TensorProduct.map φ.range.val (.id K L)).comp
        (Algebra.TensorProduct.map φ.rangeRestrict (.id K L)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.val_comp_rangeRestrict, AlgHom.id_comp]
  -- The coordinates of the universal point of `J_b` come from those of `J_{b'}`.
  refine (AlgHom.range_eq_top φ).1 <|
    eq_top_of_forall_twistedCentralizerPoint_mem_range hσ b fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_twistedCentralizerMap_twistedCentralizerPoint hσ f h]
  exact ⟨_, (DFunLike.congr_fun hφ _).symm⟩

end Ring

section CommRing

variable {K H H' L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [CommRing H']
  [HopfAlgebra K H'] [Field L] [Algebra K L] {σ : L →ₐ[K] L}
  (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (f : H' →ₐc[K] H)
  {b : WithConv (H →ₐ[K] L)} {b' : WithConv (H' →ₐ[K] L)} (h : BialgHom.mapDomain f b = b')

/-- **Over `L`, the homomorphism `J_b → J_{b'}` is the restriction of `G → G'`**: the composite
`(J_b)_L → (J_{b'})_L → G'_L` is the composite `(J_b)_L → G_L → G'_L`. -/
@[reassoc]
theorem toBaseChangeTwistedCentralizer_comp_baseChangeMap_twistedCentralizerMap :
    toBaseChangeTwistedCentralizer hσ b' ≫
        baseChangeMap (K := L) (twistedCentralizerMap hσ f h) =
      baseChangeMap (K := L) (_root_.CommHopfAlgCat.ofHom f) ≫
        toBaseChangeTwistedCentralizer hσ b := by
  refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun z ↦ ?_)
  induction z using TensorProduct.inductionOn with
  | tmul l x =>
    have hc := Algebra.TensorProduct.comm_comp_map_apply (twistedCentralizerMap hσ f h).hom.toAlgHom
      (.id K L) ((twistedCentralizerPoint hσ b').ofConv x)
    rw [map_twistedCentralizerMap_twistedCentralizerPoint, AlgHom.coe_tensorProduct_map_id] at hc
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    -- The values of the three coordinate maps at a pure tensor.
    rw [baseChangeMap_apply_tmul, toBaseChangeTwistedCentralizer_tmul,
      toBaseChangeTwistedCentralizer_tmul]
    simp only [map_smul, hom_baseChangeMap, BialgHom.coe_tensorProduct_map_id]
    -- On elements, `Algebra.TensorProduct.comm` is `TensorProduct.comm`, which is used in `hc`.
    exact congrArg (l • ·) hc.symm
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- **When `J_b → J_{b'}` is an isomorphism.** Let `G → G'` be a closed immersion which maps `b` to
`b'`. The homomorphism `J_b → J_{b'}` is an isomorphism if and only if the closed subgroup
`(J_{b'})_L` of `G'_L` is contained in `G_L`, that is, if all functions on `G'` which vanish on `G`
vanish on `(J_{b'})_L`. -/
theorem isIso_twistedCentralizerMap_iff (hf : Function.Surjective f) :
    IsIso (twistedCentralizerMap hσ f h) ↔
      ∀ x, f x = 0 → (toBaseChangeTwistedCentralizer hσ b').hom (1 ⊗ₜ x) = 0 := by
  have hker (x : H') : (toBaseChangeTwistedCentralizer hσ b').hom (1 ⊗ₜ x) = 0 ↔
      (twistedCentralizerPoint hσ b').ofConv x = 0 := by
    rw [toBaseChangeTwistedCentralizer_tmul, one_smul]
    exact map_eq_zero_iff _ (Algebra.TensorProduct.comm K _ L).injective
  simp only [hker]
  refine ⟨fun hiso x hx ↦ ?_, fun hx ↦ isIso_of_bijective_points _ fun A _ _ ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · have hinj := Algebra.TensorProduct.map_id_injective (H := L)
      (twistedCentralizerMap hσ f h).hom.toAlgHom
      ((ConcreteCategory.isIso_iff_bijective (twistedCentralizerMap hσ f h)).1 hiso).1
    refine hinj ?_
    rw [map_twistedCentralizerMap_twistedCentralizerPoint, hx, map_zero, map_zero]
  · intro p q hpq
    refine BialgHom.mapDomain_injective_of_surjective _ (twistedCentralizerMap_surjective hσ f h hf)
      ?_
    rwa [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
  · let g := (twistedCentralizerPointsMulEquiv hσ b' A y : WithConv (H' →ₐ[K] A ⊗[K] L))
    -- The point `g` of `J_{b'}(A)` vanishes on the kernel of `f`, so it is a point of `G`.
    have hg (x : H') (h0 : f x = 0) : g.ofConv x = 0 := by
      simp only [g, coe_twistedCentralizerPointsMulEquiv, AlgHom.mapValue_apply, ofConv_toConv,
        AlgHom.comp_apply, hx x h0, map_zero]
    obtain ⟨g₀, hg₀⟩ : ∃ g₀, BialgHom.mapDomain f g₀ = g :=
      ⟨toConv (AlgHom.liftOfSurjective (f : H' →ₐ[K] H) hf g.ofConv hg),
        (BialgHom.mapDomain_apply _ _).trans
          (WithConv.ext (AlgHom.liftOfSurjective_comp _ _ _ _))⟩
    have hmem : g₀ ∈ AlgHom.twistedCentralizerBaseChange σ A b := by
      rw [← AlgHom.mapDomain_mem_twistedCentralizerBaseChange_iff σ
        (BialgHom.mapDomain_injective_of_surjective f hf), h, hg₀]
      exact Subtype.property _
    refine ⟨(twistedCentralizerPointsMulEquiv hσ b A).symm ⟨g₀, hmem⟩, ?_⟩
    refine (twistedCentralizerPointsMulEquiv hσ b' A).injective (Subtype.ext ?_)
    refine (congrArg _ (congrArg _ (BialgHom.mapDomain_apply _ _).symm)).trans ?_
    rw [coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap,
      MulEquiv.apply_symm_apply, hg₀]

end CommRing

end TauCeti.CommHopfAlgCat
