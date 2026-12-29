/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Homomorphisms to the `σ`-centralizer

Let `G = Spec H` be an affine group over a field `K`, let `σ` be an endomorphism of a field
extension `L` of `K` whose fixed field is `K`, and let `b ∈ G(L)`. A homomorphism `T → G` of affine
groups over `K` whose image commutes with `b` induces a homomorphism `T → J_b` over `K` to the
`σ`-centralizer (`TauCeti.CommHopfAlgCat.twistedCentralizer`), because `σ` fixes the points of `G`
that come from `T(A)`. The base change `T_L → G_L` is the composite of `T_L → (J_b)_L` and the
closed immersion `(J_b)_L → G_L`. If `T → G` is a closed immersion, then so is `T → J_b`.

## Main declarations

In the namespace `TauCeti.CommHopfAlgCat`:

* `twistedCentralizerHomOfCommute`: the homomorphism `T → J_b`, on coordinate rings.
* `coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerHomOfCommute`: its description
  on points.
* `baseChange_twistedCentralizerHomOfCommute`: the factorization of `T_L → G_L` through `(J_b)_L`.
* `twistedCentralizerHomOfCommute_surjective`: closed subgroups of `G` that commute with `b` are
  closed subgroups of `J_b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u

namespace TauCeti.CommHopfAlgCat

variable {K H L T : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]
  [CommRing T] [HopfAlgebra K T]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (H →ₐ[K] L)}
  (f : H →ₐc[K] T)
  (hf : Commute (AlgHom.mapValue (Algebra.TensorProduct.includeLeft : T →ₐ[K] T ⊗[K] L)
      (toConv (f : H →ₐ[K] T)))
    (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] T ⊗[K] L) b))

variable (σ) in
include hf in
private theorem mapValue_includeLeft_mapDomain_mem (A : Type u) [CommRing A] [Algebra K A]
    (x : WithConv (T →ₐ[K] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L)
      (BialgHom.mapDomain f x) ∈ AlgHom.twistedCentralizerBaseChange σ A b := by
  have h := hf.map (AlgHom.mapValue (H := H) (Algebra.TensorProduct.map x.ofConv (.id K L)))
  rw [AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id] at h
  rw [AlgHom.mem_twistedCentralizerBaseChange_iff, AlgHom.mapValue_mapValue,
    Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]
  have h1 : BialgHom.mapDomain f x = toConv (x.ofConv.comp (f : H →ₐ[K] T)) := by
    rw [BialgHom.mapDomain_apply]
  rw [h1]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc] using h.eq

variable (σ) in
private noncomputable def pointsHomOfCommute (A : Type u) [CommRing A] [Algebra K A] :
    WithConv (T →ₐ[K] A) →* AlgHom.twistedCentralizerBaseChange σ A b :=
  ((AlgHom.mapValue (H := H) (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L)).comp
    (BialgHom.mapDomain f)).codRestrict _ (mapValue_includeLeft_mapDomain_mem σ f hf A)

private theorem coe_pointsHomOfCommute {A : Type u} [CommRing A] [Algebra K A]
    (x : WithConv (T →ₐ[K] A)) :
    (pointsHomOfCommute σ f hf A x : WithConv (H →ₐ[K] A ⊗[K] L)) =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft (BialgHom.mapDomain f x) := by
  simp only [pointsHomOfCommute, MonoidHom.codRestrict_apply, MonoidHom.comp_apply]

private theorem coe_pointsHomOfCommute_mapValue {A B : Type u} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (x : WithConv (T →ₐ[K] A)) :
    (pointsHomOfCommute σ f hf B (AlgHom.mapValue φ x) : WithConv (H →ₐ[K] B ⊗[K] L)) =
      AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L)) (pointsHomOfCommute σ f hf A x) := by
  rw [coe_pointsHomOfCommute, coe_pointsHomOfCommute, BialgHom.mapDomain_mapValue_apply,
    AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, Algebra.TensorProduct.map_comp_includeLeft]

private noncomputable def pointsMapOfCommute :
    HopfAlgebra.pointsFunctor (R := K) (H := _root_.CommHopfAlgCat.of K T) ⟶
      AlgHom.twistedCentralizerFunctor.{u, u, u, u} σ b where
  app A := GrpCat.ofHom (pointsHomOfCommute σ f hf A)
  naturality _ _ φ := AlgHom.twistedCentralizerFunctor_naturality _ φ _ _
    (coe_pointsHomOfCommute_mapValue f hf φ.hom)

/-- **Homomorphisms to the `σ`-centralizer.** Let `f` be the coordinate map of a homomorphism
`T → G` of affine groups over `K` whose image commutes with `b ∈ G(L)`. This is the coordinate map
of the induced homomorphism `T → J_b` over `K`. The canonical closed immersion `(J_b)_L → G_L` need
not descend to `K`, so the factorization of `T → G` through `J_b` is stated after base change to `L`
(`baseChange_twistedCentralizerHomOfCommute`). -/
noncomputable def twistedCentralizerHomOfCommute : twistedCentralizer hσ b →ₐc[K] T :=
  (homOfPointsMap (H := _root_.CommHopfAlgCat.of K T)
    (pointsMapOfCommute f hf ≫ (twistedCentralizerPointsIso hσ b).inv)).hom

private theorem twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerHomOfCommute
    {A : Type u} [CommRing A] [Algebra K A] (x : WithConv (T →ₐ[K] A)) :
    twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
      (twistedCentralizerHomOfCommute hσ f hf) x) = pointsHomOfCommute σ f hf A x :=
  (twistedCentralizerPointsIso_hom_app_apply hσ b (.of K A) _).symm.trans
    ((twistedCentralizerPointsIso hσ b).hom_app_mapDomain_homOfPointsMap_comp_inv
      (K := _root_.CommHopfAlgCat.of K T) (pointsMapOfCommute f hf) (.of K A) x)

/-- On points, `twistedCentralizerHomOfCommute` sends `x ∈ T(A)` to the image of `f(x) ∈ G(A)` in
`G(A ⊗[K] L)`. -/
theorem coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerHomOfCommute
    {A : Type u} [CommRing A] [Algebra K A] (x : WithConv (T →ₐ[K] A)) :
    (twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
      (twistedCentralizerHomOfCommute hσ f hf) x) : WithConv (H →ₐ[K] A ⊗[K] L)) =
    AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L)
      (BialgHom.mapDomain f x) := by
  rw [twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerHomOfCommute,
    coe_pointsHomOfCommute]

private theorem map_twistedCentralizerHomOfCommute_point (h : H) :
    Algebra.TensorProduct.map
        (twistedCentralizerHomOfCommute hσ f hf : twistedCentralizer hσ b →ₐ[K] T) (.id K L)
      ((twistedCentralizerPoint hσ b).ofConv h) = f h ⊗ₜ 1 := by
  have h1 := coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerHomOfCommute hσ f hf
    (toConv (.id K T))
  rw [coe_twistedCentralizerPointsMulEquiv] at h1
  simpa using DFunLike.congr_fun (congrArg ofConv h1) h

/-- **Factorization over `L`.** The base change `T_L → G_L` of a homomorphism whose image commutes
with `b` is the composite of the base change of `T → J_b` with `(J_b)_L → G_L`. -/
theorem baseChange_twistedCentralizerHomOfCommute (z : L ⊗[K] H) :
    (twistedCentralizerHomOfCommute hσ f hf :
        twistedCentralizer hσ b →ₐ[K] T).toLinearMap.baseChange L
          ((toBaseChangeTwistedCentralizer hσ b).hom z) =
      (f : H →ₐ[K] T).toLinearMap.baseChange L z := by
  have h (l : L) (w : twistedCentralizer hσ b ⊗[K] L) :
      (twistedCentralizerHomOfCommute hσ f hf :
          twistedCentralizer hσ b →ₐ[K] T).toLinearMap.baseChange L
        (l • Algebra.TensorProduct.comm K _ L w) =
        l • Algebra.TensorProduct.comm K _ L (Algebra.TensorProduct.map
          (twistedCentralizerHomOfCommute hσ f hf : twistedCentralizer hσ b →ₐ[K] T)
            (.id K L) w) := by
    rw [map_smul, Algebra.TensorProduct.comm_comp_map_apply,
      AlgHom.coe_tensorProduct_map_id]
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul l h' =>
    rw [toBaseChangeTwistedCentralizer_tmul, h, map_twistedCentralizerHomOfCommute_point]
    simp [TensorProduct.smul_tmul']

/-- **Closed subgroups of `G` that commute with `b` are closed subgroups of `J_b`.** -/
theorem twistedCentralizerHomOfCommute_surjective (hsurj : Function.Surjective f) :
    Function.Surjective (twistedCentralizerHomOfCommute hσ f hf) := by
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective K L
    (twistedCentralizerHomOfCommute hσ f hf : twistedCentralizer hσ b →ₐ[K] T).toLinearMap).1
      fun z ↦ ?_
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective L (g := (f : H →ₐ[K] T).toLinearMap) hsurj z
  rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.baseChange_eq_lTensor]
  exact ⟨_, baseChange_twistedCentralizerHomOfCommute hσ f hf y⟩

end TauCeti.CommHopfAlgCat
