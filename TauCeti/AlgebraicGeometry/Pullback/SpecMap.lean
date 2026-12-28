/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Pullback of schemes along `Spec.map`

Mathlib's `CategoryTheory.Over.pullbackId` and `CategoryTheory.Over.pullbackComp` compare the
pullback functors on `Over` categories along an identity morphism and along a composite. This
file reads those comparisons through `Spec`: `Spec.map` takes an identity ring map to an
identity morphism of schemes and a composite `f ≫ g` to `Spec.map g ≫ Spec.map f`, so pullback
along `Spec.map (𝟙 R)` is the identity functor on schemes over `Spec R`, and pullback along
`Spec.map (f ≫ g)` is the composite of pullback along `Spec.map f` with pullback along
`Spec.map g`.

These two comparisons mention neither affineness nor group objects: they are statements about
arbitrary schemes over an affine base, and they are the underlying comparisons of the base-change
functors on affine group schemes in
`TauCeti/AlgebraicGeometry/AffineGroupScheme/BaseChange/Basic.lean`.

The same pullback along `Spec.map` of a ring map `k → K` carries affine charts: if `Spec A` is an
open subscheme of `X` over `Spec k`, then `Spec (A ⊗[k] K)` is an open subscheme of the base
change `X ×_k Spec K`, over `Spec K`.

Extension of coefficients `R[X] → S[X]` along an `R`-algebra `S` is a pushout of commutative
rings, so `Spec S[X]` is the base change `Spec R[X] ×_{Spec R} Spec S` of the affine line.

A split scheme `Spec (ι → L)`, with `ι` finite, stays split after base change to a commutative
`L`-algebra `F`, with model `Spec (ι → F)` and compatibility with both pullback projections.

## Main declarations

* `TauCeti.AlgebraicGeometry.Over.pullbackSpecMapId`: pullback along `Spec.map (𝟙 R)` is the
  identity functor.
* `TauCeti.AlgebraicGeometry.Over.pullbackSpecMapComp`: pullback along `Spec.map (f ≫ g)` is a
  composite of pullbacks.
* `TauCeti.AlgebraicGeometry.SpecMap_ofHom_comp`: `Spec.map` turns a composite of ring
  homomorphisms into a composite of morphisms of schemes.
* `TauCeti.AlgebraicGeometry.exists_isOpenImmersion_tensorProduct_of_isPullback`: the base change
  of an affine chart is an affine chart of the base change.
* `TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial`: `Spec S[X]` is the base change of
  `Spec R[X]` along `Spec S ⟶ Spec R`.
* `TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv`: an `R`-algebra isomorphism identifies the
  spectra over `Spec R`.
* `TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv`: an algebra equivalence
  identifies an affine base change over its new base.
* `TauCeti.AlgebraicGeometry.homMk_SpecMap_comp_pullbackSpecIsoOfAlgEquiv_inv`: this identification
  is natural in the algebra.
* `TauCeti.AlgebraicGeometry.isPullback_SpecMap_of_algEquiv`: an isomorphism `T ⊗[R] B ≃ₐ[T] C`
  exhibits `Spec C` as the base change of `Spec B`.
* `CategoryTheory.IsPullback.exists_split`: a scheme split over a commutative ring stays split
  after affine base change, with the same finite index type.
* `TauCeti.AlgebraicGeometry.exists_isPullback_of_algEquiv_tensorProduct`: an affine scheme over
  `Spec S` whose algebra of functions is `S ⊗[R] A` is the base change of `Spec A`.
* `TauCeti.AlgebraicGeometry.tensorProductChart`: affine charts `Spec A ⟶ X` and `Spec B ⟶ Y`
  over an affine chart `Spec C ⟶ Z` give an affine chart `Spec (A ⊗[C] B)` of a fibre product of
  `X ⟶ Z ⟵ Y`, whose image is the intersection of the preimages of the two charts
  (`TauCeti.AlgebraicGeometry.range_tensorProductChart`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti

namespace AlgebraicGeometry

universe u v

variable {R S T : CommRingCat.{u}}

/-- Pullback along `Spec.map (𝟙 R)` is the identity functor on schemes over `Spec R`. -/
noncomputable def Over.pullbackSpecMapId :
    Over.pullback (Spec.map (𝟙 R)) ≅ 𝟭 (Over (Spec R)) :=
  eqToIso (by simp only [Spec.map_id]) ≪≫ Over.pullbackId

/-- Pullback along `Spec.map (f ≫ g)` is pullback along `Spec.map f` followed by pullback along
`Spec.map g`. -/
noncomputable def Over.pullbackSpecMapComp (f : R ⟶ S) (g : S ⟶ T) :
    Over.pullback (Spec.map (f ≫ g)) ≅
      Over.pullback (Spec.map f) ⋙ Over.pullback (Spec.map g) :=
  eqToIso (by simp only [Spec.map_comp]) ≪≫ Over.pullbackComp (Spec.map g) (Spec.map f)

/-- `Spec.map` turns a composite `g.comp f = h` of ring homomorphisms into a composite of morphisms
of schemes. With `rfl` for the equation this normalises chains of `Spec.map (CommRingCat.ofHom _)`.
-/
@[reassoc]
theorem SpecMap_ofHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B}
    {g : B →+* C} {h : A →+* C} (hgf : g.comp f = h) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom h) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hgf]

/-- **The base change of an affine chart is an affine chart of the base change.** Let
`φ : Spec A ⟶ X` be an open immersion of schemes over `Spec k`, and let `Y = X ×_k Spec K` be a
base change of `X`. Then `Spec (A ⊗[k] K)` is an open subscheme of `Y`, over `Spec K`. -/
theorem exists_isOpenImmersion_tensorProduct_of_isPullback {k A K : Type u} [CommRing k]
    [CommRing A] [CommRing K] [Algebra k A] [Algebra k K] {X Y : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {φ : Spec (.of A) ⟶ X} [IsOpenImmersion φ]
    (hφ : φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A))) {g : Y ⟶ X}
    {q : Y ⟶ Spec (.of K)} (H : IsPullback g q f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    ∃ ι : Spec (.of (A ⊗[k] K)) ⟶ Y, IsOpenImmersion ι ∧
      ι ≫ q = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[k] A ⊗[k] K).toRingHom) := by
  refine ⟨(pullbackSpecIso k A K).inv ≫ (pullback.congrHom hφ.symm rfl).hom ≫
    (pullbackRightPullbackFstIso _ _ _).inv ≫ pullback.snd _ _ ≫ H.isoPullback.inv,
    inferInstance, ?_⟩
  simp

section Polynomial

open scoped Polynomial

/-- **Base change of the affine line**: for an `R`-algebra `S`, the square formed by extension of
coefficients `Spec S[X] ⟶ Spec R[X]`, the structure morphisms and `Spec S ⟶ Spec R` is a
pullback, that is, `Spec S[X] = Spec R[X] ×_{Spec R} Spec S`. -/
lemma isPullback_SpecMap_polynomial (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R S))))
      (Spec.map (CommRingCat.ofHom (algebraMap S S[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  -- `R[X] → S[X]` is the algebra map of the non-instance `Polynomial.algebra`, which makes
  -- `R[X] ⊗[R] S = S[X]` a pushout of commutative rings.
  let := Polynomial.algebra R S
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R S R[X] S[X]).flip

/-- Extension of polynomial coefficients commutes with the structure morphisms to the
spectra of the coefficient rings. -/
@[reassoc]
theorem SpecMap_polynomial_comp_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) :
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f)) ≫ Spec.algebraMap R R[X] =
      Spec.algebraMap S S[X] ≫ Spec.map (CommRingCat.ofHom f) :=
  letI : Algebra R S := f.toAlgebra
  (isPullback_SpecMap_polynomial R S).w

end Polynomial

/-- An `R`-algebra isomorphism `B ≃ₐ[R] C` identifies `Spec B` with `Spec C` as schemes over
`Spec R`. -/
noncomputable def overSpecIsoOfAlgEquiv {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) :
    Over.mk (Spec.algebraMap R B) ≅ Over.mk (Spec.algebraMap R C) :=
  Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op) (by
    simp only [Over.mk_hom, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
      Spec.algebraMap, ← Spec.map_comp]
    -- The structure maps agree since `e.symm` is an `R`-algebra map.
    refine congrArg Spec.map ?_
    ext r
    exact e.symm.commutes r)

/-- The underlying map of `overSpecIsoOfAlgEquiv e` is the spectrum map of `e.symm`. -/
@[simp]
theorem overSpecIsoOfAlgEquiv_hom_left {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) :
    (overSpecIsoOfAlgEquiv e).hom.left = Spec.map (CommRingCat.ofHom e.symm.toRingHom) :=
  (rfl)

/-- The inverse comparison is the spectrum map of the algebra equivalence. -/
@[simp]
theorem overSpecIsoOfAlgEquiv_inv_left {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) :
    (overSpecIsoOfAlgEquiv e).inv.left = Spec.map (CommRingCat.ofHom e.toRingHom) :=
  (rfl)

/-- An algebraic identification of a base-changed algebra induces an isomorphism over the
new affine base. No finiteness or étaleness assumptions are needed for this transport. -/
noncomputable def pullbackSpecIsoOfAlgEquiv (R B T C : Type u)
    [CommRing R] [CommRing B] [CommRing T] [CommRing C]
    [Algebra R B] [Algebra R T] [Algebra T C]
    (e : T ⊗[R] B ≃ₐ[T] C) :
    Over.mk (pullback.snd (Spec.algebraMap R B) (Spec.algebraMap R T)) ≅
      Over.mk (Spec.algebraMap T C) := by
  let e₁ : Over.mk (pullback.snd (Spec.algebraMap R B) (Spec.algebraMap R T)) ≅
      Over.mk (Spec.algebraMap T (T ⊗[R] B)) :=
    Over.isoMk (pullbackSymmetry _ _ ≪≫ pullbackSpecIso R T B) (by
      simp [Spec.algebraMap, pullbackSpecIso_hom_fst'])
  exact e₁ ≪≫ overSpecIsoOfAlgEquiv e

/-- The underlying map of the affine base-change isomorphism is the standard pullback
comparison followed by the spectrum map of the inverse algebra equivalence. -/
@[simp]
theorem pullbackSpecIsoOfAlgEquiv_hom_left (R B T C : Type u)
    [CommRing R] [CommRing B] [CommRing T] [CommRing C]
    [Algebra R B] [Algebra R T] [Algebra T C]
    (e : T ⊗[R] B ≃ₐ[T] C) :
    (pullbackSpecIsoOfAlgEquiv R B T C e).hom.left =
      (pullbackSymmetry (Spec.algebraMap R B) (Spec.algebraMap R T)).hom ≫
        (pullbackSpecIso R T B).hom ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) :=
  (rfl)

/-- The underlying map of the inverse of the affine base-change isomorphism is the spectrum map of
the algebra equivalence followed by the inverse of the standard pullback comparison. -/
@[simp]
theorem pullbackSpecIsoOfAlgEquiv_inv_left (R B T C : Type u)
    [CommRing R] [CommRing B] [CommRing T] [CommRing C]
    [Algebra R B] [Algebra R T] [Algebra T C]
    (e : T ⊗[R] B ≃ₐ[T] C) :
    (pullbackSpecIsoOfAlgEquiv R B T C e).inv.left =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (pullbackSpecIso R T B).inv ≫
        (pullbackSymmetry (Spec.algebraMap R B) (Spec.algebraMap R T)).inv :=
  (rfl)

/-- The affine base-change isomorphisms are natural in the algebra: if `g : C →ₐ[T] C'` is the
extension of scalars of `f : B →ₐ[R] B'`, then `Spec g` is the pullback of `Spec f`. -/
@[reassoc]
theorem homMk_SpecMap_comp_pullbackSpecIsoOfAlgEquiv_inv {R B B' T C C' : Type u}
    [CommRing R] [CommRing B] [CommRing B'] [CommRing T] [CommRing C] [CommRing C']
    [Algebra R B] [Algebra R B'] [Algebra R T] [Algebra T C] [Algebra T C'] (e : T ⊗[R] B ≃ₐ[T] C)
    (e' : T ⊗[R] B' ≃ₐ[T] C') (f : B →ₐ[R] B') (g : C →ₐ[T] C')
    (h : ∀ b, g (e (1 ⊗ₜ b)) = e' (1 ⊗ₜ f b)) :
    Over.homMk (U := Over.mk (Spec.algebraMap T C')) (V := Over.mk (Spec.algebraMap T C))
        (Spec.map (CommRingCat.ofHom (g : C →+* C')))
        (by simp only [Over.mk_hom, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          AlgHom.comp_algebraMap]) ≫
        (pullbackSpecIsoOfAlgEquiv R B T C e).inv =
      (pullbackSpecIsoOfAlgEquiv R B' T C' e').inv ≫
        (Over.pullback (Spec.algebraMap R T)).map
          (Over.homMk (U := Over.mk (Spec.algebraMap R B')) (V := Over.mk (Spec.algebraMap R B))
            (Spec.map (CommRingCat.ofHom (f : B →+* B')))
            (by simp only [Over.mk_hom, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
              AlgHom.comp_algebraMap])) := by
  ext1
  apply pullback.hom_ext
  · simp only [Over.comp_left, Over.homMk_left, pullbackSpecIsoOfAlgEquiv_inv_left, Category.assoc,
      Over.pullback_map_left, Over.mk_hom, pullback.lift_fst, pullbackSymmetry_inv_comp_fst,
      pullbackSymmetry_inv_comp_fst_assoc, pullbackSpecIso_inv_snd, pullbackSpecIso_inv_snd_assoc,
      SpecMap_ofHom_comp rfl]
    exact congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) (RingHom.ext h)
  · simp only [Over.comp_left, Over.homMk_left, pullbackSpecIsoOfAlgEquiv_inv_left, Category.assoc,
      Over.pullback_map_left, Over.mk_hom, pullback.lift_snd, pullbackSymmetry_inv_comp_snd,
      pullbackSpecIso_inv_fst, SpecMap_ofHom_comp rfl]
    refine congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) (RingHom.ext fun t ↦ ?_)
    -- Both sides are the structure map of the `T`-algebra `C'`.
    exact (congrArg g (e.commutes t)).trans ((g.commutes t).trans (e'.commutes t).symm)

/-- An isomorphism `e : T ⊗[R] B ≃ₐ[T] C` of `T`-algebras exhibits `Spec C` as the base change of
`Spec B` along `Spec T ⟶ Spec R`, with projection to `Spec B` given by `b ↦ e (1 ⊗ b)`. -/
theorem isPullback_SpecMap_of_algEquiv {R B T C : Type u} [CommRing R] [CommRing B] [CommRing T]
    [CommRing C] [Algebra R B] [Algebra R T] [Algebra T C] (e : T ⊗[R] B ≃ₐ[T] C) :
    IsPullback (Spec.map (CommRingCat.ofHom (e.toAlgHom.toRingHom.comp
        (Algebra.TensorProduct.includeRight : B →ₐ[R] T ⊗[R] B).toRingHom)))
      (Spec.algebraMap T C) (Spec.algebraMap R B) (Spec.algebraMap R T) := by
  have : IsIso (CommRingCat.ofHom e.toAlgHom.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 e.bijective
  -- Paste the isomorphism `Spec e` over `Spec T` with the cartesian square of the tensor product.
  have he : IsPullback (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)) (Spec.algebraMap T C)
      (Spec.algebraMap T (T ⊗[R] B)) (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) e.toAlgHom.comp_algebraMap⟩
  have h := he.paste_horiz (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R T B)).flip
  rwa [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h

/-- If `V` is affine over `Spec S` and `Γ(V, ⊤) ≅ S ⊗[R] A` as `S`-algebras, then `V` is the base
change of `Spec A` along `Spec S ⟶ Spec R`. -/
theorem exists_isPullback_of_algEquiv_tensorProduct {R S A : Type u} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] {V : Scheme.{u}} [IsAffine V] (v : V ⟶ Spec (.of S))
    [Algebra S Γ(V, ⊤)]
    (halg : algebraMap S Γ(V, ⊤) = ((Scheme.ΓSpecIso (.of S)).inv ≫ v.appTop).hom)
    (e : Γ(V, ⊤) ≃ₐ[S] S ⊗[R] A) :
    ∃ top : V ⟶ Spec (.of A), IsPullback top v (Spec.algebraMap R A) (Spec.algebraMap R S) := by
  have hv : V.isoSpec.hom ≫ Spec.algebraMap S Γ(V, ⊤) = v := by
    simp [Spec.algebraMap, halg, Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc,
      Scheme.isoSpec_Spec_hom]
  let i : Over.mk v ≅ Over.mk (pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R S)) :=
    Over.isoMk (g := Over.mk (Spec.algebraMap S Γ(V, ⊤))) V.isoSpec hv ≪≫
      (pullbackSpecIsoOfAlgEquiv R A S Γ(V, ⊤) e.symm).symm
  have hi : i.hom.left ≫ pullback.snd _ _ = v := Over.w i.hom
  exact ⟨i.hom.left ≫ pullback.fst _ _, .of_iso_pullback
    ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hi]⟩ ((Over.forget _).mapIso i) rfl hi⟩

/-- **A split scheme stays split after base change.** If `s : S ⟶ Spec L` is identified with
`Spec (ι → L) ⟶ Spec L` for a finite type `ι`, then every base change `s' : S' ⟶ Spec F` of `s`
along `Spec F ⟶ Spec L` is identified with `Spec (ι → F) ⟶ Spec F`, compatibly with the projection
to `S`. -/
theorem _root_.CategoryTheory.IsPullback.exists_split {L F : Type (max u v)}
    [CommRing L] [CommRing F] [Algebra L F] {ι : Type v} [Finite ι]
    {S S' : Scheme.{max u v}} {s : S ⟶ Spec (.of L)} {s' : S' ⟶ Spec (.of F)} {p : S' ⟶ S}
    (H : IsPullback p s' s (Spec.algebraMap L F)) (e : S ≅ Spec (.of (ι → L)))
    (he : e.hom ≫ Spec.algebraMap L (ι → L) = s) :
    ∃ e' : S' ≅ Spec (.of (ι → F)), e'.hom ≫ Spec.algebraMap F (ι → F) = s' ∧
      e'.hom ≫ Spec.algebraMap (ι → L) (ι → F) = p ≫ e.hom := by
  classical
  let _ := Fintype.ofFinite ι
  have H' : IsPullback (p ≫ e.hom) s' (Spec.algebraMap L (ι → L)) (Spec.algebraMap L F) := by
    simpa using H.paste_horiz (IsPullback.of_horiz_isIso (snd := s)
      (f := Spec.algebraMap L (ι → L)) (g := 𝟙 _) ⟨by rw [he, Category.comp_id]⟩)
  let eP := TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv L (ι → L) F (ι → F)
    (Algebra.TensorProduct.piScalarRight L F F ι)
  refine ⟨H'.isoPullback ≪≫ (Over.forget _).mapIso eP, ?_, ?_⟩
  · have := Over.w eP.hom
    simp only [Over.mk_hom] at this
    simp [this]
  · have hpi : Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.piScalarRight L F F ι).symm.toRingHom) ≫
        Spec.algebraMap (ι → L) (ι → F) =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
      rw [← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
      apply (Algebra.TensorProduct.piScalarRight L F F ι).injective
      ext i
      simp [Algebra.smul_def]
      rfl
    simp only [Iso.trans_hom, Functor.mapIso_hom, Over.forget_map, eP,
      TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv_hom_left, Category.assoc]
    rw [hpi]
    simp

section TensorProductChart

variable {X Y Z P : Scheme.{u}} {g₁ : X ⟶ Z} {g₂ : Y ⟶ Z} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
  (hP : IsPullback p₁ p₂ g₁ g₂) {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra C A] [Algebra C B] {iA : Spec (.of A) ⟶ X} {iB : Spec (.of B) ⟶ Y}
  {iC : Spec (.of C) ⟶ Z}
  (hA : Spec.map (CommRingCat.ofHom (algebraMap C A)) ≫ iC = iA ≫ g₁)
  (hB : Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫ iC = iB ≫ g₂)

/-- The affine chart `Spec (A ⊗[C] B) ⟶ P` of a fibre product `P` of `X ⟶ Z ⟵ Y`, built from
affine charts `Spec A ⟶ X` and `Spec B ⟶ Y` lying over an affine chart `Spec C ⟶ Z`. -/
noncomputable def tensorProductChart : Spec (.of (A ⊗[C] B)) ⟶ P :=
  (pullbackSpecIso C A B).inv ≫ pullback.map _ _ _ _ iA iB iC hA hB ≫ hP.isoPullback.inv

/-- The tensor-product chart of a fibre product of open charts is an open chart. -/
instance [IsOpenImmersion iA] [IsOpenImmersion iB] [IsOpenImmersion iC] :
    IsOpenImmersion (tensorProductChart hP hA hB) := by
  unfold tensorProductChart
  infer_instance

/-- The first projection of the tensor-product chart is the chart of `X` on the left factor. -/
@[reassoc (attr := simp)]
theorem tensorProductChart_fst : tensorProductChart hP hA hB ≫ p₁ =
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ iA := by
  simp [tensorProductChart]

/-- The second projection of the tensor-product chart is the chart of `Y` on the right factor. -/
@[reassoc (attr := simp)]
theorem tensorProductChart_snd : tensorProductChart hP hA hB ≫ p₂ = Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := C) (A := A) (B := B)).toRingHom) ≫ iB := by
  simp [tensorProductChart]

/-- The image of the tensor-product chart consists of the points whose projections lie in the
images of the charts of `X` and of `Y`. -/
theorem range_tensorProductChart [Mono iC] :
    Set.range (tensorProductChart hP hA hB) = p₁ ⁻¹' Set.range iA ∩ p₂ ⁻¹' Set.range iB := by
  have h : Set.range (tensorProductChart hP hA hB) =
      hP.isoPullback.hom ⁻¹' Set.range (pullback.map _ _ _ _ iA iB iC hA hB) := by
    rw [tensorProductChart, Scheme.Hom.comp_base, TopCat.coe_comp,
      (pullbackSpecIso C A B).inv.surjective.range_comp, Scheme.Hom.comp_base, TopCat.coe_comp,
      Set.range_comp]
    exact hP.isoPullback.symm.schemeIsoToHomeo.image_eq_preimage_symm _
  rw [h, Scheme.Pullback.range_map]
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, ← Scheme.Hom.comp_apply,
    hP.isoPullback_hom_fst, hP.isoPullback_hom_snd]

end TensorProductChart

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A pullback of schemes with affine coordinates is the spectrum of the tensor product,
compatibly with both projections. -/
theorem exists_pullback_isoSpec_tensorProduct
    {H Q M : Scheme.{u}} (q : Q ⟶ H) (s : M ⟶ H)
    (R A B : CommRingCat.{u}) [Algebra R A] [Algebra R B]
    (e0 : H ≅ Spec R) (eB : Q ≅ Spec B) (eA : M ≅ Spec A)
    (hB : q ≫ e0.hom = eB.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hA : s ≫ e0.hom = eA.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ i : pullback q s ≅ Spec (.of (A ⊗[R] B)),
      i.inv ≫ pullback.fst q s = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom) ≫ eB.inv ∧
      i.inv ≫ pullback.snd q s = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B)) ≫ eA.inv := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let a := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let j : pullback q s ≅ pullback b a :=
    asIso (pullback.map q s b a eB.hom eA.hom e0.hom hB hA)
  let i := j ≪≫ pullbackSymmetry b a ≪≫ pullbackSpecIso R A B
  refine ⟨i, ?_, ?_⟩
  · apply (cancel_epi i.hom).mp
    simp [i, j, a, b]
  · apply (cancel_epi i.hom).mp
    simp [i, j, a, b]

/-- In affine coordinates, base change of a morphism is the spectrum of its tensor product map. -/
theorem nonempty_pullbackMap_arrowIso_specMap_tensorProduct
    {H P Q M : Scheme.{u}} (g : P ⟶ Q) (q : Q ⟶ H) (s : M ⟶ H)
    (R A B C : CommRingCat.{u}) [Algebra R A] [Algebra R B] [Algebra R C]
    (φ : B →ₐ[R] C) (e0 : H ≅ Spec R) (eB : Q ≅ Spec B)
    (eC : P ≅ Spec C) (eA : M ≅ Spec A)
    (hB : q ≫ e0.hom = eB.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hC : g ≫ eB.hom = eC.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (hA : s ≫ e0.hom = eA.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    Nonempty (Arrow.mk (pullback.map (g ≫ q) s q s g (𝟙 _) (𝟙 _)
      (by simp) (by simp)) ≅ Arrow.mk (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id R A) φ).toRingHom))) := by
  have hc : (g ≫ q) ≫ e0.hom =
      eC.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    rw [Category.assoc, hB, ← Category.assoc, hC, Category.assoc]
    rw [← Spec.map_comp]
    congr 1
    exact congrArg (fun k : R →+* C ↦ Spec.map (CommRingCat.ofHom k)) φ.comp_algebraMap
  obtain ⟨iB, hb₁, hb₂⟩ := exists_pullback_isoSpec_tensorProduct q s R A B e0 eB eA hB hA
  obtain ⟨iC, hc₁, hc₂⟩ := exists_pullback_isoSpec_tensorProduct (g ≫ q) s R A C e0 eC eA hc hA
  let ψ := Algebra.TensorProduct.map (AlgHom.id R A) φ
  let sψ := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have hRight : sψ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : C →ₐ[R] A ⊗[R] C).toRingHom) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    dsimp [sψ]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hLeft : sψ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B)) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] C)) := by
    dsimp [sψ]
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [ψ]
  have hh : sψ ≫ iB.inv = iC.inv ≫
      pullback.map (g ≫ q) s q s g (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [hb₁, reassoc_of% hRight, reassoc_of% hc₁]
      rw [← cancel_mono eB.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hC, Iso.inv_hom_id_assoc]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [hb₂, ← Category.assoc, hLeft, hc₂]
  refine ⟨Arrow.isoMk' _ sψ iC iB ?_⟩
  rw [← cancel_epi iC.inv, ← cancel_mono iB.inv]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using hh


end AlgebraicGeometry.Scheme.Hom
