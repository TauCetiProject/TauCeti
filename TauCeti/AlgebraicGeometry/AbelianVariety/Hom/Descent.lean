/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.FieldMap
import TauCeti.AlgebraicGeometry.AbelianScheme.Descent
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.SchemeBaseChange
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Fiber

/-!
# Fields of definition of homomorphisms of abelian varieties

Let `A` and `B` be abelian varieties over a field `K` and `L / K` a field extension. A homomorphism
`f : A_L ⟶ B_L` is defined over `K` if and only if all maps from `L` to a further extension `M` of
`K` carry `f` to the same homomorphism `A_M ⟶ B_M`. No assumption on `L / K` is needed: by descent
along `Spec L ⟶ Spec K` and rigidity, it suffices to compare the two pullbacks of `f` to
`L ⊗[K] L` at the points of its spectrum, although this ring need not be reduced.

If `L / K` is normal, it suffices that the automorphisms of `L` over `K` fix `f`; this is
`AbelianVariety.exists_hom_baseChange_eq_iff`. There are two consequences for arbitrary extensions.

* If `Spec L` is geometrically connected over `K`, then every homomorphism over `L` is defined over
  `K`. This is Chow's theorem, usually stated for primary extensions. Hence for arbitrary `L` every
  homomorphism over `L` is defined over the separable closure of `K` in `L`.
* The transports of `f` depend only on the restriction of the maps `L → M` to a finite extension of
  `K` in `L`. Since `f` is defined over the separable closure of `K` in `L`, one may assume that
  `L / K` is algebraic. Then `A_L` is the limit of the schemes `A_E` over the finite extensions `E`
  of `K` in `L`, and the morphism `A_L ⟶ B_L ⟶ B` factors through some `A_E`.

## Main results

* `AbelianVariety.exists_hom_baseChange_eq_iff_forall_homMapField_eq`: the criterion for `f` to be
  defined over `K`.
* `AbelianVariety.Hom.baseChange_bijective_of_geometricallyConnected`: Chow's theorem.
* `AbelianVariety.homMapField_val_separableClosure_bijective`: every homomorphism over `L` is
  defined over the separable closure of `K` in `L`.
* `AbelianVariety.exists_finiteDimensional_forall_homMapField_eq`: the transports of `f` depend
  only on a finite extension of `K`.

## References

* W.-L. Chow, *Abelian varieties over function fields*, Trans. Amer. Math. Soc. 78 (1955), 253–275.
* B. Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang-Néron theorem*, L'Enseignement
  Math. 52 (2006), Section 3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}
variable {L M : Type u} [Field L] [Algebra K L] [Field M] [Algebra K M]

/-- If all maps from `L` to fields over `K` carry `f` to the same homomorphism, then the pullbacks
of `f` along two points of `Spec L` with values in a field over `K` agree. -/
private theorem baseChangeHomOfComp_homBaseChangeEquiv_eq {f : A.baseChange L ⟶ B.baseChange L}
    (h : ∀ (M : Type u) [Field M] [Algebra K M] (σ τ : L →ₐ[K] M),
      homMapField σ f = homMapField τ f) {k : Type u} [Field k] {q : Spec (.of k) ⟶ Spec (.of K)}
    (x y : Spec (.of k) ⟶ Spec (.of L))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = q)
    (hy : y ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = q) :
    AbelianScheme.baseChangeHomOfComp (homBaseChangeEquiv A B _ f) x hx hx =
      AbelianScheme.baseChangeHomOfComp (homBaseChangeEquiv A B _ f) y hy hy := by
  obtain ⟨q, rfl⟩ := Spec.map_surjective q
  let : Algebra K k := q.hom.toAlgebra
  -- `x` and `y` are the spectra of homomorphisms of `K`-algebras.
  obtain ⟨σ, hσ⟩ := Spec.homEquivAlgHom.symm.surjective
    (⟨x, hx⟩ : {f // f ≫ _ = Spec.map (CommRingCat.ofHom (algebraMap K k))})
  obtain ⟨τ, hτ⟩ := Spec.homEquivAlgHom.symm.surjective
    (⟨y, hy⟩ : {f // f ≫ _ = Spec.map (CommRingCat.ofHom (algebraMap K k))})
  obtain rfl := congrArg Subtype.val hσ
  obtain rfl := congrArg Subtype.val hτ
  exact (homBaseChangeEquiv_homMapField σ f).symm.trans
    ((congrArg (homBaseChangeEquiv A B k) (h k σ τ)).trans (homBaseChangeEquiv_homMapField τ f))

/-- **The field of definition of a homomorphism.** For an arbitrary field extension `L / K`, a
homomorphism `f : A_L ⟶ B_L` is defined over `K` if and only if, for every field `M` over `K`, all
maps `L →ₐ[K] M` carry `f` to the same homomorphism `A_M ⟶ B_M`. -/
theorem exists_hom_baseChange_eq_iff_forall_homMapField_eq (f : A.baseChange L ⟶ B.baseChange L) :
    (∃ g : A ⟶ B, Hom.baseChange g L = f) ↔
      ∀ (M : Type u) [Field M] [Algebra K M] (σ τ : L →ₐ[K] M),
        homMapField σ f = homMapField τ f := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ M _ _ σ τ
    rw [homMapField_baseChange, homMapField_baseChange]
  obtain ⟨g, hg⟩ := (AbelianScheme.exists_baseChangeFunctor_map_eq_iff_forall _
    (homBaseChangeEquiv A B _ f)).mpr fun k _ x y hxy ↦
      baseChangeHomOfComp_homBaseChangeEquiv_eq h x y rfl hxy.symm
  obtain ⟨g, rfl⟩ := AbelianScheme.ofAbelianVarietyFunctor.map_surjective (X := A) (Y := B) g
  exact ⟨g, (homBaseChangeEquiv A B L).injective ((homBaseChangeEquiv_baseChange g).trans hg)⟩

/-- **Chow's theorem.** If `Spec L` is geometrically connected over `K`, then every homomorphism
`A_L ⟶ B_L` is defined over `K`, uniquely. -/
theorem Hom.baseChange_bijective_of_geometricallyConnected
    [GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap K L)))] :
    Function.Bijective fun f : A ⟶ B ↦ Hom.baseChange f L := by
  refine ⟨Hom.baseChange_injective A B L, fun f ↦ ?_⟩
  have : PreconnectedSpace ↥(pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := inferInstance
  obtain ⟨g, hg⟩ :=
    (AbelianScheme.baseChangeFunctor_map_bijective_of_preconnectedSpace_pullback _).2
      (homBaseChangeEquiv A B _ f)
  obtain ⟨g, rfl⟩ := AbelianScheme.ofAbelianVarietyFunctor.map_surjective (X := A) (Y := B) g
  exact ⟨g, (homBaseChangeEquiv A B L).injective ((homBaseChangeEquiv_baseChange g).trans hg)⟩

/-- **Chow's theorem** for a map `τ : L →ₐ[K] M` of extensions of `K`: if `Spec M` is geometrically
connected over `Spec L`, then transport along `τ` is a bijection from the homomorphisms over `L` to
those over `M`. -/
theorem homMapField_bijective_of_geometricallyConnected (τ : L →ₐ[K] M)
    [GeometricallyConnected (Spec.map (CommRingCat.ofHom (τ : L →+* M)))] :
    Function.Bijective (homMapField τ : (A.baseChange L ⟶ B.baseChange L) → _) := by
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algHom τ
  have hτ : IsScalarTower.toAlgHom K L M = τ := AlgHom.ext fun _ ↦ rfl
  have : GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap L M))) := ‹_›
  rw [← hτ]
  exact homMapField_toAlgHom_bijective_iff.mpr Hom.baseChange_bijective_of_geometricallyConnected

variable (A B L) in
/-- **Every homomorphism over `L` is defined over the separable closure of `K` in `L`**, for an
arbitrary field extension `L / K`. -/
theorem homMapField_val_separableClosure_bijective :
    Function.Bijective (homMapField (separableClosure K L).val :
      (A.baseChange (separableClosure K L) ⟶ B.baseChange (separableClosure K L)) →
        (A.baseChange L ⟶ B.baseChange L)) := by
  have : GeometricallyIrreducible
      (Spec.map (CommRingCat.ofHom ((separableClosure K L).val : separableClosure K L →+* L))) :=
    geometricallyIrreducible_Spec_of_separableClosure_eq_bot
      (separableClosure.separableClosure_eq_bot K L)
  exact homMapField_bijective_of_geometricallyConnected (separableClosure K L).val

/-- **The transports of a homomorphism depend only on a finite extension of `K`.** For
`f : A_L ⟶ B_L` there is a finite extension `E` of `K` in `L` such that two maps from `L` to a field
`M` over `K` that agree on `E` carry `f` to the same homomorphism. The extension `L / K` is
arbitrary. -/
theorem exists_finiteDimensional_forall_homMapField_eq (f : A.baseChange L ⟶ B.baseChange L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∀ (M : Type u) [Field M] [Algebra K M]
      (σ τ : L →ₐ[K] M), (∀ x ∈ E, σ x = τ x) → homMapField σ f = homMapField τ f := by
  let F := separableClosure K L
  obtain ⟨g, rfl⟩ := (homMapField_val_separableClosure_bijective A B L).2 f
  -- The morphism `A_F ⟶ B_F ⟶ B` factors through `A_E` for some finite extension `E` of `K` in `F`.
  let e : (A.baseChange F).toScheme ≅ pullback (Spec.algebraMap K F ≫ 𝟙 _) A.toOver.hom :=
    IsPullback.isoPullback (by simpa using (A.isPullback_baseChangeπ F).flip)
  obtain ⟨E, hE, v, hv, -⟩ := exists_fiberTowerMap_comp_eq A.toOver.hom (𝟙 _) B.toOver.hom
    (e.inv ≫ Hom.toSchemeHom g ≫ B.baseChangeπ F) (by
      rw [Category.assoc, Category.assoc, (B.isPullback_baseChangeπ F).w,
        Hom.toSchemeHom_comp_hom_assoc]
      simp [e, ← pullback.condition])
  rw [Iso.eq_inv_comp] at hv
  refine ⟨E.map F.val, Module.Finite.equiv (IntermediateField.equivMap _ _).toLinearEquiv,
    fun M _ _ σ τ h ↦ ?_⟩
  rw [homMapField_homMapField, homMapField_homMapField]
  apply Hom.ext_of_comp_baseChangeπ
  -- The projections `A_M ⟶ A_F ⟶ A_E` attached to `σ` and `τ` are equal.
  have hA : A.baseChangeMap (σ.comp F.val) ≫ e.hom ≫ fiberTowerMap A.toOver.hom (𝟙 _) E F =
      A.baseChangeMap (τ.comp F.val) ≫ e.hom ≫ fiberTowerMap A.toOver.hom (𝟙 _) E F := by
    have hστ : ((σ.comp F.val : F →ₐ[K] M) : F →+* M).comp (algebraMap E F) =
        ((τ.comp F.val : F →ₐ[K] M) : F →+* M).comp (algebraMap E F) :=
      RingHom.ext fun x ↦ h _ ⟨x, x.property, rfl⟩
    ext1
    · simp only [e, Category.assoc, fiberTowerMap_fst, IsPullback.isoPullback_hom_fst_assoc,
        baseChangeMap_hom_assoc, AlgHom.toRingHom_eq_coe, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, hστ]
    · simp [e]
  rw [toSchemeHom_homMapField_baseChangeπ, toSchemeHom_homMapField_baseChangeπ, ← hv,
    reassoc_of% hA]

end TauCeti.AlgebraicGeometry.AbelianVariety
