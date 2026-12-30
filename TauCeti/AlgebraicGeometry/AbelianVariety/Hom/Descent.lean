/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.FieldMap
import TauCeti.AlgebraicGeometry.AbelianScheme.Descent
import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.SchemeBaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.FieldTheory.Galois.Restriction

/-!
# Fields of definition of homomorphisms of abelian varieties

Let `A` and `B` be abelian varieties over a field `K` and `L / K` a field extension. A homomorphism
`f : A_L ⟶ B_L` is defined over `K` if and only if all maps from `L` to a further extension `M` of
`K` carry `f` to the same homomorphism `A_M ⟶ B_M`. No assumption on `L / K` is needed: by descent
along `Spec L ⟶ Spec K` and rigidity, it suffices to compare the two pullbacks of `f` to
`L ⊗[K] L` at the points of its spectrum, although this ring need not be reduced.

There are three consequences.

* If `L / K` is normal, `f` is defined over `K` if and only if it is fixed by the automorphisms of
  `L` over `K`. In particular nothing is asked if `L / K` is purely inseparable.
* If `Spec L` is geometrically connected over `K`, then every homomorphism over `L` is defined over
  `K`. This is Chow's theorem, usually stated for primary extensions. Hence for arbitrary `L` every
  homomorphism over `L` is defined over the separable closure of `K` in `L`.
* The locus of `Spec (L ⊗[K] L)` on which the two pullbacks of `f` agree is cut out by an
  idempotent, which involves only finitely many elements of `L`. Applied over the separable closure
  of `K` in `L`, where `f` is already defined, this shows that the transports of `f` depend only on
  the restriction of the maps `L → M` to a finite extension of `K` in `L`.

## Main results

* `AbelianVariety.exists_hom_baseChange_eq_iff`: the criterion for `f` to be defined over `K`.
* `AbelianVariety.exists_hom_baseChange_eq_iff_of_normal`: the criterion for normal extensions.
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

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj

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
theorem exists_hom_baseChange_eq_iff (f : A.baseChange L ⟶ B.baseChange L) :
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

/-- The condition that `σ` and `τ` carry `f` to the same homomorphism is one equation
`∑ σ(aᵢ) τ(bᵢ) = 1`, for an element `e = ∑ aᵢ ⊗ bᵢ` of `L ⊗[K] L` depending only on `f`. -/
private theorem exists_forall_homMapField_eq_iff (f : A.baseChange L ⟶ B.baseChange L) :
    ∃ e : L ⊗[K] L, ∀ (M : Type u) [Field M] [Algebra K M] (σ τ : L →ₐ[K] M),
      homMapField σ f = homMapField τ f ↔ Algebra.TensorProduct.productMap σ τ e = 1 := by
  -- The two pullbacks of `f` to `Spec (L ⊗[K] L)`.
  let F (i : L →ₐ[K] L ⊗[K] L) := AbelianScheme.baseChangeHomOfComp (homBaseChangeEquiv A B _ f)
    (Spec.map (CommRingCat.ofHom (i : L →+* L ⊗[K] L))) (Spec.map_algHom_comp_map_algebraMap i)
    (Spec.map_algHom_comp_map_algebraMap i)
  obtain ⟨e, -, he⟩ := AbelianScheme.exists_isIdempotentElem_forall_baseChange_eq_iff
    (F Algebra.TensorProduct.includeLeft) (F Algebra.TensorProduct.includeRight)
  refine ⟨e, fun M _ _ σ τ ↦ ?_⟩
  let φ := Algebra.TensorProduct.productMap σ τ
  have hφ (i : L →ₐ[K] L ⊗[K] L) (ρ : L →ₐ[K] M) (hi : φ.comp i = ρ) :
      AbelianScheme.baseChangeHomOfComp (F i) (Spec.map (CommRingCat.ofHom (φ : L ⊗[K] L →+* M)))
        (Spec.map_algHom_comp_map_algebraMap φ) (Spec.map_algHom_comp_map_algebraMap φ) =
      homBaseChangeEquiv A B _ (homMapField ρ f) := by
    subst hi
    rw [homBaseChangeEquiv_homMapField]
    refine (AbelianScheme.baseChangeHomOfComp_baseChangeHomOfComp ..).trans ?_
    congr 1
    exact (Spec.map_comp _ _).symm
  rw [← (homBaseChangeEquiv A B M).apply_eq_iff_eq,
    ← hφ _ σ (Algebra.TensorProduct.productMap_left σ τ),
    ← hφ _ τ (Algebra.TensorProduct.productMap_right σ τ), AbelianScheme.baseChangeHomOfComp_eq_iff]
  exact he M (CommRingCat.ofHom (φ : L ⊗[K] L →+* M))

/-- **Galois descent of homomorphisms.** For a normal extension `L / K`, a homomorphism
`f : A_L ⟶ B_L` is defined over `K` if and only if it is fixed by every automorphism of `L` over
`K`. The extension need not be separable or finite. -/
theorem exists_hom_baseChange_eq_iff_of_normal [Normal K L] (f : A.baseChange L ⟶ B.baseChange L) :
    (∃ g : A ⟶ B, Hom.baseChange g L = f) ↔
      ∀ σ : L ≃ₐ[K] L, homMapField σ.toAlgHom f = f := by
  rw [exists_hom_baseChange_eq_iff]
  refine ⟨fun h σ ↦ by simpa using h L σ.toAlgHom (AlgHom.id K L), fun h M _ _ σ τ ↦ ?_⟩
  obtain ⟨ρ, rfl⟩ := σ.exists_comp_eq_of_normal τ
  rw [← homMapField_homMapField]
  exact congrArg _ (h ρ).symm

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
  have : IsScalarTower K L M := .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  have : GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap L M))) := ‹_›
  exact homMapField_toAlgHom_bijective_iff.mpr Hom.baseChange_bijective_of_geometricallyConnected

variable (A B L) in
/-- **Every homomorphism over `L` is defined over the separable closure of `K` in `L`**, for an
arbitrary field extension `L / K`. -/
theorem homMapField_val_separableClosure_bijective :
    Function.Bijective (homMapField (separableClosure K L).val :
      (A.baseChange (separableClosure K L) ⟶ B.baseChange (separableClosure K L)) →
        (A.baseChange L ⟶ B.baseChange L)) :=
  have : GeometricallyIrreducible
      (Spec.map (CommRingCat.ofHom (algebraMap (separableClosure K L) L))) :=
    geometricallyIrreducible_Spec_of_separableClosure_eq_bot
      (separableClosure.separableClosure_eq_bot K L)
  homMapField_toAlgHom_bijective_iff.mpr Hom.baseChange_bijective_of_geometricallyConnected

/-- The transports of `f` depend only on the restriction of the maps `L → M` to a finitely generated
extension of `K` in `L`. This is improved in
`AbelianVariety.exists_finiteDimensional_forall_homMapField_eq`. -/
private theorem exists_fg_forall_homMapField_eq (f : A.baseChange L ⟶ B.baseChange L) :
    ∃ E : IntermediateField K L, E.FG ∧ ∀ (M : Type u) [Field M] [Algebra K M]
      (σ τ : L →ₐ[K] M), (∀ x ∈ E, σ x = τ x) → homMapField σ f = homMapField τ f := by
  obtain ⟨e, he⟩ := exists_forall_homMapField_eq_iff f
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset e
  classical
  refine ⟨IntermediateField.adjoin K (s.image Prod.snd : Finset L),
    IntermediateField.fg_adjoin_finset _, fun M _ _ σ τ h ↦ (he M σ τ).mpr ?_⟩
  have h₁ := (he L (.id K L) (.id K L)).mp rfl
  rw [map_sum] at h₁ ⊢
  rw [← map_one σ, ← h₁, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := h i.2 (IntermediateField.subset_adjoin K _ (by simpa using ⟨i.1, hi⟩))
  simp [this]

/-- **The transports of a homomorphism depend only on a finite extension of `K`.** For
`f : A_L ⟶ B_L` there is a finite extension `E` of `K` in `L` such that two maps from `L` to a field
`M` over `K` that agree on `E` carry `f` to the same homomorphism. The extension `L / K` is
arbitrary. -/
theorem exists_finiteDimensional_forall_homMapField_eq (f : A.baseChange L ⟶ B.baseChange L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∀ (M : Type u) [Field M] [Algebra K M]
      (σ τ : L →ₐ[K] M), (∀ x ∈ E, σ x = τ x) → homMapField σ f = homMapField τ f := by
  obtain ⟨g, rfl⟩ := (homMapField_val_separableClosure_bijective A B L).2 f
  obtain ⟨E, ⟨t, rfl⟩, h⟩ := exists_fg_forall_homMapField_eq g
  have : FiniteDimensional K (IntermediateField.adjoin K (t : Set (separableClosure K L))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine ⟨(IntermediateField.adjoin K t).map (separableClosure K L).val,
    Module.Finite.equiv (IntermediateField.equivMap _ _).toLinearEquiv, fun M _ _ σ τ hστ ↦ ?_⟩
  rw [homMapField_homMapField, homMapField_homMapField]
  exact h M _ _ fun x hx ↦ hστ _ ⟨x, hx, rfl⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
