/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.RationalCurves
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.AlgebraicGeometry.Birational.RationalMap.IsoOfOpenImmersion
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Power
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.GroupTheory.Finiteness

/-!
# Homomorphisms from tori to abelian varieties

Every homomorphism from a torus to an abelian variety over a field `K` is trivial
(`TauCeti.GroupScheme.IsTorus.eq_one`). This is the field case of the statement that a
homomorphism from a torus to an abelian scheme vanishes, which makes the torus part of an extension
of an abelian scheme by a torus functorial.

The proof has four steps.

* A morphism from the torus `Spec K[t, t⁻¹]` to an abelian variety extends to the projective line,
  whose local rings are valuation rings, by the valuative criterion of properness. Morphisms from
  the projective line to an abelian variety are constant, so the morphism is constant
  (`TauCeti.AlgebraicGeometry.projectiveLine.eq_toUnit_comp_torus`). A constant homomorphism is
  trivial, which settles the multiplicative group `D_K(ℤ)`.
* For a split torus `D_K(M)` with `M` free with basis `(bᵢ)`, the identity of `M` is the sum of the
  maps `M → ℤ → M` given by the coordinates and the basis vectors. Since `D` turns sums of
  homomorphisms of character groups into products (`TauCeti.GroupScheme.diagonalizableMap_sum`),
  every homomorphism `D_K(M) ⟶ A` is a product of homomorphisms factoring through `D_K(ℤ)`
  (`TauCeti.GroupScheme.IsSplitTorus.eq_one`).
* A torus over `K` splits over the residue field `L` of a point of a member of an fppf cover
  trivialising it.
* The homomorphism is trivial after base change to `L`, hence trivial, since the projection
  `T_L ⟶ T` is flat and surjective, so an epimorphism.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.eq_toUnit_comp_torus`: a morphism from
  `Spec K[t, t⁻¹]` to an abelian variety is constant.
* `TauCeti.GroupScheme.IsSplitTorus.eq_one`: a homomorphism from a split torus to an abelian
  variety is trivial.
* `TauCeti.GroupScheme.IsTorus.eq_one`: a homomorphism from a torus to an abelian variety is
  trivial.

## References

* J. S. Milne, *Abelian varieties*: rational maps from rational varieties to abelian varieties are
  constant.
* G. Faltings and C.-L. Chai, *Degeneration of abelian varieties*: extensions of abelian schemes by
  tori.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry

universe u

namespace projectiveLine

variable {k : Type u} [Field k]

/-- **Morphisms from the torus to an abelian variety are constant.** Every morphism over `k` from
the torus `Spec k[t, t⁻¹]` to an abelian variety is its constant value at any rational point. -/
lemma eq_toUnit_comp_torus (A : AbelianVariety k) (f : Over.mk (scalingToBase k) ⟶ A.toOver)
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (scalingToBase k)) :
    f = toUnit _ ≫ p ≫ f := by
  let : (scalingBase k).Over (Spec (.of k)) := ⟨scalingToBase k⟩
  let : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  have : (torusInclusion k).IsOver (Spec (.of k)) := ⟨torusInclusion_over k⟩
  have : f.left.IsOver (Spec (.of k)) := ⟨Over.w f⟩
  have hY := Scheme.IsCurveOver.valuationRing_stalk k (projectiveLine k)
  obtain ⟨g, hg, hfg⟩ := Scheme.exists_isOver_and_comp_eq_of_isOpenImmersion
    (S := Spec (.of k)) hY (torusInclusion k) f.left
  let g' : toOver k ⟶ A.toOver := Over.homMk g hg.comp_over
  let i : Over.mk (scalingToBase k) ⟶ toOver k := Over.homMk (torusInclusion k)
  have hf : f = i ≫ g' := Over.OverMorphism.ext hfg.symm
  rw [hf, eq_toUnit_comp A g' (p ≫ i)]
  simp

end projectiveLine

namespace AbelianVariety

variable {k : Type u} [Field k]

/-- The character group `ℤ` of the multiplicative group, in the universe of the base. -/
private noncomputable abbrev gmCharacters : FGCommGrpCat.{u} :=
  FGCommGrpCat.of (Multiplicative (ULift.{u} ℤ))

/-- The group algebra `k[ℤ]` is the Laurent polynomial ring `k[t, t⁻¹]`. -/
private noncomputable def laurentAlgEquiv :
    MonoidAlgebra k gmCharacters.{u} ≃ₐ[k] LaurentPolynomial k :=
  (MonoidAlgebra.domCongr k k (AddEquiv.toMultiplicative AddEquiv.ulift)).trans
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ).symm

/-- The identification `k[t, t⁻¹] ≅ k[ℤ]` commutes with the structure maps from `k`. -/
private lemma spec_laurentAlgEquiv_comp :
    Spec.map (CommRingCat.ofHom (laurentAlgEquiv (k := k)).toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MonoidAlgebra k gmCharacters.{u}))) =
      projectiveLine.scalingToBase k := by
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext (laurentAlgEquiv (k := k)).commutes

/-- The torus `Spec k[t, t⁻¹]` over `k` is the spectrum of the group algebra `k[ℤ]`. -/
private noncomputable def gmIso₁ :
    Over.mk (projectiveLine.scalingToBase k) ≅
      (Spec (.of (MonoidAlgebra k gmCharacters.{u}))).asOver (Spec (.of k)) :=
  Over.isoMk (Scheme.Spec.mapIso (laurentAlgEquiv (k := k)).toRingEquiv.toCommRingCatIso.op)
    spec_laurentAlgEquiv_comp

/-- The spectrum of `k[ℤ]` is the underlying scheme of the diagonalizable group `D(ℤ)` over `k`. -/
private noncomputable def gmIso₂ :
    (Spec (.of (MonoidAlgebra k gmCharacters.{u}))).asOver (Spec (.of k)) ≅
      (DiagonalizableGroup.groupScheme k gmCharacters.{u}).X :=
  (DiagonalizableGroup.groupSchemeIsoSpec (R := k) gmCharacters.{u}).symm

/-- The diagonalizable group `D(ℤ)` over `k` is the base change of `D(ℤ)` over `ℤ`. -/
private noncomputable def gmIso₃ :
    (DiagonalizableGroup.groupScheme k gmCharacters.{u}).X ≅
      (GroupScheme.diagonalizable (Spec (.of k)) (ULift.{u} ℤ)).X :=
  (Grp.forget _).mapIso (GroupScheme.diagonalizableSpecIso (ULift.{u} ℤ) k).symm

/-- The torus `Spec k[t, t⁻¹]` over `k` is the multiplicative group `D_k(ℤ)`. -/
private noncomputable def gmIso :
    Over.mk (projectiveLine.scalingToBase k) ≅
      (GroupScheme.diagonalizable (Spec (.of k)) (ULift.{u} ℤ)).X :=
  gmIso₁ ≪≫ gmIso₂ ≪≫ gmIso₃

/-- Every homomorphism from the multiplicative group to an abelian variety is trivial. -/
private theorem diagonalizable_ulift_int_eq_one (A : AbelianVariety k)
    (f : (GroupScheme.diagonalizable (Spec (.of k)) (ULift.{u} ℤ)).X ⟶ A.toOver) [IsMonHom f] :
    f = 1 := by
  let p : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (projectiveLine.scalingToBase k) :=
    Over.homMk (projectiveLine.scalingUnit k) (projectiveLine.scalingUnit_over k)
  have h := projectiveLine.eq_toUnit_comp_torus A (gmIso.hom ≫ f) p
  refine eq_one_of_toUnit_comp_eq (IsMonHom.one_hom f) (p ≫ gmIso.hom ≫ f) ?_
  rw [← cancel_epi gmIso.hom, ← Category.assoc, comp_toUnit]
  exact h.symm

/-- Every homomorphism from a split torus `D_k(M)` to an abelian variety is trivial: the identity
of `M` is a sum of maps factoring through `ℤ`, one for each element of a basis. -/
private theorem diagonalizable_eq_one_of_free (A : AbelianVariety k) (M : Type u)
    [AddCommGroup M] [AddGroup.FG M] [Module.Free ℤ M]
    (f : (GroupScheme.diagonalizable (Spec (.of k)) M).X ⟶ A.toOver) [IsMonHom f] : f = 1 := by
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr ‹_›
  let b := Module.Free.chooseBasis ℤ M
  let c : Module.Free.ChooseBasisIndex ℤ M → M →+ ULift.{u} ℤ := fun i ↦
    AddEquiv.ulift.symm.toAddMonoidHom.comp (b.coord i).toAddMonoidHom
  let e : Module.Free.ChooseBasisIndex ℤ M → ULift.{u} ℤ →+ M := fun i ↦
    (zmultiplesHom M (b i)).comp AddEquiv.ulift.toAddMonoidHom
  have hsum : ∑ i, (e i).comp (c i) = AddMonoidHom.id M := by
    ext x
    simp [e, c]
  have h := GroupScheme.diagonalizableMap_sum (S := Spec (.of k)) Finset.univ
    fun i ↦ (e i).comp (c i)
  rw [hsum, GroupScheme.diagonalizableMap_id, Grp.id_hom_hom] at h
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = ∏ i, (GroupScheme.diagonalizableMap _ ((e i).comp (c i))).hom.hom ≫ f := by
      rw [h, MonObj.prod_comp]
    _ = 1 := Finset.prod_eq_one fun i _ ↦ by
      rw [GroupScheme.diagonalizableMap_comp, Grp.comp_hom_hom, Category.assoc,
        diagonalizable_ulift_int_eq_one A ((GroupScheme.diagonalizableMap _ (c i)).hom.hom ≫ f),
        MonObj.comp_one]

end AbelianVariety

end TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

variable {K : Type u} [Field K] {T : Grp (Over (Spec (.of K)))}

/-- **Every homomorphism from a split torus to an abelian variety is trivial.** -/
theorem IsSplitTorus.eq_one (hT : IsSplitTorus T) {A : AbelianVariety K} (f : T.X ⟶ A.toOver)
    [IsMonHom f] : f = 1 := by
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := isSplitTorus_iff.mp hT
  calc f = e.hom.hom.hom ≫ e.inv.hom.hom ≫ f := by
        rw [← Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.id_comp]
    _ = 1 := by
      rw [AbelianVariety.diagonalizable_eq_one_of_free A M (e.inv.hom.hom ≫ f), MonObj.comp_one]

/-- **Every homomorphism from a torus to an abelian variety is trivial.** A torus over `K` splits
over the residue field `L` of a point of a member of an fppf cover trivialising it; there the
homomorphism is trivial, and it descends along the faithfully flat morphism `Spec L ⟶ Spec K`. -/
theorem IsTorus.eq_one (hT : IsTorus T) {A : AbelianVariety K} (f : T.X ⟶ A.toOver)
    [IsMonHom f] : f = 1 := by
  obtain ⟨𝒰, h𝒰⟩ := isTorus_iff.mp hT
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage.{u} := inferInstanceAs
    (Scheme.JointlySurjective (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  obtain ⟨i, u, -⟩ := 𝒰.exists_eq (IsLocalRing.closedPoint K)
  let L := (𝒰.X i).residueField u
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((𝒰.X i).fromSpecResidueField u ≫ 𝒰.f i)
  let : Algebra K L := φ.hom.toAlgebra
  let q := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hq : q = (𝒰.X i).fromSpecResidueField u ≫ 𝒰.f i := hφ
  -- the base change of `T` to `L` is split
  have hsplit : IsSplitTorus ((Over.pullback q).mapGrp.obj T) := by
    rw [hq]
    exact ((h𝒰 i).baseChange _).of_iso
      ((Over.mapGrpPullbackComp ((𝒰.X i).fromSpecResidueField u) (𝒰.f i)).app T).symm
  -- so the base change of `f` is trivial
  have key : ∀ (B : Grp (Over (Spec (.of L)))), Grp.mk (A.baseChange L).toOver = B →
      ∀ g : (Over.pullback q).mapGrp.obj T ⟶ B, g.hom.hom = 1 := by
    rintro B rfl g
    exact hsplit.eq_one g.hom.hom
  have hL : (Over.pullback q).map f = (Over.pullback q).map 1 := by
    have h := key _ (congrArg (CommGrp.forget₂Grp _).obj
      (AbelianVariety.commGrpMk_baseChange_toOver A L))
      ((Over.pullback q).mapGrp.map (Grp.ofHom f))
    rw [Functor.mapGrp_map_hom_hom, Grp.ofHom_hom_hom] at h
    rw [h, Functor.map_one]
    -- the two units agree up to unfolding the group structure of `Functor.mapGrp`
    rfl
  -- and the projection `T_L ⟶ T` is an epimorphism
  have : Flat q := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  have : Surjective q :=
    inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst T.X.hom q)]
  have hfst (g : T.X ⟶ A.toOver) :
      ((Over.pullback q).map g).left ≫ pullback.fst A.toOver.hom q =
        pullback.fst T.X.hom q ≫ g.left := by
    simp
  rw [← hfst, ← hfst, hL]

end TauCeti.GroupScheme
