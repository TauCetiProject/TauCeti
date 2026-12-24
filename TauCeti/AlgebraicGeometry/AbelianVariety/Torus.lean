/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.RationalCurves
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.LaurentTorus
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Power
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
  trivial, which settles the multiplicative group `D_K(ℤ)`, identified with the torus by
  `TauCeti.GroupScheme.scalingBaseIsoDiagonalizable`.
* For a split torus `D_K(M)` with `M` free with basis `(bᵢ)`, the identity of `M` is the sum of the
  maps `M → ℤ → M` given by the coordinates and the basis vectors. Since `D` turns sums of
  homomorphisms of character groups into products (`TauCeti.GroupScheme.diagonalizableMap_sum`),
  every homomorphism `D_K(M) ⟶ A` is a product of homomorphisms factoring through `D_K(ℤ)`
  (`TauCeti.GroupScheme.IsSplitTorus.eq_one`).
* A torus over `K` splits over the residue field `L` of a point of a member of an fppf cover
  trivialising it.
* The homomorphism is trivial after base change to `L`, hence trivial, since pullback along the
  flat, surjective and quasi-compact morphism `Spec L ⟶ Spec K` is faithful.

## Main results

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

namespace AbelianVariety

variable {k : Type u} [Field k]

/-- Every homomorphism from the multiplicative group to an abelian variety is trivial. -/
private theorem diagonalizable_ulift_int_eq_one (A : AbelianVariety k)
    (f : (GroupScheme.diagonalizable (Spec (.of k)) (ULift.{u} ℤ)).X ⟶ A.toOver) [IsMonHom f] :
    f = 1 := by
  let e := GroupScheme.scalingBaseIsoDiagonalizable k
  let p := projectiveLine.unitOver k
  have h := projectiveLine.eq_toUnit_comp_torus A (e.hom ≫ f) p
  refine eq_one_of_toUnit_comp_eq (IsMonHom.one_hom f) (p ≫ e.hom ≫ f) ?_
  rw [← cancel_epi e.hom, ← Category.assoc, comp_toUnit]
  exact h.symm

/-- Every homomorphism from a split torus `D_k(M)` to an abelian variety is trivial. -/
private theorem diagonalizable_eq_one_of_free (A : AbelianVariety k) (M : Type u)
    [AddCommGroup M] [AddGroup.FG M] [Module.Free ℤ M]
    (f : (GroupScheme.diagonalizable (Spec (.of k)) M).X ⟶ A.toOver) [IsMonHom f] : f = 1 := by
  -- the identity of `M` is a sum of maps factoring through `ℤ`, one for each basis element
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

/-- **Every homomorphism from a torus to an abelian variety is trivial.** -/
theorem IsTorus.eq_one (hT : IsTorus T) {A : AbelianVariety K} (f : T.X ⟶ A.toOver)
    [IsMonHom f] : f = 1 := by
  -- `T` splits over the residue field `L` of a point of a member of a trivialising fppf cover
  obtain ⟨𝒰, h𝒰⟩ := isTorus_iff.mp hT
  -- `Scheme.fppfPrecoverage` is by definition the precoverage of
  -- `@Flat ⊓ @LocallyOfFinitePresentation`, and instance search does not unfold it
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage.{u} := inferInstanceAs
    (Scheme.JointlySurjective (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  obtain ⟨i, u, -⟩ := 𝒰.exists_eq (IsLocalRing.closedPoint K)
  let L := (𝒰.X i).residueField u
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((𝒰.X i).fromSpecResidueField u ≫ 𝒰.f i)
  let : Algebra K L := φ.hom.toAlgebra
  let q := Spec.map (CommRingCat.ofHom (algebraMap K L))
  -- by definition, `algebraMap K L` is `φ.hom` and `CommRingCat.ofHom φ.hom` is `φ`
  have hq : q = (𝒰.X i).fromSpecResidueField u ≫ 𝒰.f i := hφ
  -- the base change of `T` to `L` is split
  have hsplit : IsSplitTorus ((Over.pullback q).mapGrp.obj T) := by
    rw [hq]
    exact ((h𝒰 i).baseChange _).of_iso
      ((Over.mapGrpPullbackComp ((𝒰.X i).fromSpecResidueField u) (𝒰.f i)).app T).symm
  -- so the base change of `f` is trivial. `IsSplitTorus.eq_one` needs a morphism to the abelian
  -- variety `A.baseChange L`, but the base change of `f` lands in the pullback of `A` (they are
  -- equal by `hA` below). Stating `key` for every `B` equal to the former lets `rintro B rfl`
  -- transport along that equality without casting morphisms
  have key : ∀ (B : Grp (Over (Spec (.of L)))), Grp.mk (A.baseChange L).toOver = B →
      ∀ g : (Over.pullback q).mapGrp.obj T ⟶ B, g.hom.hom = 1 := by
    rintro B rfl g
    exact hsplit.eq_one g.hom.hom
  -- `CommGrp.forget₂Grp` sends `CommGrp.mk X` to `Grp.mk X` and `mapCommGrp.obj` to `mapGrp.obj`,
  -- both by definition, so this is the image of `commGrpMk_baseChange_toOver` under `forget₂Grp`
  have hA : Grp.mk (A.baseChange L).toOver = (Over.pullback q).mapGrp.obj (Grp.mk A.toOver) :=
    congrArg (CommGrp.forget₂Grp _).obj (AbelianVariety.commGrpMk_baseChange_toOver A L)
  have hL : (Over.pullback q).map f = (Over.pullback q).map 1 := by
    have h := key _ hA ((Over.pullback q).mapGrp.map (Grp.ofHom f))
    rw [Functor.mapGrp_map_hom_hom, Grp.ofHom_hom_hom] at h
    rw [h, Functor.map_one]
    -- the two units agree up to unfolding the group structure of `Functor.mapGrp`
    rfl
  -- and pullback along the flat surjective quasi-compact morphism `q` is faithful
  have : Flat q := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  have : Surjective q :=
    inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  have : QuasiCompact q :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  exact (Over.pullback q).map_injective hL

end TauCeti.GroupScheme
