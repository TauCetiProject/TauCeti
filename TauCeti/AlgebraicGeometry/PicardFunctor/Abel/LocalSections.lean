/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.HighDegree
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity

/-!
# Local sections of high-degree Abel--Jacobi morphisms

For a smooth proper geometrically connected pointed curve over a field, a Picard fppf class over
a Noetherian affine test scheme can be represented by a line bundle. If its degree exceeds
`2g - 2`, the affine-local lifting theorem produces relative effective Cartier divisors
representing that class on an open neighborhood. Translation by the marked divisor gives the same
lifting property for normalized Abel classes over a Noetherian affine test scheme.
Applying representability gives affine Zariski local sections of the actual Abel--Jacobi morphism
over a locally Noetherian Picard representative.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8 and §9.3.
* J. S. Milne, *Jacobian Varieties*, §§4–5.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]

local notation "f" => (C ↘ Spec (CommRingCat.of k))
local notation "g" => (Spec.algebraMap k R)
local notation "Taff" => (Over.mk (Spec.algebraMap k R))

/-- Over a Noetherian affine test scheme `Spec R`, a degree-`d` Picard fppf class lifts to a
degree-`d` effective Cartier divisor over an affine neighborhood of each point when
`d > 2g - 2`. -/
theorem exists_isAffineOpen_abelMapOfDegreeToPicardDegreeFppf_app_eq_of_two_mul_genus_sub_two_lt
    {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ f = 𝟙 _)
    (d : ℕ)
    (hg : letI : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
        Scheme.Modules.finiteDimensional_cohomology_of_smooth (InvertibleSheaf.trivial C).obj 1
      2 * (C.genus k : ℤ) - 2 < d)
    (σ : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op Taff)) (p : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, IsAffineOpen U ∧ p ∈ U ∧
      let T' : Over (Spec (.of k)) := Over.mk (U.ι ≫ g)
      let j : T' ⟶ Taff := Over.homMk U.ι
      ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T'),
        (abelMapOfDegreeToPicardDegreeFppf f d).app (op T') (ULift.up D) =
          (relativePicardDegreeFppfSubfunctor f d).toFunctor.map j.op σ := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral f
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton f
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀
    (hasTrivialRigidifiedAutomorphisms_of_universallyClosed f x₀ hx₀)
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    ((relativePicardToFppfSheaf f).app (op Taff))).surjective σ.val
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f (op Taff) a
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have hd (y : Spec (.of R)) :
      let π := pullback.fst g f
      letI := π.fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback (π.fiberι y)).obj L).eulerDegree
        ((Spec (.of R)).residueField y) = d := by
    dsimp only
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk]
    refine (relativePicardFiberDegree_mk_eq_eulerDegree_pullback f (T := Over.mk g)
      ((Spec (.of R)).fromSpecResidueField y) (LineBundleClass.mk L)).symm.trans ?_
    refine (relativePicardFppfSheafDegree_toFppfSheaf f (T := op Taff)
      ((Spec (.of R)).fromSpecResidueField y) (LineBundleClass.mk L)).symm.trans ?_
    rw [ha]
    exact (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f σ.val).mp σ.property _
  obtain ⟨U, hU, hp, D, hD⟩ :=
    exists_isAffineOpen_abelMap_app_eq_of_two_mul_genus_sub_two_lt L d hg hd p
  refine ⟨U, hU, hp, D, Subtype.ext ?_⟩
  let j : Over.mk (U.ι ≫ g) ⟶ Taff := Over.homMk U.ι
  simp only [abelMapOfDegreeToPicardDegreeFppf_app_val, Subfunctor.toFunctor_map,
    TypeCat.ofHom_apply]
  rw [← ha, ← relativePicardToFppfSheafOfMul_app_mk]
  exact (congrArg ((relativePicardToFppfSheafOfMul f).app (op (Over.mk (U.ι ≫ g)))) hD).trans
    (ConcreteCategory.congr_hom ((relativePicardToFppfSheafOfMul f).naturality j.op) _)

/-- Over a Noetherian affine test scheme `Spec R`, a degree-zero Picard fppf class lifts through
the normalized Abel map to a degree-`d` effective Cartier divisor over an affine neighborhood
of each point when `d > 2g - 2`. -/
theorem exists_isAffineOpen_abelJacobiMapOfDegreeToPicZeroFppf_app_eq_of_two_mul_genus_sub_two_lt
    {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ f = 𝟙 _)
    (d : ℕ)
    (hg : letI : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
        Scheme.Modules.finiteDimensional_cohomology_of_smooth (InvertibleSheaf.trivial C).obj 1
      2 * (C.genus k : ℤ) - 2 < d)
    (σ : (relativePicardDegreeZeroFppfSheaf f).obj.obj (op Taff)) (p : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, IsAffineOpen U ∧ p ∈ U ∧
      let T' : Over (Spec (.of k)) := Over.mk (U.ι ≫ g)
      let j : T' ⟶ Taff := Over.homMk U.ι
      ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T'),
        (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op T') (ULift.up D) =
          (relativePicardDegreeZeroFppfSheaf f).obj.map j.op σ := by
  let B (Q : (Over (Spec (.of k)))ᵒᵖ) :
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj Q :=
    ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d Q⟩
  let b (Q : (Over (Spec (.of k)))ᵒᵖ) :=
    (abelMapOfDegreeToPicardDegreeFppf f d).app Q (ULift.up (B Q))
  let a := relativePicardDegreeTranslateEquiv f 0 d (zero_add _) (b (op Taff))
    ((relativePicardDegreeZeroFppfSheafIso f).hom.app (op Taff) σ)
  obtain ⟨U, hU, hp, D, hD⟩ :=
    exists_isAffineOpen_abelMapOfDegreeToPicardDegreeFppf_app_eq_of_two_mul_genus_sub_two_lt
      hx₀ d hg a p
  refine ⟨U, hU, hp, D, ?_⟩
  let j : Over.mk (U.ι ≫ g) ⟶ Taff := Over.homMk U.ι
  apply abelJacobiMapOfDegreeToPicZeroFppf_app_eq_of_translate f hx₀ D
    ((relativePicardDegreeZeroFppfSheaf f).obj.map j.op σ)
  rw [hD]
  apply Subtype.ext
  simp only [Subfunctor.toFunctor_map, TypeCat.ofHom_apply, a,
    relativePicardDegreeTranslateEquiv_apply_val, relativePicardDegreeZeroFppfSheafIso_hom_app_val]
  have hσ := NatTrans.naturality_apply (relativePicardDegreeZeroFppfSheafι f).hom j.op σ
  have hb := relativePicardFppfSheaf_map_abelMapOfDegreeToPicardDegreeFppf_app f j.op (B (op Taff))
  rw [relativeEffectiveCartierDegreeSubfunctor_map_pow_basePoint f hx₀ d j.op] at hb
  exact (((relativePicardFppfSheaf f).obj.map j.op).hom.map_add _ _).trans
    (congrArg₂ (· + ·) hσ.symm hb)

section Represented

variable {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ (C ↘ Spec (.of k)) = 𝟙 _)
    {d : ℕ} {D J : Over (Spec (.of k))}
    (rD : (relativeEffectiveCartierDegreeSubfunctor
      (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy D)
    (hPic : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
      forget AddCommGrpCat).RepresentableBy J)
    [IsLocallyNoetherian J.left]

/-- A normalized Abel morphism of degree greater than `2g - 2` on a pointed curve admits
affine local sections over a locally Noetherian Picard representative. -/
theorem exists_openImmersion_comp_abelJacobiMorphismOfDegree
    (hg : letI : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
        Scheme.Modules.finiteDimensional_cohomology_of_smooth (InvertibleSheaf.trivial C).obj 1
      2 * (C.genus k : ℤ) - 2 < d)
    (p : J.left) :
    ∃ (U : Scheme.{u}) (i : U ⟶ J.left), IsAffine U ∧ IsOpenImmersion i ∧ p ∈ Set.range i ∧
      ∃ s : U ⟶ D.left, s ≫ (abelJacobiMorphismOfDegree f hx₀ hPic rD).left = i := by
  let 𝒰 := J.left.affineOpenCover
  let R := 𝒰.X (𝒰.idx p)
  let i := 𝒰.f (𝒰.idx p)
  obtain ⟨z, hz⟩ : p ∈ Set.range i := 𝒰.covers p
  have : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion i
  have : IsNoetherianRing R := isLocallyNoetherian_Spec.mp inferInstance
  let _ : Algebra k R := (Spec.preimage (i ≫ J.hom)).hom.toAlgebra
  have hA : Spec.algebraMap k R = i ≫ J.hom := Spec.map_preimage _
  let q : Over.mk (Spec.algebraMap k R) ⟶ J := Over.homMk i hA.symm
  let σ := hPic.homEquiv q
  obtain ⟨V, hV, hzV, E, hE⟩ :=
    exists_isAffineOpen_abelJacobiMapOfDegreeToPicZeroFppf_app_eq_of_two_mul_genus_sub_two_lt
      hx₀ d hg σ z
  let j : Over.mk (V.ι ≫ Spec.algebraMap k R) ⟶ Over.mk (Spec.algebraMap k R) :=
    Over.homMk V.ι
  let rD' := Functor.representableByUliftFunctorEquiv.symm rD
  let s : _ ⟶ D := rD'.homEquiv.symm (ULift.up E)
  have hcomp : s ≫ abelJacobiMorphismOfDegree f hx₀ hPic rD = j ≫ q := by
    apply hPic.homEquiv.injective
    refine (homEquiv_comp_abelJacobiMorphismOfDegree f hx₀ hPic rD s).trans ?_
    refine (congrArg ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app _)
      (rD'.homEquiv.apply_symm_apply _)).trans ?_
    exact hE.trans (hPic.homEquiv_comp j q).symm
  exact ⟨_, V.ι ≫ i, hV, inferInstance, ⟨⟨z, hzV⟩, hz⟩, s.left,
    congrArg Over.Hom.left hcomp⟩

/-- For `d > 2g - 2`, the normalized Abel morphism admits sections over the members of a
Zariski open cover of a locally Noetherian Picard representative. -/
theorem exists_openCover_sections_abelJacobiMorphismOfDegree
    (hg : letI : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
        Scheme.Modules.finiteDimensional_cohomology_of_smooth (InvertibleSheaf.trivial C).obj 1
      2 * (C.genus k : ℤ) - 2 < d) :
    ∃ (𝒰 : J.left.OpenCover.{u}) (s : ∀ i, 𝒰.X i ⟶ D.left),
      ∀ i, s i ≫ (abelJacobiMorphismOfDegree f hx₀ hPic rD).left = 𝒰.f i := by
  classical
  choose U i _ hi hp s hs using exists_openImmersion_comp_abelJacobiMorphismOfDegree hx₀ rD hPic hg
  let 𝒰 : J.left.OpenCover.{u} := Scheme.Cover.mkOfCovers J.left U i (fun p ↦ ⟨p, hp p⟩) hi
  exact ⟨𝒰, s, hs⟩

end Represented

end TauCeti.AlgebraicGeometry
