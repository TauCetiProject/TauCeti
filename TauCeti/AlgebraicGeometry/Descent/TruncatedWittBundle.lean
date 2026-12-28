/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Int
public import TauCeti.Algebra.Category.Ring.WittVector
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FiniteProjective
public import TauCeti.AlgebraicGeometry.Sites.Perfect
import TauCeti.RingTheory.WittVector.Truncated.BaseChange

/-!
# Fpqc descent of vector bundles over truncated Witt vectors

Let `p` be a prime. For a perfect ring `A` in which `p = 0`, a truncated Witt vector bundle of
length `n` on the perfect affine scheme `Spec A` is a finitely generated projective `Wₙ(A)`-module.
This file proves that these bundles satisfy effective descent along fpqc coverings of perfect
affine schemes, as do all `Wₙ(A)`-modules and the bundles of constant rank `r`. Pullback along
`A ⟶ B` is extension of scalars along `Wₙ(A) → Wₙ(B)`.

On perfect rings in which `p = 0`, the functor `Wₙ` preserves

* fpqc coverings: if `A ⟶ Bᵢ` is a finite family with `A → ∏ Bᵢ` faithfully flat, then
  `Wₙ(A) → ∏ Wₙ(Bᵢ)` is faithfully flat (`TruncatedWittVector.faithfullyFlat_pi_map`), and
* pushouts, that is, `Wₙ(B ⊗[A] C) = Wₙ(B) ⊗[Wₙ(A)] Wₙ(C)`
  (`CommRingCat.isPushout_truncatedWittVector_map`).

Both can fail for rings that are not perfect. By the first, descent for modules along the family
`Wₙ(A) → Wₙ(Bᵢ)` is ordinary fpqc descent. By the second, the overlaps of that family are the
truncated Witt vectors of the overlaps `Bᵢ ⊗[A] Bⱼ`, so the gluing isomorphisms live over
`Wₙ(Bᵢ ⊗[A] Bⱼ)`. The length `n = 0` and the zero ring are allowed.

## Main declarations

* `TauCeti.perfectTruncatedWittVector`: the functor `Wₙ` from perfect rings in which `p = 0` to the
  affine test category. It preserves pushouts, and its opposite preserves pullbacks and fpqc covers
  (`TauCeti.coverPreserving_perfectTruncatedWittVector`).
* `TauCeti.isEquivalence_toDescentData_perfectTruncatedWittVector`: effective descent for a stack
  `F` on the affine test category along the families `Wₙ(A) → Wₙ(Bᵢ)`.
* `TauCeti.CommAlgCat.moduleFamily_isEquivalence_toDescentData_perfectTruncatedWittVector`,
  `TauCeti.CommAlgCat.finiteProjective_isEquivalence_toDescentData_perfectTruncatedWittVector` and
  `TauCeti.CommAlgCat.finiteProjectiveOfRank_isEquivalence_toDescentData_perfectTruncatedWittVector`
  are the cases of modules, of finitely generated projective modules, and of those of constant
  rank `r`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Section 4, where descent is proved for the finer v-topology.
-/

public section

universe u

open CategoryTheory Limits Opposite Bicategory

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

-- The body is exposed so that the underlying ring of the value at `A` is seen to be `Wₙ(A)`.
/-- The functor `A ↦ Wₙ(A)` from perfect rings in which `p = 0` to the affine test category over
`ULift ℤ`, whose objects are just commutative rings. -/
@[expose]
noncomputable def perfectTruncatedWittVector :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ CommAlgCat.{u} (ULift.{u} ℤ) :=
  (isPerfectFpAlgebra p).ι ⋙ CommRingCat.truncatedWittVector p n ⋙ CommAlgCat.intEquivalence.inverse

theorem coe_perfectTruncatedWittVector_obj (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    ((perfectTruncatedWittVector p n).obj A : Type u) = TruncatedWittVector p n A.obj :=
  rfl

@[simp]
theorem perfectTruncatedWittVector_map_hom_apply {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (f : A ⟶ B) (x : TruncatedWittVector p n A.obj) :
    ((perfectTruncatedWittVector p n).map f).hom x = TruncatedWittVector.map n f.hom.hom x :=
  rfl

/-- `Wₙ` preserves pushouts of perfect rings in which `p = 0`. -/
instance : PreservesColimitsOfShape WalkingSpan (perfectTruncatedWittVector.{u} p n) :=
  inferInstanceAs (PreservesColimitsOfShape WalkingSpan
    (((isPerfectFpAlgebra p).ι ⋙ CommRingCat.truncatedWittVector p n) ⋙
      CommAlgCat.intEquivalence.inverse))

/-- `Wₙ` preserves fibre products of perfect affine schemes. -/
instance : PreservesLimitsOfShape WalkingCospan (perfectTruncatedWittVector.{u} p n).op := by
  have : PreservesColimitsOfShape WalkingCospanᵒᵖ (perfectTruncatedWittVector.{u} p n) :=
    preservesColimitsOfShape_of_equiv walkingCospanOpEquiv.symm _
  exact preservesLimitsOfShape_op WalkingCospan _

/-- **`Wₙ` preserves fpqc covers of perfect affine schemes.** -/
theorem coverPreserving_perfectTruncatedWittVector :
    CoverPreserving (perfectFpqcTopology.{u} p) (CommAlgCat.fpqcTopology (ULift.{u} ℤ))
      (perfectTruncatedWittVector p n).op where
  cover_preserve {U S} hS := by
    obtain ⟨m, B, f, hf, hSf⟩ := mem_perfectFpqcTopology_iff.1 hS
    have hU := isPerfectFpAlgebra_iff.1 U.unop.property
    have := hU.1
    have (i : Fin m) := (isPerfectFpAlgebra_iff.1 (B i).property).1
    exact CommAlgCat.mem_fpqcTopology_iff.2 ⟨m, fun i ↦ (perfectTruncatedWittVector p n).obj (B i),
      fun i ↦ (perfectTruncatedWittVector p n).map (f i),
      TruncatedWittVector.faithfullyFlat_pi_map hU.2 hf n,
      fun i ↦ Sieve.image_mem_functorPushforward _ _ (hSf i)⟩

section Descent

variable {ι : Type*} [_root_.Finite ι] {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
  {B : ι → (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : ∀ i, A ⟶ B i)
  (hf : (RingHom.pi fun i ↦ (f i).hom.hom).FaithfullyFlat)

include hf

/-- **Fpqc descent along truncated Witt vectors.** Let `F` be a stack for the fpqc topology on the
affine test category, and let `fᵢ : A ⟶ Bᵢ` be finitely many maps of perfect rings in which `p = 0`,
with `A → ∏ Bᵢ` faithfully flat. The objects of `F` over `Wₙ(A)` are equivalent to descent data for
`F` along the maps `Wₙ(A) → Wₙ(Bᵢ)`. -/
theorem isEquivalence_toDescentData_perfectTruncatedWittVector
    (F : LocallyDiscrete ((CommAlgCat.{u} (ULift.{u} ℤ))ᵒᵖ)ᵒᵖ ⥤ᵖ Cat)
    [F.IsStack (CommAlgCat.fpqcTopology (ULift.{u} ℤ))] :
    (F.toDescentData fun i ↦ ((perfectTruncatedWittVector p n).map (f i)).op).IsEquivalence := by
  have hA := isPerfectFpAlgebra_iff.1 A.property
  have := hA.1
  have (i : ι) := (isPerfectFpAlgebra_iff.1 (B i).property).1
  exact F.isEquivalence_toDescentData _ <| CommAlgCat.generate_ofArrows_mem_fpqcTopology _ <|
    TruncatedWittVector.faithfullyFlat_pi_map hA.2 hf n

/-- **Effective descent of modules over truncated Witt vectors.** Let `fᵢ : A ⟶ Bᵢ` be finitely
many maps of perfect rings in which `p = 0`, with `A → ∏ Bᵢ` faithfully flat. Then `Wₙ(A)`-modules
are equivalent to descent data of `Wₙ(Bᵢ)`-modules. -/
theorem CommAlgCat.moduleFamily_isEquivalence_toDescentData_perfectTruncatedWittVector :
    ((CommAlgCat.moduleFamily (ULift.{u} ℤ)).toDescentData fun i ↦
      ((perfectTruncatedWittVector p n).map (f i)).op).IsEquivalence :=
  isEquivalence_toDescentData_perfectTruncatedWittVector p n f hf _

/-- **Effective descent of truncated Witt vector bundles.** Let `fᵢ : A ⟶ Bᵢ` be finitely many maps
of perfect rings in which `p = 0`, with `A → ∏ Bᵢ` faithfully flat. Then finitely generated
projective `Wₙ(A)`-modules are equivalent to descent data of finitely generated projective
`Wₙ(Bᵢ)`-modules. -/
theorem CommAlgCat.finiteProjective_isEquivalence_toDescentData_perfectTruncatedWittVector :
    ((CommAlgCat.finiteProjective (ULift.{u} ℤ)).fullsubcategory.toDescentData fun i ↦
      ((perfectTruncatedWittVector p n).map (f i)).op).IsEquivalence :=
  isEquivalence_toDescentData_perfectTruncatedWittVector p n f hf _

/-- **Effective descent of truncated Witt vector bundles of constant rank.** The equivalence
`TauCeti.CommAlgCat.finiteProjective_isEquivalence_toDescentData_perfectTruncatedWittVector`
restricts to bundles of constant rank `r`. -/
theorem CommAlgCat.finiteProjectiveOfRank_isEquivalence_toDescentData_perfectTruncatedWittVector
    (r : ℕ) :
    ((CommAlgCat.finiteProjectiveOfRank (ULift.{u} ℤ) r).fullsubcategory.toDescentData fun i ↦
      ((perfectTruncatedWittVector p n).map (f i)).op).IsEquivalence :=
  isEquivalence_toDescentData_perfectTruncatedWittVector p n f hf _

end Descent

end TauCeti
