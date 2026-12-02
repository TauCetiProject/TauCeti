/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero

/-!
# The degree of a homomorphism of abelian varieties

The **degree** `deg f` of a homomorphism `f : A ⟶ B` of abelian varieties over a field `K` is
the rank of the finite flat morphism `f` at the zero point of `B` when `f` is an isogeny, and `0`
otherwise. It is the rank of a finite locally free morphism, not the number of geometric points of
the kernel, so it counts the inseparable degree. For an isogeny the rank is the same at every point
of `B` (`AbelianVariety.IsIsogeny.finrank_eq_deg`), since `Spec K` has a single point and the rank
of a finite flat surjective homomorphism of group schemes only depends on the image in the base.
So the degree of an isogeny is the degree `TauCeti.GroupScheme.degree` of the underlying
homomorphism of group schemes over `Spec K` (`AbelianVariety.IsIsogeny.deg_eq_degree`), and its
basic properties are those of the group-scheme degree.

The degree vanishes exactly on the homomorphisms that are not isogenies
(`AbelianVariety.isIsogeny_iff_deg_ne_zero`), and it is `1` exactly on the isomorphisms
(`AbelianVariety.deg_eq_one_iff`). On isogenies it is multiplicative, by multiplicativity of
ranks in towers of finite flat morphisms. When `B` and `C` have the same dimension it is
multiplicative on all composites `f ≫ g` of `f : A ⟶ B` and `g : B ⟶ C`
(`AbelianVariety.deg_comp`), because then `f ≫ g` is an isogeny exactly when `f` and `g` are
(`AbelianVariety.isIsogeny_comp_iff`). In particular the degree is multiplicative on
endomorphisms, which is the form used for characteristic polynomials of endomorphisms.

## Main declarations

* `AbelianVariety.deg`: the degree of a homomorphism of abelian varieties.
* `AbelianVariety.IsIsogeny.deg_eq_degree`: the degree of an isogeny is the degree of the
  underlying homomorphism of group schemes.
* `AbelianVariety.isIsogeny_iff_deg_ne_zero`: the isogenies are the homomorphisms of nonzero
  degree.
* `AbelianVariety.deg_comp_of_isIsogeny`: the degree of a composite of isogenies is the
  product of the degrees.
* `AbelianVariety.deg_comp`: if `B` and `C` have the same dimension, then
  `deg (f ≫ g) = deg f * deg g`.
* `AbelianVariety.deg_eq_one_iff`: the homomorphisms of degree one are the isomorphisms.
* `AbelianVariety.deg_inv`: the pointwise inverse `f⁻¹` has the degree of `f`.
* `AbelianVariety.deg_one`: the zero homomorphism, written `1`, into an abelian variety of
  nonzero dimension has degree `0`, while every endomorphism of an abelian variety of dimension
  zero has degree `1` (`AbelianVariety.deg_of_dim_eq_zero`).

## References

* J. S. Milne, *Abelian Varieties* (2008), §8 and §10, Theorem 10.9 and Remark 10.11.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.12, for the degree as the
  rank of a finite locally free morphism.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

noncomputable section

open Classical in
/-- The **degree** of a homomorphism of abelian varieties: the rank of the finite flat morphism
`f` at the zero point of the target when `f` is an isogeny, and `0` otherwise. It counts the
inseparable degree. -/
def deg (f : A ⟶ B) : ℕ :=
  if IsIsogeny f then (Hom.toSchemeHom f).finrank B.zeroPoint else 0

/-- The degree of an isogeny is its rank at the zero point of the target. -/
theorem deg_of_isIsogeny {f : A ⟶ B} (hf : IsIsogeny f) :
    deg f = (Hom.toSchemeHom f).finrank B.zeroPoint := by
  simp only [deg, hf, ↓reduceIte]

/-- A homomorphism that is not an isogeny has degree `0`. -/
theorem deg_of_not_isIsogeny {f : A ⟶ B} (hf : ¬IsIsogeny f) : deg f = 0 := by
  simp only [deg, hf, ↓reduceIte]

/-- The underlying morphism of schemes of the homomorphism of group schemes of an isogeny is finite,
flat and surjective; destructuring this provides the instances used by the group-scheme degree
lemmas. -/
private theorem IsIsogeny.groupScheme_hom_left {f : A ⟶ B} (hf : IsIsogeny f) :
    IsFinite ((CommGrp.forget₂Grp _).map f.hom).hom.hom.left ∧
      Flat ((CommGrp.forget₂Grp _).map f.hom).hom.hom.left ∧
      Surjective ((CommGrp.forget₂Grp _).map f.hom).hom.hom.left :=
  (GroupScheme.isIsogeny_iff _).mp ((isIsogeny_iff_groupScheme_isIsogeny f).mp hf)

/-- **The degree is the group-scheme degree.** The degree of an isogeny `f` is the degree
`TauCeti.GroupScheme.degree` of the underlying homomorphism of group schemes over `Spec K`, at the
unique point of `Spec K`. -/
theorem IsIsogeny.deg_eq_degree {f : A ⟶ B} (hf : IsIsogeny f) (s : Spec (.of K)) :
    deg f = GroupScheme.degree ((CommGrp.forget₂Grp _).map f.hom) s := by
  obtain ⟨_, _, _⟩ := hf.groupScheme_hom_left
  -- The underlying scheme morphism is that of the homomorphism of group schemes over `Spec K`,
  -- whose rank at a point only depends on the image of that point in `Spec K`.
  rw [deg_of_isIsogeny hf]
  exact (GroupScheme.finrank_hom_hom_left ((CommGrp.forget₂Grp _).map f.hom) B.zeroPoint).trans
    (congrArg _ (Subsingleton.elim _ _))

/-- **The rank of an isogeny is its degree at every point.** The rank of the underlying finite
flat morphism of an isogeny `f : A ⟶ B` is `deg f` at every point of `B`, not only at the zero
point. -/
theorem IsIsogeny.finrank_eq_deg {f : A ⟶ B} (hf : IsIsogeny f) (x : B.toScheme) :
    (Hom.toSchemeHom f).finrank x = deg f := by
  obtain ⟨_, _, _⟩ := hf.groupScheme_hom_left
  rw [hf.deg_eq_degree (B.toOver.hom x)]
  exact GroupScheme.finrank_hom_hom_left ((CommGrp.forget₂Grp _).map f.hom) x

/-- The degree of an isogeny is positive. -/
theorem IsIsogeny.deg_pos {f : A ⟶ B} (hf : IsIsogeny f) : 0 < deg f := by
  obtain ⟨_, _, -⟩ := hf.groupScheme_hom_left
  rw [hf.deg_eq_degree (B.toOver.hom B.zeroPoint)]
  exact GroupScheme.degree_pos ((CommGrp.forget₂Grp _).map f.hom) _

/-- **The isogenies are the homomorphisms of nonzero degree.** -/
theorem isIsogeny_iff_deg_ne_zero (f : A ⟶ B) : IsIsogeny f ↔ deg f ≠ 0 :=
  ⟨fun hf ↦ hf.deg_pos.ne', not_imp_comm.mp deg_of_not_isIsogeny⟩

/-- **The degree is multiplicative on isogenies.** -/
theorem deg_comp_of_isIsogeny {f : A ⟶ B} {g : B ⟶ C} (hf : IsIsogeny f)
    (hg : IsIsogeny g) : deg (f ≫ g) = deg f * deg g := by
  obtain ⟨_, _, _⟩ := hf.groupScheme_hom_left
  obtain ⟨_, _, -⟩ := hg.groupScheme_hom_left
  let s := C.toOver.hom C.zeroPoint
  rw [(hf.comp hg).deg_eq_degree s, hf.deg_eq_degree s, hg.deg_eq_degree s,
    InducedCategory.comp_hom, Functor.map_comp, GroupScheme.degree_comp]

/-- **The degree is multiplicative in equal dimensions.** For homomorphisms `f : A ⟶ B` and
`g : B ⟶ C` with `B` and `C` of the same dimension, `deg (f ≫ g) = deg f * deg g`; both sides
vanish when `f` or `g` is not an isogeny. -/
theorem deg_comp (f : A ⟶ B) (g : B ⟶ C) (hBC : B.dim = C.dim) :
    deg (f ≫ g) = deg f * deg g := by
  by_cases h : IsIsogeny (f ≫ g)
  · obtain ⟨hf, hg⟩ := (isIsogeny_comp_iff hBC).mp h
    exact deg_comp_of_isIsogeny hf hg
  · rw [deg_of_not_isIsogeny h, eq_comm, mul_eq_zero]
    by_contra! hfg
    exact h (((isIsogeny_iff_deg_ne_zero f).mpr hfg.1).comp
      ((isIsogeny_iff_deg_ne_zero g).mpr hfg.2))

/-- **The homomorphisms of degree one are the isomorphisms.** -/
theorem deg_eq_one_iff (f : A ⟶ B) : deg f = 1 ↔ IsIso f := by
  rw [isIso_iff_groupScheme_isIso]
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have hf := (isIsogeny_iff_deg_ne_zero f).mpr (h ▸ one_ne_zero)
    obtain ⟨_, _, _⟩ := hf.groupScheme_hom_left
    exact (GroupScheme.isIso_iff_degree_eq_one _).mpr
      (funext fun s ↦ (hf.deg_eq_degree s).symm.trans h)
  · have hf := (isIsogeny_iff_groupScheme_isIsogeny f).mpr (GroupScheme.isIsogeny_of_isIso _)
    rw [hf.deg_eq_degree (B.toOver.hom B.zeroPoint), GroupScheme.degree_eq_one_of_isIso,
      Pi.one_apply]

/-- An isomorphism of abelian varieties has degree one. -/
theorem deg_of_isIso (f : A ⟶ B) [IsIso f] : deg f = 1 :=
  (deg_eq_one_iff f).mpr ‹_›

/-- The identity homomorphism has degree one. -/
@[simp]
theorem deg_id (A : AbelianVariety K) : deg (𝟙 A) = 1 :=
  deg_of_isIso _

/-- Composing with an isomorphism on the right does not change the degree. -/
@[simp]
theorem deg_comp_of_isIso_right (f : A ⟶ B) (g : B ⟶ C) [IsIso g] :
    deg (f ≫ g) = deg f := by
  by_cases hf : IsIsogeny f
  · rw [deg_comp_of_isIsogeny hf (isIsogeny_of_isIso g), deg_of_isIso g, mul_one]
  · rw [deg_of_not_isIsogeny hf, deg_of_not_isIsogeny]
    rwa [IsIsogeny, (isogenies K).cancel_right_of_respectsIso]

/-- Composing with an isomorphism on the left does not change the degree. -/
@[simp]
theorem deg_comp_of_isIso_left (f : A ⟶ B) (g : B ⟶ C) [IsIso f] :
    deg (f ≫ g) = deg g := by
  by_cases hg : IsIsogeny g
  · rw [deg_comp_of_isIsogeny (isIsogeny_of_isIso f) hg, deg_of_isIso f, one_mul]
  · rw [deg_of_not_isIsogeny hg, deg_of_not_isIsogeny]
    rwa [IsIsogeny, (isogenies K).cancel_left_of_respectsIso]

/-- The pointwise inverse `f⁻¹` of a homomorphism has the degree of `f`: it is `f` followed by the
automorphism `x ↦ x⁻¹` of the commutative target. -/
@[simp]
theorem deg_inv (f : A ⟶ B) : deg f⁻¹ = deg f := by
  calc deg f⁻¹ = deg (f ≫ mulBy B (-1)) := by
        rw [mulBy_neg, mulBy_one, Hom.comp_inv, Category.comp_id]
    _ = deg f := deg_comp_of_isIso_right f _

/-- **The zero homomorphism has degree zero** into an abelian variety of nonzero dimension. The
zero homomorphism is written `1`. -/
theorem deg_one (hB : B.dim ≠ 0) : deg (1 : A ⟶ B) = 0 := by
  refine deg_of_not_isIsogeny fun h ↦ hB ?_
  have := h.surjective
  rw [Hom.toSchemeHom_one] at this
  exact (surjective_zeroSection_iff B).mp (Surjective.of_comp A.toOver.hom B.zeroSection)

/-- Every endomorphism of an abelian variety of dimension zero has degree one; in particular so
does the zero endomorphism. -/
theorem deg_of_dim_eq_zero (hA : A.dim = 0) (f : A ⟶ A) : deg f = 1 := by
  rw [((isZero_iff_dim_eq_zero A).mpr hA).eq_of_src f (𝟙 A), deg_id]

end

end TauCeti.AlgebraicGeometry.AbelianVariety
