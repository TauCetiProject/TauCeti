/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# The degree of a homomorphism of abelian varieties

The **degree** `Hom.deg f` of a homomorphism `f : A ⟶ B` of abelian varieties over a field `K` is
the rank of the finite flat morphism `f` at the zero point of `B` when `f` is an isogeny, and `0`
otherwise. It is the rank of a finite locally free morphism, not the number of geometric points of
the kernel, so it counts the inseparable degree. For an isogeny the rank is the same at every point
of `B` (`AbelianVariety.IsIsogeny.finrank_eq_deg`), since `Spec K` has a single point and the rank
of a finite flat surjective homomorphism of group schemes only depends on the image in the base.

The degree vanishes exactly on the homomorphisms that are not isogenies
(`AbelianVariety.isIsogeny_iff_deg_ne_zero`), and it is `1` exactly on the isomorphisms
(`AbelianVariety.Hom.deg_eq_one_iff`). On isogenies it is multiplicative, by multiplicativity of
ranks in towers of finite flat morphisms. When `B` and `C` have the same dimension it is
multiplicative on all composites `f ≫ g` of `f : A ⟶ B` and `g : B ⟶ C`
(`AbelianVariety.Hom.deg_comp`), because then `f ≫ g` is an isogeny exactly when `f` and `g` are
(`AbelianVariety.isIsogeny_comp_iff`). In particular the degree is multiplicative on
endomorphisms, which is the form used for characteristic polynomials of endomorphisms.

## Main declarations

* `AbelianVariety.Hom.deg`: the degree of a homomorphism of abelian varieties.
* `AbelianVariety.isIsogeny_iff_deg_ne_zero`: the isogenies are the homomorphisms of nonzero
  degree.
* `AbelianVariety.Hom.deg_comp_of_isIsogeny`: the degree of a composite of isogenies is the
  product of the degrees.
* `AbelianVariety.Hom.deg_comp`: if `B` and `C` have the same dimension, then
  `deg (f ≫ g) = deg f * deg g`.
* `AbelianVariety.Hom.deg_eq_one_iff`: the homomorphisms of degree one are the isomorphisms.
* `AbelianVariety.Hom.deg_inv`: the pointwise inverse `f⁻¹` has the degree of `f`.
* `AbelianVariety.Hom.deg_one`: the zero homomorphism, written `1`, into an abelian variety of
  nonzero dimension has degree `0`, while every endomorphism of an abelian variety of dimension
  zero has degree `1` (`AbelianVariety.Hom.deg_of_dim_eq_zero`).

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
def Hom.deg (f : A ⟶ B) : ℕ :=
  if IsIsogeny f then (Hom.toSchemeHom f).finrank B.zeroPoint else 0

/-- The degree of an isogeny is its rank at the zero point of the target. -/
theorem Hom.deg_of_isIsogeny {f : A ⟶ B} (hf : IsIsogeny f) :
    Hom.deg f = (Hom.toSchemeHom f).finrank B.zeroPoint := by
  simp only [Hom.deg, hf, ↓reduceIte]

/-- A homomorphism that is not an isogeny has degree `0`. -/
theorem Hom.deg_of_not_isIsogeny {f : A ⟶ B} (hf : ¬IsIsogeny f) : Hom.deg f = 0 := by
  simp only [Hom.deg, hf, ↓reduceIte]

/-- **The rank of an isogeny is its degree at every point.** The rank of the underlying finite
flat morphism of an isogeny `f : A ⟶ B` is `Hom.deg f` at every point of `B`, not only at the zero
point. -/
theorem IsIsogeny.finrank_eq_deg {f : A ⟶ B} (hf : IsIsogeny f) (x : B.toScheme) :
    (Hom.toSchemeHom f).finrank x = Hom.deg f := by
  have hg := (isIsogeny_iff_groupScheme_isIsogeny f).mp hf
  have := hg.isFinite
  have := hg.flat
  have := hg.surjective
  -- The underlying scheme morphism is that of the homomorphism of group schemes over `Spec K`,
  -- whose rank at a point only depends on the image of that point in `Spec K`.
  have h (y : B.toScheme) : (Hom.toSchemeHom f).finrank y =
      GroupScheme.degree ((CommGrp.forget₂Grp _).map f.hom) (B.toOver.hom y) :=
    GroupScheme.finrank_hom_hom_left ((CommGrp.forget₂Grp (Over (Spec (.of K)))).map f.hom) y
  rw [Hom.deg_of_isIsogeny hf, h, h]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The degree of an isogeny is positive. -/
theorem IsIsogeny.deg_pos {f : A ⟶ B} (hf : IsIsogeny f) : 0 < Hom.deg f := by
  have := hf.isFinite
  have := hf.flat
  rw [← hf.finrank_eq_deg ((Hom.toSchemeHom f) A.zeroPoint)]
  exact (Hom.toSchemeHom f).one_le_finrank_map A.zeroPoint

/-- **The isogenies are the homomorphisms of nonzero degree.** -/
theorem isIsogeny_iff_deg_ne_zero (f : A ⟶ B) : IsIsogeny f ↔ Hom.deg f ≠ 0 :=
  ⟨fun hf ↦ hf.deg_pos.ne', not_imp_comm.mp Hom.deg_of_not_isIsogeny⟩

/-- **The degree is multiplicative on isogenies.** -/
theorem Hom.deg_comp_of_isIsogeny {f : A ⟶ B} {g : B ⟶ C} (hf : IsIsogeny f)
    (hg : IsIsogeny g) : Hom.deg (f ≫ g) = Hom.deg f * Hom.deg g := by
  have := hf.isFinite
  have := hf.flat
  have := hg.isFinite
  have := hg.flat
  rw [Hom.deg_of_isIsogeny (hf.comp hg), Hom.toSchemeHom_comp,
    Scheme.Hom.finrank_comp _ _ hf.finrank_eq_deg, hg.finrank_eq_deg]

/-- **The degree is multiplicative in equal dimensions.** For homomorphisms `f : A ⟶ B` and
`g : B ⟶ C` with `B` and `C` of the same dimension, `deg (f ≫ g) = deg f * deg g`; both sides
vanish when `f` or `g` is not an isogeny. -/
theorem Hom.deg_comp (f : A ⟶ B) (g : B ⟶ C) (hBC : B.dim = C.dim) :
    Hom.deg (f ≫ g) = Hom.deg f * Hom.deg g := by
  by_cases h : IsIsogeny (f ≫ g)
  · obtain ⟨hf, hg⟩ := (isIsogeny_comp_iff hBC).mp h
    exact Hom.deg_comp_of_isIsogeny hf hg
  · rw [Hom.deg_of_not_isIsogeny h, eq_comm, mul_eq_zero]
    by_contra! hfg
    exact h (((isIsogeny_iff_deg_ne_zero f).mpr hfg.1).comp
      ((isIsogeny_iff_deg_ne_zero g).mpr hfg.2))

/-- **The homomorphisms of degree one are the isomorphisms.** -/
theorem Hom.deg_eq_one_iff (f : A ⟶ B) : Hom.deg f = 1 ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have hf := (isIsogeny_iff_deg_ne_zero f).mpr (h ▸ one_ne_zero)
    have := hf.isFinite
    have := hf.flat
    exact (isIso_toSchemeHom_iff f).mp <| (Scheme.Hom.isIso_iff_finrank_eq _).mpr
      (funext fun x ↦ (hf.finrank_eq_deg x).trans h)
  · rw [Hom.deg_of_isIsogeny (isIsogeny_of_isIso f), Scheme.Hom.finrank_eq_one_of_isIso,
      Pi.one_apply]

/-- An isomorphism of abelian varieties has degree one. -/
theorem Hom.deg_of_isIso (f : A ⟶ B) [IsIso f] : Hom.deg f = 1 :=
  (Hom.deg_eq_one_iff f).mpr ‹_›

/-- The identity homomorphism has degree one. -/
@[simp]
theorem Hom.deg_id (A : AbelianVariety K) : Hom.deg (𝟙 A) = 1 :=
  Hom.deg_of_isIso _

/-- Composing with an isomorphism on the right does not change the degree. -/
@[simp]
theorem Hom.deg_comp_of_isIso_right (f : A ⟶ B) (g : B ⟶ C) [IsIso g] :
    Hom.deg (f ≫ g) = Hom.deg f := by
  by_cases hf : IsIsogeny f
  · rw [Hom.deg_comp_of_isIsogeny hf (isIsogeny_of_isIso g), Hom.deg_of_isIso g, mul_one]
  · rw [Hom.deg_of_not_isIsogeny hf, Hom.deg_of_not_isIsogeny]
    rwa [IsIsogeny, (isogenies K).cancel_right_of_respectsIso]

/-- Composing with an isomorphism on the left does not change the degree. -/
@[simp]
theorem Hom.deg_comp_of_isIso_left (f : A ⟶ B) (g : B ⟶ C) [IsIso f] :
    Hom.deg (f ≫ g) = Hom.deg g := by
  by_cases hg : IsIsogeny g
  · rw [Hom.deg_comp_of_isIsogeny (isIsogeny_of_isIso f) hg, Hom.deg_of_isIso f, one_mul]
  · rw [Hom.deg_of_not_isIsogeny hg, Hom.deg_of_not_isIsogeny]
    rwa [IsIsogeny, (isogenies K).cancel_left_of_respectsIso]

/-- The pointwise inverse `f⁻¹` of a homomorphism has the degree of `f`: it is `f` followed by the
automorphism `x ↦ x⁻¹` of the commutative target. -/
@[simp]
theorem Hom.deg_inv (f : A ⟶ B) : Hom.deg f⁻¹ = Hom.deg f := by
  have hsq : (𝟙 B)⁻¹ ≫ (𝟙 B)⁻¹ = 𝟙 B := by rw [comp_inv, Category.comp_id, inv_inv]
  have : IsIso (𝟙 B)⁻¹ := ⟨(𝟙 B)⁻¹, hsq, hsq⟩
  calc Hom.deg f⁻¹ = Hom.deg (f ≫ (𝟙 B)⁻¹) := by rw [comp_inv, Category.comp_id]
    _ = Hom.deg f := Hom.deg_comp_of_isIso_right f _

/-- **The zero homomorphism has degree zero** into an abelian variety of nonzero dimension. The
zero homomorphism is written `1`. -/
theorem Hom.deg_one (hB : B.dim ≠ 0) : Hom.deg (1 : A ⟶ B) = 0 := by
  refine Hom.deg_of_not_isIsogeny fun h ↦ hB ?_
  have := h.surjective
  rw [toSchemeHom_one] at this
  exact (surjective_zeroSection_iff B).mp (Surjective.of_comp A.toOver.hom B.zeroSection)

/-- Every endomorphism of an abelian variety of dimension zero has degree one; in particular so
does the zero endomorphism. -/
theorem Hom.deg_of_dim_eq_zero (hA : A.dim = 0) (f : A ⟶ A) : Hom.deg f = 1 := by
  rw [((isZero_iff_dim_eq_zero A).mpr hA).eq_of_src f (𝟙 A), Hom.deg_id]

end

end TauCeti.AlgebraicGeometry.AbelianVariety
