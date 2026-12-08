/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
-- Proof-only: the dual of a nonzero morphism is nonzero.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
-- Proof-only: the group of morphisms is torsion-free.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom

/-!
# Morphisms into a curve without complex multiplication form a cyclic group

Let `W₁` and `W₂` be elliptic curves over a field `F` such that every endomorphism of `W₂` defined
over `F` is multiplication by an integer. Then the group `Hom W₁ W₂` of morphisms `W₁ → W₂` over
`F` is cyclic. If it is nonzero it is infinite cyclic: it has a nonzero generator `f₀`, and every
morphism is `n • f₀` for a unique integer `n`. The degree of `n • f₀` is then `n² · deg f₀`
(`TauCeti.Isogeny.Hom.degree_zsmul`), so the nonzero morphisms `W₁ → W₂` are the multiples of one
isogeny of minimal degree.

Indeed, if `f : W₁ → W₂` is nonzero then so is its dual `f̂ : W₂ → W₁`, and precomposition with
`f̂` is an injective additive map from `Hom W₁ W₂` into the endomorphisms of `W₂`, which are the
cyclic group `ℤ`. A subgroup of a cyclic group is cyclic, and the group of morphisms is
torsion-free, so a nonzero cyclic group of morphisms is infinite cyclic. No hypothesis on `F` is
needed: the dual isogeny exists over every field.

The hypothesis on the endomorphisms of `W₂` cannot be dropped. When `F` contains a square root `i`
of `-1`, the curve `y² = x³ + a₄x` has the automorphism `(x, y) ↦ (-x, iy)`, through which the
Gaussian integers `ℤ[i]` act faithfully on it (`WeierstrassCurve.gaussianIntCMAction`). Its
endomorphism group then contains a copy of `ℤ[i] ≅ ℤ²` and is not cyclic.

## Main results

* `TauCeti.Isogeny.Hom.isAddCyclic_of_surjective_intCast`: if every endomorphism of `W₂` is an
  integer, `Hom W₁ W₂` is cyclic.
* `TauCeti.Isogeny.Hom.exists_generator_of_surjective_intCast`: if moreover some morphism
  `W₁ → W₂` is nonzero, there is a nonzero `f₀` with every morphism `n • f₀` for a unique `n : ℤ`.
* `WeierstrassCurve.not_isAddCyclic_hom_of_a₆_eq_zero`: over a field containing a square root of
  `-1`, the endomorphisms of `y² = x³ + a₄x` do not form a cyclic group.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.1 for the dual isogeny
  and III.4.2(b) for the torsion-freeness of the group of morphisms.
* J. S. Milne, *Abelian varieties*, I Theorem 10.15, for the finite generation of the group of
  homomorphisms between abelian varieties, of which this is the rank one case for elliptic curves.
-/

public section

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
  [W₂.IsElliptic]

/-- **Morphisms into a curve with only integer endomorphisms form a cyclic group.** If every
endomorphism of `W₂` is multiplication by an integer, the group `Hom W₁ W₂` is cyclic: a nonzero
`f : W₁ → W₂` has a nonzero dual `f̂`, and `g ↦ g ∘ f̂` embeds `Hom W₁ W₂` into the endomorphisms
of `W₂`. -/
theorem isAddCyclic_of_surjective_intCast (h : Function.Surjective (Int.cast : ℤ → Hom W₂ W₂)) :
    IsAddCyclic (Hom W₁ W₂) := by
  by_cases hHom : ∃ f : Hom W₁ W₂, f ≠ 0
  · obtain ⟨f, hf⟩ := hHom
    have : IsAddCyclic (Hom W₂ W₂) := isAddCyclic_of_surjective (Int.castAddHom _) h
    exact isAddCyclic_of_injective (compRightHom f.dual)
      (compRightHom_injective (dual_eq_zero_iff.not.mpr hf))
  · push Not at hHom
    have : Subsingleton (Hom W₁ W₂) := ⟨fun f g ↦ (hHom f).trans (hHom g).symm⟩
    infer_instance

/-- **The morphisms into a curve with only integer endomorphisms are the multiples of one
isogeny.** If every endomorphism of `W₂` is multiplication by an integer and some morphism
`W₁ → W₂` is nonzero, then there is a nonzero `f₀ : W₁ → W₂` such that every morphism is `n • f₀`
for a unique integer `n`. A nonzero morphism then has `n ≠ 0`, and the degree of `n • f₀` is
`n² · deg f₀` (`TauCeti.Isogeny.Hom.degree_zsmul`). -/
theorem exists_generator_of_surjective_intCast
    (h : Function.Surjective (Int.cast : ℤ → Hom W₂ W₂)) {f : Hom W₁ W₂} (hf : f ≠ 0) :
    ∃ f₀ : Hom W₁ W₂, f₀ ≠ 0 ∧ ∀ g : Hom W₁ W₂, ∃! n : ℤ, n • f₀ = g := by
  have := isAddCyclic_of_surjective_intCast (W₁ := W₁) h
  obtain ⟨f₀, hf₀⟩ := IsAddCyclic.exists_generator (α := Hom W₁ W₂)
  have h0 : f₀ ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hf₀ f)
    exact hf (by rw [← hn, smul_zero])
  refine ⟨f₀, h0, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hf₀ g)
  exact ⟨n, hn, fun m hm ↦ IsAddTorsionFree.zsmul_left_injective h0 (hm.trans hn.symm)⟩

end TauCeti.Isogeny.Hom

namespace WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsShortNF] [W.IsElliptic]

/-- **Complex multiplication by `ℤ[i]` makes the endomorphisms non-cyclic.** Over a field `K`
containing a square root `i` of `-1`, the endomorphisms of `y² = x³ + a₄x` over `K` do not form a
cyclic group: they contain the faithful image of the Gaussian integers, a free abelian group of
rank two. So the hypothesis of `TauCeti.Isogeny.Hom.isAddCyclic_of_surjective_intCast` cannot be
dropped. -/
theorem not_isAddCyclic_hom_of_a₆_eq_zero (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) :
    ¬IsAddCyclic (TauCeti.Isogeny.Hom W W) := by
  intro hW
  let ι := W.gaussianIntCMAction ha₆ i hi
  have : IsAddCyclic GaussianInt := isAddCyclic_of_injective
    (ι : GaussianInt →+* TauCeti.Isogeny.Hom W W).toAddMonoidHom ι.injective
  -- `1 = a • g` and `i = b • g` for a generator `g` give `b • 1 = a • i`, whose imaginary part
  -- forces `a = 0`, and then `1 = 0 • g = 0`
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := GaussianInt)
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg 1)
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg Zsqrtd.sqrtd)
  have hab : b • (1 : GaussianInt) = a • Zsqrtd.sqrtd := by
    rw [← ha, ← hb, smul_smul, smul_smul, mul_comm]
  have him : 0 = a := by simpa using congrArg Zsqrtd.im hab
  rw [← him, zero_smul] at ha
  exact zero_ne_one ha

end WeierstrassCurve
