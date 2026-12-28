/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
-- Proof-only: the dual of a nonzero morphism is nonzero.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
-- Proof-only: the group of morphisms is torsion-free.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
-- Proof-only: the dual is additive.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Add
-- Proof-only: `#E[n] = n²` over a separably closed field.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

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

Over a separably closed field, a multiple `a • f` with `a` invertible kills `W₁[a] ≅ (ℤ/a)²`, which
is cyclic only for `a = ±1`. So when every endomorphism of `W₁` is an integer, a morphism
`W₁ → W₂` with cyclic kernel and invertible degree is `±ĝ₀` for a generator `g₀` of `Hom W₂ W₁`,
and all such morphisms have the degree of `g₀`.

The hypothesis on the endomorphisms of `W₂` cannot be dropped. When `F` contains a square root `i`
of `-1`, the curve `y² = x³ + a₄x` has the automorphism `(x, y) ↦ (-x, iy)`, through which the
Gaussian integers `ℤ[i]` act faithfully on it (`WeierstrassCurve.gaussianIntCMAction`). Its
endomorphism group then contains a copy of `ℤ[i] ≅ ℤ²` and is not cyclic
(`WeierstrassCurve.not_isAddCyclic_hom_of_a₆_eq_zero`, in
`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication`).

## Main results

* `TauCeti.Isogeny.Hom.isAddCyclic_of_surjective_intCast`: if every endomorphism of `W₂` is an
  integer, `Hom W₁ W₂` is cyclic.
* `TauCeti.Isogeny.Hom.exists_generator_of_surjective_intCast`: if moreover some morphism
  `W₁ → W₂` is nonzero, there is a nonzero `f₀` with every morphism `n • f₀` for a unique `n : ℤ`.
* `TauCeti.Isogeny.Hom.natAbs_eq_one_of_isAddCyclic_ker_zsmul`: over a separably closed field, a
  multiple `a • f` with cyclic kernel and `a` invertible has `a = ±1`, since its kernel contains
  `W₁[a] ≅ (ℤ/a)²`.
* `TauCeti.Isogeny.Hom.degree_eq_of_isAddCyclic_ker`: hence, if every endomorphism of `W₁` is an
  integer, all morphisms `W₁ → W₂` with cyclic kernel and invertible degree have the same degree.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.1 for the dual isogeny,
  III.4.2(b) for the torsion-freeness of the group of morphisms and III.6.4(b) for the structure
  of `W₁[a]`.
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

section IsSepClosed

variable [IsSepClosed F] [DecidableEq F]

/-- **A multiple `a • f` with cyclic kernel has `a = ±1`**, over a separably closed field in which
`a` is invertible: the kernel of `a • f` contains the `a`-torsion `W₁[a]`, which has `a²` points
and exponent dividing `a`, so it is cyclic only for `a = ±1`. -/
theorem natAbs_eq_one_of_isAddCyclic_ker_zsmul {a : ℤ} (ha : (a : F) ≠ 0) (f : Hom W₁ W₂)
    (h : IsAddCyclic (a • f).pointMapHom.ker) : a.natAbs = 1 := by
  have hmem (P : W₁.Point) : P ∈ AddSubgroup.torsionBy W₁.Point a ↔ a • P = 0 :=
    Submodule.mem_torsionBy_iff ..
  have hle : AddSubgroup.torsionBy W₁.Point a ≤ (a • f).pointMapHom.ker := fun P hP ↦ by
    rw [mem_ker_pointMapHom_iff, zsmul_pointMap, ← pointMapHom_apply, ← _root_.map_zsmul,
      (hmem P).mp hP, _root_.map_zero]
  have : IsAddCyclic (AddSubgroup.torsionBy W₁.Point a) :=
    isAddCyclic_of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
  have hcard : Nat.card (AddSubgroup.torsionBy W₁.Point a) = a.natAbs ^ 2 := by
    -- the count is stated with the classical decidable equality, which equals the given one
    obtain rfl : ‹DecidableEq F› = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
    exact WeierstrassCurve.natCard_torsionBy W₁ ha
  -- the exponent of `W₁[a]` is its order `a²` and divides `a`
  have hdvd : a.natAbs * a.natAbs ∣ a.natAbs * 1 := by
    rw [mul_one, ← sq, ← hcard, ← IsAddCyclic.exponent_eq_card]
    refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun P ↦ Subtype.ext ?_
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, natAbs_nsmul_eq_zero]
    exact (hmem P).mp P.property
  have ha₀ : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h ↦ ha (by rw [h, Int.cast_zero])
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha₀) hdvd)

/-- **Morphisms with cyclic kernel out of a curve with only integer endomorphisms all have the same
degree**, over a separably closed field in which the degrees are invertible. The duals lie in
`Hom W₂ W₁`, which is infinite cyclic with a generator `g₀`. Writing `f̂ = a • g₀` gives
`f = a • ĝ₀`, whose cyclic kernel forces `a = ±1`, so `deg f = deg g₀`; likewise for `g`. -/
theorem degree_eq_of_isAddCyclic_ker (h : Function.Surjective (Int.cast : ℤ → Hom W₁ W₁))
    {f g : Hom W₁ W₂} (hf : IsAddCyclic f.pointMapHom.ker) (hfF : (f.degree : F) ≠ 0)
    (hg : IsAddCyclic g.pointMapHom.ker) (hgF : (g.degree : F) ≠ 0) : f.degree = g.degree := by
  have hf₀ : f.dual ≠ 0 := dual_eq_zero_iff.not.mpr fun h0 ↦ hfF (by
    rw [h0, degree_zero, Nat.cast_zero])
  obtain ⟨g₀, -, hg₀⟩ := exists_generator_of_surjective_intCast h hf₀
  have key (k : Hom W₁ W₂) (hk : IsAddCyclic k.pointMapHom.ker) (hkF : (k.degree : F) ≠ 0) :
      k.degree = g₀.degree := by
    obtain ⟨a, ha, -⟩ := hg₀ k.dual
    have hka : k = a • g₀.dual := by rw [← dual_zsmul, ha, dual_dual]
    have hdeg : k.degree = a.natAbs ^ 2 * g₀.degree := by rw [hka, degree_zsmul, degree_dual]
    have haF : (a : F) ≠ 0 := fun h0 ↦ hkF <| by
      have hdegZ : (k.degree : ℤ) = a ^ 2 * g₀.degree := by simp [hdeg]
      simpa [h0] using congrArg (Int.cast : ℤ → F) hdegZ
    rw [hdeg, natAbs_eq_one_of_isAddCyclic_ker_zsmul haF _ (hka ▸ hk), one_pow, one_mul]
  rw [key f hf hfF, key g hg hgF]

end IsSepClosed

end TauCeti.Isogeny.Hom
