/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Quotient
public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

/-!
# Torsion detects divisibility of homomorphisms of abelian schemes

Let `A` and `B` be abelian schemes over an arbitrary base scheme `S`, and let `n` be an integer
such that multiplication by `n` on `A` is flat and surjective. This holds when `n` is invertible
on `S`, and more generally when at every point `s` of `S` either `n` is nonzero in the residue
field `κ(s)` or the fibre of `A` over `s` has dimension zero
(`TauCeti.AlgebraicGeometry.AbelianScheme.flat_mulBy_left` and
`TauCeti.AlgebraicGeometry.AbelianScheme.surjective_mulBy_left`).

* **Divisibility.** If the group law of `A` is commutative, a homomorphism `f : A ⟶ B` is `n`
  times a unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if `f` kills the
  scheme-theoretic `n`-torsion `A[n]`, the kernel of `[n]`. Killing `A[n]` can equally be tested
  on points: `f` sends every point `x` of `A` with values in a scheme over `S` and with
  `x ^ n = 1` to the unit.
* **No torsion.** For morphisms `h, h' : A ⟶ B` over `S` preserving the group laws,
  `h ^ n = h' ^ n` implies `h = h'` in the pointwise group law. In particular a homomorphism
  killed by `n` is the zero homomorphism `1`. This needs no commutativity of `A`.

Both rest on the same two facts. Every homomorphism commutes with multiplication by `n`, so
`h ≫ [n]` is `[n] ≫ h`, and `[n]` on `A` is faithfully flat, hence an epimorphism, through which
a homomorphism factors exactly when it kills its kernel
(`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero`).
Over a field these are `TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_comp_mulBy_eq_iff`
and `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.eq_one_of_zpow_eq_one_of_isIsogeny`.

Integers divisible by a residue characteristic are not covered on positive-dimensional fibres,
where surjectivity of multiplication by `n` goes through the theorem of the cube.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_iff`: a homomorphism is
  `n` times a unique homomorphism if and only if it kills every point `x` with `x ^ n = 1`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one`:
  the same criterion, with the scheme-theoretic `n`-torsion `A[n]`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.zpow_left_inj` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.eq_one_of_zpow_eq_one`: homomorphisms out of `A` have
  no `n`-torsion.
* `TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_iff_of_isUnit`,
  `AbelianScheme.existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one_of_isUnit`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.zpow_left_inj_of_isUnit` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.eq_one_of_zpow_eq_one_of_isUnit`: the same results
  for `n` invertible on `S`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.0 (2008), Remark 8.12, for the factorization
  through multiplication by `n` of a homomorphism vanishing on the `n`-torsion.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1, for quotients
  of abelian schemes by finite flat subgroup schemes.
-/

public section

open CategoryTheory Limits MonObj
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A B : AbelianScheme S} {n : ℤ}

/-! ### Homomorphisms have no torsion of flat surjective order -/

section NoTorsion

variable [Flat (A.mulBy n).left] [Surjective (A.mulBy n).left]

/-- **Homomorphisms have no torsion of flat surjective order.** If multiplication by `n` on `A` is
flat and surjective, then two morphisms `h, h' : A ⟶ B` over `S` preserving the group laws are
equal when `h ^ n = h' ^ n` in the pointwise group law. -/
theorem zpow_left_inj {h h' : A.toOver ⟶ B.toOver} [IsMonHom h] [IsMonHom h'] :
    h ^ n = h' ^ n ↔ h = h' := by
  refine ⟨fun e ↦ ?_, fun e ↦ e ▸ rfl⟩
  have : Epi (A.mulBy n).left := Flat.epi_of_flat_of_surjective _
  have : Epi (A.mulBy n) := Over.epi_of_epi_left _
  -- `h ^ n` is multiplication by `n` on `A` followed by `h`; cancel the faithfully flat factor.
  rw [← cancel_epi (A.mulBy n), mulBy_comp, mulBy_comp, comp_mulBy, comp_mulBy, e]

/-- **Homomorphisms have no torsion of flat surjective order.** If multiplication by `n` on `A` is
flat and surjective and a morphism `h : A ⟶ B` over `S` preserving the group laws satisfies
`h ^ n = 1` in the pointwise group law, then `h` is the zero homomorphism `1`. -/
theorem eq_one_of_zpow_eq_one {h : A.toOver ⟶ B.toOver} [IsMonHom h] (e : h ^ n = 1) : h = 1 := by
  have : Epi (A.mulBy n).left := Flat.epi_of_flat_of_surjective _
  have : Epi (A.mulBy n) := Over.epi_of_epi_left _
  rw [← cancel_epi (A.mulBy n), mulBy_comp, comp_mulBy, e, comp_one]

end NoTorsion

/-! ### Torsion detects divisibility -/

section Divisibility

variable [IsCommMonObj A.toOver] [Flat (A.mulBy n).left] [Surjective (A.mulBy n).left]

/-- **Torsion detects divisibility, on points.** Let the group law of `A` be commutative and
multiplication by `n` on `A` be flat and surjective. A homomorphism `f : A ⟶ B` is `n` times a
unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if for every scheme `T` over `S`, `f`
sends each `T`-valued point `x` of `A` with `x ^ n = 1` to the unit. -/
theorem existsUnique_comp_mulBy_eq_iff (f : A ⟶ B) :
    (∃! h : A ⟶ B, toOverHom h ≫ B.mulBy n = toOverHom f) ↔
      ∀ (T : Over S) (x : T ⟶ A.toOver), x ^ n = 1 → x ≫ toOverHom f = 1 := by
  -- multiplication by `n` on `A` as a homomorphism of abelian schemes
  let m : A ⟶ A := (homEquivIsMonHom A A).symm ⟨A.mulBy n, inferInstance⟩
  have hm : toOverHom m = A.mulBy n := toOverHom_homEquivIsMonHom_symm_apply _
  have : Flat (toOverHom m).left := hm ▸ inferInstance
  have : Surjective (toOverHom m).left := hm ▸ inferInstance
  -- dividing `f` by `n` is factoring it through `m`, since homomorphisms commute with `[n]`
  have key (h : A ⟶ B) : toOverHom h ≫ B.mulBy n = toOverHom f ↔ m ≫ h = f := by
    rw [← mulBy_comp, ← hm, ← toOverHom_comp]
    exact ⟨toOverHom_injective, congrArg toOverHom⟩
  simp_rw [key]
  rw [existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero, GroupScheme.kernel_ι_comp_eq_zero_iff]
  simp only [toGrpFunctor_map_hom_hom, hm]
  exact forall₂_congr fun T x ↦ imp_congr_left (Eq.congr_left (comp_mulBy A x n))

/-- **Torsion detects divisibility.** Let the group law of `A` be commutative and multiplication
by `n` on `A` be flat and surjective. A homomorphism `f : A ⟶ B` is `n` times a unique
homomorphism `h`, that is `f = h ≫ [n]`, if and only if `f` vanishes on the scheme-theoretic
`n`-torsion `A[n]` of `A`. -/
theorem existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one (f : A ⟶ B) :
    (∃! h : A ⟶ B, toOverHom h ≫ B.mulBy n = toOverHom f) ↔
      GroupScheme.torsionι (CommGrp.mk A.toOver) n ≫ toOverHom f = 1 := by
  rw [existsUnique_comp_mulBy_eq_iff]
  refine ⟨fun h ↦ h _ _ (GroupScheme.torsionι_zpow _ n), fun h T x hx ↦ ?_⟩
  rw [← GroupScheme.torsionLift_ι (G := CommGrp.mk A.toOver) x hx, Category.assoc, h, comp_one]

end Divisibility

/-! ### Integers invertible on the base -/

section IsUnit

variable (A) in
/-- An integer invertible on `S` is nonzero in every residue field of `S`, so multiplication by
it on an abelian scheme over `S` is flat and surjective. -/
private theorem flat_and_surjective_mulBy_left_of_isUnit (hn : IsUnit (n : Γ(S, ⊤))) :
    Flat (A.mulBy n).left ∧ Surjective (A.mulBy n).left := by
  have hn' (s : S) : (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0 := by
    have := hn.map (S.Γevaluation s).hom
    rw [map_intCast] at this
    exact .inl this.ne_zero
  exact ⟨flat_mulBy_left hn', surjective_mulBy_left hn'⟩

/-- **Homomorphisms have no torsion invertible on the base.** If `n` is invertible on `S`, two
morphisms `h, h' : A ⟶ B` over `S` preserving the group laws are equal when `h ^ n = h' ^ n`. -/
theorem zpow_left_inj_of_isUnit (hn : IsUnit (n : Γ(S, ⊤))) {h h' : A.toOver ⟶ B.toOver}
    [IsMonHom h] [IsMonHom h'] : h ^ n = h' ^ n ↔ h = h' :=
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).1
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).2
  zpow_left_inj

/-- **Homomorphisms have no torsion invertible on the base.** If `n` is invertible on `S` and a
morphism `h : A ⟶ B` over `S` preserving the group laws satisfies `h ^ n = 1`, then `h` is the
zero homomorphism `1`. -/
theorem eq_one_of_zpow_eq_one_of_isUnit (hn : IsUnit (n : Γ(S, ⊤))) {h : A.toOver ⟶ B.toOver}
    [IsMonHom h] (e : h ^ n = 1) : h = 1 :=
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).1
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).2
  eq_one_of_zpow_eq_one e

variable [IsCommMonObj A.toOver]

/-- **Torsion detects divisibility by an integer invertible on the base, on points.** Let the
group law of `A` be commutative and `n` be invertible on `S`. A homomorphism `f : A ⟶ B` is `n`
times a unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if for every scheme `T` over
`S`, `f` sends each `T`-valued point `x` of `A` with `x ^ n = 1` to the unit. -/
theorem existsUnique_comp_mulBy_eq_iff_of_isUnit (hn : IsUnit (n : Γ(S, ⊤))) (f : A ⟶ B) :
    (∃! h : A ⟶ B, toOverHom h ≫ B.mulBy n = toOverHom f) ↔
      ∀ (T : Over S) (x : T ⟶ A.toOver), x ^ n = 1 → x ≫ toOverHom f = 1 :=
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).1
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).2
  existsUnique_comp_mulBy_eq_iff f

/-- **Torsion detects divisibility by an integer invertible on the base.** Let the group law of
`A` be commutative and `n` be invertible on `S`. A homomorphism `f : A ⟶ B` is `n` times a unique
homomorphism `h`, that is `f = h ≫ [n]`, if and only if `f` vanishes on the scheme-theoretic
`n`-torsion `A[n]` of `A`. -/
theorem existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one_of_isUnit
    (hn : IsUnit (n : Γ(S, ⊤))) (f : A ⟶ B) :
    (∃! h : A ⟶ B, toOverHom h ≫ B.mulBy n = toOverHom f) ↔
      GroupScheme.torsionι (CommGrp.mk A.toOver) n ≫ toOverHom f = 1 :=
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).1
  have := (flat_and_surjective_mulBy_left_of_isUnit A hn).2
  existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one f

end IsUnit

end TauCeti.AlgebraicGeometry.AbelianScheme
