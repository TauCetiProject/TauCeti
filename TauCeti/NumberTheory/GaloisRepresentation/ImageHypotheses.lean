/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.IsPerfect
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Span
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import TauCeti.NumberTheory.GaloisRepresentation.NonsolvableImage
import TauCeti.RepresentationTheory.Irreducible.Absolute.Restriction
import TauCeti.RepresentationTheory.SolvableImage

/-!
# Image hypotheses on residual Galois representations

To choose Taylor–Wiles auxiliary primes for a residual representation
`ρbar : G_F →* GL_n(k)` of the absolute Galois group `G_F` of a field `F`, over a field `k` of
characteristic `p`, modularity lifting theorems impose one of three different conditions on the
image of `ρbar`. In rank two they are:

1. *cyclotomic absolute irreducibility*: the restriction of `ρbar` to `G_{F(ζ_p)}` is absolutely
   irreducible (`MonoidHom.IsCyclotomicAbsIrred`). This is the hypothesis of the
   Khare–Wintenberger argument for odd `p`;
2. *big image*: the image of `ρbar` contains `SL_n(𝔽_p)` (`MonoidHom.HasBigImage`). In rank two
   with `p ≥ 5` this is the hypothesis of Gee's argument;
3. *nonsolvable image*: the image `ρbar.range` is not a solvable group. This is the hypothesis of
   the Khare–Wintenberger argument at `p = 2`. It is stated directly as
   `¬ Group.IsSolvable ρbar.range`, as in the rest of the library, and needs no new definition.

Here `G_F` is `Gal(F^alg/F)`, `F(ζ_p)` is the subfield of the algebraic closure `F^alg` generated
over `F` by all `p`-th roots of unity, and `G_{F(ζ_p)}` is the subgroup of `G_F` fixing it.
Condition (1) is stated for `G_F`, and not for the Galois group of an arbitrary extension `L / F`
through which `ρbar` factors, because such an `L` need not contain the `p`-th roots of unity. The
three conditions are not interchangeable, and this file records how they are related. In rank two, a
nonsolvable image gives cyclotomic absolute irreducibility, because `F(ζ_p) / F` is abelian
(`MonoidHom.isCyclotomicAbsIrred_of_not_isSolvable_range`). Big image survives restriction to a
normal subgroup of index prime to `p` (`MonoidHom.HasBigImage.comp_subtype_of_coprime_index`), such
as `G_{F(ζ_p)}`, so in every positive rank and for every prime `p` a big image gives cyclotomic
absolute irreducibility (`MonoidHom.HasBigImage.isCyclotomicAbsIrred`). When `SL_n(𝔽_p)` is perfect,
as it is for `p ≥ 5` and for `n ≥ 3`, a big image of rank `n ≥ 2` is moreover nonsolvable
(`MonoidHom.HasBigImage.not_isSolvable_range`), and big image survives restriction to a subgroup
containing a term of the derived series, such as the subgroup fixing a solvable extension
(`MonoidHom.HasBigImage.comp_subtype_of_derivedSeries_le`). In particular, in rank two and for
`p ≥ 5` a big image satisfies all three conditions.
For `p = 2` the field `F(ζ_2)` is `F`, and condition (1) is plain absolute irreducibility
(`MonoidHom.isCyclotomicAbsIrred_two_iff`). Condition (1) is inherited by the subgroups between
`G_{F(ζ_p)}` and `G_F`
(`MonoidHom.IsCyclotomicAbsIrred.isAbsolutelyIrreducible_comp_fixingSubgroup`): so a representation
induced from the Galois group of a quadratic subfield of `F(ζ_p)`, which is reducible there, fails
it although it may be absolutely irreducible. Condition (1) is unchanged by extending the field of
coefficients and by conjugation (`MonoidHom.isCyclotomicAbsIrred_map_iff`,
`MonoidHom.isCyclotomicAbsIrred_conj_iff`).

The big image condition is independent of `F`, so it is stated for a representation of an
arbitrary group, over any commutative ring of characteristic `p`. Containing `SL_n(𝔽_p)` is a
condition on the matrices, not on their conjugacy class: the prime field `𝔽_p` is embedded in `k`
canonically, but for `n ≥ 2` the group `SL_n(𝔽_p)` is not normal in `GL_n(k)` when `k ≠ 𝔽_p`.
A big image gives absolute irreducibility in every positive rank and every characteristic
(`MonoidHom.HasBigImage.isAbsolutelyIrreducible`), and its order is a multiple of the order of
`SL_n(𝔽_p)` (`MonoidHom.HasBigImage.natCard_dvd`). Big image is kept by a change of coefficients
(`MonoidHom.HasBigImage.map`), and reflected by an injective one (`MonoidHom.hasBigImage_map_iff`).
It passes from `ρ.comp f` to `ρ` (`MonoidHom.HasBigImage.of_comp`), and is unchanged by inflation
along a surjective `f` (`MonoidHom.hasBigImage_comp_surjective_iff`).

## Main definitions

* `MonoidHom.IsCyclotomicAbsIrred ρbar p`: the restriction of `ρbar : G_F →* GL_n(k)` to the
  subgroup fixing the `p`-th roots of unity is absolutely irreducible.
* `MonoidHom.HasBigImage ρ p`: the image of `ρ : G →* GL_n(R)` contains `SL_n(𝔽_p)`, for a
  commutative ring `R` of characteristic `p`.

## Main results

* `MonoidHom.isCyclotomicAbsIrred_iff_span`: the span criterion for cyclotomic absolute
  irreducibility.
* `MonoidHom.IsCyclotomicAbsIrred.isAbsolutelyIrreducible_comp_fixingSubgroup` and
  `MonoidHom.IsCyclotomicAbsIrred.isAbsolutelyIrreducible`: it gives absolute irreducibility on
  every intermediate subgroup, in particular of `ρbar` itself.
* `MonoidHom.isCyclotomicAbsIrred_two_iff`: for `p = 2` it is absolute irreducibility.
* `MonoidHom.isCyclotomicAbsIrred_map_iff` and `MonoidHom.isCyclotomicAbsIrred_conj_iff`: it is
  invariant under extension of coefficients and conjugation.
* `MonoidHom.isCyclotomicAbsIrred_of_not_isSolvable_range`: in rank two, nonsolvable image gives
  cyclotomic absolute irreducibility.
* `MonoidHom.hasBigImage_iff`: `ρ` has big image exactly when every matrix of `SL_n(𝔽_p)`, read
  in `M_n(R)`, is a value of `ρ`.
* `MonoidHom.HasBigImage.map` and `MonoidHom.hasBigImage_map_iff`: change of coefficients.
* `MonoidHom.HasBigImage.of_comp` and `MonoidHom.hasBigImage_comp_surjective_iff`: change of the
  group.
* `MonoidHom.HasBigImage.isAbsolutelyIrreducible`: a big image is absolutely irreducible.
* `MonoidHom.HasBigImage.natCard_dvd`: `#SL_n(𝔽_p)` divides the order of a big image.
* `MonoidHom.HasBigImage.not_isSolvable_range`: if `SL_n(𝔽_p)` is perfect and `n ≥ 2`, a big image
  is nonsolvable.
* `MonoidHom.HasBigImage.comp_subtype_of_derivedSeries_le`: if `SL_n(𝔽_p)` is perfect, big image
  passes to subgroups containing a term of the derived series.
* `MonoidHom.HasBigImage.comp_subtype_of_coprime_index`: big image passes to normal subgroups of
  index prime to `p`.
* `MonoidHom.HasBigImage.isCyclotomicAbsIrred`: over a field of positive characteristic, big image
  gives cyclotomic absolute irreducibility.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), Theorem 5.2 and §5.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178 (2009),
  §4 and §5.
-/

public section

open Matrix IntermediateField

namespace MonoidHom

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-! ### Big image -/

section BigImage

variable {G : Type*} [Group G] {R : Type*} [CommRing R]

/-- A matrix representation `ρ : G →* GL_n(R)` over a commutative ring of characteristic `p` **has
big image** if its image contains `SL_n(𝔽_p)`, embedded in `GL_n(R)` by `SpecialLinearGroup.mapGL`
through the prime ring `𝔽_p = ZMod p` of `R`. For a field `R`, `n = 2` and `p ≥ 5` this is the
image hypothesis of Gee's modularity lifting theorem. -/
def HasBigImage (ρ : G →* GL n R) (p : ℕ) [CharP R p] : Prop :=
  letI := ZMod.algebra R p
  (SpecialLinearGroup.mapGL R : SpecialLinearGroup n (ZMod p) →* GL n R).range ≤ ρ.range

variable {ρ : G →* GL n R} {p : ℕ} [CharP R p]

/-- `ρ` has big image exactly when its image contains the image of `SL_n(𝔽_p)` in `GL_n(R)`. -/
theorem hasBigImage_def : ρ.HasBigImage p ↔
    letI := ZMod.algebra R p
    (SpecialLinearGroup.mapGL R : SpecialLinearGroup n (ZMod p) →* GL n R).range ≤ ρ.range :=
  Iff.rfl

/-- **The matrix form of big image.** `ρ` has big image exactly when every matrix of
`SL_n(𝔽_p)`, read in `M_n(R)`, is a value of `ρ`. -/
theorem hasBigImage_iff :
    ρ.HasBigImage p ↔ ∀ A : SpecialLinearGroup n (ZMod p),
      ∃ g, (ρ g : Matrix n n R) = (A : Matrix n n (ZMod p)).map (ZMod.castHom (dvd_refl p) R) := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  -- Under `ZMod.algebra R p`, the structure map `𝔽_p → R` is `ZMod.castHom`.
  have hmap (A : SpecialLinearGroup n (ZMod p)) : (SpecialLinearGroup.mapGL R A : Matrix n n R) =
      (A : Matrix n n (ZMod p)).map (ZMod.castHom (dvd_refl p) R) :=
    (SpecialLinearGroup.mapGL_coe_matrix A).trans (congrArg
      (fun f : ZMod p →+* R ↦ (A : Matrix n n (ZMod p)).map f) (Subsingleton.elim _ _))
  refine ⟨fun h A ↦ ?_, fun h _ ⟨A, hA⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h ⟨A, rfl⟩
    exact ⟨g, by rw [hg, hmap]⟩
  · obtain ⟨g, hg⟩ := h A
    exact ⟨g, hA ▸ Units.ext (by rw [hg, hmap])⟩

/-- **Big image passes up from a restriction.** If `ρ.comp f` has big image, then so does `ρ`. -/
theorem HasBigImage.of_comp {H : Type*} [Group H] {f : H →* G} (h : (ρ.comp f).HasBigImage p) :
    ρ.HasBigImage p :=
  h.trans ((MonoidHom.range_comp ρ f).trans_le (Subgroup.map_le_range ρ _))

/-- **Big image is invariant under inflation**: precomposing `ρ` with a surjective homomorphism does
not change its image. For example, a representation of `Gal(L/F)` has big image exactly when its
inflation to the absolute Galois group of `F` does. -/
@[simp]
theorem hasBigImage_comp_surjective_iff {H : Type*} [Group H] (f : H →* G)
    (hf : Function.Surjective f) : (ρ.comp f).HasBigImage p ↔ ρ.HasBigImage p := by
  rw [hasBigImage_def, hasBigImage_def, MonoidHom.range_comp_of_surjective _ _ hf]

/-- **Big image is kept by a change of coefficients** to another ring of characteristic `p`. -/
theorem HasBigImage.map {S : Type*} [CommRing S] [CharP S p] (f : R →+* S)
    (h : ρ.HasBigImage p) : ((GeneralLinearGroup.map f).comp ρ).HasBigImage p := by
  refine hasBigImage_iff.2 fun A ↦ ?_
  obtain ⟨g, hg⟩ := hasBigImage_iff.1 h A
  refine ⟨g, ?_⟩
  rw [MonoidHom.comp_apply, GeneralLinearGroup.val_map_apply, hg, Matrix.map_map]
  exact congrArg (fun φ : ZMod p →+* S ↦ (A : Matrix n n (ZMod p)).map φ)
    (Subsingleton.elim (f.comp (ZMod.castHom (dvd_refl p) R)) _)

/-- **Big image descends along an injective change of coefficients.** For an injective ring
homomorphism `f : R → S`, such as a field extension, `ρ` has big image exactly when its extension of
coefficients to `S` does. -/
@[simp]
theorem hasBigImage_map_iff {S : Type*} [CommRing S] [CharP S p] {f : R →+* S}
    (hf : Function.Injective f) :
    ((GeneralLinearGroup.map f).comp ρ).HasBigImage p ↔ ρ.HasBigImage p := by
  refine ⟨fun h ↦ hasBigImage_iff.2 fun A ↦ ?_, HasBigImage.map f⟩
  obtain ⟨g, hg⟩ := hasBigImage_iff.1 h A
  refine ⟨g, Matrix.map_injective hf ?_⟩
  beta_reduce
  rw [← GeneralLinearGroup.val_map_apply, ← MonoidHom.comp_apply, hg, Matrix.map_map]
  exact congrArg (fun φ : ZMod p →+* S ↦ (A : Matrix n n (ZMod p)).map φ)
    (Subsingleton.elim _ (f.comp (ZMod.castHom (dvd_refl p) R)))

/-- **A big image has order divisible by `#SL_n(𝔽_p)`.** When the image of `ρ` is infinite both
sides of the divisibility are read with `Nat.card`, and the statement is trivial. -/
theorem HasBigImage.natCard_dvd (h : ρ.HasBigImage p) :
    Nat.card (SpecialLinearGroup n (ZMod p)) ∣ Nat.card ρ.range := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  have : FaithfulSMul (ZMod p) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (ZMod.castHom_injective R)
  rw [Nat.card_congr (MonoidHom.ofInjective
    (SpecialLinearGroup.mapGL_injective (n := n) (R := ZMod p) (S := R))).toEquiv]
  exact Subgroup.card_dvd_of_le h

/-- **A big image of rank at least two is not solvable** when `SL_n(𝔽_p)` is perfect. This is the
case for `p ≥ 5` (`Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard`) and, in rank at
least three, for every prime `p`
(`Matrix.SpecialLinearGroup.commutator_eq_top_of_three_le_card`). -/
theorem HasBigImage.not_isSolvable_range [Group.IsPerfect (SpecialLinearGroup n (ZMod p))]
    [Nontrivial n] [Nontrivial R] (h : ρ.HasBigImage p) : ¬ Group.IsSolvable ρ.range := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  have : FaithfulSMul (ZMod p) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (ZMod.castHom_injective R)
  have : Nontrivial (ZMod p) := (ZMod.castHom (dvd_refl p) R).domain_nontrivial
  have : Nontrivial (SpecialLinearGroup n (ZMod p)) := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    exact (SpecialLinearGroup.transvection_injective hij).nontrivial
  intro hs
  -- `SL_n(𝔽_p)` embeds in the image of `ρ`, so it would be solvable.
  exact Group.IsPerfect.not_isSolvable (SpecialLinearGroup n (ZMod p))
    (Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.inclusion h).comp (SpecialLinearGroup.mapGL R).rangeRestrict)
      ((Subgroup.inclusion_injective h).comp
        (MonoidHom.rangeRestrict_injective_iff.2 SpecialLinearGroup.mapGL_injective)))

/-- **Big image passes to subgroups containing a term of the derived series** when `SL_n(𝔽_p)` is
perfect, because `SL_n(𝔽_p)` then lies in the image of every term of the derived series. For
example, the subgroup of a Galois group fixing a solvable extension contains such a term. -/
theorem HasBigImage.comp_subtype_of_derivedSeries_le
    [Group.IsPerfect (SpecialLinearGroup n (ZMod p))] {N : Subgroup G} {m : ℕ}
    (hN : Subgroup.derivedSeries G m ≤ N) (h : ρ.HasBigImage p) :
    (ρ.comp N.subtype).HasBigImage p := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  have : Group.IsPerfect
      (SpecialLinearGroup.mapGL R : SpecialLinearGroup n (ZMod p) →* GL n R).range :=
    Group.IsPerfect.range _
  rw [hasBigImage_def, ← MonoidHom.map_range, N.range_subtype]
  exact (Group.IsPerfect.le_map_derivedSeries h m).trans (Subgroup.map_mono hN)

/-- **Big image passes to normal subgroups of index prime to `p`**, in every rank and every
characteristic. The group `SL_n(𝔽_p)` is generated by transvections, and each of them is the
`N.index`-th power of another one, because `N.index` is invertible modulo `p`. For example, the
subgroup fixing the `p`-th roots of unity has index prime to `p`. -/
theorem HasBigImage.comp_subtype_of_coprime_index {N : Subgroup G} [N.Normal]
    (hN : N.index.Coprime p) (h : ρ.HasBigImage p) : (ρ.comp N.subtype).HasBigImage p := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  rw [hasBigImage_def, ← MonoidHom.map_range, N.range_subtype]
  -- `SL_n(ℤ)` is generated by transvections and maps onto `SL_n(ℤ/p)`.
  let π := SpecialLinearGroup.map (n := n) (Int.castRingHom (ZMod p))
  suffices hπ : (⊤ : Subgroup (SpecialLinearGroup n ℤ)) ≤
      (N.map ρ).comap ((SpecialLinearGroup.mapGL R).comp π) by
    rintro _ ⟨A, rfl⟩
    obtain ⟨B, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective A
    exact hπ (Subgroup.mem_top B)
  rw [← SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top, Subgroup.closure_le]
  rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
  let u := ZMod.unitOfCoprime N.index hN
  have hpow : π (SpecialLinearGroup.transvection hij c) =
      SpecialLinearGroup.transvection hij (↑u⁻¹ * (c : ZMod p)) ^ N.index := by
    have hu : (N.index : ZMod p) = u := (ZMod.coe_unitOfCoprime _ hN).symm
    rw [SpecialLinearGroup.map_transvection, SpecialLinearGroup.transvection_pow, nsmul_eq_mul,
      hu, Units.mul_inv_cancel_left, eq_intCast]
  obtain ⟨g, hg⟩ := h ⟨SpecialLinearGroup.transvection hij (↑u⁻¹ * (c : ZMod p)), rfl⟩
  refine ⟨g ^ N.index, N.pow_index_mem g, ?_⟩
  rw [TransvectionStruct.toSpecialLinearGroup_mk, MonoidHom.comp_apply, hpow, map_pow, map_pow, hg]

/-- **A big image is absolutely irreducible**, in every positive rank and every characteristic:
the matrices of `SL_n(𝔽_p)` span `M_n(𝔽_p)`, hence their images span `M_n(k)`. -/
theorem HasBigImage.isAbsolutelyIrreducible [Nonempty n] [CharP k p] {ρ : G →* GL n k}
    (h : ρ.HasBigImage p) : (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  refine Representation.isAbsolutelyIrreducible_ofGL_iff.2 ⟨‹_›, top_unique ?_⟩
  rw [← Matrix.span_range_map_eq_top (ZMod.castHom (dvd_refl p) k)
    (SpecialLinearGroup.span_range_coe_eq_top n (ZMod p))]
  refine Submodule.span_mono ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨g, hg⟩ := hasBigImage_iff.1 h A
  exact ⟨g, hg⟩

end BigImage

/-! ### Cyclotomic absolute irreducibility -/

section Cyclotomic

variable {F : Type*} [Field F]

/-- A matrix representation `ρbar : G_F →* GL_n(k)` of the absolute Galois group of `F` is
**cyclotomically absolutely irreducible** at `p` if its restriction to `G_{F(ζ_p)}`, the subgroup of
`G_F` fixing the `p`-th roots of unity of the algebraic closure of `F`, is absolutely irreducible.

A representation of `Gal(L/F)` for a normal extension `L / F` is to be inflated to `G_F` first: if
`L` does not contain the `p`-th roots of unity, those it does contain do not determine the image of
`G_{F(ζ_p)}` in `Gal(L/F)`. -/
def IsCyclotomicAbsIrred (ρbar : Gal(AlgebraicClosure F/F) →* GL n k) (p : ℕ) : Prop :=
  (Representation.ofGL
    (ρbar.comp (adjoin F {x : AlgebraicClosure F | x ^ p = 1}).fixingSubgroup.subtype)
    ).IsAbsolutelyIrreducible

variable {ρbar : Gal(AlgebraicClosure F/F) →* GL n k} {p : ℕ}

/-- `ρbar` is cyclotomically absolutely irreducible at `p` exactly when its restriction to the
subgroup fixing the `p`-th roots of unity is absolutely irreducible. -/
theorem isCyclotomicAbsIrred_def : ρbar.IsCyclotomicAbsIrred p ↔
    (Representation.ofGL
      (ρbar.comp (adjoin F {x : AlgebraicClosure F | x ^ p = 1}).fixingSubgroup.subtype)
      ).IsAbsolutelyIrreducible :=
  Iff.rfl

/-- **The span criterion for cyclotomic absolute irreducibility.** `ρbar` is cyclotomically
absolutely irreducible at `p` exactly when `n` is nonempty and the matrices `ρbar σ`, for `σ`
fixing the `p`-th roots of unity, span `M_n(k)`. -/
theorem isCyclotomicAbsIrred_iff_span :
    ρbar.IsCyclotomicAbsIrred p ↔ Nonempty n ∧
      Submodule.span k ((fun σ ↦ (ρbar σ : Matrix n n k)) ''
        (adjoin F {x : AlgebraicClosure F | x ^ p = 1}).fixingSubgroup) = ⊤ := by
  rw [IsCyclotomicAbsIrred, Representation.isAbsolutelyIrreducible_ofGL_iff, Set.image_eq_range]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, SetLike.coe_sort_coe]

/-- **Restriction to an intermediate subgroup.** If `ρbar` is cyclotomically absolutely irreducible
at `p`, then its restriction to `G_K` is absolutely irreducible for every intermediate field `K`
contained in the field generated by the `p`-th roots of unity. -/
theorem IsCyclotomicAbsIrred.isAbsolutelyIrreducible_comp_fixingSubgroup
    (h : ρbar.IsCyclotomicAbsIrred p) {K : IntermediateField F (AlgebraicClosure F)}
    (hK : K ≤ adjoin F {x : AlgebraicClosure F | x ^ p = 1}) :
    (Representation.ofGL (ρbar.comp K.fixingSubgroup.subtype)).IsAbsolutelyIrreducible := by
  refine Representation.IsAbsolutelyIrreducible.of_comp
    (f := Subgroup.inclusion (fixingSubgroup_antitone hK)) ?_
  rw [← Representation.ofGL_comp, MonoidHom.comp_assoc, Subgroup.subtype_comp_inclusion]
  exact h

/-- A cyclotomically absolutely irreducible representation is absolutely irreducible. -/
theorem IsCyclotomicAbsIrred.isAbsolutelyIrreducible (h : ρbar.IsCyclotomicAbsIrred p) :
    (Representation.ofGL ρbar).IsAbsolutelyIrreducible := by
  refine Representation.IsAbsolutelyIrreducible.of_comp
    (f := (adjoin F {x : AlgebraicClosure F | x ^ p = 1}).fixingSubgroup.subtype) ?_
  rw [← Representation.ofGL_comp]
  exact h

/-- **Cyclotomic absolute irreducibility is invariant under extension of coefficients.** For a field
extension `K / k`, the extension of scalars of `ρbar` to `K` is cyclotomically absolutely
irreducible at `p` exactly when `ρbar` is. -/
@[simp]
theorem isCyclotomicAbsIrred_map_iff {K : Type*} [Field K] [Algebra k K] :
    ((GeneralLinearGroup.map (algebraMap k K)).comp ρbar).IsCyclotomicAbsIrred p ↔
      ρbar.IsCyclotomicAbsIrred p := by
  rw [isCyclotomicAbsIrred_def, isCyclotomicAbsIrred_def, MonoidHom.comp_assoc,
    Representation.isAbsolutelyIrreducible_ofGL_map_iff]

/-- **Cyclotomic absolute irreducibility is invariant under conjugation.** For `P ∈ GL_n(k)`, the
representation `σ ↦ P ρbar(σ) P⁻¹` is cyclotomically absolutely irreducible at `p` exactly when
`ρbar` is. -/
@[simp]
theorem isCyclotomicAbsIrred_conj_iff (P : GL n k) :
    ((MulAut.conj P : GL n k →* GL n k).comp ρbar).IsCyclotomicAbsIrred p ↔
      ρbar.IsCyclotomicAbsIrred p := by
  rw [isCyclotomicAbsIrred_def, isCyclotomicAbsIrred_def, MonoidHom.comp_assoc,
    Representation.isAbsolutelyIrreducible_ofGL_conj_iff]

/-- **Cyclotomic absolute irreducibility at `2`.** The square roots of unity `±1` lie in `F`, so at
`p = 2` cyclotomic absolute irreducibility is absolute irreducibility. -/
@[simp]
theorem isCyclotomicAbsIrred_two_iff :
    ρbar.IsCyclotomicAbsIrred 2 ↔ (Representation.ofGL ρbar).IsAbsolutelyIrreducible := by
  have hsurj : Function.Surjective (⊤ : Subgroup Gal(AlgebraicClosure F/F)).subtype :=
    fun σ ↦ ⟨⟨σ, Subgroup.mem_top σ⟩, rfl⟩
  rw [IsCyclotomicAbsIrred, Representation.ofGL_comp, adjoin_setOf_sq_eq_one_eq_bot,
    fixingSubgroup_bot, isAbsolutelyIrreducible_comp_surjective_iff _ hsurj]

open Representation in
/-- **Nonsolvable image gives cyclotomic absolute irreducibility in rank two.** The field generated
by the `p`-th roots of unity is abelian over `F`, so restricting to the subgroup fixing it keeps a
two-dimensional image nonsolvable, hence absolutely irreducible. -/
theorem isCyclotomicAbsIrred_of_not_isSolvable_range [NeZero p] (hn : Fintype.card n = 2)
    (h : ¬ Group.IsSolvable ρbar.range) : ρbar.IsCyclotomicAbsIrred p := by
  have := isAbelianGalois_adjoin_nth_roots F (M := AlgebraicClosure F) p
  rw [IsCyclotomicAbsIrred, Representation.ofGL_comp]
  have hV : Module.finrank k (n → k) = 2 := by rw [Module.finrank_fintype_fun_eq_card, hn]
  exact isAbsolutelyIrreducible_comp_fixingSubgroup_of_not_isSolvable_range_asGroupHom hV _
    ((isSolvable_range_asGroupHom_ofGL_iff ρbar).not.mpr h)

/-- **Big image gives cyclotomic absolute irreducibility**, in every positive rank and every
positive characteristic. The subgroup fixing the `p`-th roots of unity is normal of index prime to
`p`, so it still has big image. For `p ≥ 5` in rank two this is the passage from the image
hypothesis of Gee's argument to that of Khare–Wintenberger's. -/
theorem HasBigImage.isCyclotomicAbsIrred [CharP k p] [NeZero p] [Nonempty n]
    (h : ρbar.HasBigImage p) : ρbar.IsCyclotomicAbsIrred p := by
  have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right (NeZero.ne p)
  have : (adjoin F {x : AlgebraicClosure F | x ^ p = 1}).fixingSubgroup.Normal := by
    rw [fixingSubgroup_adjoin_nth_roots_eq_ker]
    infer_instance
  exact (h.comp_subtype_of_coprime_index
    (coprime_index_fixingSubgroup_adjoin_nth_roots hp)).isAbsolutelyIrreducible

end Cyclotomic

end MonoidHom
