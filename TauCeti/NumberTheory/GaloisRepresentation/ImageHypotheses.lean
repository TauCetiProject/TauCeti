/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Span
import TauCeti.NumberTheory.Cyclotomic.Adjoin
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
(`MonoidHom.isCyclotomicAbsIrred_of_not_isSolvable_range`). For `p ≥ 5`, `SL₂(𝔽_p)` is not solvable,
so a big image is nonsolvable (`MonoidHom.HasBigImage.not_isSolvable_range`), and hence satisfies
all three conditions (`MonoidHom.HasBigImage.isCyclotomicAbsIrred`). For `p = 2` the field `F(ζ_2)`
is `F`, and condition (1) is plain absolute irreducibility
(`MonoidHom.isCyclotomicAbsIrred_two_iff`). Condition (1) is inherited by the subgroups between
`G_{F(ζ_p)}` and `G_F`
(`MonoidHom.IsCyclotomicAbsIrred.isAbsolutelyIrreducible_comp_fixingSubgroup`): so a representation
induced from the Galois group of a quadratic subfield of `F(ζ_p)`, which is reducible there, fails
it although it may be absolutely irreducible.

The big image condition is independent of `F`, so it is stated for a representation of an
arbitrary group, over any commutative ring of characteristic `p`. Containing `SL_n(𝔽_p)` is a
condition on the matrices, not on their conjugacy class: the prime field `𝔽_p` is embedded in `k`
canonically, but `SL_n(𝔽_p)` is not normal in `GL_n(k)` when `k ≠ 𝔽_p`. A big image gives
absolute irreducibility in every positive rank and every characteristic
(`MonoidHom.HasBigImage.isAbsolutelyIrreducible`), and its order is a multiple of the order of
`SL_n(𝔽_p)` (`MonoidHom.HasBigImage.natCard_dvd`).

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
* `MonoidHom.isCyclotomicAbsIrred_of_not_isSolvable_range`: in rank two, nonsolvable image gives
  cyclotomic absolute irreducibility.
* `MonoidHom.hasBigImage_iff`: a big image consists of matrices realising every element of
  `SL_n(𝔽_p)`.
* `MonoidHom.HasBigImage.isAbsolutelyIrreducible`: a big image is absolutely irreducible.
* `MonoidHom.HasBigImage.natCard_dvd`: `#SL_n(𝔽_p)` divides the order of a big image.
* `MonoidHom.HasBigImage.not_isSolvable_range` and `MonoidHom.HasBigImage.isCyclotomicAbsIrred`:
  in rank two and for a prime `p ≥ 5`, a big image is nonsolvable and, over a field,
  cyclotomically absolutely irreducible.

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
big image** if its image contains `SL_n(𝔽_p)`, embedded in `GL_n(R)` through the prime ring
`𝔽_p = ZMod p` of `R`. For a field `R`, `n = 2` and `p ≥ 5` this is the image hypothesis of Gee's
modularity lifting theorem. -/
def HasBigImage (ρ : G →* GL n R) (p : ℕ) [CharP R p] : Prop :=
  (SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (ZMod.castHom (dvd_refl p) R))).range ≤
    ρ.range

variable {ρ : G →* GL n R} {p : ℕ} [CharP R p]

/-- `ρ` has big image exactly when its image contains the image of `SL_n(𝔽_p)` in `GL_n(R)`. -/
theorem hasBigImage_def : ρ.HasBigImage p ↔
    (SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (ZMod.castHom (dvd_refl p) R))).range ≤
      ρ.range :=
  Iff.rfl

/-- **The matrix form of big image.** `ρ` has big image exactly when every matrix of
`SL_n(𝔽_p)`, read in `M_n(R)`, is a value of `ρ`. -/
theorem hasBigImage_iff :
    ρ.HasBigImage p ↔ ∀ A : SpecialLinearGroup n (ZMod p),
      ∃ g, (ρ g : Matrix n n R) = (A : Matrix n n (ZMod p)).map (ZMod.castHom (dvd_refl p) R) := by
  refine ⟨fun h A ↦ ?_, fun h _ ⟨A, hA⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h ⟨A, rfl⟩
    exact ⟨g, by simp [hg]⟩
  · obtain ⟨g, hg⟩ := h A
    exact ⟨g, hA ▸ Units.ext (by simp [hg])⟩

/-- The embedding of `SL_n(𝔽_p)` in `GL_n(R)` is injective. -/
private theorem injective_toGL_comp_map :
    Function.Injective (SpecialLinearGroup.toGL.comp
      (SpecialLinearGroup.map (n := n) (ZMod.castHom (dvd_refl p) R))) := by
  intro A B h
  refine Subtype.ext (Matrix.map_injective (ZMod.castHom_injective (n := p) R) ?_)
  simpa using congrArg (fun M : GL n R ↦ (M : Matrix n n R)) h

/-- **A big image has order divisible by `#SL_n(𝔽_p)`.** When the image of `ρ` is infinite both
sides of the divisibility are read with `Nat.card`, and the statement is trivial. -/
theorem HasBigImage.natCard_dvd (h : ρ.HasBigImage p) :
    Nat.card (SpecialLinearGroup n (ZMod p)) ∣ Nat.card ρ.range := by
  rw [Nat.card_congr
    (MonoidHom.ofInjective (injective_toGL_comp_map (n := n) (p := p) (R := R))).toEquiv]
  exact Subgroup.card_dvd_of_le h

/-- **For a prime `p ≥ 5` a big image in rank two is not solvable**, because `SL₂(𝔽_p)` is not. -/
theorem HasBigImage.not_isSolvable_range [Fact p.Prime] (hn : Fintype.card n = 2) (hp : 5 ≤ p)
    (h : ρ.HasBigImage p) : ¬ Group.IsSolvable ρ.range := by
  intro hs
  -- `SL₂(𝔽_p)` embeds in the image of `ρ`, so it would be solvable.
  let φ := SpecialLinearGroup.toGL.comp
    (SpecialLinearGroup.map (n := n) (ZMod.castHom (dvd_refl p) R))
  have : Group.IsSolvable (SpecialLinearGroup n (ZMod p)) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.inclusion h).comp φ.rangeRestrict)
      ((Subgroup.inclusion_injective h).comp
        (MonoidHom.rangeRestrict_injective_iff.2 injective_toGL_comp_map))
  have : Group.IsSolvable (SpecialLinearGroup (Fin 2) (ZMod p)) :=
    (SpecialLinearGroup.reindex (ZMod p) (Fintype.equivFinOfCardEq hn)).isSolvable_congr.mp this
  have hcard := ((TauCeti.Matrix.SpecialLinearGroup.isSolvable_fin_two_iff (ZMod p)).mp this).2
  rw [Nat.card_zmod] at hcard
  omega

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
  rfl

/-- **Restriction to an intermediate subgroup.** If `ρbar` is cyclotomically absolutely irreducible
at `p`, then its restriction to `G_K` is absolutely irreducible for every intermediate field `K`
contained in the field generated by the `p`-th roots of unity. -/
theorem IsCyclotomicAbsIrred.isAbsolutelyIrreducible_comp_fixingSubgroup
    (h : ρbar.IsCyclotomicAbsIrred p) {K : IntermediateField F (AlgebraicClosure F)}
    (hK : K ≤ adjoin F {x : AlgebraicClosure F | x ^ p = 1}) :
    (Representation.ofGL (ρbar.comp K.fixingSubgroup.subtype)).IsAbsolutelyIrreducible := by
  refine Representation.IsAbsolutelyIrreducible.of_comp
    (f := Subgroup.inclusion (fixingSubgroup_antitone hK)) ?_
  rw [← Representation.ofGL_comp]
  exact h

/-- A cyclotomically absolutely irreducible representation is absolutely irreducible. -/
theorem IsCyclotomicAbsIrred.isAbsolutelyIrreducible (h : ρbar.IsCyclotomicAbsIrred p) :
    (Representation.ofGL ρbar).IsAbsolutelyIrreducible := by
  refine Representation.IsAbsolutelyIrreducible.of_comp
    (f := (adjoin F {x : AlgebraicClosure F | x ^ p = 1}).fixingSubgroup.subtype) ?_
  rw [← Representation.ofGL_comp]
  exact h

/-- **Cyclotomic absolute irreducibility at `2`.** The square roots of unity `±1` lie in `F`, so at
`p = 2` cyclotomic absolute irreducibility is absolute irreducibility. -/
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

/-- **Big image gives cyclotomic absolute irreducibility in rank two for `p ≥ 5`.** This is the
passage from the image hypothesis of Gee's argument to that of Khare–Wintenberger's. -/
theorem HasBigImage.isCyclotomicAbsIrred [CharP k p] (hn : Fintype.card n = 2) (hp : 5 ≤ p)
    (h : ρbar.HasBigImage p) : ρbar.IsCyclotomicAbsIrred p :=
  have : NeZero p := ⟨by omega⟩
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right (by omega)⟩
  isCyclotomicAbsIrred_of_not_isSolvable_range hn (h.not_isSolvable_range hn hp)

end Cyclotomic

end MonoidHom
