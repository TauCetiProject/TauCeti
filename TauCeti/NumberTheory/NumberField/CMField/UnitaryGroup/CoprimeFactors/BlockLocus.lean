/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.Topology.Algebra.Group.Slice
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Semiconj
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Matrix.Idempotent.Conjugacy
import TauCeti.Topology.Algebra.Ring.Idempotent
import TauCeti.Topology.Instances.Matrix

/-!
# The block diagonal locus at a split place is a slice

Let `E` be a CM field, `G_f` its finite adelic unitary group, `w` a finite place of `E` and
`E_w` the completion. For `P ∈ E_w[X]` the **characteristic polynomial locus**
`charpolyLocus E ι w P` is the set of `y ∈ G_f` whose component `y_w ∈ GL_n(E_w)` has
characteristic polynomial `P`; for a further polynomial `p` and a matrix `ε` the
**block locus** `blockLocus E ι w P p ε` is the subset where moreover `p(y_w) = ε`.

Let `A`, `B` be monic with `u * A + v * B = 1` in `E_w[X]`. If `y_w` has characteristic
polynomial `A * B`, then `(v * B)(y_w)` is the idempotent projecting onto the kernel of `A(y_w)`,
of rank `deg A`. For an idempotent `ε` of rank `deg A`, for instance the diagonal projector onto
`deg A` coordinates, the elements with `(v * B)(y_w) = ε` are those for which `y_w` is block
diagonal with respect to `ε` with the block of characteristic polynomial `A` on the range of `ε`
(commuting with `ε` alone is not enough: that block could have characteristic polynomial `B`).
At a split place `w`, where `GL_n(E_w)` acts on `G_f` by conjugation through the embedding
`ι_w = ofSplitPlace E ι w hw`, the block locus is then a slice in the characteristic polynomial
locus, with stabiliser the units commuting with `ε` (the Levi subgroup of block diagonal
matrices):

* every element of the characteristic polynomial locus is conjugate into the block locus, since
  idempotent matrices of equal rank are conjugate;
* a conjugate `ι_w(g) y ι_w(g)⁻¹` of a point of the block locus lies in it exactly when `g`
  commutes with `ε`;
* near a point `y` of the block locus, the idempotents `(v * B)(x_w)` are close to `ε` and hence
  conjugate to it by matrices close to `1` (`IsIdempotentElem.eventually_exists_semiconjBy`).

This is the first half of the vanishing of invariant distributions supported on elements whose
characteristic polynomial at a split place has two coprime factors (after Deligne, Kazhdan and
Vignéras): the slice reduces such a distribution to the Levi subgroup through
`TauCeti.IsSlice.map_eq_zero_of_integral_eq_zero_of_eq_fiberIntegral`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.charpolyLocus E ι w P`: the elements whose component at `w`
  has characteristic polynomial `P`.
* `TauCeti.finiteAdelicUnitaryGroup.blockLocus E ι w P p ε`: the elements of
  `charpolyLocus E ι w P` whose component `y_w` at `w` satisfies `p(y_w) = ε`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.isClosed_charpolyLocus`: the characteristic polynomial locus
  is closed.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_mul_mul_inv_mem_blockLocus_iff`:
  `ι_w(g) y ι_w(g)⁻¹` lies in the block locus exactly when `y` lies in the characteristic
  polynomial locus and `g` conjugates `p(y_w)` to `ε`.
* `TauCeti.finiteAdelicUnitaryGroup.isSlice_blockLocus`: for `u * A + v * B = 1` and an
  idempotent `ε` of rank `deg A`, the block locus for `A * B`, `v * B` and `ε` is a slice in the
  characteristic polynomial locus of `A * B` for the conjugation action of `GL_n(E_w)` through
  `ι_w`, with stabiliser the units commuting with `ε`.

## References

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, for
  the vanishing of invariant distributions on classes with coprime factors at a place.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`, declarations `New.charpolyLocus`,
`New.blockLocus`, `New.semiconjBy_aeval_atPlace_conj`, `New.conj_mem_blockLocus_iff` and
`New.isSlice_blockLocus`. There the stabiliser is the block diagonal group of a coordinate
projector; here `ε` is any idempotent of rank `deg A`, and the conjugacy of idempotents of equal
rank is `Matrix.exists_semiconjBy_of_isIdempotentElem`.
-/

public section

open IsDedekindDomain Matrix NumberField Polynomial Filter Topology

namespace TauCeti

namespace finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

variable (E ι w) in
/-- The **characteristic polynomial locus**: the elements of `G_f` whose component at `w` has
characteristic polynomial `P`. -/
def charpolyLocus (P : (w.adicCompletion E)[X]) : Set (finiteAdelicUnitaryGroup E ι) :=
  {y | (proj E ι w y : Matrix ι ι (w.adicCompletion E)).charpoly = P}

variable (E ι w) in
/-- The **block locus**: the elements `y` of `charpolyLocus E ι w P` whose component `y_w` at `w`
satisfies `p(y_w) = ε`. When `p = v * B` for monic `A`, `B` with `P = A * B` and
`u * A + v * B = 1`, and `ε` is a coordinate projector, these are the `y` for which `y_w` is block
diagonal for `ε` with the block of characteristic polynomial `A` on the range of `ε`. -/
def blockLocus (P p : (w.adicCompletion E)[X]) (ε : Matrix ι ι (w.adicCompletion E)) :
    Set (finiteAdelicUnitaryGroup E ι) :=
  {y ∈ charpolyLocus E ι w P | aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p = ε}

/-- Membership in the characteristic polynomial locus. -/
@[simp]
theorem mem_charpolyLocus {P : (w.adicCompletion E)[X]} {y : finiteAdelicUnitaryGroup E ι} :
    y ∈ charpolyLocus E ι w P ↔ (proj E ι w y : Matrix ι ι (w.adicCompletion E)).charpoly = P :=
  Iff.rfl

/-- Membership in the block locus. -/
@[simp]
theorem mem_blockLocus {P p : (w.adicCompletion E)[X]} {ε : Matrix ι ι (w.adicCompletion E)}
    {y : finiteAdelicUnitaryGroup E ι} :
    y ∈ blockLocus E ι w P p ε ↔ y ∈ charpolyLocus E ι w P ∧
      aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p = ε :=
  Iff.rfl

/-- The characteristic polynomial locus is closed. -/
theorem isClosed_charpolyLocus (P : (w.adicCompletion E)[X]) :
    IsClosed (charpolyLocus E ι w P) :=
  (isClosed_setOf_charpoly_eq P).preimage (Units.continuous_val.comp (continuous_proj w))

variable (hw : w.conjPlace ≠ w)

/-- `ι_w(g) y ι_w(g)⁻¹` lies in the characteristic polynomial locus exactly when `y` does. -/
theorem ofSplitPlace_mul_mul_inv_mem_charpolyLocus_iff {P : (w.adicCompletion E)[X]}
    {g : GL ι (w.adicCompletion E)} {y : finiteAdelicUnitaryGroup E ι} :
    ofSplitPlace E ι w hw g * y * (ofSplitPlace E ι w hw g)⁻¹ ∈ charpolyLocus E ι w P ↔
      y ∈ charpolyLocus E ι w P := by
  simp [charpoly_units_conj]

/-- For a polynomial `p`, the matrix `g` conjugates `p(y_w)` to `p` of the component at `w` of
`ι_w(g) y ι_w(g)⁻¹`. -/
theorem semiconjBy_aeval_proj_ofSplitPlace_mul_mul_inv (g : GL ι (w.adicCompletion E))
    (y : finiteAdelicUnitaryGroup E ι) (p : (w.adicCompletion E)[X]) :
    SemiconjBy (g : Matrix ι ι (w.adicCompletion E))
      (aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p)
      (aeval (proj E ι w (ofSplitPlace E ι w hw g * y * (ofSplitPlace E ι w hw g)⁻¹) :
        Matrix ι ι (w.adicCompletion E)) p) := by
  rw [aeval_eq_smeval, aeval_eq_smeval]
  refine SemiconjBy.smeval_right ?_ p
  simp [SemiconjBy, mul_assoc]

/-- `ι_w(g) y ι_w(g)⁻¹` lies in the block locus exactly when `y` lies in the characteristic
polynomial locus and `g` conjugates `p(y_w)` to `ε`. -/
theorem ofSplitPlace_mul_mul_inv_mem_blockLocus_iff {P p : (w.adicCompletion E)[X]}
    {ε : Matrix ι ι (w.adicCompletion E)} {g : GL ι (w.adicCompletion E)}
    {y : finiteAdelicUnitaryGroup E ι} :
    ofSplitPlace E ι w hw g * y * (ofSplitPlace E ι w hw g)⁻¹ ∈ blockLocus E ι w P p ε ↔
      y ∈ charpolyLocus E ι w P ∧ SemiconjBy (g : Matrix ι ι (w.adicCompletion E))
        (aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p) ε := by
  rw [mem_blockLocus]
  refine and_congr (ofSplitPlace_mul_mul_inv_mem_charpolyLocus_iff hw) ?_
  rw [SemiconjBy, (semiconjBy_aeval_proj_ofSplitPlace_mul_mul_inv hw g y p).eq,
    Units.mul_left_inj]

/-- If `y` lies in the characteristic polynomial locus and `g ε = p(y_w) g`, then `y` is the
conjugate `ι_w(g) x ι_w(g)⁻¹` of a point `x` of the block locus. -/
theorem exists_mem_blockLocus_ofSplitPlace_mul_mul_inv_eq {P p : (w.adicCompletion E)[X]}
    {ε : Matrix ι ι (w.adicCompletion E)} {g : GL ι (w.adicCompletion E)}
    {y : finiteAdelicUnitaryGroup E ι} (hy : y ∈ charpolyLocus E ι w P)
    (hg : SemiconjBy (g : Matrix ι ι (w.adicCompletion E)) ε
      (aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p)) :
    ∃ x ∈ blockLocus E ι w P p ε,
      ofSplitPlace E ι w hw g * x * (ofSplitPlace E ι w hw g)⁻¹ = y :=
  ⟨_, (ofSplitPlace_mul_mul_inv_mem_blockLocus_iff hw (g := g⁻¹)).2
    ⟨hy, hg.units_inv_symm_left⟩, by simp [mul_assoc]⟩

variable {A B u v : (w.adicCompletion E)[X]} {ε : Matrix ι ι (w.adicCompletion E)}

/-- **The block locus is a slice.** Let `u * A + v * B = 1` and let `ε` be an idempotent matrix
of rank `deg A`. For the conjugation action of `GL_n(E_w)` on `G_f` through `ι_w`, the elements
`y` with `χ(y_w) = A * B` and `(v * B)(y_w) = ε` form a slice in the elements with
`χ(y_w) = A * B`, with stabiliser the units commuting with `ε`. -/
theorem isSlice_blockLocus (huv : u * A + v * B = 1) (hε : IsIdempotentElem ε)
    (hrank : ε.rank = A.natDegree) :
    IsSlice (ofSplitPlace E ι w hw) (Submonoid.centralizer {ε}).units
      (blockLocus E ι w (A * B) (v * B) ε) (charpolyLocus E ι w (A * B)) where
  isClosed := isClosed_charpolyLocus _
  mem_iff c := by
    refine ⟨fun hc ↦ ?_, fun ⟨g, y, hy, hc⟩ ↦
      hc ▸ (ofSplitPlace_mul_mul_inv_mem_charpolyLocus_iff hw).2 (mem_blockLocus.1 hy).1⟩
    -- `(v * B)(c_w)` is an idempotent of rank `deg A`, hence conjugate to `ε`.
    have hc' := mem_charpolyLocus.1 hc
    obtain ⟨g, hg⟩ := exists_semiconjBy_of_isIdempotentElem
      (isIdempotentElem_aeval_mul_of_add_eq_one huv (hc' ▸ aeval_self_charpoly _)) hε
      (hrank.trans (rank_aeval_mul_of_charpoly_eq_mul hc' huv).symm)
    exact ⟨g, exists_mem_blockLocus_ofSplitPlace_mul_mul_inv_eq hw hc hg⟩
  conj_mem_iff γ y hy := by
    obtain ⟨hyC, hyε⟩ := mem_blockLocus.1 hy
    rw [ofSplitPlace_mul_mul_inv_mem_blockLocus_iff, hyε, and_iff_right hyC,
      Submonoid.mem_units_centralizer_singleton_iff]
    -- `Commute a b` is by definition `SemiconjBy a b b`.
    exact Iff.rfl
  eventually_exists_conj y hy U hU := by
    have h_lim : Tendsto
        (fun x : finiteAdelicUnitaryGroup E ι ↦
          aeval (proj E ι w x : Matrix ι ι (w.adicCompletion E)) (v * B))
        (𝓝[charpolyLocus E ι w (A * B)] y) (𝓝 ε) := by
      rw [← (mem_blockLocus.1 hy).2]
      exact ((v * B).continuous_aeval.comp
        (Units.continuous_val.comp (continuous_proj w))).continuousWithinAt.tendsto
    have h_idem : ∀ᶠ x in 𝓝[charpolyLocus E ι w (A * B)] y,
        IsIdempotentElem (aeval (proj E ι w x : Matrix ι ι (w.adicCompletion E)) (v * B)) :=
      eventually_mem_nhdsWithin.mono fun x hx ↦
        isIdempotentElem_aeval_mul_of_add_eq_one huv
          (mem_charpolyLocus.1 hx ▸ aeval_self_charpoly _)
    filter_upwards [eventually_mem_nhdsWithin, hε.eventually_exists_semiconjBy h_lim h_idem hU]
      with x hx ⟨g, hg, hg_semiconj⟩
    exact ⟨g, hg, exists_mem_blockLocus_ofSplitPlace_mul_mul_inv_eq hw hx hg_semiconj⟩

end finiteAdelicUnitaryGroup

end TauCeti
