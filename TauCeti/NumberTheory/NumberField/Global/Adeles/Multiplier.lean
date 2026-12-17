/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.Algebra.Algebra.Subalgebra.Span
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactOpenSubmodule
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.SpanCol

/-!
# The multiplier of `GL_n` of the finite adeles

Let `E` be a number field, `𝔸_f` its finite adeles and `Ô` the integral ones. For
`g ∈ GL_n(𝔸_f)`, a *saturating* matrix `u ∈ GL_n(𝔸_f)` is one with `u` and `g u` integral and
`u⁻¹ = l + m g` for integral `l`, `m` (`Matrix.GeneralLinearGroup.IsSaturating`). This file shows
that saturating matrices exist and that they are exactly the `u` with `u Ôⁿ = Ôⁿ ∩ g⁻¹Ôⁿ`; two of
them differ by an element of `GL_n(Ô)` (`Matrix.GeneralLinearGroup.IsSaturating.exists_eq_mul_map`).
Hence the class `Δ(g)` of `det u` modulo the integral
units `Ô^×` depends on `g` alone (`NumberField.FiniteAdeleRing.glMultiplier`), and so does
`Δ_χ(g) = χ(det u)` for every character `χ` of the finite ideles trivial on `Ô^×`: it is the image
of `Δ(g)` under the character that `χ` induces on `𝔸_f^× / Ô^×`. Moreover `[Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]` is
the generalised index `[det u]`.

Existence is a lattice statement. A matrix `u` is saturating for `g` exactly when the columns of
`(u⁻¹)ᵀ` span the lattice `Ôⁿ + gᵀÔⁿ`
(`Matrix.GeneralLinearGroup.isSaturating_iff_span_col_transpose_eq`). That lattice is the column
span of `fromCols 1 gᵀ`, so it is compact, and it contains the open `Ôⁿ`, so it is open; hence it
has a basis by `NumberField.FiniteAdeleRing.exists_basis_span_eq_of_isCompact_of_isOpen`.
The index `[Ôⁿ : u Ôⁿ]` of an integral `u` is `[det u]`
(`NumberField.FiniteAdeleRing.genIndex_det_eq_relIndex`, in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice`).

The multiplier satisfies the following laws, which pass to every `Δ_χ`:

* `Δ(k g k') = Δ(g)` for `k`, `k' ∈ GL_n(Ô)`, and `Δ(g) = 1` if `g` is integral;
* `Δ(k d k') = ∏ᵢ δᵢ` for `d` diagonal, where `δᵢ Ô = Ô ∩ dᵢ⁻¹ Ô`;
* `Δ(g⁻¹) = det g · Δ(g)` and `Δ(gᵀ) = Δ(g)`;
* `Δ(σ g) = σ Δ(g)` for a ring homomorphism `σ : 𝔸_f(E) → 𝔸_f(L)` carrying `Ô_E` into `Ô_L`,
  such as conjugation;
* `Δ` is invariant under reindexing, and multiplicative on block-diagonal matrices and on
  products `a b` where `a` is `1` along `1 - e` and `b` is `1` along `e`, for an idempotent `e` of
  `𝔸_f`: for instance `a` supported at a set `S` of finite places and `b` supported off `S`.

## Main declarations

* `NumberField.FiniteAdeleRing.exists_isSaturating`: saturating matrices exist.
* `NumberField.FiniteAdeleRing.isSaturating_iff_span_col_eq`: `u` is saturating for `g` exactly
  when `u Ôⁿ = Ôⁿ ∩ g⁻¹Ôⁿ`.
* `Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_inf`,
  `Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_comap`:
  `[det u] = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]` for a saturating `u`.
* `NumberField.FiniteAdeleRing.glMultiplier`: the multiplier `Δ(g)`, the class of `det u` in
  `𝔸_f^× / Ô^×`, with `Matrix.GeneralLinearGroup.IsSaturating.glMultiplier_eq` (independence of
  `u`), `Matrix.GeneralLinearGroup.IsSaturating.lift_glMultiplier` (`Δ_χ(g) = χ(det u)`),
  `glMultiplier_map_mul_mul_map`, `glMultiplier_eq_one_of_mem`,
  `glMultiplier_map_mul_diagGL_mul_map`, `glMultiplier_inv`, `glMultiplier_transpose`,
  `glMultiplier_map`, `glMultiplier_reindexGL`, `glMultiplier_fromBlocksGL` and
  `glMultiplier_cutGL_mul_cutGL_one_sub`, with its Weil-data-free index form
  `relIndex_comap_cutGL_mul_cutGL_one_sub`.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, American Mathematical Society, 1997: coprime fractions of matrices and the
  denominator ideal.

## Attribution

Saturating matrices and the multiplier follow `New.IsSaturating` and `New.glMultiplier` in the
file `src/Lib/Weil/Construction/FiniteMultiplier.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the
multiplier is computed through elementary divisors place by place. The local unit comparison
`Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem` adapts
`New.IsSaturating.v_det_saturatingElem` and its application in
`New.Parameters.norm_finMultiplier_eq_one`. Here saturating matrices come
instead from a basis of the lattice `Ôⁿ + gᵀÔⁿ`, and the multiplier takes values in `𝔸_f^× / Ô^×`,
which covers every character trivial on `Ô^×`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Existence of saturating matrices -/

/-- **Saturating matrices exist** over the finite adeles: every `g ∈ GL_n(𝔸_f)` has one. -/
theorem exists_isSaturating (g : GL n 𝔸ᶠ[E]) :
    ∃ u : GL n 𝔸ᶠ[E], IsSaturating (integralAdeles (𝓞 E) E) g u := by
  set M := Submodule.span (integralAdeles (𝓞 E) E) (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ⊔
    Submodule.span (integralAdeles (𝓞 E) E) (Set.range (g : Matrix n n 𝔸ᶠ[E])ᵀ.col)
  -- `Ôⁿ + gᵀ Ôⁿ` is the column span of `fromCols 1 gᵀ`, hence compact, and it contains the open
  -- `Ôⁿ`, hence open.
  have hM_eq : M = Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (fromCols (1 : Matrix n n 𝔸ᶠ[E]) (g : Matrix n n 𝔸ᶠ[E])ᵀ).col) := by
    have : (fromCols (1 : Matrix n n 𝔸ᶠ[E]) (g : Matrix n n 𝔸ᶠ[E])ᵀ).col =
        Sum.elim (1 : Matrix n n 𝔸ᶠ[E]).col (g : Matrix n n 𝔸ᶠ[E])ᵀ.col :=
      funext fun j ↦ by cases j <;> ext <;> simp
    rw [this, Set.Sum.elim_range, Submodule.span_union]
  have hM_compact : IsCompact (M : Set (n → 𝔸ᶠ[E])) :=
    hM_eq ▸ isCompact_span_col isCompact_integralAdeles _
  have hM_open : IsOpen (M : Set (n → 𝔸ᶠ[E])) :=
    Submodule.isOpen_mono le_sup_left
      (by simpa using isOpen_span_col (isOpen_integralAdeles (𝓞 E) E) (1 : GL n 𝔸ᶠ[E]))
  -- A basis `β` of `M`, as the columns of an invertible matrix `w`.
  obtain ⟨β, hβ⟩ := exists_basis_span_eq_of_isCompact_of_isOpen hM_compact hM_open
  let := (Pi.basisFun 𝔸ᶠ[E] n).invertibleToMatrix β
  let w : GL n 𝔸ᶠ[E] := unitOfInvertible ((Pi.basisFun 𝔸ᶠ[E] n).toMatrix β)
  have hw : (w : Matrix n n 𝔸ᶠ[E]).col = β := by
    ext j i : 2
    simp [w, Module.Basis.toMatrix_apply]
  -- The basis `w` of `Ôⁿ + gᵀ Ôⁿ` gives the saturating matrix `(wᵀ)⁻¹`.
  refine ⟨((transposeMulEquiv n w).unop)⁻¹, isSaturating_iff_span_col_transpose_eq.2 ?_⟩
  rw [inv_inv, coe_unop_transposeMulEquiv, transpose_transpose, hw, hβ]

/-- **Saturating matrices are the bases of `Ôⁿ ∩ g⁻¹Ôⁿ`.** A matrix `u ∈ GL_n(𝔸_f)` is saturating
for `g` exactly when the `Ô`-span of its columns is `Ôⁿ ∩ g⁻¹Ôⁿ`. -/
theorem isSaturating_iff_span_col_eq {g u : GL n 𝔸ᶠ[E]} :
    IsSaturating (integralAdeles (𝓞 E) E) g u ↔
      Submodule.span (integralAdeles (𝓞 E) E) (Set.range (u : Matrix n n 𝔸ᶠ[E]).col) =
        Submodule.span (integralAdeles (𝓞 E) E) (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ⊓
          Submodule.span (integralAdeles (𝓞 E) E)
            (Set.range ((g⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col) := by
  refine ⟨IsSaturating.span_col_eq, fun h ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := exists_isSaturating g
  obtain ⟨k, rfl⟩ := exists_eq_mul_map_of_span_col_eq (hu₀.span_col_eq.trans h.symm)
  exact hu₀.mul_map k

/-- **The index of `Ôⁿ ∩ g⁻¹Ôⁿ`.** For a saturating matrix `u` of `g`,
`[Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]` is the generalised index of `det u`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_inf
    {g u : GL n 𝔸ᶠ[E]} (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    genIndex E (det u : 𝔸ᶠ[E]) = (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ⊓ Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range ((g⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup.relIndex
          (Submodule.span (integralAdeles (𝓞 E) E)
            (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup := by
  rw [← h.span_col_eq, genIndex_det_eq_relIndex h.val_mem]

/-- **The index of `Ôⁿ ∩ g⁻¹Ôⁿ` as a preimage index.** For a saturating matrix `u` of `g`,
`[Ôⁿ : g⁻¹Ôⁿ ∩ Ôⁿ]`, the relative index of the preimage of `Ôⁿ` under `g`, is the generalised
index of `det u`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_comap
    {g u : GL n 𝔸ᶠ[E]} (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    genIndex E (det u : 𝔸ᶠ[E]) = ((piIntegralAdeles (𝓞 E) E n).comap
      (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) := by
  have h_one : (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup = piIntegralAdeles (𝓞 E) E n := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_span_col_one_iff, mem_piIntegralAdeles]
  have h_inv : (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range ((g⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup =
        (piIntegralAdeles (𝓞 E) E n).comap (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_span_col_iff_mulVec_inv_mem, inv_inv,
      mem_comap_piIntegralAdeles]
  have h_inf (p q : Submodule (integralAdeles (𝓞 E) E) (n → 𝔸ᶠ[E])) :
      (p ⊓ q).toAddSubgroup = p.toAddSubgroup ⊓ q.toAddSubgroup :=
    AddSubgroup.ext fun _ ↦ Iff.rfl
  rw [h.genIndex_det_eq_relIndex_inf, h_inf, h_one, h_inv, AddSubgroup.inf_relIndex_left]

/-! ### The multiplier -/

/-- The **multiplier** of `g ∈ GL_n(𝔸_f)`: the class of `det u` modulo the integral units `Ô^×`,
for a saturating matrix `u` of `g` (`u` and `g u` integral, `u⁻¹ = l + m g` with `l`, `m`
integral). It does not depend on `u`
(`Matrix.GeneralLinearGroup.IsSaturating.glMultiplier_eq`), since `u Ôⁿ = Ôⁿ ∩ g⁻¹Ôⁿ` determines
`u` up to `GL_n(Ô)`. For a character `χ` of the finite ideles trivial on `Ô^×`, the multiplier
`Δ_χ(g) = χ(det u)` is the image of `glMultiplier g` under the character
`QuotientGroup.lift _ χ hχ` induced on the quotient
(`Matrix.GeneralLinearGroup.IsSaturating.lift_glMultiplier`). -/
def glMultiplier (g : GL n 𝔸ᶠ[E]) : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E :=
  (det (exists_isSaturating g).choose : 𝔸ᶠ[E]ˣ)

/-- The multiplier of `g` is the class of `det u` for every saturating matrix `u` of `g`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.glMultiplier_eq {g u : GL n 𝔸ᶠ[E]}
    (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    glMultiplier g = (det u : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E) := by
  obtain ⟨k, rfl⟩ := (exists_isSaturating g).choose_spec.exists_eq_mul_map h
  rw [glMultiplier, map_mul, QuotientGroup.mk_mul_of_mem _ (det_map_mem_integralUnits k)]

/-- **The multiplier of a character.** For a character `χ` of the finite ideles trivial on the
integral units, `Δ_χ(g) = χ(det u)` for every saturating matrix `u` of `g`: the value does not
depend on `u`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.lift_glMultiplier {M : Type*} [Monoid M]
    {χ : 𝔸ᶠ[E]ˣ →* M} (hχ : integralUnits (𝓞 E) E ≤ χ.ker) {g u : GL n 𝔸ᶠ[E]}
    (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    QuotientGroup.lift _ χ hχ (glMultiplier g) = χ (det u) := by
  rw [h.glMultiplier_eq, QuotientGroup.lift_mk]

/-- If every entry of `g ∈ GL_n(𝔸_f)` is integral at a finite place `v`, then the determinant of
any saturating matrix `u` of `g` is a local unit at `v`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {g u : GL n (FiniteAdeleRing R K)} (hu : IsSaturating (integralAdeles R K) g u)
    {v : IsDedekindDomain.HeightOneSpectrum R}
    (hg : ∀ i j, ((g : Matrix n n (FiniteAdeleRing R K)) i j) v ∈ v.adicCompletionIntegers K) :
    Valued.v ((det u : FiniteAdeleRing R K) v) = 1 := by
  let f : FiniteAdeleRing R K →+* v.adicCompletion K :=
    IsDedekindDomain.FiniteAdeleRing.proj K v
  have hf (x : FiniteAdeleRing R K) : f x = x v :=
    IsDedekindDomain.FiniteAdeleRing.proj_apply v x
  have hu_mem : ∀ i j, ((map f u : GL n (v.adicCompletion K)) :
      Matrix n n (v.adicCompletion K)) i j ∈ (v.adicCompletionIntegers K).toSubring := fun i j ↦ by
    rw [val_map_apply, Matrix.map_apply, hf]
    exact (mem_integralAdeles.1 (Subalgebra.mem_matrix.1 hu.val_mem i j)) v
  obtain ⟨l, hl, m, hm, hlm⟩ := hu.exists_inv_eq
  have hu_inv_mem : ∀ i j, (((map f u)⁻¹ : GL n (v.adicCompletion K)) :
      Matrix n n (v.adicCompletion K)) i j ∈ (v.adicCompletionIntegers K).toSubring := fun i j ↦ by
    rw [← map_inv, val_map_apply, Matrix.map_apply, hlm, Matrix.add_apply, Matrix.mul_apply,
      map_add, map_sum]
    refine add_mem ?_ (sum_mem fun k _ ↦ ?_)
    · rw [hf]
      exact (mem_integralAdeles.1 (Subalgebra.mem_matrix.1 hl i j)) v
    · rw [map_mul, hf, hf]
      exact mul_mem ((mem_integralAdeles.1 (Subalgebra.mem_matrix.1 hm i k)) v) (hg k j)
  obtain ⟨k, hk⟩ := (mem_range_map_subtype_iff (v.adicCompletionIntegers K).toSubring).2
    ⟨hu_mem, hu_inv_mem⟩
  have hdet : (det u : FiniteAdeleRing R K) v =
      ((map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) k :
        GL n (v.adicCompletion K)) : Matrix n n (v.adicCompletion K)).det := by
    have hsub : (v.adicCompletionIntegers K).toSubring.subtype =
        algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) :=
      RingHom.ext fun _ ↦ rfl
    rw [← hf, ← val_det_map, ← hk, hsub, val_det_apply]
  rw [hdet]
  exact ((Valued.v : Valuation (v.adicCompletion K) _).isEquiv_valuation_valuationSubring
    ).eq_one_iff_eq_one.2 ((v.adicCompletionIntegers K).valuation_det_map_eq_one k)

/-- **Bi-invariance.** `Δ(k g k') = Δ(g)` for `k`, `k' ∈ GL_n(Ô)`. -/
theorem glMultiplier_map_mul_mul_map (k k' : GL n (integralAdeles (𝓞 E) E)) (g : GL n 𝔸ᶠ[E]) :
    glMultiplier (map (integralAdeles (𝓞 E) E).val.toRingHom k * g *
      map (integralAdeles (𝓞 E) E).val.toRingHom k') = glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [(hu.map_mul_mul_map k k').glMultiplier_eq, hu.glMultiplier_eq, map_mul, mul_comm,
    ← GeneralLinearGroup.map_inv, QuotientGroup.mk_mul_of_mem _ (det_map_mem_integralUnits k'⁻¹)]

/-- The multiplier of an integral matrix is `1`. -/
theorem glMultiplier_eq_one_of_mem {g : GL n 𝔸ᶠ[E]}
    (hg : (g : Matrix n n 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix) : glMultiplier g = 1 := by
  rw [(isSaturating_one_of_mem hg).glMultiplier_eq, map_one, QuotientGroup.mk_one]

/-- **The multiplier of the inverse.** `Δ(g⁻¹) = det g · Δ(g)`. -/
theorem glMultiplier_inv (g : GL n 𝔸ᶠ[E]) :
    glMultiplier g⁻¹ = (det g : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E) * glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [hu.inv.glMultiplier_eq, hu.glMultiplier_eq, map_mul, QuotientGroup.mk_mul]

/-- **The multiplier of the transpose.** `Δ(gᵀ) = Δ(g)`. -/
@[simp]
theorem glMultiplier_transpose (g : GL n 𝔸ᶠ[E]) :
    glMultiplier (transposeMulEquiv n g).unop = glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  obtain ⟨u', hu'⟩ := exists_isSaturating (transposeMulEquiv n g).unop
  obtain ⟨t, ht⟩ := hu.exists_det_eq_mul_of_transpose hu'
  rw [hu'.glMultiplier_eq, hu.glMultiplier_eq, ht, QuotientGroup.mk_mul_of_mem]
  rw [← range_units_map_val_eq_integralUnits]
  exact ⟨t, rfl⟩

/-- A ring homomorphism `σ : 𝔸_f(E) → 𝔸_f(L)` mapping `Ô_E` into `Ô_L` maps `Ô_E^×` into
`Ô_L^×`. -/
theorem integralUnits_le_comap_units_map {L : Type*} [Field L] [NumberField L]
    {σ : 𝔸ᶠ[E] →+* 𝔸ᶠ[L]}
    (hσ : ∀ x ∈ integralAdeles (𝓞 E) E, σ x ∈ integralAdeles (𝓞 L) L) :
    integralUnits (𝓞 E) E ≤ (integralUnits (𝓞 L) L).comap (Units.map (σ : 𝔸ᶠ[E] →* 𝔸ᶠ[L])) := by
  rw [integralUnits_eq_units_integralAdeles, integralUnits_eq_units_integralAdeles]
  exact fun u hu ↦ ⟨hσ _ hu.1, hσ _ hu.2⟩

/-- **The multiplier along a ring homomorphism.** If a ring homomorphism `σ : 𝔸_f(E) → 𝔸_f(L)`
maps `Ô_E` into `Ô_L`, then `Δ(σ g)` is the image of `Δ(g)` under the map
`𝔸_f(E)^× / Ô_E^× → 𝔸_f(L)^× / Ô_L^×` that `σ` induces. Conjugation on `𝔸_f` of a CM field is
the case `L = E`. -/
theorem glMultiplier_map {L : Type*} [Field L] [NumberField L] {σ : 𝔸ᶠ[E] →+* 𝔸ᶠ[L]}
    (hσ : ∀ x ∈ integralAdeles (𝓞 E) E, σ x ∈ integralAdeles (𝓞 L) L) (g : GL n 𝔸ᶠ[E]) :
    glMultiplier (map σ g) = QuotientGroup.map _ _ (Units.map (σ : 𝔸ᶠ[E] →* 𝔸ᶠ[L]))
      (integralUnits_le_comap_units_map hσ) (glMultiplier g) := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [(hu.map σ hσ).glMultiplier_eq, hu.glMultiplier_eq, GeneralLinearGroup.map_det,
    QuotientGroup.map_mk]

/-- **The multiplier through elementary divisors.** For `k`, `k' ∈ GL_n(Ô)` and a diagonal matrix
`d`, `Δ(k d k') = ∏ᵢ δᵢ` whenever `δᵢ Ô = Ô ∩ dᵢ⁻¹ Ô` for every `i`. -/
theorem glMultiplier_map_mul_diagGL_mul_map (k k' : GL n (integralAdeles (𝓞 E) E))
    {d δ : n → 𝔸ᶠ[E]ˣ}
    (hδ : ∀ i, Submodule.span (integralAdeles (𝓞 E) E) {(δ i : 𝔸ᶠ[E])} =
      Submodule.span (integralAdeles (𝓞 E) E) {1} ⊓
        Submodule.span (integralAdeles (𝓞 E) E) {(((d i)⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E])}) :
    glMultiplier (map (integralAdeles (𝓞 E) E).val.toRingHom k * GeneralLinearGroup.diagonal d *
      map (integralAdeles (𝓞 E) E).val.toRingHom k') =
        ∏ i, (δ i : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E) := by
  -- `GeneralLinearGroup.diagonal δ` is saturating for `GeneralLinearGroup.diagonal d`: its columns
  -- span `Ôⁿ ∩ (GeneralLinearGroup.diagonal d)⁻¹ Ôⁿ`.
  have hsat : IsSaturating (integralAdeles (𝓞 E) E) (GeneralLinearGroup.diagonal d)
      (GeneralLinearGroup.diagonal δ) := by
    rw [isSaturating_iff_span_col_eq]
    ext x
    rw [Submodule.mem_inf, mem_span_col_one_iff, mem_span_col_iff_mulVec_inv_mem,
      mem_span_col_iff_mulVec_inv_mem, inv_inv, ← map_inv, GeneralLinearGroup.coe_diagonal_apply,
      GeneralLinearGroup.coe_diagonal_apply]
    simp only [mulVec_diagonal, ← forall_and]
    refine forall_congr' fun i ↦ ?_
    have h := SetLike.ext_iff.1 (hδ i) (x i)
    have h_one :=
      Subalgebra.mem_span_singleton_iff_inv_mul_mem (integralAdeles (𝓞 E) E) 1 (x := x i)
    rw [Units.val_one, inv_one, Units.val_one, one_mul] at h_one
    rw [Submodule.mem_inf, Subalgebra.mem_span_singleton_iff_inv_mul_mem,
      Subalgebra.mem_span_singleton_iff_inv_mul_mem, inv_inv, h_one] at h
    simpa using h
  rw [glMultiplier_map_mul_mul_map, hsat.glMultiplier_eq, ← QuotientGroup.mk_prod]
  congr 1
  ext
  simp

/-- **Multiplicativity on block-diagonal matrices.** -/
theorem glMultiplier_fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] (g₁ : GL n 𝔸ᶠ[E])
    (g₂ : GL m 𝔸ᶠ[E]) :
    glMultiplier (TauCeti.fromBlocksGL (g₁, g₂)) = glMultiplier g₁ * glMultiplier g₂ := by
  obtain ⟨u₁, hu₁⟩ := exists_isSaturating g₁
  obtain ⟨u₂, hu₂⟩ := exists_isSaturating g₂
  rw [(hu₁.fromBlocksGL hu₂).glMultiplier_eq, hu₁.glMultiplier_eq, hu₂.glMultiplier_eq,
    ← QuotientGroup.mk_mul]
  congr 1
  ext
  simp [val_det_apply, det_fromBlocks_zero₂₁]

/-- **Invariance under reindexing.** -/
@[simp]
theorem glMultiplier_reindexGL {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (g : GL n 𝔸ᶠ[E]) : glMultiplier (e.reindexGL 𝔸ᶠ[E] g) = glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [(hu.reindexGL e).glMultiplier_eq, hu.glMultiplier_eq, Equiv.det_reindexGL]

/-- **Multiplicativity along complementary idempotents.** For an idempotent `e` of `𝔸_f`, the
multiplier of `a b`, where `a` is `g₁` along `e` and `1` along `1 - e` and `b` is `1` along `e` and
`g₂` along `1 - e`, is `Δ(a) Δ(b)`. For the idempotent `e` that is `1` at the places of a set `S`
and `0` elsewhere, this is multiplicativity on products of a matrix supported at `S` and one
supported off `S`. -/
theorem glMultiplier_cutGL_mul_cutGL_one_sub {e : 𝔸ᶠ[E]} (he : IsIdempotentElem e)
    (g₁ g₂ : GL n 𝔸ᶠ[E]) :
    glMultiplier (he.cutGL g₁ * he.one_sub.cutGL g₂) =
      glMultiplier (he.cutGL g₁) * glMultiplier (he.one_sub.cutGL g₂) := by
  obtain ⟨u₁, hu₁⟩ := exists_isSaturating g₁
  obtain ⟨u₂, hu₂⟩ := exists_isSaturating g₂
  have heS := mem_integralAdeles_of_isIdempotentElem he
  have h_one : IsSaturating (integralAdeles (𝓞 E) E) (1 : GL n 𝔸ᶠ[E]) 1 :=
    isSaturating_one_of_mem (by rw [Units.val_one]; exact one_mem _)
  have h₁ := hu₁.cutGL_mul_cutGL_one_sub he heS h_one
  have h₂ := h_one.cutGL_mul_cutGL_one_sub he heS hu₂
  simp only [map_one, mul_one, one_mul] at h₁ h₂
  rw [(hu₁.cutGL_mul_cutGL_one_sub he heS hu₂).glMultiplier_eq, h₁.glMultiplier_eq,
    h₂.glMultiplier_eq, map_mul, QuotientGroup.mk_mul]

/-- **The lattice index along complementary idempotents.** For `a`, `b` as in
`glMultiplier_cutGL_mul_cutGL_one_sub`, `[Ôⁿ : Ôⁿ ∩ (ab)⁻¹Ôⁿ]` is the product of their indices. -/
theorem relIndex_comap_cutGL_mul_cutGL_one_sub {e : 𝔸ᶠ[E]} (he : IsIdempotentElem e)
    (g₁ g₂ : GL n 𝔸ᶠ[E]) :
    ((piIntegralAdeles (𝓞 E) E n).comap (((he.cutGL g₁ * he.one_sub.cutGL g₂ : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E])).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) =
      ((piIntegralAdeles (𝓞 E) E n).comap ((he.cutGL g₁ : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) *
      ((piIntegralAdeles (𝓞 E) E n).comap ((he.one_sub.cutGL g₂ : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) := by
  obtain ⟨u₁, hu₁⟩ := exists_isSaturating g₁
  obtain ⟨u₂, hu₂⟩ := exists_isSaturating g₂
  have heS := mem_integralAdeles_of_isIdempotentElem he
  have h_one : IsSaturating (integralAdeles (𝓞 E) E) (1 : GL n 𝔸ᶠ[E]) 1 :=
    isSaturating_one_of_mem (by rw [Units.val_one]; exact one_mem _)
  have h₁ := (hu₁.cutGL_mul_cutGL_one_sub he heS h_one).genIndex_det_eq_relIndex_comap
  have h₂ := (h_one.cutGL_mul_cutGL_one_sub he heS hu₂).genIndex_det_eq_relIndex_comap
  simp only [map_one, mul_one, one_mul] at h₁ h₂
  have h := (hu₁.cutGL_mul_cutGL_one_sub he heS hu₂).genIndex_det_eq_relIndex_comap
  rw [map_mul, Units.val_mul, map_mul, h₁, h₂] at h
  exact_mod_cast h.symm

end NumberField.FiniteAdeleRing
