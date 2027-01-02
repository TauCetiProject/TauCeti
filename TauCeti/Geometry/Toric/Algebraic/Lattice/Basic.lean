/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.Module.ZLattice.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Topology.DiscreteSubset

/-!
# Integral lattices in a real vector space

The combinatorics of a toric variety takes place in a real vector space `V` carrying a
distinguished additive map `i : N →+ V` from an abelian group of integral vectors. For that
picture to determine anything, `N` has to be finite free over `ℤ` and `V` has to be the real
scalar extension of `N` along `i`: the latter is exactly Mathlib's `IsBaseChange ℝ` condition on
the `ℤ`-linear map underlying `i`, and `TauCeti.Toric.IsIntegralLattice` is the name this
development gives this interface.

Injectivity of `i` together with a full real span is strictly weaker and is not enough. The map
`ℤ² →+ ℝ`, `(a, b) ↦ a + √2 * b`, is injective and its image spans `ℝ`, yet its image is dense,
so its positive image has arbitrarily small elements and a ray has no least positive lattice
vector to serve as its "primitive generator". The scalar-extension condition rules this out by
forcing the integral and real ranks to agree.

## Main declarations

* `TauCeti.Toric.IsIntegralLattice`: for finite free `N`, the scalar-extension condition on
  `i : N →+ V`, stated as Mathlib's `IsBaseChange ℝ` for the underlying `ℤ`-linear map.
  `isIntegralLattice_iff` is the equivalent formulation by an `ℝ`-linear equivalence
  `ℝ ⊗[ℤ] N ≃ₗ[ℝ] V` restricting to `i`.
* `TauCeti.Toric.isIntegralLattice_of_basis`: an integral basis of `N` whose image is a real
  basis of `V` exhibits an integral lattice.
* `TauCeti.Toric.IsIntegralLattice.injective`, `TauCeti.Toric.IsIntegralLattice.span_range_eq_top`
  and `TauCeti.Toric.IsIntegralLattice.finrank_eq`: an integral lattice is injective with full
  real span, and the integral rank of `N` equals the real dimension of `V`.
* `TauCeti.Toric.IsIntegralLattice.finiteIndex_range`: a map of integral lattices in the same
  real vector space compatible with them has image of finite index.
* `TauCeti.Toric.IsIntegralLattice.exists_nsmul_mem_range`: an integral lattice inside another
  one contains a nonzero multiple of each vector of the larger one.
* `TauCeti.Toric.IsIntegralLattice.mem_span_image_of_mem`: so a subspace spanned by the vectors
  of the larger lattice that it contains is spanned by those of the smaller one.
* `TauCeti.Toric.linearIndependent_comp_iff_of_liftBaseChange_injective`: when the real-linear
  map `ℝ ⊗[ℤ] N →ₗ[ℝ] V` induced by `i` is injective (as it is when `i` extends scalars from `ℤ`
  to `ℝ`, by `IsBaseChange.liftBaseChange_injective`), a family of integral vectors is linearly
  independent over `ℤ` exactly when its image is linearly independent over `ℝ`.
* `TauCeti.Toric.IsIntegralLattice.linearIndependent_basis`: the images of the vectors of an
  integral basis are linearly independent over the reals.
* `TauCeti.Toric.IsIntegralLattice.extend_injective`: real extension preserves injectivity.
* `TauCeti.Toric.IsIntegralLattice.extend` and `TauCeti.Toric.IsIntegralLattice.eq_extend`: a map
  of integral vectors extends to a unique real-linear map, so the real-linear map accompanying a
  map of lattices is determined by it rather than being extra data.
* `TauCeti.Toric.IsIntegralLattice.realCharacter` and
  `TauCeti.Toric.IsIntegralLattice.eq_realCharacter`: an integral character extends to a unique
  real-linear functional, additively in the character.
* `TauCeti.Toric.IsIntegralLattice.exists_realCharacter_apply_eq`: every additive real-valued
  function on the integral characters is evaluation at a point of `V`.
* `TauCeti.Toric.IsIntegralLattice.finrank_span_image`: the real span of the image of a
  sublattice has dimension the integral rank of the sublattice.
* `TauCeti.Toric.IsIntegralLattice.mem_span_singleton_iff_mem_zmultiples`: the lattice vectors on
  the real line through a primitive lattice vector are its integer multiples.
* `TauCeti.Toric.IsIntegralLattice.eq_of_isPrimitive_of_eq_smul`: two primitive lattice vectors
  whose images point in the same direction are equal.
* `TauCeti.Toric.IsIntegralLattice.exists_isPrimitive_eq_smul`: if the lattice vectors have
  rational coordinates in a real basis `b`, the ray through each `b k` is spanned by a primitive
  lattice vector.
* `TauCeti.Toric.IsIntegralLattice.prod`: products of integral lattices are integral lattices for
  the componentwise lattice map.
* `TauCeti.Toric.IsIntegralLattice.isZLattice`: in a normed space the image of an integral
  lattice is discrete, hence a `ZLattice` in Mathlib's sense.
* `TauCeti.Toric.IsIntegralLattice.isClosed_range_smul`: in a normed space every rescaling
  `p i(N)` of the image of an integral lattice is closed.
* `TauCeti.Toric.IsIntegralLattice.isDiscrete_range_smul`,
  `TauCeti.Toric.IsIntegralLattice.discreteTopology_range_smul`: every rescaling `p i(N)` of the
  image of an integral lattice is discrete.
* `TauCeti.Toric.isIntegralLattice_subtype_of_isZLattice`: conversely, a full `ZLattice` in a
  finite-dimensional space is an integral lattice for its inclusion.
* `TauCeti.Toric.isIntegralLattice_castAddHom`, `TauCeti.Toric.isIntegralLattice_intCast`: the
  standard lattices `ℤ ⊆ ℝ` and `ℤ^n ⊆ ℝ^n`.
* `TauCeti.Toric.IsIntegralLattice.dualBasis`: in a normed space, the basis of the continuous dual
  `V*` dual to the real basis `i ∘ b` of an integral basis `b`, with coordinates `x ↦ x (i (b j))`.
  Its `ℤ`-span is the weight lattice `TauCeti.Toric.weightLattice` of functionals taking integer
  values on the lattice (`TauCeti.Toric.IsIntegralLattice.span_dualBasis`), whatever `b` is.
* `TauCeti.Toric.IsIntegralLattice.isZLattice_weightLattice`: the weight lattice is discrete,
  hence a `ZLattice` in Mathlib's sense, with `ℤ`-basis
  `TauCeti.Toric.IsIntegralLattice.weightLatticeBasis` given by the dual basis.
* `TauCeti.Toric.IsIntegralLattice.exists_equiv_apply_eq_of_eventually_forall_le_iff`: the
  simplicial cone `{y | ⟨y, i(b k)⟩ ≤ ⟨v, i(b k)⟩ for all k}` of a `ℤ`-basis `b`, near its apex
  `v`, determines the basis up to reindexing.

## Implementation notes

`IsIntegralLattice` packages finite freeness of the source with a named specialization of
`IsBaseChange`: it fixes the ring extension `ℤ → ℝ`, takes the bare additive map `i` that the
ambient cone geometry uses, and is the vocabulary in which toric cones, fans and their morphisms
are stated. The `IsIntegralLattice.isBaseChange` projection is the interface that downstream
modules use to reach the whole of Mathlib's base-change API.

## References

The mathematics is §1.2 of D. Cox, J. Little and H. Schenck, *Toric Varieties*, and §1.2 of
W. Fulton, *Introduction to Toric Varieties*.
-/

public section

namespace TauCeti.Toric

open scoped TensorProduct

section Basic

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- An additive map `i : N →+ V` from a finite free `ℤ`-module into a real vector space is an
*integral lattice* when it exhibits `V` as the extension of scalars of `N` from `ℤ` to `ℝ`. -/
structure IsIntegralLattice (i : N →+ V) : Prop where
  /-- The module of integral vectors is free. -/
  free : Module.Free ℤ N
  /-- The module of integral vectors is finitely generated. -/
  finite : Module.Finite ℤ N
  /-- Extending scalars from `ℤ` to `ℝ` along `i` gives the ambient real vector space. -/
  isBaseChange : IsBaseChange ℝ i.toIntLinearMap

/-- An integral lattice, spelled by the scalar-extension equivalence it provides. -/
theorem isIntegralLattice_iff :
    IsIntegralLattice i ↔ Module.Free ℤ N ∧ Module.Finite ℤ N ∧
      ∃ e : ℝ ⊗[ℤ] N ≃ₗ[ℝ] V, ∀ n : N, e (1 ⊗ₜ[ℤ] n) = i n := by
  refine ⟨fun h ↦ ⟨h.free, h.finite, h.isBaseChange.equiv, fun n ↦ by simp⟩, ?_⟩
  rintro ⟨hfree, hfinite, e, he⟩
  exact ⟨hfree, hfinite, IsBaseChange.of_equiv e he⟩

/-- The canonical map `n ↦ 1 ⊗ₜ n` into `ℝ ⊗[ℤ] N` is an integral lattice. -/
theorem isIntegralLattice_mk_one [Module.Free ℤ N] [Module.Finite ℤ N] :
    IsIntegralLattice (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom :=
  isIntegralLattice_iff.mpr
    ⟨inferInstance, inferInstance, LinearEquiv.refl ℝ (ℝ ⊗[ℤ] N), fun _ ↦ rfl⟩

/-- An integral basis of `N` whose image under `i` is a real basis of `V` exhibits `i` as an
integral lattice. -/
theorem isIntegralLattice_of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ N)
    (c : Module.Basis ι ℝ V) (hbc : ∀ j, i (b j) = c j) : IsIntegralLattice i := by
  obtain ⟨e, he⟩ : ∃ e : ℝ ⊗[ℤ] N ≃ₗ[ℝ] V, ∀ j, e (1 ⊗ₜ[ℤ] b j) = i (b j) := by
    refine ⟨(b.baseChange ℝ).equiv c (Equiv.refl ι), fun j ↦ ?_⟩
    rw [← Module.Basis.baseChange_apply ℝ b j, Module.Basis.equiv_apply]
    exact (hbc j).symm
  refine isIntegralLattice_iff.2
    ⟨Module.Free.of_basis b, Module.Finite.of_basis b, e, fun n ↦ ?_⟩
  exact LinearMap.congr_fun
    (b.ext fun j ↦ he j : (e.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℝ N 1)
      = i.toIntLinearMap) n

/-- An integral lattice is injective. -/
theorem IsIntegralLattice.injective (h : IsIntegralLattice i) :
    Function.Injective i := by
  let _ := h.free
  obtain ⟨e, he⟩ := (isIntegralLattice_iff.1 h).2.2
  intro x y hxy
  refine Module.Flat.tensorProduct_mk_injective ℤ N ℝ (e.injective ?_)
  simpa only [TensorProduct.mk_apply, he] using hxy

/-- When the real-linear map `ℝ ⊗[ℤ] N →ₗ[ℝ] V` induced by `i` is injective (for instance when
`i` extends scalars from `ℤ` to `ℝ`, by `IsBaseChange.liftBaseChange_injective`), a family of
integral vectors is linearly independent over `ℤ` exactly when its image under `i` is linearly
independent over `ℝ`: a real linear relation among lattice vectors forces an integral one. The
image of `i` need not span `V`. -/
theorem linearIndependent_comp_iff_of_liftBaseChange_injective
    (h : Function.Injective (i.toIntLinearMap.liftBaseChange ℝ)) {ι : Type*} {v : ι → N} :
    LinearIndependent ℝ (i ∘ v) ↔ LinearIndependent ℤ v := by
  refine ⟨fun hv ↦ LinearIndependent.of_comp i.toIntLinearMap (hv.restrict_scalars' ℤ),
    fun hv ↦ ?_⟩
  have := (Module.Flat.linearIndependent_one_tmul (S := ℝ) hv).map' _ (LinearMap.ker_eq_bot.2 h)
  simpa [Function.comp_def] using this

/-- The image of an integral lattice spans the ambient real vector space. -/
theorem IsIntegralLattice.span_range_eq_top (h : IsIntegralLattice i) :
    Submodule.span ℝ (Set.range i) = ⊤ := by
  refine top_unique fun v _ ↦ ?_
  exact h.isBaseChange.inductionOn v
    (fun n ↦ Submodule.subset_span ⟨n, rfl⟩) (fun r _ hn ↦ Submodule.smul_mem _ r hn)
    (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)

/-- The integral rank of the lattice equals the real dimension of the ambient space. -/
theorem IsIntegralLattice.finrank_eq (h : IsIntegralLattice i) :
    Module.finrank ℤ N = Module.finrank ℝ V := by
  let _ := h.free
  rw [← Module.finrank_baseChange (R := ℝ) (S := ℤ) (M' := N),
    h.isBaseChange.equiv.finrank_eq]

/-- An integral dual lattice of `ℤ` spans a one-dimensional real vector space. -/
theorem IsIntegralLattice.finrank_eq_one_intDual
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {i : (ℤ →+ ℤ) →+ V} (h : Toric.IsIntegralLattice i) :
    Module.finrank ℝ V = 1 := by
  rw [← h.finrank_eq, (zmultiplesAddHom ℤ).symm.toIntLinearEquiv.finrank_eq, Module.finrank_self]

/-- A map `f : N' →+ N` compatible with integral lattices `i'` and `i` in the same real vector
space has image of finite index: the two lattices have the same rank. -/
theorem IsIntegralLattice.finiteIndex_range {N' : Type*} [AddCommGroup N'] {i' : N' →+ V}
    {f : N' →+ N} (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (hf : ∀ n, i' n = i (f n)) : f.range.FiniteIndex := by
  have := hi.free
  have := hi.finite
  have hinj : Function.Injective f.toIntLinearMap := fun a b hab ↦
    hi'.injective (by simp only [hf, AddMonoidHom.coe_toIntLinearMap] at hab ⊢; rw [hab])
  have : Finite (N ⧸ AddSubgroup.toIntSubmodule f.range) := by
    rw [← AddMonoidHom.coe_toIntLinearMap_range]
    exact Submodule.finiteQuotientOfFreeOfRankEq _
      (by rw [LinearMap.finrank_range_of_inj hinj, hi'.finrank_eq, hi.finrank_eq])
  -- The quotient by a submodule is defined as the quotient by its underlying additive subgroup,
  -- and the subgroup underlying `AddSubgroup.toIntSubmodule f.range` is `f.range` itself.
  have : Finite (N ⧸ f.range) := this
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- **A sublattice contains a nonzero multiple of each vector of the larger lattice.** If the
integral lattice `i(N)` lies in the integral lattice `i'(N')` of the same real vector space, then
every vector of `i'(N')` has a nonzero multiple in `i(N)`. -/
theorem IsIntegralLattice.exists_nsmul_mem_range {N' : Type*} [AddCommGroup N'] {i' : N' →+ V}
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i') (hle : i.range ≤ i'.range)
    (n' : N') : ∃ m : ℕ, m ≠ 0 ∧ m • i' n' ∈ i.range := by
  -- `i` factors through the injective `i'` by a map `f`, whose image has finite index.
  let e : N' ≃+ i'.range := AddMonoidHom.ofInjective hi'.injective
  let f : N →+ N' := e.symm.toAddMonoidHom.comp (i.codRestrict i'.range fun n ↦ hle ⟨n, rfl⟩)
  have hf (n : N) : i n = i' (f n) :=
    (congrArg Subtype.val (e.apply_symm_apply ⟨i n, hle ⟨n, rfl⟩⟩)).symm.trans
      (AddMonoidHom.ofInjective_apply hi'.injective)
  have := hi'.finiteIndex_range hi hf
  obtain ⟨n, hn⟩ := f.range.nsmul_index_mem n'
  exact ⟨f.range.index, AddSubgroup.FiniteIndex.index_ne_zero, n, by rw [hf, hn, map_nsmul]⟩

/-- **Rational subspaces do not depend on the lattice.** If the integral lattice `i(N)` lies in
the integral lattice `i'(N')`, then every vector of `i'(N')` in a subspace `W` lies in the span of
the vectors of `i(N)` in `W`. -/
theorem IsIntegralLattice.mem_span_image_of_mem {N' : Type*} [AddCommGroup N'] {i' : N' →+ V}
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i') (hle : i.range ≤ i'.range)
    {W : Submodule ℝ V} {n' : N'} (hn' : i' n' ∈ W) :
    i' n' ∈ Submodule.span ℝ (i '' {n | i n ∈ W}) := by
  obtain ⟨m, hm, n, hn⟩ := hi.exists_nsmul_mem_range hi' hle n'
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hn
  have hnW : i n ∈ W := hn ▸ W.smul_mem _ hn'
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 hm : (m : ℝ) ≠ 0) (i' n'), ← hn]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hnW, rfl⟩)

/-- An integral lattice sits in a finite-dimensional real vector space. -/
theorem IsIntegralLattice.finiteDimensional (h : IsIntegralLattice i) :
    FiniteDimensional ℝ V := by
  let _ := h.finite
  exact Module.Finite.equiv h.isBaseChange.equiv

/-- The range of an integral lattice is the `ℤ`-span of the real basis attached to an integral
basis of `N`. -/
theorem IsIntegralLattice.range_eq_span {ι : Type*} (h : IsIntegralLattice i)
    (b : Module.Basis ι ℤ N) :
    LinearMap.range i.toIntLinearMap = Submodule.span ℤ (Set.range (h.isBaseChange.basis b)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun j ↦ by
    simpa only [Function.comp_apply, AddMonoidHom.coe_toIntLinearMap] using
      (h.isBaseChange.basis_apply b j).symm))

/-- The images of the vectors of an integral basis of an integral lattice are linearly
independent over the reals. -/
theorem IsIntegralLattice.linearIndependent_basis {ι : Type*} (h : IsIntegralLattice i)
    (b : Module.Basis ι ℤ N) : LinearIndependent ℝ fun j ↦ i (b j) := by
  have hB (j : ι) : h.isBaseChange.basis b j = i (b j) := by
    simpa using h.isBaseChange.basis_apply b j
  exact funext hB ▸ (h.isBaseChange.basis b).linearIndependent

/-- The real span of the image of a sublattice has real dimension equal to the integral rank of
the sublattice. -/
theorem IsIntegralLattice.finrank_span_image (h : IsIntegralLattice i) (L : Submodule ℤ N) :
    Module.finrank ℝ (Submodule.span ℝ (i '' L)) = Module.finrank ℤ L := by
  have := h.free
  have := h.finite
  let b := Module.finBasis ℤ L
  have hli : LinearIndependent ℝ (i ∘ (L.subtype ∘ b)) :=
    (linearIndependent_comp_iff_of_liftBaseChange_injective
      h.isBaseChange.liftBaseChange_injective).2
      (b.linearIndependent.map' L.subtype (Submodule.ker_subtype L))
  have hL : Submodule.span ℤ (Set.range (L.subtype ∘ b)) = L := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  -- An integral basis of the sublattice maps to a real basis of the real span of its image.
  have hspan :
      Submodule.span ℝ (i '' L) = Submodule.span ℝ (Set.range (i ∘ (L.subtype ∘ b))) := by
    conv_lhs => rw [← hL]
    rw [← AddMonoidHom.coe_toIntLinearMap i, ← Submodule.map_coe, Submodule.map_span,
      Submodule.span_span_of_tower, ← Set.range_comp]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

end Basic

/-! ### Maps of lattices -/

section Naturality

variable {N N' N'' V V' V'' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}

/-- The real-linear map extending a map `f : N →+ N'` of integral vectors. -/
noncomputable def IsIntegralLattice.extend (h : IsIntegralLattice i) (i' : N' →+ V')
    (f : N →+ N') : V →ₗ[ℝ] V' :=
  h.isBaseChange.lift (i'.toIntLinearMap.comp f.toIntLinearMap)

@[simp]
theorem IsIntegralLattice.extend_apply (h : IsIntegralLattice i) (i' : N' →+ V') (f : N →+ N')
    (n : N) : h.extend i' f (i n) = i' (f n) :=
  h.isBaseChange.lift_eq _ n

/-- A real-linear map compatible with a map of integral vectors is *the* extension of it. This is
what makes the real-linear part of a map of lattices determined rather than chosen. -/
theorem IsIntegralLattice.eq_extend (h : IsIntegralLattice i) {f : N →+ N'} {g : V →ₗ[ℝ] V'}
    (hg : ∀ n, g (i n) = i' (f n)) : g = h.extend i' f :=
  h.isBaseChange.algHom_ext g (h.extend i' f) fun n ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, hg, IsIntegralLattice.extend_apply]

@[simp]
theorem IsIntegralLattice.extend_id (h : IsIntegralLattice i) :
    h.extend i (AddMonoidHom.id N) = LinearMap.id :=
  (h.eq_extend fun _ ↦ rfl).symm

@[simp]
theorem IsIntegralLattice.extend_comp (h : IsIntegralLattice i) (h' : IsIntegralLattice i')
    (f : N →+ N') (f' : N' →+ N'') :
    (h'.extend i'' f').comp (h.extend i' f) = h.extend i'' (f'.comp f) :=
  h.eq_extend (i' := i'') (f := f'.comp f) fun n ↦ by simp

/-- Real extension preserves injectivity even if the target lattice does not span,
provided its scalar extension is injective. -/
theorem IsIntegralLattice.extend_injective_of_liftBaseChange_injective (h : IsIntegralLattice i)
    (h' : Function.Injective (i'.toIntLinearMap.liftBaseChange ℝ))
    {f : N →+ N'} (hf : Function.Injective f) :
    Function.Injective (h.extend i' f) := by
  have := h.free
  let b := Module.Free.chooseBasis ℤ N
  have hli : LinearIndependent ℝ (i' ∘ (f ∘ b)) :=
    (linearIndependent_comp_iff_of_liftBaseChange_injective h').2
      (b.linearIndependent.map' f.toIntLinearMap (LinearMap.ker_eq_bot.2 hf))
  apply LinearMap.injective_of_linearIndependent (h.isBaseChange.basis b).span_eq
  simpa only [Function.comp_def, IsBaseChange.basis_apply,
    AddMonoidHom.coe_toIntLinearMap, extend_apply] using hli

/-- An injection of integral lattices stays injective after real extension. -/
theorem IsIntegralLattice.extend_injective (h : IsIntegralLattice i)
    (h' : IsIntegralLattice i') {f : N →+ N'} (hf : Function.Injective f) :
    Function.Injective (h.extend i' f) :=
  h.extend_injective_of_liftBaseChange_injective h'.isBaseChange.liftBaseChange_injective hf

/-- The real-linear extension of an integral character. Extension is additive in the character,
so this is bundled as an additive homomorphism into the real dual space. -/
noncomputable def IsIntegralLattice.realCharacter (h : IsIntegralLattice i) :
    (N →+ ℤ) →+ Module.Dual ℝ V :=
  (h.isBaseChange.toDual.comp (addMonoidHomLequivInt ℤ).toLinearMap).toAddMonoidHom

/-- Extending an integral character and evaluating it on a lattice point recovers the integer
value of the character, viewed as a real number. -/
@[simp]
theorem IsIntegralLattice.realCharacter_apply (h : IsIntegralLattice i)
    (m : N →+ ℤ) (n : N) : h.realCharacter m (i n) = (m n : ℝ) := by
  simpa [IsIntegralLattice.realCharacter] using
    h.isBaseChange.toDual_comp_apply m.toIntLinearMap n

/-- For prescribed characters, contraction adds a transverse lattice line to their
common real kernel. No independence or codimension assumption is needed. -/
theorem IsIntegralLattice.ker_realCharacter_apply_smul_sub_apply_smul (h : IsIntegralLattice i)
    (f g : N →+ ℤ) (v : N)
    (hv : i v ∉ (h.realCharacter f).ker ⊓ (h.realCharacter g).ker) :
    (h.realCharacter (f v • g - g v • f)).ker =
      (h.realCharacter f).ker ⊓ (h.realCharacter g).ker ⊔ ℝ ∙ i v := by
  simpa only [map_sub, map_zsmul, h.realCharacter_apply, ← Int.cast_smul_eq_zsmul ℝ] using
    LinearMap.ker_apply_smul_sub_apply_smul (h.realCharacter f) (h.realCharacter g) hv

/-- Contracting integral characters with independent real extensions at a lattice vector
outside their common real kernel gives a nonzero character. -/
theorem IsIntegralLattice.apply_smul_sub_apply_smul_ne_zero (h : IsIntegralLattice i)
    (f g : N →+ ℤ) (hind : LinearIndependent ℝ ![h.realCharacter f, h.realCharacter g]) {v : N}
    (hv : i v ∉ (h.realCharacter f).ker ⊓ (h.realCharacter g).ker) :
    f v • g - g v • f ≠ 0 := by
  intro he
  apply LinearMap.apply_smul_sub_apply_smul_ne_zero (h.realCharacter f) (h.realCharacter g) hind hv
  simpa only [map_sub, map_zsmul, map_zero, h.realCharacter_apply, ← Int.cast_smul_eq_zsmul ℝ] using
    congrArg h.realCharacter he

/-- A real-linear functional agreeing with an integral character on lattice points is *the* real
extension of that character. -/
theorem IsIntegralLattice.eq_realCharacter (h : IsIntegralLattice i) {m : N →+ ℤ}
    {φ : Module.Dual ℝ V} (hφ : ∀ n, φ (i n) = (m n : ℝ)) : φ = h.realCharacter m :=
  h.isBaseChange.algHom_ext φ (h.realCharacter m) fun n ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, hφ, IsIntegralLattice.realCharacter_apply]

/-- The real extension of an integral coordinate character is the corresponding coordinate of the
real basis attached to an integral basis. -/
theorem IsIntegralLattice.realCharacter_coord {ι : Type*} (h : IsIntegralLattice i)
    (b : Module.Basis ι ℤ N) (j : ι) :
    h.realCharacter (b.coord j).toAddMonoidHom = (h.isBaseChange.basis b).coord j := by
  classical
  refine (h.isBaseChange.basis b).ext fun k ↦ ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, h.isBaseChange.basis_apply,
    AddMonoidHom.coe_toIntLinearMap, h.realCharacter_apply, Finsupp.single_apply]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

/-- A real-linear functional is the real extension of an integral character exactly when it takes
integer values at every lattice point. -/
theorem IsIntegralLattice.exists_realCharacter_eq_iff (h : IsIntegralLattice i)
    {φ : Module.Dual ℝ V} : (∃ m : N →+ ℤ, h.realCharacter m = φ) ↔ ∀ n, ∃ k : ℤ, φ (i n) = k := by
  refine ⟨fun ⟨m, hm⟩ n ↦ ⟨m n, by rw [← hm, h.realCharacter_apply]⟩, fun hφ ↦ ?_⟩
  choose k hk using hφ
  let m : N →+ ℤ :=
    { toFun := k
      map_zero' := Int.cast_injective (α := ℝ) (by rw [← hk, map_zero, map_zero, Int.cast_zero])
      map_add' := fun a b ↦ Int.cast_injective (α := ℝ) (by
        rw [Int.cast_add, ← hk, ← hk, ← hk, map_add, map_add]) }
  exact ⟨m, (h.eq_realCharacter (m := m) hk).symm⟩

/-- Real extension of integral characters is injective. -/
theorem IsIntegralLattice.realCharacter_injective (h : IsIntegralLattice i) :
    Function.Injective h.realCharacter := by
  intro m m' hm
  ext n
  have hc : (m n : ℝ) = (m' n : ℝ) := by
    simpa using DFunLike.congr_fun hm (i n)
  exact Int.cast_injective hc

/-- A lattice vector whose image lies on the real line spanned by the image of a primitive lattice
vector `v` is an integer multiple of `v`, and conversely. -/
theorem IsIntegralLattice.mem_span_singleton_iff_mem_zmultiples (h : IsIntegralLattice i)
    {v n : N} (hv : IsPrimitive v) : i n ∈ ℝ ∙ i v ↔ n ∈ AddSubgroup.zmultiples v := by
  rw [Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf⟩ := isPrimitive_def.1 hv
    -- The real extension of an integral functional taking the value `1` at `v` shows that `a` is
    -- the integer `f n`.
    have haf : a = (f n : ℝ) := by
      simpa [hf] using congrArg (h.realCharacter f.toAddMonoidHom) ha
    exact ⟨f n, h.injective (by rw [map_zsmul, ← ha, haf, Int.cast_smul_eq_zsmul])⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [map_zsmul, Int.cast_smul_eq_zsmul]⟩

/-- Two primitive lattice vectors whose images point in the same direction are equal: if
`i w = a • i v` for some `a ≥ 0`, then `w = v`. -/
theorem IsIntegralLattice.eq_of_isPrimitive_of_eq_smul (h : IsIntegralLattice i) {v w : N}
    (hv : IsPrimitive v) (hw : IsPrimitive w) {a : ℝ} (ha : 0 ≤ a) (hvw : i w = a • i v) :
    w = v := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 <|
    (h.mem_span_singleton_iff_mem_zmultiples hv).1 (Submodule.mem_span_singleton.2 ⟨a, hvw.symm⟩)
  have hv0 : i v ≠ 0 := by simpa using h.injective.ne hv.ne_zero
  have hak : a = (k : ℝ) := smul_left_injective ℝ hv0 <| by
    simp only [← hvw, ← hk, map_zsmul, Int.cast_smul_eq_zsmul]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.1 (hak ▸ ha))
  have hwv : w = m • v := by rw [← hk, natCast_zsmul]
  rw [hwv, hw.eq_one_of_eq_nsmul hwv, one_nsmul]

/-- **Rational bases of an integral lattice.** Let `b` be a real basis of `V` such that every
lattice vector has a positive multiple with integer coordinates in `b`. Then the ray through each
`b k` is spanned by a primitive lattice vector. -/
theorem IsIntegralLattice.exists_isPrimitive_eq_smul {ι : Type*}
    (h : IsIntegralLattice i) (b : Module.Basis ι ℝ V)
    (hb : ∀ n, ∃ m : ℕ, 0 < m ∧ ∀ k, ∃ z : ℤ, b.repr (i (m • n)) k = z) (k : ι) :
    ∃ u : N, IsPrimitive u ∧ ∃ c : ℝ, 0 < c ∧ i u = c • b k := by
  have := h.free
  have := h.finite
  have := h.finiteDimensional
  have : Finite ι := Module.Finite.finite_basis b
  choose m hm hint using hb
  -- Scaling a `ℤ`-basis `c` of `N` by the `m (c j)` gives a sublattice `i ∘ f` of the lattice
  -- spanned by `b`, which therefore contains a multiple of `b k`.
  let c := Module.Free.chooseBasis ℤ N
  let f : N →ₗ[ℤ] N := c.constr ℤ fun j ↦ m (c j) • c j
  have hf : IsIntegralLattice (i.comp f.toAddMonoidHom) := by
    refine isIntegralLattice_of_basis c ((h.isBaseChange.basis c).isUnitSMul fun j ↦
      (Nat.cast_ne_zero.2 (hm (c j)).ne' : (m (c j) : ℝ) ≠ 0).isUnit) fun j ↦ ?_
    rw [Module.Basis.isUnitSMul_apply, IsBaseChange.basis_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, c.constr_basis, map_nsmul, Nat.cast_smul_eq_nsmul]
    simp
  let L := Submodule.span ℤ (Set.range b)
  have hL : IsIntegralLattice L.subtype.toAddMonoidHom :=
    isIntegralLattice_of_basis (b.restrictScalars ℤ) b (b.restrictScalars_apply ℤ)
  have hle : (i.comp f.toAddMonoidHom).range ≤ L.subtype.toAddMonoidHom.range := by
    have hfL : ⊤ ≤ L.comap (i.toIntLinearMap ∘ₗ f) := by
      rw [← c.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply,
        AddMonoidHom.coe_toIntLinearMap, c.constr_basis]
      refine (b.mem_span_iff_repr_mem ℤ _).2 fun k ↦ ?_
      obtain ⟨z, hz⟩ := hint (c j) k
      exact ⟨z, by rw [hz, algebraMap_int_eq, eq_intCast]⟩
    rintro _ ⟨n, rfl⟩
    -- `i.comp f.toAddMonoidHom` and `i.toIntLinearMap ∘ₗ f` agree pointwise by definition, and
    -- `L.subtype.toAddMonoidHom` sends `⟨v, hv⟩` to `v`, so both sides are `i (f n)`.
    exact ⟨⟨_, hfL Submodule.mem_top⟩, rfl⟩
  obtain ⟨d, hd, n, hn⟩ := hf.exists_nsmul_mem_range hL hle ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply]
    at hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  obtain ⟨e, w, he, hw, hew⟩ := exists_eq_nsmul_isPrimitive (v := f n) <| by
    intro h0
    rw [h0, map_zero, ← Nat.cast_smul_eq_nsmul ℝ, eq_comm, smul_eq_zero] at hn
    exact hn.elim hd'.ne' (b.ne_zero k)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨w, hw, d / e, by positivity, ?_⟩
  rw [hew, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hn
  rw [div_eq_inv_mul, mul_smul, ← hn, inv_smul_smul₀ he'.ne']

/-- Every additive real-valued function on the integral characters is evaluation at a point of
the ambient real space: the real extensions of the characters identify `V` with the real-valued
additive functions on `N →+ ℤ`. -/
theorem IsIntegralLattice.exists_realCharacter_apply_eq (h : IsIntegralLattice i)
    (f : (N →+ ℤ) →+ ℝ) : ∃ v : V, ∀ m, h.realCharacter m v = f m := by
  let _ := h.free
  let _ := h.finite
  have := h.finiteDimensional
  -- Extend `f` to a functional on the real dual, which is the base change of the integral dual,
  -- and read it as a point of `V`, which is its own double dual.
  let f' := f.toIntLinearMap.comp (addMonoidHomLequivInt ℤ).symm.toLinearMap
  refine ⟨(Module.evalEquiv ℝ V).symm (h.isBaseChange.dual.lift f'), fun m ↦ ?_⟩
  have hm : m.toIntLinearMap.toAddMonoidHom = m := AddMonoidHom.ext fun _ ↦ rfl
  simpa [IsIntegralLattice.realCharacter, f', hm] using
    h.isBaseChange.dual.lift_eq f' (addMonoidHomLequivInt ℤ m)

/-- Real extension commutes with a compatible map of lattices. -/
theorem IsIntegralLattice.realCharacter_comp (h : IsIntegralLattice i)
    (h' : IsIntegralLattice i') (f : N →+ N') (g : V →ₗ[ℝ] V')
    (hfg : ∀ n, g (i n) = i' (f n)) (m : N' →+ ℤ) :
    h.realCharacter (m.comp f) = (h'.realCharacter m).comp g :=
  (h.eq_realCharacter fun n ↦ by simp [hfg]).symm

/-- Being an integral lattice transfers along an isomorphism of the integral vectors together
with a compatible real-linear equivalence. -/
theorem isIntegralLattice_congr (f : N ≃+ N') (e : V ≃ₗ[ℝ] V')
    (hfe : ∀ n, e (i n) = i' (f n)) : IsIntegralLattice i ↔ IsIntegralLattice i' := by
  have hbase : IsBaseChange ℝ i.toIntLinearMap ↔ IsBaseChange ℝ i'.toIntLinearMap :=
    IsBaseChange.iff_of_equiv_comm f.toIntLinearEquiv e
      (by ext n; exact (hfe n).symm)
  constructor
  · intro h
    exact ⟨(Module.Free.iff_of_equiv f.toIntLinearEquiv).1 h.free,
      (Module.Finite.equiv_iff f.toIntLinearEquiv).1 h.finite, hbase.1 h.isBaseChange⟩
  · intro h
    exact ⟨(Module.Free.iff_of_equiv f.toIntLinearEquiv).2 h.free,
      (Module.Finite.equiv_iff f.toIntLinearEquiv).2 h.finite, hbase.2 h.isBaseChange⟩

/-- The product of two integral lattices is an integral lattice for the componentwise map. -/
theorem IsIntegralLattice.prod (h : IsIntegralLattice i) (h' : IsIntegralLattice i') :
    IsIntegralLattice (i.prodMap i') := by
  let _ := h.free
  let _ := h'.free
  let _ := h.finite
  let _ := h'.finite
  exact ⟨inferInstance, inferInstance,
    IsBaseChange.prodMap i.toIntLinearMap i'.toIntLinearMap h.isBaseChange h'.isBaseChange⟩

/-- Real extension commutes with the second projection of a product lattice. -/
@[simp]
theorem IsIntegralLattice.realCharacter_comp_snd (h : IsIntegralLattice i)
    (h' : IsIntegralLattice i') (m : N' →+ ℤ) :
    (h.prod h').realCharacter (m.comp (AddMonoidHom.snd N N')) =
      (h'.realCharacter m).comp (LinearMap.snd ℝ V V') :=
  (h.prod h').realCharacter_comp h' _ _ (fun _ => rfl) m

/-- Real extension commutes with the first projection of a product lattice. -/
@[simp]
theorem IsIntegralLattice.realCharacter_comp_fst (h : IsIntegralLattice i)
    (h' : IsIntegralLattice i') (m : N →+ ℤ) :
    (h.prod h').realCharacter (m.comp (AddMonoidHom.fst N N')) =
      (h.realCharacter m).comp (LinearMap.fst ℝ V V') :=
  (h.prod h').realCharacter_comp h _ _ (fun _ => rfl) m

/-- Real extension of the sum of characters on the two factors of a product lattice is the
sum of their real extensions. -/
@[simp]
theorem IsIntegralLattice.realCharacter_coprod (h : IsIntegralLattice i)
    (h' : IsIntegralLattice i') (m : N →+ ℤ) (m' : N' →+ ℤ) :
    (h.prod h').realCharacter (m.coprod m') =
      (h.realCharacter m).coprod (h'.realCharacter m') := by
  apply Eq.symm
  apply (h.prod h').eq_realCharacter
  intro n
  simp

end Naturality

/-! ### Discreteness -/

section Discrete

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

/-- The image of an integral lattice is a discrete subgroup of a normed real vector space; this
is what fails for an injective map with dense image. -/
theorem IsIntegralLattice.discreteTopology (h : IsIntegralLattice i) :
    DiscreteTopology (LinearMap.range i.toIntLinearMap) := by
  let _ := h.free
  let _ := h.finite
  rw [h.range_eq_span (Module.Free.chooseBasis ℤ N)]
  infer_instance

/-- The image of an integral lattice is a `ℤ`-lattice in Mathlib's sense. -/
theorem IsIntegralLattice.isZLattice (h : IsIntegralLattice i) :
    haveI := h.discreteTopology
    IsZLattice ℝ (LinearMap.range i.toIntLinearMap) :=
  haveI := h.discreteTopology
  ⟨by rw [LinearMap.coe_range]; exact h.span_range_eq_top⟩

/-- For an integral lattice `i`, the rescaled lattice `p i(N)` is closed in `V`: it is discrete
for `p ≠ 0`, and zero for `p = 0`. -/
theorem IsIntegralLattice.isClosed_range_smul (hi : IsIntegralLattice i) (p : ℝ) :
    IsClosed ((p • i).range : Set V) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have := hi.discreteTopology
  have h : IsClosed (LinearMap.range i.toIntLinearMap : Set V) :=
    (LinearMap.range i.toIntLinearMap).toAddSubgroup.isClosed_of_discreteTopology
  have hrange : ((p • i).range : Set V) =
      Homeomorph.smulOfNeZero p hp '' (LinearMap.range i.toIntLinearMap) := by
    ext v
    simp [eq_comm]
  rw [hrange]
  exact (Homeomorph.smulOfNeZero p hp).isClosedMap _ h

/-- For an integral lattice `i`, the rescaled lattice `p i(N)` is discrete in `V`: it is the image
of the discrete lattice `i(N)` under a homeomorphism for `p ≠ 0`, and zero for `p = 0`. -/
theorem IsIntegralLattice.isDiscrete_range_smul (hi : IsIntegralLattice i) (p : ℝ) :
    IsDiscrete ((p • i).range : Set V) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact Set.Subsingleton.isDiscrete (by simp)
  have := hi.discreteTopology
  have hrange : ((p • i).range : Set V) =
      Homeomorph.smulOfNeZero p hp '' (LinearMap.range i.toIntLinearMap) := by
    ext v
    simp [eq_comm]
  rw [hrange]
  exact (isDiscrete_iff_discreteTopology.2 ‹_›).image (Homeomorph.smulOfNeZero p hp).isInducing

/-- For an integral lattice `i`, the rescaled lattice `p i(N)` is a discrete subgroup of `V`. This
makes `V / p i(N)` a Lie group modelled on `V`. -/
theorem IsIntegralLattice.discreteTopology_range_smul (hi : IsIntegralLattice i) (p : ℝ) :
    DiscreteTopology (p • i).range :=
  isDiscrete_iff_discreteTopology.1 (hi.isDiscrete_range_smul p)

/-- Conversely, a full `ℤ`-lattice in Mathlib's sense, in a finite-dimensional normed real vector
space, is an integral lattice for its inclusion: the space is the real scalar extension of the
lattice. -/
theorem isIntegralLattice_subtype_of_isZLattice [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] : IsIntegralLattice L.subtype.toAddMonoidHom :=
  ⟨ZLattice.module_free ℝ L, ZLattice.module_finite ℝ L, ZLattice.isBaseChange_subtype ℝ L⟩

end Discrete

/-! ### The dual basis of an integral basis -/

section DualBasis

open Module Set Submodule

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
  (h : IsIntegralLattice i) {κ : Type*} [Finite κ]

variable (i) in
/-- The weight lattice `{x ∈ V* | x (i n) ∈ ℤ for every n ∈ N}` of `i`: the functionals taking
integer values on the lattice. -/
def weightLattice : Submodule ℤ (StrongDual ℝ V) where
  carrier := {x | ∀ n, x (i n) ∈ range ((↑) : ℤ → ℝ)}
  add_mem' {x y} hx hy n := by
    obtain ⟨p, hp⟩ := hx n
    obtain ⟨q, hq⟩ := hy n
    exact ⟨p + q, by simp [hp, hq]⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' m x hx n := by
    obtain ⟨p, hp⟩ := hx n
    exact ⟨m * p, by simp [hp, zsmul_eq_mul]⟩

/-- A functional lies in the weight lattice when it takes integer values on the lattice. -/
@[simp]
theorem mem_weightLattice {x : StrongDual ℝ V} :
    x ∈ weightLattice i ↔ ∀ n, x (i n) ∈ range ((↑) : ℤ → ℝ) :=
  Iff.rfl

namespace IsIntegralLattice

/-- A covector that is the real extension of an integral character `m` takes the integer value
`m n` at each lattice vector `i n`. -/
theorem apply_eq_of_realCharacter_eq {m : N →+ ℤ} {y : StrongDual ℝ V}
    (hy : h.realCharacter m = y) (n : N) : y (i n) = m n := by
  rw [← ContinuousLinearMap.coe_coe y, ← hy, realCharacter_apply]

/-- The basis of `V* = StrongDual ℝ V` dual to the real basis `i ∘ b` of `V` attached to an
integral basis `b` of `N`. -/
noncomputable def dualBasis (b : Basis κ ℤ N) : Basis κ ℝ (StrongDual ℝ V) :=
  have := h.finiteDimensional
  by classical exact (h.isBaseChange.basis b).dualBasis.map LinearMap.toContinuousLinearMap

/-- The coordinates of a functional in the dual basis of `b` are its values on the lattice vectors
`i (b j)`. -/
@[simp]
theorem dualBasis_repr (b : Basis κ ℤ N) (x : StrongDual ℝ V) (j : κ) :
    (h.dualBasis b).repr x j = x (i (b j)) := by
  have := h.finiteDimensional
  classical
  simp [dualBasis, IsBaseChange.basis_apply]

@[simp]
theorem dualBasis_equivFun (b : Basis κ ℤ N) (x : StrongDual ℝ V) (j : κ) :
    (h.dualBasis b).equivFun x j = x (i (b j)) := by
  rw [Basis.equivFun_apply, dualBasis_repr]

/-- The dual basis of `b` takes the value `1` on the matching lattice vector and `0` on the
others. -/
theorem dualBasis_apply_apply [DecidableEq κ] (b : Basis κ ℤ N) (j k : κ) :
    h.dualBasis b j (i (b k)) = if k = j then 1 else 0 := by
  rw [← h.dualBasis_repr, Basis.repr_self, Finsupp.single_apply]

/-- A functional on `V` is determined by its values on an integral basis `b`: it is the
combination of the dual basis of `b` with these values as coefficients. -/
@[simp]
theorem sum_apply_mul_dualBasis_apply [Fintype κ] (b : Basis κ ℤ N) (x : StrongDual ℝ V) (z : V) :
    ∑ j, x (i (b j)) * h.dualBasis b j z = x z := by
  conv_rhs => rw [← (h.dualBasis b).sum_repr x]
  simp [dualBasis_repr]

/-- A vector of `V` is the combination of the lattice vectors `i (b j)` with its values on the
dual basis of `b` as coefficients. -/
@[simp]
theorem sum_dualBasis_apply_smul [Fintype κ] (b : Basis κ ℤ N) (z : V) :
    ∑ j, h.dualBasis b j z • i (b j) = z := by
  have := h.finiteDimensional
  classical
  conv_rhs => rw [← (h.isBaseChange.basis b).sum_repr z]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [dualBasis, IsBaseChange.basis_apply]

/-- A vector of `V` vanishing on every vector of the dual basis of `b` but one, `l₀`, is its
value there times the matching lattice vector `i (b l₀)`. -/
theorem eq_smul_of_dualBasis_apply_eq_zero {b : Basis κ ℤ N} {z : V} {l₀ : κ}
    (hz : ∀ l, l ≠ l₀ → h.dualBasis b l z = 0) : z = h.dualBasis b l₀ z • i (b l₀) := by
  have := Fintype.ofFinite κ
  conv_lhs => rw [← h.sum_dualBasis_apply_smul b z]
  exact Finset.sum_eq_single l₀ (fun l _ hl ↦ by rw [hz l hl, zero_smul]) (by simp)

/-- A nonzero vector of `V` that is nonnegative on the dual basis of `b` is positive on one of its
vectors. -/
theorem exists_dualBasis_apply_pos {b : Basis κ ℤ N} {z : V} (hz : z ≠ 0)
    (ht : ∀ m, 0 ≤ h.dualBasis b m z) : ∃ m, 0 < h.dualBasis b m z := by
  have := Fintype.ofFinite κ
  by_contra! hneg
  refine hz ?_
  rw [← h.sum_dualBasis_apply_smul b z]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [le_antisymm (hneg k) (ht k), zero_smul]

/-- **The `ℤ`-span of the dual basis is the weight lattice**: a functional lies in it exactly when
it takes integer values on the lattice. In particular this span does not depend on `b`. -/
theorem span_dualBasis (b : Basis κ ℤ N) : span ℤ (range (h.dualBasis b)) = weightLattice i := by
  have := Fintype.ofFinite κ
  ext x
  rw [Basis.mem_span_iff_repr_mem, mem_weightLattice]
  simp only [dualBasis_repr, algebraMap_int_eq, Int.coe_castRingHom]
  refine ⟨fun hx n ↦ ?_, fun hx j ↦ hx (b j)⟩
  choose m hm using hx
  refine ⟨∑ j, b.repr n j * m j, ?_⟩
  conv_rhs => rw [← b.sum_repr n, map_sum, map_sum]
  push_cast
  simp only [map_zsmul, zsmul_eq_mul, ← hm]

/-- The `ℤ`-basis of the weight lattice given by the dual basis of an integral basis `b`. -/
noncomputable def weightLatticeBasis (b : Basis κ ℤ N) : Basis κ ℤ (weightLattice i) :=
  ((h.dualBasis b).restrictScalars ℤ).map (LinearEquiv.ofEq _ _ (h.span_dualBasis b))

/-- The vectors of `weightLatticeBasis b` are those of the dual basis of `b`. -/
@[simp]
theorem coe_weightLatticeBasis (b : Basis κ ℤ N) (j : κ) :
    (h.weightLatticeBasis b j : StrongDual ℝ V) = h.dualBasis b j := by
  simp [weightLatticeBasis]

/-- The integer coordinates of a weight in `weightLatticeBasis b` are its values on the lattice
vectors `i (b j)`. -/
@[simp]
theorem weightLatticeBasis_repr (b : Basis κ ℤ N) (x : weightLattice i) (j : κ) :
    ((h.weightLatticeBasis b).repr x j : ℝ) = (x : StrongDual ℝ V) (i (b j)) := by
  simpa [weightLatticeBasis] using Basis.restrictScalars_repr_apply ℤ (h.dualBasis b)
    (LinearEquiv.ofEq _ _ (h.span_dualBasis b).symm x) j

include h in
/-- The weight lattice of an integral lattice is a discrete subgroup of `V*`. -/
theorem discreteTopology_weightLattice : DiscreteTopology (weightLattice i) := by
  let _ := h.free
  let _ := h.finite
  rw [← h.span_dualBasis (Module.Free.chooseBasis ℤ N)]
  infer_instance

/-- The weight lattice of an integral lattice is a `ℤ`-lattice in Mathlib's sense. -/
theorem isZLattice_weightLattice :
    haveI := h.discreteTopology_weightLattice
    IsZLattice ℝ (weightLattice i) := by
  let _ := h.free
  let _ := h.finite
  have := h.discreteTopology_weightLattice
  refine ⟨?_⟩
  rw [← h.span_dualBasis (Module.Free.chooseBasis ℤ N)]
  exact ZSpan.span_top _

/-- The dual basis of `b` reads off the coordinates in `b` of a lattice vector. -/
@[simp]
theorem dualBasis_apply_apply_eq_repr (b : Basis κ ℤ N) (j : κ) (m : N) :
    h.dualBasis b j (i m) = b.repr m j := by
  simpa [dualBasis, Basis.dualBasis_apply] using h.isBaseChange.basis_repr_comp_apply b m j

open Filter Topology in
include h in
/-- If near `v` the simplicial cone of `b` lies in that of `b'`, then every vector of `b'` has
nonnegative coordinates in `b`: the points `v - t • δ_k` of the cone of `b`, for the dual basis
`δ` of `b` and small `t > 0`, lie in the cone of `b'`. -/
private theorem repr_nonneg_of_eventually_forall_le_imp {κ' : Type*} (b : Basis κ ℤ N)
    (b' : Basis κ' ℤ N) {v : StrongDual ℝ V}
    (hv : ∀ᶠ y in 𝓝 v, (∀ k, y (i (b k)) ≤ v (i (b k))) → ∀ l, y (i (b' l)) ≤ v (i (b' l)))
    (l : κ') (k : κ) : 0 ≤ b.repr (b' l) k := by
  classical
  have hlim : Tendsto (fun t : ℝ ↦ v - t • h.dualBasis b k) (𝓝[>] 0) (𝓝 v) := by
    have hc : Continuous fun t : ℝ ↦ v - t • h.dualBasis b k := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually hv).and self_mem_nhdsWithin).exists
  have h1 := ht (fun k' ↦ ?_) l
  · simp only [sub_apply, smul_apply, smul_eq_mul,
      dualBasis_apply_apply_eq_repr, sub_le_self_iff] at h1
    exact_mod_cast nonneg_of_mul_nonneg_right h1 (Set.mem_Ioi.1 ht0)
  · simp only [sub_apply, smul_apply, smul_eq_mul,
      dualBasis_apply_apply, sub_le_self_iff]
    split_ifs
    · exact mul_nonneg (Set.mem_Ioi.1 ht0).le zero_le_one
    · rw [mul_zero]

open Filter Topology in
omit [Finite κ] in
include h in
/-- **The cone of a smooth vertex determines its lattice basis.** If near a point `v` of `V*` the
simplicial cones `{y | ⟨y, i(b k)⟩ ≤ ⟨v, i(b k)⟩ for all k}` and
`{y | ⟨y, i(b' l)⟩ ≤ ⟨v, i(b' l)⟩ for all l}` of two `ℤ`-bases `b` and `b'` of the lattice agree,
then `b` and `b'` consist of the same vectors: `b' (e k) = b k` for an equivalence `e` of their
index sets. -/
theorem exists_equiv_apply_eq_of_eventually_forall_le_iff {κ' : Type*}
    (b : Basis κ ℤ N) (b' : Basis κ' ℤ N) {v : StrongDual ℝ V}
    (hv : ∀ᶠ y in 𝓝 v, (∀ k, y (i (b k)) ≤ v (i (b k))) ↔ ∀ l, y (i (b' l)) ≤ v (i (b' l))) :
    ∃ e : κ ≃ κ', ∀ k, b' (e k) = b k := by
  have := h.finite
  have := Module.Finite.finite_basis b
  have := Module.Finite.finite_basis b'
  exact Basis.exists_equiv_apply_eq_of_repr_nonneg b b'
    (repr_nonneg_of_eventually_forall_le_imp h b b' (hv.mono fun _ hy ↦ hy.1))
    (repr_nonneg_of_eventually_forall_le_imp h b' b (hv.mono fun _ hy ↦ hy.2))

end IsIntegralLattice

end DualBasis

/-! ### The standard lattice -/

/-- The standard lattice `ℤ ⊆ ℝ` given by the integer cast. -/
theorem isIntegralLattice_castAddHom : IsIntegralLattice (Int.castAddHom ℝ) :=
  isIntegralLattice_of_basis (Module.Basis.singleton (Fin 1) ℤ) (Module.Basis.singleton (Fin 1) ℝ)
    fun _ ↦ by simp

/-- The standard lattice `ℤ^κ ⊆ ℝ^κ` given by the coordinatewise integer cast, for a finite
index type `κ`. -/
theorem isIntegralLattice_intCast_compLeft (κ : Type*) [Finite κ] :
    IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ) :=
  isIntegralLattice_of_basis (Pi.basisFun ℤ κ) (Pi.basisFun ℝ κ) fun j ↦ by
    classical
    ext k
    simp [Pi.basisFun_apply, Pi.single_apply, apply_ite]

/-- The standard lattice `ℤ^n ⊆ ℝ^n` given by the coordinatewise integer cast. -/
theorem isIntegralLattice_intCast (n : ℕ) :
    IsIntegralLattice ((Int.castAddHom ℝ).compLeft (Fin n)) :=
  isIntegralLattice_intCast_compLeft (Fin n)

/-- The identity character on the integer lattice extends to the identity. -/
@[simp]
theorem realCharacter_castAddHom_id :
    isIntegralLattice_castAddHom.realCharacter (AddMonoidHom.id ℤ) = LinearMap.id :=
  (isIntegralLattice_castAddHom.eq_realCharacter fun n => by simp).symm

/-- The first coordinate character on the standard plane is the first projection. -/
@[simp]
theorem IsIntegralLattice.realCharacter_fst
    (h : IsIntegralLattice ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ))) :
    h.realCharacter (AddMonoidHom.fst ℤ ℤ) = LinearMap.fst ℝ ℝ ℝ := by
  have hc := isIntegralLattice_castAddHom.realCharacter_comp_fst
    isIntegralLattice_castAddHom (AddMonoidHom.id ℤ)
  rw [realCharacter_castAddHom_id, AddMonoidHom.id_comp, LinearMap.id_comp] at hc
  exact hc

/-- The second coordinate character on the standard plane is the second projection. -/
@[simp]
theorem IsIntegralLattice.realCharacter_snd
    (h : IsIntegralLattice ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ))) :
    h.realCharacter (AddMonoidHom.snd ℤ ℤ) = LinearMap.snd ℝ ℝ ℝ := by
  have hc := isIntegralLattice_castAddHom.realCharacter_comp_snd
    isIntegralLattice_castAddHom (AddMonoidHom.id ℤ)
  rw [realCharacter_castAddHom_id, AddMonoidHom.id_comp, LinearMap.id_comp] at hc
  exact hc

end TauCeti.Toric
