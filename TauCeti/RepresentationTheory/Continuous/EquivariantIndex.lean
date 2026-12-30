/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.CategoryTheory.GrothendieckGroup.Split.HomFinrank
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Continuous.KernelCokernel
public import TauCeti.RepresentationTheory.Continuous.Multiplicity
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.RepresentationRing.Compact
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Finrank
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.RepresentationTheory.Compact.OrbitEmbedding
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# The equivariant index of an equivariant Fredholm operator

Let a topological monoid `G` act on normed spaces `E` and `F` by strongly continuous
representations `π` and `ρ`, and let `T : π →ⁱL ρ` be an intertwining map whose underlying operator
is Fredholm. Its kernel and cokernel are finite-dimensional and carry genuine continuous
representations (`ContIntertwiningMap.continuous_kerRepresentation_of_isFredholm` and
`ContIntertwiningMap.continuous_cokerRepresentation_of_isFredholm`). The **equivariant index** of
`T` is the virtual representation

`ind_G T = [ker T] - [coker T]`

in the representation ring `TauCeti.contRepRing 𝕜 G` of continuous finite-dimensional
representations. For a compact group acting on bundles over a compact manifold and an elliptic
operator commuting with the action, this is the analytic index of Atiyah and Singer with values in
`R(G)`.

The equivariant index refines the Fredholm index: its character at `g` is the trace of `g` on the
kernel minus its trace on the cokernel, so at `g = 1` it is `dim ker T - dim coker T`; read in `ℤ`
rather than in `𝕜`, the virtual dimension of the equivariant index is the Fredholm index, and for
the trivial group the identification `R(1) = ℤ` takes the equivariant index to the Fredholm index.
It vanishes
on invertible operators and does not change under composition with equivalences of
representations on either side. For unitary representations on Hilbert spaces, the cokernel is the
kernel of the adjoint, so `ind_G T = [ker T] - [ker T†]` and `ind_G T† = - ind_G T`.

Between finite-dimensional representations `π` and `ρ` of a compact group, over `ℝ` or `ℂ`, every
intertwining map `T` has equivariant index `[π] - [ρ]`, whatever `T` is: the class of the range of
`T` cancels in `[ker T] - [coker T]`.

The Hom rank `TauCeti.SplitK0.homFinrank 𝕜 σ` of a finite-dimensional continuous representation
`σ` takes `ind_G T` to `dim Hom_G(σ, ker T) - dim Hom_G(σ, coker T)`. When `𝕜` is `ℝ` or `ℂ`,
`G` is compact and `σ` is irreducible, continuous finite-dimensional representations split into
irreducibles, and this is the multiplicity of `σ` in `ind_G T` times the dimension of the
self-intertwiners of `σ`; over `ℂ` it is the multiplicity itself. Over a general complete
nontrivially normed field this reading can fail, as representations of a compact group need not
be semisimple there. For strongly continuous unitary
representations of a group on Hilbert spaces, this difference is the index of the action of `T`
on the multiplicity spaces of `σ`, so it is constant along a norm-continuous family of equivariant
Fredholm operators over a preconnected parameter set: every Hom rank of the equivariant index is
homotopy invariant, with no compactness assumption on the group.

For strongly continuous representations of a compact group on Hilbert spaces, the equivariant index
is a homotopy invariant: it is constant along a norm-continuous family of equivariant Fredholm
operators over a preconnected parameter set, and locally constant in operator norm. The
representations need not be unitary, since each is equivalent to a unitary one
(`ContRepresentation.exists_equiv_isUnitary`). Along a family between unitary representations the
dimension of the intertwiners from a fixed representation into the kernel, minus that into the
cokernel, is constant, by
`ContinuousOn.finrank_contIntertwiningMap_kerRepresentation_sub_cokerRepresentation_eq`.
Applied to the irreducible pieces, this makes `ker T₀ ⊕ coker T₁` and `ker T₁ ⊕ coker T₀`
equivalent at any two parameters, since both are semisimple; so the two indices have the same
character, and characters detect the representation ring of a compact group
(`TauCeti.repRingCharacter_contRepRingToRepRing_injective`).

## Main definitions

* `ContIntertwiningMap.equivariantIndex`: the virtual representation `[ker T] - [coker T]` of an
  equivariant Fredholm operator.

## Main statements

* `ContIntertwiningMap.equivariantIndex_def`: the defining formula.
* `ContIntertwiningMap.repRingCharacter_equivariantIndex`: the character of the equivariant index
  is the difference of the characters of the kernel and the cokernel.
* `ContIntertwiningMap.repRingCharacter_equivariantIndex_one`: evaluated at the identity, the
  character is the Fredholm index.
* `ContIntertwiningMap.repRingFinrank_equivariantIndex`: the virtual dimension of the equivariant
  index is the Fredholm index, and `ContIntertwiningMap.contRepRingFinrankEquiv_equivariantIndex`
  its form for the trivial group, through `R(1) = ℤ`.
* `ContIntertwiningMap.homFinrank_equivariantIndex`: the Hom rank of `σ` on the equivariant
  index is `dim Hom_G(σ, ker T) - dim Hom_G(σ, coker T)`.
* `ContIntertwiningMap.equivariantIndex_eq_zero_of_bijective`: bijective intertwining maps have
  equivariant index zero.
* `ContIntertwiningMap.equivariantIndex_eq_sub_of_finiteDimensional`: between finite-dimensional
  representations of a compact group, the equivariant index is `[π] - [ρ]`.
* `ContIntertwiningMap.equivariantIndex_eq_of_equiv`: equivalences of the sources and of the
  targets that match the kernels and the ranges keep the equivariant index.
* `ContIntertwiningMap.equivariantIndex_comp_equiv` and
  `ContIntertwiningMap.equivariantIndex_equiv_comp`: composing with an equivalence of
  representations does not change the equivariant index.
* `ContIntertwiningMap.equivariantIndex_eq_sub_ker_adjoint`: for unitary representations on Hilbert
  spaces, `ind_G T = [ker T] - [ker T†]`.
* `ContIntertwiningMap.equivariantIndex_adjoint`: taking the adjoint negates the equivariant index.
* `ContinuousOn.homFinrank_equivariantIndex_eq`: for unitary representations of a
  group on Hilbert spaces, homotopy invariance of the Hom ranks of the equivariant index (its
  multiplicities, for irreducible `σ` with scalar self-intertwiners) over a preconnected parameter
  set.
* `ContinuousOn.equivariantIndex_eq`: **homotopy invariance**, the equivariant index is constant
  along a norm-continuous family of equivariant Fredholm operators on a preconnected set, and
  `ContIntertwiningMap.equivariantIndex_eq_of_segment` is the case of a straight segment.
* `ContIntertwiningMap.exists_pos_equivariantIndex_eq_of_norm_sub_lt`: **local constancy**, the
  intertwining maps close enough to an equivariant Fredholm operator in operator norm are Fredholm
  with the same equivariant index.
* `ContIntertwiningMap.equivariantIndex_add_of_isCompactOperator`: compact equivariant
  perturbations keep the equivariant index.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §§4 and 6, for the equivariant index `[ker T] - [coker T]` with values in the
  representation ring `R(G)`.
-/

public section

open CategoryTheory ContRepresentation TauCeti

namespace ContIntertwiningMap

section Basic

variable {𝕜 G E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}

/-- **The equivariant index** of an intertwining map `T : π →ⁱL ρ` between strongly continuous
representations whose underlying operator is Fredholm: the virtual representation
`[ker T] - [coker T]` in the representation ring of continuous finite-dimensional representations.
The kernel and cokernel representations are continuous for the operator norm by
`ContIntertwiningMap.continuous_kerRepresentation_of_isFredholm` and
`ContIntertwiningMap.continuous_cokerRepresentation_of_isFredholm`. -/
noncomputable def equivariantIndex (T : π →ⁱL ρ) (hT : T.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    contRepRing 𝕜 G :=
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  SplitK0.of (ContFDRep.ofContRepresentation T.kerRepresentation
      (T.continuous_kerRepresentation_of_isFredholm hT hπ)) -
    SplitK0.of (ContFDRep.ofContRepresentation T.cokerRepresentation
      (T.continuous_cokerRepresentation_of_isFredholm hT hρ))

variable (T : π →ⁱL ρ) (hT : T.toContinuousLinearMap.IsFredholm)
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)

/-- The equivariant index is the class of the kernel representation minus the class of the
cokernel representation. The instance arguments, which hold for every Fredholm operator, are the
ones needed to state the formula. -/
theorem equivariantIndex_def [FiniteDimensional 𝕜 T.toContinuousLinearMap.ker]
    [IsClosed (T.toContinuousLinearMap.range : Set F)]
    [FiniteDimensional 𝕜 (F ⧸ T.toContinuousLinearMap.range)] :
    T.equivariantIndex hT hπ hρ =
      SplitK0.of (ContFDRep.ofContRepresentation T.kerRepresentation
          (T.continuous_kerRepresentation hπ)) -
        SplitK0.of (ContFDRep.ofContRepresentation T.cokerRepresentation
          (T.continuous_cokerRepresentation hρ)) :=
  (rfl)

/-- Equal intertwining maps have equal equivariant indices, whatever the proofs that they are
Fredholm. Use it to rewrite an intertwining map given in some other form. -/
theorem equivariantIndex_congr {S S' : π →ⁱL ρ} (h : S = S')
    (hS : S.toContinuousLinearMap.IsFredholm) (hS' : S'.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    S.equivariantIndex hS hπ hρ = S'.equivariantIndex hS' hπ hρ := by
  subst h
  rfl

/-- **The equivariant index from models of the kernel and the cokernel.** If the kernel and the
cokernel of an equivariant Fredholm operator `T` are equivariantly identified with
finite-dimensional representations `σ` and `σ'`, the equivariant index of `T` is `[σ] - [σ']`. -/
theorem equivariantIndex_eq_sub_of_linearEquiv {W W' : Type*} [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] [NormedAddCommGroup W'] [NormedSpace 𝕜 W']
    [FiniteDimensional 𝕜 W'] (σ : ContRepresentation 𝕜 G W) (σ' : ContRepresentation 𝕜 G W')
    (hσ : Continuous σ) (hσ' : Continuous σ') (e : T.toContinuousLinearMap.ker ≃ₗ[𝕜] W)
    (he : ∀ g v, e (T.kerRepresentation g v) = σ g (e v))
    (e' : (F ⧸ T.toContinuousLinearMap.range) ≃ₗ[𝕜] W')
    (he' : ∀ g v, e' (T.cokerRepresentation g v) = σ' g (e' v)) :
    T.equivariantIndex hT hπ hρ =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) -
        SplitK0.of (ContFDRep.ofContRepresentation σ' hσ') := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  rw [equivariantIndex_def, SplitK0.of_congr (ContFDRep.ofContRepresentationIso e he _ hσ),
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso e' he' _ hσ')]

/-- **The character of the equivariant index** is the character of the kernel representation minus
the character of the cokernel representation: at `g`, the trace of `g` on `ker T` minus its trace
on `coker T`. -/
@[simp]
theorem repRingCharacter_equivariantIndex (g : G) :
    repRingCharacter 𝕜 G (contRepRingToRepRing 𝕜 G (T.equivariantIndex hT hπ hρ)) g =
      T.kerRepresentation.toRepresentation.character g -
        T.cokerRepresentation.toRepresentation.character g := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  simp [T.equivariantIndex_def]

/-- **The equivariant index refines the Fredholm index**: the character of the equivariant index at
the identity is `dim ker T - dim coker T`. -/
theorem repRingCharacter_equivariantIndex_one :
    repRingCharacter 𝕜 G (contRepRingToRepRing 𝕜 G (T.equivariantIndex hT hπ hρ)) 1 =
      (T.toContinuousLinearMap.index : 𝕜) := by
  have := hT.finite_ker
  have := hT.finite_coker
  simp [repRingCharacter_equivariantIndex, ContinuousLinearMap.index_eq_finrank_sub]

/-- **The virtual dimension of the equivariant index is the Fredholm index**
`dim ker T - dim coker T`, as an integer. -/
@[simp]
theorem repRingFinrank_equivariantIndex :
    repRingFinrank 𝕜 G (contRepRingToRepRing 𝕜 G (T.equivariantIndex hT hπ hρ)) =
      T.toContinuousLinearMap.index := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  simp [T.equivariantIndex_def, ContinuousLinearMap.index_eq_finrank_sub]

/-- **For the trivial group the equivariant index is the Fredholm index**: the identification
`R(G) = ℤ` of a subsingleton monoid takes the equivariant index to the Fredholm index. -/
theorem contRepRingFinrankEquiv_equivariantIndex [Subsingleton G] :
    contRepRingFinrankEquiv 𝕜 G (T.equivariantIndex hT hπ hρ) = T.toContinuousLinearMap.index := by
  simp

/-- The Hom rank of a finite-dimensional continuous representation `σ` on the equivariant index
is the dimension of the intertwiners from `σ` into the kernel minus that into the cokernel. Over
`𝕜 = ℂ`, for a compact group `G` and an irreducible `σ`, this is the multiplicity of `σ` in the
equivariant index. -/
@[simp]
theorem homFinrank_equivariantIndex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] (σ : ContRepresentation 𝕜 G V)
    (hσ : Continuous σ) :
    SplitK0.homFinrank 𝕜 (ContFDRep.ofContRepresentation σ hσ) (T.equivariantIndex hT hπ hρ) =
      Module.finrank 𝕜 (σ →ⁱL T.kerRepresentation) -
        Module.finrank 𝕜 (σ →ⁱL T.cokerRepresentation) := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  rw [equivariantIndex_def, map_sub, SplitK0.homFinrank_of, SplitK0.homFinrank_of,
    ContFDRep.finrank_hom_ofContRepresentation, ContFDRep.finrank_hom_ofContRepresentation]

/-- **A bijective intertwining map has equivariant index zero**: its kernel and cokernel are both
zero. -/
theorem equivariantIndex_eq_zero_of_bijective (h : Function.Bijective T) :
    T.equivariantIndex hT hπ hρ = 0 := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  have hker : Subsingleton T.toContinuousLinearMap.ker := by
    rw [Submodule.subsingleton_iff_eq_bot, LinearMap.ker_eq_bot]
    exact h.injective
  have hcoker : Subsingleton (F ⧸ T.toContinuousLinearMap.range) := by
    rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
    exact h.surjective
  rw [equivariantIndex_def,
    SplitK0.of_eq_zero_of_isZero (ContFDRep.isZero_ofContRepresentation _ _),
    SplitK0.of_eq_zero_of_isZero (ContFDRep.isZero_ofContRepresentation _ _), sub_zero]

/-- The identity intertwining map has equivariant index zero. -/
@[simp]
theorem equivariantIndex_id
    (hT : (ContIntertwiningMap.id : π →ⁱL π).toContinuousLinearMap.IsFredholm) :
    (ContIntertwiningMap.id : π →ⁱL π).equivariantIndex hT hπ hπ = 0 :=
  equivariantIndex_eq_zero_of_bijective _ _ _ _ Function.bijective_id

end Basic

section FiniteDimensional

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}

/-- **The equivariant index in finite dimensions.** Every intertwining map between continuous
finite-dimensional representations `π` and `ρ` of a compact group has equivariant index
`[π] - [ρ]`, so it does not depend on the map. -/
theorem equivariantIndex_eq_sub_of_finiteDimensional (T : π →ⁱL ρ)
    (hT : T.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    T.equivariantIndex hT hπ hρ =
      SplitK0.of (ContFDRep.ofContRepresentation π (continuous_clm_apply.2 hπ)) -
        SplitK0.of (ContFDRep.ofContRepresentation ρ (continuous_clm_apply.2 hρ)) := by
  -- Characters detect the representation ring, and at each group element the trace on the range of
  -- `T` cancels in the character of `[ker T] - [coker T]`.
  refine repRingCharacter_contRepRingToRepRing_injective (funext fun g ↦ ?_)
  let R := T.toContinuousLinearMap.range
  have hR : ∀ w ∈ R, ρ g w ∈ R := by
    rintro _ ⟨v, rfl⟩
    exact ⟨π g v, T.isIntertwining g v⟩
  let r : R →ₗ[𝕜] R := (ρ g : F →ₗ[𝕜] F).restrict hR
  -- The trace is additive along `0 → ker T → E → range T → 0` and `0 → range T → F → coker T → 0`.
  have hE : π.toRepresentation.character g =
      T.kerRepresentation.toRepresentation.character g + LinearMap.trace 𝕜 R r := by
    refine LinearMap.trace_eq_add_of_exact (i := T.toContinuousLinearMap.ker.subtype)
      (π := (T.toContinuousLinearMap : E →ₗ[𝕜] F).rangeRestrict) (Submodule.subtype_injective _)
      (LinearMap.surjective_rangeRestrict _) ?_ ?_ ?_
    · intro v
      simp [Subtype.ext_iff]
    · ext v
      exact (T.coe_kerRepresentation_apply g v).symm
    · ext v
      exact T.isIntertwining g v
  have hF : ρ.toRepresentation.character g =
      LinearMap.trace 𝕜 R r + T.cokerRepresentation.toRepresentation.character g := by
    refine LinearMap.trace_eq_add_of_exact (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) ?_ ?_
    · ext v
      rfl
    · ext v
      exact (T.cokerRepresentation_apply_mk g v).symm
  simp [hE, hF]
  ring

end FiniteDimensional

section Composition

variable {𝕜 G E E' F F' : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F']
  [NormedSpace 𝕜 F'] {π : ContRepresentation 𝕜 G E} {π' : ContRepresentation 𝕜 G E'}
  {ρ : ContRepresentation 𝕜 G F} {ρ' σ : ContRepresentation 𝕜 G F'}

/-- **Equivalences of the source and the target keep the equivariant index.** Let `T` and `T'` be
equivariant Fredholm operators, `e` an equivalence between their sources matching their kernels, and
`f` an equivalence between their targets mapping the range of `T` onto that of `T'`. Then `T` and
`T'` have the same equivariant index: `e` identifies the kernel representations
(`ContIntertwiningMap.kerRepresentationCongr`) and `f` the cokernel representations
(`ContIntertwiningMap.cokerRepresentationCongr`). -/
theorem equivariantIndex_eq_of_equiv {T : π →ⁱL ρ} {T' : π' →ⁱL ρ'} (e : π.Equiv π')
    (f : ρ.Equiv ρ') (he : ∀ v, T' (e v) = 0 ↔ T v = 0)
    (hf : T.toContinuousLinearMap.range.map (f.toLinearEquiv : F →ₗ[𝕜] F') =
      T'.toContinuousLinearMap.range)
    (hT : T.toContinuousLinearMap.IsFredholm) (hT' : T'.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (hπ' : ∀ v, Continuous fun g ↦ π' g v) (hρ' : ∀ w, Continuous fun g ↦ ρ' g w) :
    T.equivariantIndex hT hπ hρ = T'.equivariantIndex hT' hπ' hρ' := by
  have := hT'.finite_ker
  have := hT'.isClosed_range
  have := hT'.finite_coker
  let K := kerRepresentationCongr e he
  let C := cokerRepresentationCongr f hf
  exact T.equivariantIndex_eq_sub_of_linearEquiv hT hπ hρ _ _
    (T'.continuous_kerRepresentation hπ') (T'.continuous_cokerRepresentation hρ')
    K.toContinuousLinearEquiv.toLinearEquiv K.toContIntertwiningMap.isIntertwining
    C.toContinuousLinearEquiv.toLinearEquiv C.toContIntertwiningMap.isIntertwining

/-- **Composing on the right with an equivalence does not change the equivariant index.** For an
equivalence `e : π ≃ ρ` and an equivariant Fredholm `T : ρ →ⁱL σ`, the composite `T ∘ e` has the
same equivariant index as `T`: `e` maps the kernel of `T ∘ e` equivariantly onto the kernel of `T`,
and both operators have the same range. -/
theorem equivariantIndex_comp_equiv (T : ρ →ⁱL σ) (e : π.Equiv ρ)
    (hT : T.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (hσ : ∀ w, Continuous fun g ↦ σ g w) :
    (T.comp e.toContIntertwiningMap).equivariantIndex
        (hT.comp_equiv e.toContinuousLinearEquiv) hπ hσ =
      T.equivariantIndex hT hρ hσ :=
  -- The Fredholm proof in the statement has the type of a `∘SL` composite, which matches the
  -- intertwining-map composite only after unfolding, so it is left for unification to fill in.
  equivariantIndex_eq_of_equiv e (.refl σ)
    (fun v ↦ by
      rw [ContIntertwiningMap.comp_apply, ContRepresentation.Equiv.coe_toContIntertwiningMap])
    (by
      rw [ContRepresentation.Equiv.map_toLinearEquiv_refl,
        ContIntertwiningMap.toContinuousLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective))
    _ hT hπ hσ hρ hσ

/-- **Composing on the left with an equivalence does not change the equivariant index.** For an
equivariant Fredholm `T : π →ⁱL ρ` and an equivalence `e : ρ ≃ σ`, the composite `e ∘ T` has the
same equivariant index as `T`: both operators have the same kernel, and `e` maps the cokernel of `T`
equivariantly onto the cokernel of `e ∘ T`. -/
theorem equivariantIndex_equiv_comp (T : π →ⁱL ρ) (e : ρ.Equiv σ)
    (hT : T.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (hσ : ∀ w, Continuous fun g ↦ σ g w) :
    (e.toContIntertwiningMap.comp T).equivariantIndex
        (hT.equiv_comp e.toContinuousLinearEquiv) hπ hσ =
      T.equivariantIndex hT hπ hρ :=
  -- As in `equivariantIndex_comp_equiv`, the Fredholm proof of the composite is left to
  -- unification.
  (equivariantIndex_eq_of_equiv (.refl π) e
    (fun v ↦ by
      rw [ContIntertwiningMap.comp_apply, ContRepresentation.Equiv.coe_toContIntertwiningMap,
        ContRepresentation.Equiv.refl_apply, EmbeddingLike.map_eq_zero_iff])
    (by
      rw [ContIntertwiningMap.toContinuousLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
      exact (LinearMap.range_comp _ _).symm)
    hT _ hπ hρ hπ hσ).symm

end Composition

section Adjoint

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
  (T : π →ⁱL ρ) (hT : T.toContinuousLinearMap.IsFredholm)
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
  (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)

/-- **The cokernel as the kernel of the adjoint.** For unitary representations on Hilbert spaces,
the equivariant index of `T` is the class of its kernel minus the class of the kernel of its
adjoint, by the equivariant identification `ContIntertwiningMap.cokerEquivKerAdjoint`. The
instance arguments, which hold for every Fredholm operator, are the ones needed to state the
formula. -/
theorem equivariantIndex_eq_sub_ker_adjoint [FiniteDimensional 𝕜 T.toContinuousLinearMap.ker]
    [FiniteDimensional 𝕜 (T.adjoint hπu hρu).toContinuousLinearMap.ker] :
    T.equivariantIndex hT hπ hρ =
      SplitK0.of (ContFDRep.ofContRepresentation T.kerRepresentation
          (T.continuous_kerRepresentation hπ)) -
        SplitK0.of (ContFDRep.ofContRepresentation (T.adjoint hπu hρu).kerRepresentation
          ((T.adjoint hπu hρu).continuous_kerRepresentation hρ)) := by
  have := hT.isClosed_range
  have := hT.finite_coker
  have : CompleteSpace T.toContinuousLinearMap.range := hT.isClosed_range.completeSpace_coe
  let e := T.cokerEquivKerAdjoint hπu hρu
  rw [equivariantIndex_def]
  congr 1
  exact SplitK0.of_congr (ContFDRep.ofContRepresentationIso
    e.toContinuousLinearEquiv.toLinearEquiv e.toContIntertwiningMap.isIntertwining _ _)

/-- **Taking the adjoint negates the equivariant index**: `ind_G T† = - ind_G T` for an
equivariant Fredholm operator between unitary representations on Hilbert spaces. This refines
`ContinuousLinearMap.index_adjoint`. -/
theorem equivariantIndex_adjoint :
    (T.adjoint hπu hρu).equivariantIndex
        (T.toContinuousLinearMap_adjoint hπu hρu ▸ hT.adjoint) hρ hπ =
      -T.equivariantIndex hT hπ hρ := by
  have hT' : (T.adjoint hπu hρu).toContinuousLinearMap.IsFredholm :=
    T.toContinuousLinearMap_adjoint hπu hρu ▸ hT.adjoint
  have := hT.finite_ker
  have := hT'.finite_ker
  have : FiniteDimensional 𝕜
      ((T.adjoint hπu hρu).adjoint hρu hπu).toContinuousLinearMap.ker := by
    rwa [adjoint_adjoint]
  rw [T.equivariantIndex_eq_sub_ker_adjoint hT hπ hρ hπu hρu,
    (T.adjoint hπu hρu).equivariantIndex_eq_sub_ker_adjoint hT' hρ hπ hρu hπu, neg_sub]
  congr 1
  let K := kerRepresentationCongr (T := (T.adjoint hπu hρu).adjoint hρu hπu) (T' := T) (.refl π)
    fun v ↦ by rw [adjoint_adjoint, ContRepresentation.Equiv.refl_apply]
  exact SplitK0.of_congr (ContFDRep.ofContRepresentationIso
    K.toContinuousLinearEquiv.toLinearEquiv K.toContIntertwiningMap.isIntertwining _ _)

include hπu hρu in
/-- **Homotopy invariance of the Hom ranks of the equivariant index.** Along a family of
intertwining maps between strongly continuous unitary representations of a group on Hilbert
spaces, continuous in operator norm and Fredholm on a preconnected set `s`, the Hom rank of every
finite-dimensional continuous representation `σ` on the equivariant index is the same at every
point of `s`. This is the multiplicity of `σ` when `G` is compact and `σ` is irreducible with only
scalar self-intertwiners (as over `ℂ`). -/
theorem _root_.ContinuousOn.homFinrank_equivariantIndex_eq {X : Type*}
    [TopologicalSpace X] (σ : ContFDRep 𝕜 G)
    {A : X → π →ⁱL ρ} {s : Set X} (hA : ContinuousOn (fun x ↦ (A x).toContinuousLinearMap) s)
    (hFredholm : ∀ x ∈ s, (A x).toContinuousLinearMap.IsFredholm) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    SplitK0.homFinrank 𝕜 σ ((A x).equivariantIndex (hFredholm x hx) hπ hρ) =
      SplitK0.homFinrank 𝕜 σ ((A y).equivariantIndex (hFredholm y hy) hπ hρ) := by
  obtain ⟨σ₀, hσ₀, ⟨e⟩⟩ := ContFDRep.exists_iso_ofContRepresentation σ
  rw [SplitK0.homFinrank_congr e, homFinrank_equivariantIndex, homFinrank_equivariantIndex]
  exact hA.finrank_contIntertwiningMap_kerRepresentation_sub_cokerRepresentation_eq σ₀ hπu hρu
    hFredholm hs hx hy

end Adjoint

section Homotopy

variable {𝕜 G E F X : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
  [TopologicalSpace X] {A : X → π →ⁱL ρ} {s : Set X}

/-- Along a norm-continuous family of equivariant Fredholm operators on a preconnected set, the
kernel at `x` together with the cokernel at `y`, and the kernel at `y` together with the cokernel
at `x`, receive intertwining maps of the same dimension from every finite-dimensional
representation `τ`. -/
private theorem finrank_intertwiningMap_prod_eq (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)
    (hA : ContinuousOn (fun x ↦ (A x).toContinuousLinearMap) s)
    (hF : ∀ x ∈ s, (A x).toContinuousLinearMap.IsFredholm) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (τ : Representation 𝕜 G V) :
    Module.finrank 𝕜 (Representation.IntertwiningMap τ
        ((A x).kerRepresentation.toRepresentation.prod
          (A y).cokerRepresentation.toRepresentation)) =
      Module.finrank 𝕜 (Representation.IntertwiningMap τ
        ((A y).kerRepresentation.toRepresentation.prod
          (A x).cokerRepresentation.toRepresentation)) := by
  have := (hF x hx).finite_ker
  have := (hF x hx).finite_coker
  have := (hF y hy).finite_ker
  have := (hF y hy).finite_coker
  have h := hA.finrank_contIntertwiningMap_kerRepresentation_sub_cokerRepresentation_eq
    τ.toContRepresentation hπu hρu hF hs hx hy
  simp only [← Representation.IntertwiningMap.prodEquiv.finrank_eq, Module.finrank_prod]
  simp only [ContRepresentation.intertwiningMapEquiv.finrank_eq] at h
  rw [Representation.toContRepresentation_toRepresentation] at h
  omega

/-- Homotopy invariance of the equivariant index for unitary representations. The general case
`ContinuousOn.equivariantIndex_eq` reduces to this one. -/
private theorem equivariantIndex_eq_of_isUnitary [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)
    (hA : ContinuousOn (fun x ↦ (A x).toContinuousLinearMap) s)
    (hF : ∀ x ∈ s, (A x).toContinuousLinearMap.IsFredholm) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (A x).equivariantIndex (hF x hx) hπ hρ = (A y).equivariantIndex (hF y hy) hπ hρ := by
  have := (hF x hx).finite_ker
  have := (hF x hx).finite_coker
  have := (hF x hx).isClosed_range
  have := (hF y hy).finite_ker
  have := (hF y hy).finite_coker
  have := (hF y hy).isClosed_range
  -- The kernel and cokernel representations are continuous, hence so are the two direct sums
  -- `ker (A x) ⊕ coker (A y)` and `ker (A y) ⊕ coker (A x)`, which are therefore semisimple.
  have := isSemisimpleRepresentation_of_continuous _
    ((A x).continuous_kerRepresentation_of_isFredholm (hF x hx) hπ)
  have := isSemisimpleRepresentation_of_continuous _
    ((A y).continuous_kerRepresentation_of_isFredholm (hF y hy) hπ)
  have := isSemisimpleRepresentation_of_continuous _
    ((A x).continuous_cokerRepresentation_of_isFredholm (hF x hx) hρ)
  have := isSemisimpleRepresentation_of_continuous _
    ((A y).continuous_cokerRepresentation_of_isFredholm (hF y hy) hρ)
  -- Their irreducible pieces see the same intertwiner dimensions, so they are equivalent.
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_finrank_intertwiningMap_eq
    ((A x).kerRepresentation.toRepresentation.prod (A y).cokerRepresentation.toRepresentation)
    ((A y).kerRepresentation.toRepresentation.prod (A x).cokerRepresentation.toRepresentation)
    (fun τ _ ↦ finrank_intertwiningMap_prod_eq hπu hρu hA hF hs hx hy τ.toRepresentation)
    (fun τ _ ↦ finrank_intertwiningMap_prod_eq hπu hρu hA hF hs hx hy τ.toRepresentation)
  -- Hence the two indices have the same character, and characters detect `R(G)`.
  refine repRingCharacter_contRepRingToRepRing_injective (funext fun g ↦ ?_)
  have hchar := congrFun (Representation.char_iso e) g
  rw [Representation.char_prod, Representation.char_prod] at hchar
  simp only [repRingCharacter_equivariantIndex]
  -- The goal is `χ_ker(x) - χ_coker(x) = χ_ker(y) - χ_coker(y)` at `g`, and `hchar` is
  -- `χ_ker(x) + χ_coker(y) = χ_ker(y) + χ_coker(x)` at `g`.
  linear_combination hchar

/-- **Homotopy invariance of the equivariant index.** Along a family of intertwining maps between
strongly continuous representations of a compact group on Hilbert spaces, continuous in operator
norm and Fredholm on a preconnected set `s`, the equivariant index `[ker A x] - [coker A x]` in the
representation ring is the same at every point of `s`. The representations need not be unitary. -/
theorem _root_.ContinuousOn.equivariantIndex_eq [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (hA : ContinuousOn (fun x ↦ (A x).toContinuousLinearMap) s)
    (hF : ∀ x ∈ s, (A x).toContinuousLinearMap.IsFredholm) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (A x).equivariantIndex (hF x hx) hπ hρ = (A y).equivariantIndex (hF y hy) hπ hρ := by
  -- Read the family between unitary representations `π'` and `ρ'` equivalent to `π` and `ρ`.
  obtain ⟨E', _, _, _, π', ⟨e⟩, hπu, hπ'⟩ := π.exists_equiv_isUnitary hπ
  obtain ⟨F', _, _, _, ρ', ⟨f⟩, hρu, hρ'⟩ := ρ.exists_equiv_isUnitary hρ
  let B (z : X) : π' →ⁱL ρ' :=
    f.toContIntertwiningMap.comp ((A z).comp e.symm.toContIntertwiningMap)
  have hF₁ (z : X) (hz : z ∈ s) :
      ((A z).comp e.symm.toContIntertwiningMap).toContinuousLinearMap.IsFredholm :=
    (hF z hz).comp_equiv e.symm.toContinuousLinearEquiv
  have hFB (z : X) (hz : z ∈ s) : (B z).toContinuousLinearMap.IsFredholm :=
    (hF₁ z hz).equiv_comp f.toContinuousLinearEquiv
  have hB (z : X) (hz : z ∈ s) :
      (B z).equivariantIndex (hFB z hz) hπ' hρ' = (A z).equivariantIndex (hF z hz) hπ hρ :=
    (equivariantIndex_equiv_comp _ f (hF₁ z hz) hπ' hρ hρ').trans
      (equivariantIndex_comp_equiv _ e.symm (hF z hz) hπ' hπ hρ)
  rw [← hB x hx, ← hB y hy]
  refine equivariantIndex_eq_of_isUnitary hπ' hρ' hπu hρu ?_ hFB hs hx hy
  exact continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)

/-- **Homotopy invariance along a segment.** If every operator on the straight segment between two
intertwining maps `T` and `T'` of strongly continuous representations of a compact group on Hilbert
spaces is Fredholm, then `T` and `T'` have the same equivariant index. (The Fredholm property of `T`
and `T'` is the case `r = 0, 1`; it is assumed separately because the equivariant indices take it as
an argument.) This refines `ContinuousLinearMap.index_eq_of_segment`. -/
theorem equivariantIndex_eq_of_segment [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) {T T' : π →ⁱL ρ}
    (hT : T.toContinuousLinearMap.IsFredholm) (hT' : T'.toContinuousLinearMap.IsFredholm)
    (h : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (((1 - r : ℝ) : 𝕜) • T + (r : 𝕜) • T').toContinuousLinearMap.IsFredholm) :
    T.equivariantIndex hT hπ hρ = T'.equivariantIndex hT' hπ hρ := by
  let A : ℝ → π →ⁱL ρ := fun r ↦ ((1 - r : ℝ) : 𝕜) • T + (r : 𝕜) • T'
  have hcont : ContinuousOn (fun r ↦ (A r).toContinuousLinearMap) (Set.Icc (0 : ℝ) 1) := by
    simp only [A, toContinuousLinearMap_add, toContinuousLinearMap_smul]
    fun_prop
  have h' := ContinuousOn.equivariantIndex_eq (A := A) hπ hρ hcont h isPreconnected_Icc
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rwa [equivariantIndex_congr (S := A 0) (S' := T) (by simp [A]) _ hT,
    equivariantIndex_congr (S := A 1) (S' := T') (by simp [A]) _ hT'] at h'

/-- **Local constancy of the equivariant index.** An equivariant Fredholm operator `T₀` between
strongly continuous representations of a compact group on Hilbert spaces has a neighbourhood in
operator norm in which every intertwining map is Fredholm with the same equivariant index. -/
theorem exists_pos_equivariantIndex_eq_of_norm_sub_lt [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (T₀ : π →ⁱL ρ) (h₀ : T₀.toContinuousLinearMap.IsFredholm) :
    ∃ ε > 0, ∀ T : π →ⁱL ρ, ‖T.toContinuousLinearMap - T₀.toContinuousLinearMap‖ < ε →
      ∃ hT : T.toContinuousLinearMap.IsFredholm,
        T.equivariantIndex hT hπ hρ = T₀.equivariantIndex h₀ hπ hρ := by
  obtain ⟨ε, hε, hball⟩ := h₀.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  refine ⟨ε, hε, fun T hT ↦ ⟨(hball _ hT).1, ?_⟩⟩
  -- The straight segment from `T` to `T₀` stays in the ball.
  refine equivariantIndex_eq_of_segment hπ hρ _ h₀ fun r hr ↦ (hball _ ?_).1
  have hsub : (((1 - r : ℝ) : 𝕜) • T + (r : 𝕜) • T₀).toContinuousLinearMap -
      T₀.toContinuousLinearMap =
        ((1 - r : ℝ) : 𝕜) • (T.toContinuousLinearMap - T₀.toContinuousLinearMap) := by
    rw [toContinuousLinearMap_add, toContinuousLinearMap_smul, toContinuousLinearMap_smul]
    push_cast
    module
  rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 hr.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr.1)).trans_lt hT

/-- **Compact perturbations keep the equivariant index.** For an equivariant Fredholm operator `T`
between strongly continuous representations of a compact group on Hilbert spaces and a compact
intertwining map `C`, the operator `T + C` is Fredholm with the same equivariant index: along the
family `T + τ C`, `τ ∈ ℝ`, every operator is a compact perturbation of `T`, hence Fredholm. -/
theorem equivariantIndex_add_of_isCompactOperator [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    {T C : π →ⁱL ρ}
    (hT : T.toContinuousLinearMap.IsFredholm) (hC : IsCompactOperator C.toContinuousLinearMap) :
    (T + C).equivariantIndex (hT.add_of_isCompactOperator hC) hπ hρ =
      T.equivariantIndex hT hπ hρ := by
  let A : ℝ → π →ⁱL ρ := fun τ ↦ T + (τ : 𝕜) • C
  have hF : ∀ τ ∈ Set.univ, (A τ).toContinuousLinearMap.IsFredholm := fun τ _ ↦
    hT.add_of_isCompactOperator (hC.smul (τ : 𝕜))
  have hcont : ContinuousOn (fun τ ↦ (A τ).toContinuousLinearMap) Set.univ := by
    simp only [A, toContinuousLinearMap_add, toContinuousLinearMap_smul]
    fun_prop
  have h := ContinuousOn.equivariantIndex_eq (A := A) hπ hρ hcont hF isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ 0)
  -- The endpoints are `T + C` and `T`, and the index only depends on the operator.
  rwa [equivariantIndex_congr (S := A 1) (S' := T + C) (by simp [A]) _
      (hT.add_of_isCompactOperator hC),
    equivariantIndex_congr (S := A 0) (S' := T) (by simp [A]) _ hT] at h

end Homotopy

end ContIntertwiningMap
