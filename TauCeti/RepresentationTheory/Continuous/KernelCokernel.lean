/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Kernel and cokernel representations of intertwining maps

An intertwining continuous linear map has an invariant kernel and range, giving representations
on the kernel and cokernel. Strong continuity restricts to the kernel and descends to the
quotient. Over a complete nontrivially normed field, finite-dimensionality upgrades these actions
to continuity for the operator norm. The Fredholm specializations obtain finite-dimensionality
and closedness of the range from the Fredholm hypothesis; they do not require unitarity or an
inner product.

For unitary group representations on Hilbert spaces these constructions give the two
representations entering the equivariant index `[ker T] - [coker T]`.

The continuity is the finite-dimensional upgrade of strong continuity, Mathlib's
`continuous_clm_apply`, applied to the kernel and to the quotient by
the closed range. It needs neither unitarity nor an inner product. Over an `RCLike` field, when
`ρ` is unitary and the range admits an orthogonal projection, the cokernel is equivariantly
identified with the orthogonal complement of the range. Norm preservation and isometry follow
from the general quotient/complement API. This comparison does not itself require a Fredholm
hypothesis. For unitary source and target representations on complete inner-product spaces,
the separate adjoint construction identifies the cokernel with the kernel of the adjoint.

The kernel and cokernel actions are `ContIntertwiningMap.kerRepresentation` and
`ContIntertwiningMap.cokerRepresentation`, the representations underlying the objects `TopRep.ker`
and `TopRep.coker` of the category `TopRep`. Here they are studied as `ContRepresentation`s, the
carrier on which continuity for the operator norm and the comparison with the orthogonal complement
are stated.

Equivalences of representations that match the kernels, or the ranges, of two intertwining maps
restrict to equivalences of the kernel representations, or descend to equivalences of the cokernel
representations. For instance, replacing `T` by `T ∘ e` for an equivalence `e` changes the kernel
by `e` and does not change the cokernel.

## Main definitions

* `ContIntertwiningMap.kerRepresentationCongr`: the equivalence between two kernel representations
  given by an equivalence of the sources matching the kernels.
* `ContIntertwiningMap.cokerRepresentationCongr`: the equivalence between two cokernel
  representations given by an equivalence of the targets matching the ranges.
* `ContIntertwiningMap.orthogonalRangeRepresentation`: for a unitary target, the action on the
  orthogonal complement of the range.
* `ContIntertwiningMap.cokerEquivOrthogonalRange`: the equivalence of representations between the
  cokernel and the orthogonal complement of the range, when the range admits an orthogonal
  projection (for instance, when it is closed in a Hilbert space).
* `ContIntertwiningMap.cokerEquivKerAdjoint`: the equivalence of representations between the
  cokernel and the kernel of the adjoint, for unitary representations on Hilbert spaces.

## Main statements

* `ContIntertwiningMap.continuous_kerRepresentation`: a finite-dimensional kernel of an
  intertwining map out of a strongly continuous representation carries a continuous representation.
* `ContIntertwiningMap.continuous_cokerRepresentation`: likewise for a finite-dimensional cokernel
  of an intertwining map with closed range into a strongly continuous representation.
* `ContIntertwiningMap.continuous_kerRepresentation_of_isFredholm` and
  `ContIntertwiningMap.continuous_cokerRepresentation_of_isFredholm`: both apply to equivariant
  Fredholm operators between normed spaces.
* `ContIntertwiningMap.cokerEquivOrthogonalRange_apply_mk` and
  `ContIntertwiningMap.cokerEquivOrthogonalRange_symm_apply`: forward evaluation takes a class
  to its orthogonal representative; inverse evaluation takes an orthogonal vector to its class.
* `ContIntertwiningMap.isometry_cokerEquivOrthogonalRange` and
  `ContIntertwiningMap.isometry_cokerEquivKerAdjoint`: the identifications of the cokernel preserve
  norms.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, for the equivariant index `[ker T] - [coker T]` of an operator commuting with a compact
  group action, as a virtual representation.
-/

public section

open ContRepresentation

namespace ContIntertwiningMap

/-! ### Strong continuity of the kernel and cokernel representations -/

section Representations

variable {R G V W : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] [AddCommGroup W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [Module R W] [TopologicalSpace G]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W} (T : π →ⁱL ρ)

/-- The kernel representation of an intertwining map out of a strongly continuous representation
is strongly continuous. -/
theorem continuous_kerRepresentation_apply (hπ : ∀ v, Continuous fun g ↦ π g v)
    (v : T.toContinuousLinearMap.ker) : Continuous fun g ↦ T.kerRepresentation g v :=
  T.kerRepresentation_eq_subrepresentation ▸ continuous_subrepresentation_apply hπ v

/-- The cokernel representation of an intertwining map into a strongly continuous representation
is strongly continuous. -/
theorem continuous_cokerRepresentation_apply (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (x : W ⧸ T.toContinuousLinearMap.range) : Continuous fun g ↦ T.cokerRepresentation g x :=
  T.cokerRepresentation_eq_quotient ▸ continuous_quotient_apply hρ x

end Representations

/-! ### Equivalences of kernel and cokernel representations -/

section Congr

variable {R G V V' W W' : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] [AddCommGroup V'] [TopologicalSpace V']
  [IsTopologicalAddGroup V'] [Module R V'] [AddCommGroup W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [Module R W] [AddCommGroup W'] [TopologicalSpace W']
  [IsTopologicalAddGroup W'] [Module R W']
  {π : ContRepresentation R G V} {π' : ContRepresentation R G V'}
  {ρ : ContRepresentation R G W} {ρ' : ContRepresentation R G W'}
  {T : π →ⁱL ρ} {T' : π' →ⁱL ρ'}

/-- **Equivalent kernels.** An equivalence `e` between the sources of two intertwining maps `T` and
`T'` under which their kernels correspond, `T' (e v) = 0 ↔ T v = 0`, restricts to an equivalence of
the kernel representations. -/
def kerRepresentationCongr (e : π.Equiv π') (h : ∀ v, T' (e v) = 0 ↔ T v = 0) :
    T.kerRepresentation.Equiv T'.kerRepresentation :=
  .mk (e.toContinuousLinearEquiv.ofSubmodules _ _ (by
      ext v
      obtain ⟨v, rfl⟩ := e.surjective v
      refine ⟨?_, fun hv ↦ ⟨v, (h v).1 hv, rfl⟩⟩
      rintro ⟨u, hu, huv⟩
      exact huv ▸ (h u).2 hu))
    fun g ↦ by
      ext v
      simpa [ContRepresentation.Equiv.toContinuousLinearEquiv_apply] using
        e.toContIntertwiningMap.isIntertwining g (v : V)

@[simp]
theorem coe_kerRepresentationCongr_apply (e : π.Equiv π') (h : ∀ v, T' (e v) = 0 ↔ T v = 0)
    (v : T.toContinuousLinearMap.ker) : (kerRepresentationCongr e h v : V') = e v :=
  (rfl)

@[simp]
theorem coe_kerRepresentationCongr_symm_apply (e : π.Equiv π')
    (h : ∀ v, T' (e v) = 0 ↔ T v = 0) (v : T'.toContinuousLinearMap.ker) :
    ((kerRepresentationCongr e h).symm v : V) = e.symm v :=
  (rfl)

/-- **Equivalent cokernels.** An equivalence `e` between the targets of two intertwining maps `T`
and `T'` that maps the range of `T` onto the range of `T'` descends to an equivalence of the
cokernel representations. For `e` the identity this identifies the cokernels of two intertwining
maps with the same range; the range condition then follows from
`ContRepresentation.Equiv.map_toLinearEquiv_refl`. -/
def cokerRepresentationCongr (e : ρ.Equiv ρ')
    (h : T.toContinuousLinearMap.range.map (e.toLinearEquiv : W →ₗ[R] W') =
      T'.toContinuousLinearMap.range) :
    T.cokerRepresentation.Equiv T'.cokerRepresentation :=
  .mk (e.toContinuousLinearEquiv.quotientEquiv _ _ h) fun g ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      simpa [ContRepresentation.Equiv.toContinuousLinearEquiv_apply] using
        congrArg (Submodule.Quotient.mk (p := T'.toContinuousLinearMap.range))
          (e.toContIntertwiningMap.isIntertwining g w)

@[simp]
theorem cokerRepresentationCongr_apply_mk (e : ρ.Equiv ρ')
    (h : T.toContinuousLinearMap.range.map (e.toLinearEquiv : W →ₗ[R] W') =
      T'.toContinuousLinearMap.range) (w : W) :
    cokerRepresentationCongr e h (Submodule.Quotient.mk w) = Submodule.Quotient.mk (e w) :=
  e.toContinuousLinearEquiv.quotientEquiv_mk _ _ h w

@[simp]
theorem cokerRepresentationCongr_symm_apply_mk (e : ρ.Equiv ρ')
    (h : T.toContinuousLinearMap.range.map (e.toLinearEquiv : W →ₗ[R] W') =
      T'.toContinuousLinearMap.range) (w : W') :
    (cokerRepresentationCongr e h).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (e.symm w) :=
  EquivLike.injective (cokerRepresentationCongr e h) <| by simp

end Congr

/-! ### Continuity of the kernel and cokernel representations -/

section Kernel

variable {𝕜 G E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} (T : π →ⁱL ρ)

/-- **The kernel carries a continuous representation.** If an intertwining map out of a strongly
continuous representation has finite-dimensional kernel, then the kernel representation is
continuous for the operator norm. -/
theorem continuous_kerRepresentation (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 T.toContinuousLinearMap.ker] : Continuous T.kerRepresentation :=
  continuous_clm_apply.mpr (T.continuous_kerRepresentation_apply hπ)

/-- **The kernel of an equivariant Fredholm operator is a continuous representation.** For a
Fredholm operator intertwining strongly continuous representations, the action on its
finite-dimensional kernel is continuous for the operator norm. -/
theorem continuous_kerRepresentation_of_isFredholm (hT : T.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : Continuous T.kerRepresentation :=
  have := hT.finite_ker
  T.continuous_kerRepresentation hπ

/-- **The cokernel carries a continuous representation.** If an intertwining map into a strongly
continuous representation has closed range and finite-dimensional cokernel, then the cokernel
representation is continuous for the operator norm. -/
theorem continuous_cokerRepresentation (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    [IsClosed (T.toContinuousLinearMap.range : Set F)]
    [FiniteDimensional 𝕜 (F ⧸ T.toContinuousLinearMap.range)] :
    Continuous T.cokerRepresentation :=
  continuous_clm_apply.mpr (T.continuous_cokerRepresentation_apply hρ)

/-- **The cokernel of an equivariant Fredholm operator is a continuous representation.** For a
Fredholm operator intertwining strongly continuous representations, the action on its
finite-dimensional cokernel is continuous for the operator norm. -/
theorem continuous_cokerRepresentation_of_isFredholm (hT : T.toContinuousLinearMap.IsFredholm)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w) : Continuous T.cokerRepresentation :=
  have := hT.isClosed_range
  have := hT.finite_coker
  T.continuous_cokerRepresentation hρ

end Kernel

section KernelUnitary

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} (T : π →ⁱL ρ)

/-- The kernel representation of an intertwining map out of a unitary representation is
unitary. -/
theorem isUnitary_kerRepresentation (hπ : π.IsUnitary) : T.kerRepresentation.IsUnitary :=
  T.kerRepresentation_eq_subrepresentation ▸ hπ.subrepresentation _

end KernelUnitary

/-! ### The cokernel as the orthogonal complement of the range -/

section Cokernel

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} (T : π →ⁱL ρ)

/-- For a unitary target representation `ρ`, the action of `G` on the orthogonal complement of the
range of an intertwining map `T : π →ⁱL ρ`, which is invariant because the range is. -/
def orthogonalRangeRepresentation (hρ : ρ.IsUnitary) :
    ContRepresentation 𝕜 G T.toContinuousLinearMap.rangeᗮ :=
  hρ.orthogonalRepresentation (W := T.toContinuousLinearMap.range) fun g _ hw ↦
    T.toIntertwiningMap.range.apply_mem_toSubmodule g hw

/-- The representation on the orthogonal complement of the range acts as `ρ` on the underlying
vectors. -/
@[simp]
theorem coe_orthogonalRangeRepresentation_apply (hρ : ρ.IsUnitary) (g : G)
    (v : T.toContinuousLinearMap.rangeᗮ) :
    ((T.orthogonalRangeRepresentation hρ g v : T.toContinuousLinearMap.rangeᗮ) : F) = ρ g v :=
  coe_subrepresentation_apply g v

/-- The representation on the orthogonal complement of the range is unitary. -/
theorem isUnitary_orthogonalRangeRepresentation (hρ : ρ.IsUnitary) :
    (T.orthogonalRangeRepresentation hρ).IsUnitary :=
  hρ.subrepresentation _

variable [TopologicalSpace G] in
/-- A finite-dimensional orthogonal complement of the range of an intertwining map into a strongly
continuous unitary representation carries a continuous representation. -/
theorem continuous_orthogonalRangeRepresentation (hρ : ρ.IsUnitary)
    (hρc : ∀ w, Continuous fun g ↦ ρ g w) [FiniteDimensional 𝕜 T.toContinuousLinearMap.rangeᗮ] :
    Continuous (T.orthogonalRangeRepresentation hρ) :=
  continuous_subrepresentation_of_finiteDimensional hρc

section OrthogonalProjection

variable [T.toContinuousLinearMap.range.HasOrthogonalProjection]

/-- **The cokernel is the orthogonal complement of the range, equivariantly.** For a unitary target
representation and a range admitting an orthogonal projection, Mathlib's isometric identification
`Submodule.quotientEquivOrthogonal` of `F ⧸ range T` with `(range T)ᗮ` intertwines the cokernel
representation with the representation on the orthogonal complement. Its inverse sends a vector of
the orthogonal complement to its class (`cokerEquivOrthogonalRange_symm_apply`). -/
noncomputable def cokerEquivOrthogonalRange (hρ : ρ.IsUnitary) :
    T.cokerRepresentation.Equiv (T.orthogonalRangeRepresentation hρ) :=
  ContRepresentation.Equiv.mk
    (hρ.quotientEquivOrthogonal (W := T.toContinuousLinearMap.range)
      fun g _ hw ↦ T.toIntertwiningMap.range.apply_mem_toSubmodule g hw).toContinuousLinearEquiv
    fun g ↦ by
      rw [T.cokerRepresentation_eq_quotient]
      exact (hρ.quotientEquivOrthogonal (W := T.toContinuousLinearMap.range)
        fun g _ hw ↦ T.toIntertwiningMap.range.apply_mem_toSubmodule g hw).isIntertwining g

/-- The identification of the cokernel with the orthogonal complement of the range sends the class
of `w` to the orthogonal projection of `w` onto that complement. -/
@[simp]
theorem cokerEquivOrthogonalRange_apply_mk (hρ : ρ.IsUnitary) (w : F) :
    T.cokerEquivOrthogonalRange hρ (Submodule.Quotient.mk w) =
      T.toContinuousLinearMap.rangeᗮ.orthogonalProjectionOnto w := by
  simpa only [cokerEquivOrthogonalRange, ContRepresentation.Equiv.mk_apply,
    ContRepresentation.Equiv.toContinuousLinearEquiv_apply,
    ContRepresentation.Equiv.coe_toContIntertwiningMap] using
    hρ.quotientEquivOrthogonal_apply_mk (W := T.toContinuousLinearMap.range)
      (fun g _ hw ↦ T.toIntertwiningMap.range.apply_mem_toSubmodule g hw) w

/-- The inverse of the cokernel-to-orthogonal-complement equivalence sends an orthogonal vector
to its quotient class, by specializing the general quotient inverse formula. -/
@[simp]
theorem cokerEquivOrthogonalRange_symm_apply (hρ : ρ.IsUnitary)
    (v : T.toContinuousLinearMap.rangeᗮ) :
    (T.cokerEquivOrthogonalRange hρ).symm v = Submodule.Quotient.mk (v : F) := by
  let e := hρ.quotientEquivOrthogonal (W := T.toContinuousLinearMap.range)
    (fun g _ hw ↦ T.toIntertwiningMap.range.apply_mem_toSubmodule g hw)
  calc
    (T.cokerEquivOrthogonalRange hρ).symm v = e.toLinearEquiv.symm v := by
      simp only [cokerEquivOrthogonalRange, ContRepresentation.Equiv.mk_symm,
        ContRepresentation.Equiv.mk_apply]
      exact (congrFun (ContinuousLinearEquiv.coe_symm_toLinearEquiv e.toContinuousLinearEquiv)
        v).symm
    _ = e.symm v := congrFun (ContRepresentation.Equiv.coe_symm e) v
    _ = Submodule.Quotient.mk (v : F) :=
      hρ.quotientEquivOrthogonal_symm_apply (W := T.toContinuousLinearMap.range)
        (fun g _ hw ↦ T.toIntertwiningMap.range.apply_mem_toSubmodule g hw) v

/-- The cokernel-to-orthogonal-complement equivalence preserves norms by specializing
`IsUnitary.norm_quotientEquivOrthogonal_apply` to the range. -/
@[simp]
theorem norm_cokerEquivOrthogonalRange_apply (hρ : ρ.IsUnitary)
    (x : F ⧸ T.toContinuousLinearMap.range) :
    ‖(T.cokerEquivOrthogonalRange hρ x : F)‖ = ‖x‖ := by
  simpa only [cokerEquivOrthogonalRange, ContRepresentation.Equiv.mk_apply,
    ContRepresentation.Equiv.toContinuousLinearEquiv_apply,
    ContRepresentation.Equiv.coe_toContIntertwiningMap] using
    hρ.norm_quotientEquivOrthogonal_apply (W := T.toContinuousLinearMap.range)
      (fun g _ hw ↦ T.toIntertwiningMap.range.apply_mem_toSubmodule g hw) x

/-- The identification of the cokernel with the orthogonal complement of the range is an
isometry. -/
theorem isometry_cokerEquivOrthogonalRange (hρ : ρ.IsUnitary) :
    Isometry (T.cokerEquivOrthogonalRange hρ) :=
  AddMonoidHomClass.isometry_of_norm _ (T.norm_cokerEquivOrthogonalRange_apply hρ)

end OrthogonalProjection

end Cokernel

/-! ### The cokernel as the kernel of the adjoint -/

section Adjoint

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} (T : π →ⁱL ρ)

variable [T.toContinuousLinearMap.range.HasOrthogonalProjection]

/-- **The cokernel is the kernel of the adjoint, equivariantly.** For unitary representations on
Hilbert spaces and a range admitting an orthogonal projection, the cokernel representation of `T`
is equivalent to the kernel representation of the adjoint intertwining map
`ContIntertwiningMap.adjoint`, through the orthogonal complement of the range, which is the kernel
of the adjoint (`ContinuousLinearMap.orthogonal_range`). This is the equivariant form of
`ContinuousLinearMap.cokerEquivKerAdjoint`. -/
noncomputable def cokerEquivKerAdjoint (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    T.cokerRepresentation.Equiv (T.adjoint hπ hρ).kerRepresentation :=
  (T.cokerEquivOrthogonalRange hρ).trans <| ContRepresentation.Equiv.mk
    (LinearIsometryEquiv.ofEq _ _ <| by
      rw [toContinuousLinearMap_adjoint]
      exact T.toContinuousLinearMap.orthogonal_range).toContinuousLinearEquiv
    fun g ↦ by
      ext v
      simp

/-- The equivariant identification of the cokernel with the kernel of the adjoint sends the class
of `w` to the orthogonal projection of `w` onto the orthogonal complement of the range. -/
@[simp]
theorem coe_cokerEquivKerAdjoint_apply_mk (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) (w : F) :
    (T.cokerEquivKerAdjoint hπ hρ (Submodule.Quotient.mk w) : F) =
      T.toContinuousLinearMap.rangeᗮ.orthogonalProjectionOnto w := by
  simp [cokerEquivKerAdjoint]

/-- The inverse of the equivariant identification of the cokernel with the kernel of the adjoint
sends a kernel vector to its class. -/
@[simp]
theorem cokerEquivKerAdjoint_symm_apply (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (v : (T.adjoint hπ hρ).toContinuousLinearMap.ker) :
    (T.cokerEquivKerAdjoint hπ hρ).symm v = Submodule.Quotient.mk (v : F) := by
  have hv : (v : F) ∈ T.toContinuousLinearMap.rangeᗮ := by
    rw [T.toContinuousLinearMap.orthogonal_range, ← toContinuousLinearMap_adjoint T hπ hρ]
    exact v.property
  apply EquivLike.injective (T.cokerEquivKerAdjoint hπ hρ)
  ext
  rw [ContRepresentation.Equiv.apply_symm_apply, coe_cokerEquivKerAdjoint_apply_mk,
    ← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr hv]

/-- The equivariant identification of the cokernel with the kernel of the adjoint preserves
norms. -/
@[simp]
theorem norm_cokerEquivKerAdjoint_apply (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (x : F ⧸ T.toContinuousLinearMap.range) :
    ‖(T.cokerEquivKerAdjoint hπ hρ x : F)‖ = ‖x‖ := by
  have h : (T.cokerEquivKerAdjoint hπ hρ x : F) = T.cokerEquivOrthogonalRange hρ x := by
    induction x using Submodule.Quotient.induction_on with
    | H w => rw [coe_cokerEquivKerAdjoint_apply_mk, cokerEquivOrthogonalRange_apply_mk]
  rw [h, norm_cokerEquivOrthogonalRange_apply]

/-- The equivariant identification of the cokernel with the kernel of the adjoint is an
isometry. -/
theorem isometry_cokerEquivKerAdjoint (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    Isometry (T.cokerEquivKerAdjoint hπ hρ) :=
  AddMonoidHomClass.isometry_of_norm _ (T.norm_cokerEquivKerAdjoint_apply hπ hρ)

end Adjoint

end ContIntertwiningMap
