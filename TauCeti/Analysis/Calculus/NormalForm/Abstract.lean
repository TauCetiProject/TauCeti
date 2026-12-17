/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Complemented

/-!
# Abstract normal forms

An *abstract normal form* is a map `x ↦ T x + s(x)` on an open neighbourhood of `0` in a normed
space `E`, with values in a normed space `F`, where:

* `T : E →L[𝕜] F` is continuous linear, and `ker T ⊕ Coim = E` and `Coker ⊕ range T = F` are
  chosen topological complements;
* the *singular part* `s` is `C^n`, takes values in the cokernel `Coker`, vanishes on the coimage
  `Coim` and has derivative `0` at `0`.

The coimage and the cokernel are subspaces of `E` and `F`, not quotients. This is the shape that
the normal form theorem of Diez and Rudolph gives a `C^n` map in suitable charts, when its
derivative has a generalized inverse. The component of the map in the range of `T` is linear; all
of its nonlinearity sits in the cokernel component, which is the singular part.

## Main declarations

* `TauCeti.AbstractNormalForm 𝕜 E F n`: the structure, with the map `A x = A.linear x +
  A.singular x` as coercion to a function.
* `TauCeti.AbstractNormalForm.hasFDerivAt_zero`: the derivative of `A` at `0` is `A.linear`.
* `TauCeti.AbstractNormalForm.contDiffOn`: `A` is `C^n` on its source.
* `TauCeti.AbstractNormalForm.projectionL_range_apply`: the range component of `A x` is
  `A.linear x`.
* `TauCeti.AbstractNormalForm.apply_eq_zero_iff`: on the source, `A x = 0` exactly when `x` lies
  in the kernel of `A.linear` and `A.singular x = 0`.
* `TauCeti.AbstractNormalForm.singular_eq_zero_of_ker_eq_bot` and
  `TauCeti.AbstractNormalForm.singular_eq_zero_of_cokernel_eq_bot`: the singular part vanishes when
  the linear part is injective, and when the cokernel is trivial.
* `TauCeti.AbstractNormalForm.kuranishiMap`: the singular part on the kernel, as a map into the
  cokernel. On the source, the zeros of `A` are the zeros of the Kuranishi map
  (`TauCeti.AbstractNormalForm.apply_eq_zero_iff_exists_kuranishiMap_eq_zero`).
* `TauCeti.AbstractNormalForm.immersionEquiv` and
  `TauCeti.AbstractNormalForm.eqOn_immersionEquiv`: on Banach spaces, an abstract normal form with
  injective linear part is `x ↦ (x, 0)` followed by the continuous linear equivalence
  `(u, q) ↦ A.linear u + q` from `E × Coker` onto `F`.
* `TauCeti.AbstractNormalForm.submersionEquiv` and
  `TauCeti.AbstractNormalForm.eqOn_submersionEquiv`: on Banach spaces, an abstract normal form with
  trivial cokernel is the continuous linear equivalence `u ↦ (A.linear u, pr_ker u)` from `E` onto
  `F × ker A.linear` followed by the first projection.

The last two are the chart equations of Mathlib's chart-based immersions and submersions
(`Manifold.IsImmersionAtOfComplement`, `Manifold.IsSubmersionAtOfComplement`).

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Definition 3.1, (3.2) and
  Proposition 3.3 (1), (2).
-/

public section

noncomputable section

open Function Set Submodule

namespace TauCeti

/-- An *abstract normal form* `E → F` of class `C^n`: the map `x ↦ linear x + singular x` on an
open neighbourhood `source` of `0`, where `linear` is continuous linear, `coimage` and `cokernel`
are topological complements of its kernel and of its range, and the *singular part* `singular`
is `C^n` on `source`, takes values in `cokernel` there, vanishes on `source ∩ coimage` and has
derivative `0` at `0`.

This is [Diez–Rudolph, Definition 3.1]. As for `PartialEquiv`, the values of `singular` outside
`source` play no role. -/
structure AbstractNormalForm (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (n : WithTop ℕ∞) where
  /-- The linear part. -/
  linear : E →L[𝕜] F
  /-- The coimage: a chosen topological complement of the kernel of the linear part. -/
  coimage : Submodule 𝕜 E
  /-- The cokernel: a chosen topological complement of the range of the linear part. -/
  cokernel : Submodule 𝕜 F
  isTopCompl_ker_coimage : linear.ker.IsTopCompl coimage
  isTopCompl_cokernel_range : cokernel.IsTopCompl linear.range
  /-- The open neighbourhood of `0` on which the normal form is considered. -/
  source : Set E
  isOpen_source : IsOpen source
  zero_mem_source : 0 ∈ source
  /-- The singular part. -/
  singular : E → F
  singular_mem_cokernel ⦃x : E⦄ : x ∈ source → singular x ∈ cokernel
  singular_eq_zero_of_mem_coimage ⦃x : E⦄ : x ∈ source → x ∈ coimage → singular x = 0
  contDiffOn_singular : ContDiffOn 𝕜 n singular source
  hasFDerivAt_singular_zero : HasFDerivAt singular (0 : E →L[𝕜] F) 0

namespace AbstractNormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}
  (A : AbstractNormalForm 𝕜 E F n) {x : E}

/-- The map `x ↦ A.linear x + A.singular x` of an abstract normal form, used as its coercion to a
function. -/
@[coe] def toFun : E → F := fun x ↦ A.linear x + A.singular x

instance : CoeFun (AbstractNormalForm 𝕜 E F n) fun _ ↦ E → F :=
  ⟨toFun⟩

theorem coe_def : ⇑A = ⇑A.linear + A.singular := (rfl)

theorem apply_def (x : E) : A x = A.linear x + A.singular x := (rfl)

@[simp]
theorem singular_zero : A.singular 0 = 0 :=
  A.singular_eq_zero_of_mem_coimage A.zero_mem_source A.coimage.zero_mem

@[simp]
theorem apply_zero : A 0 = 0 := by
  rw [apply_def, map_zero, singular_zero, add_zero]

/-- The derivative of an abstract normal form at `0` is its linear part. -/
theorem hasFDerivAt_zero : HasFDerivAt A A.linear 0 := by
  have h := A.linear.hasFDerivAt.add A.hasFDerivAt_singular_zero
  rwa [add_zero, ← coe_def] at h

/-- An abstract normal form is `C^n` on its source. -/
theorem contDiffOn : ContDiffOn 𝕜 n A A.source := by
  rw [coe_def]
  exact A.linear.contDiff.contDiffOn.add A.contDiffOn_singular

/-- The cokernel of an abstract normal form is closed. -/
theorem isClosed_cokernel : IsClosed (A.cokernel : Set F) :=
  A.isTopCompl_cokernel_range.isClosed

instance [CompleteSpace F] : CompleteSpace A.cokernel :=
  A.isClosed_cokernel.completeSpace_coe

theorem linear_apply_mem_range (x : E) : A.linear x ∈ A.linear.range :=
  LinearMap.mem_range_self _ x

/-- The component of `A x` in the range of the linear part, along the cokernel, is
`A.linear x`. -/
theorem projectionL_range_apply (hx : x ∈ A.source) :
    A.linear.range.projectionL A.cokernel A.isTopCompl_cokernel_range.symm (A x) = A.linear x := by
  rw [apply_def, map_add, (projectionL_eq_self_iff _ _).2 (A.linear_apply_mem_range x),
    projectionL_apply_eq_zero_of_mem_right _ (A.singular_mem_cokernel hx), add_zero]

/-- The component of `A x` in the cokernel, along the range of the linear part, is
`A.singular x`. -/
theorem projectionL_cokernel_apply (hx : x ∈ A.source) :
    A.cokernel.projectionL A.linear.range A.isTopCompl_cokernel_range (A x) = A.singular x := by
  rw [apply_def, map_add, projectionL_apply_eq_zero_of_mem_right _ (A.linear_apply_mem_range x),
    (projectionL_eq_self_iff _ _).2 (A.singular_mem_cokernel hx), zero_add]

/-- On the source, `A x` lies in the range of the linear part exactly when the singular part
vanishes at `x`. -/
theorem apply_mem_range_iff (hx : x ∈ A.source) :
    A x ∈ A.linear.range ↔ A.singular x = 0 := by
  rw [apply_def, Submodule.add_mem_iff_right _ (A.linear_apply_mem_range x)]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zero_mem _⟩
  exact (Submodule.disjoint_def.1 A.isTopCompl_cokernel_range.isCompl.disjoint) _
    (A.singular_mem_cokernel hx) h

/-- On the source, `A x = 0` exactly when `x` lies in the kernel of the linear part and the
singular part vanishes at `x`. -/
theorem apply_eq_zero_iff (hx : x ∈ A.source) :
    A x = 0 ↔ x ∈ A.linear.ker ∧ A.singular x = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hker, hs⟩ ↦ by rwa [apply_def, hs, add_zero]⟩
  have hs : A.singular x = 0 := (A.apply_mem_range_iff hx).1 (h ▸ zero_mem _)
  rw [apply_def, hs, add_zero] at h
  exact ⟨h, hs⟩

/-- The singular part vanishes on the source when the cokernel is trivial. -/
theorem singular_eq_zero_of_cokernel_eq_bot (h : A.cokernel = ⊥) (hx : x ∈ A.source) :
    A.singular x = 0 := by
  simpa [h] using A.singular_mem_cokernel hx

/-- The singular part vanishes on the source when the linear part is injective, since the
coimage is then the whole space. -/
theorem singular_eq_zero_of_ker_eq_bot (h : A.linear.ker = ⊥) (hx : x ∈ A.source) :
    A.singular x = 0 := by
  have hC : A.coimage = ⊤ := eq_top_of_bot_isCompl (h ▸ A.isTopCompl_ker_coimage.isCompl)
  exact A.singular_eq_zero_of_mem_coimage hx (hC ▸ Submodule.mem_top)

/-! ### The Kuranishi map -/

/-- The *Kuranishi map* of an abstract normal form: the singular part on the kernel of the linear
part, as a map into the cokernel. It is the projection of the singular part onto the cokernel
along the range, which is the singular part itself on the source
(`TauCeti.AbstractNormalForm.coe_kuranishiMap_apply`). -/
def kuranishiMap (u : A.linear.ker) : A.cokernel :=
  A.cokernel.projectionOntoL A.linear.range A.isTopCompl_cokernel_range (A.singular u)

theorem kuranishiMap_apply (u : A.linear.ker) :
    A.kuranishiMap u =
      A.cokernel.projectionOntoL A.linear.range A.isTopCompl_cokernel_range (A.singular u) :=
  (rfl)

/-- On the source, the Kuranishi map is the singular part. -/
theorem coe_kuranishiMap_apply {u : A.linear.ker} (hu : (u : E) ∈ A.source) :
    (A.kuranishiMap u : F) = A.singular u := by
  rw [kuranishiMap_apply, coe_projectionOntoL_apply,
    (projectionL_eq_self_iff _ _).2 (A.singular_mem_cokernel hu)]

@[simp]
theorem kuranishiMap_zero : A.kuranishiMap 0 = 0 := by
  rw [kuranishiMap_apply, ZeroMemClass.coe_zero, singular_zero, map_zero]

/-- On the source, a point of the kernel is a zero of the Kuranishi map exactly when it is a zero
of the abstract normal form. -/
theorem kuranishiMap_eq_zero_iff {u : A.linear.ker} (hu : (u : E) ∈ A.source) :
    A.kuranishiMap u = 0 ↔ A u = 0 := by
  rw [← ZeroMemClass.coe_eq_zero, coe_kuranishiMap_apply A hu, A.apply_eq_zero_iff hu,
    and_iff_right u.property]

/-- On the source, the zeros of an abstract normal form are the zeros of its Kuranishi map. -/
theorem apply_eq_zero_iff_exists_kuranishiMap_eq_zero (hx : x ∈ A.source) :
    A x = 0 ↔ ∃ h : x ∈ A.linear.ker, A.kuranishiMap ⟨x, h⟩ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h, h0⟩ ↦ (A.kuranishiMap_eq_zero_iff (u := ⟨x, h⟩) hx).1 h0⟩
  have h : x ∈ A.linear.ker := ((A.apply_eq_zero_iff hx).1 h0).1
  exact ⟨h, (A.kuranishiMap_eq_zero_iff (u := ⟨x, h⟩) hx).2 h0⟩

/-- The Kuranishi map is `C^n` on the part of the kernel that lies in the source. -/
theorem contDiffOn_kuranishiMap :
    ContDiffOn 𝕜 n A.kuranishiMap ((↑) ⁻¹' A.source : Set A.linear.ker) :=
  (A.cokernel.projectionOntoL _ A.isTopCompl_cokernel_range).contDiff.comp_contDiffOn <|
    A.contDiffOn_singular.comp A.linear.ker.subtypeL.contDiff.contDiffOn fun _ hu ↦ hu

/-- The Kuranishi map has derivative `0` at `0`. -/
theorem hasFDerivAt_kuranishiMap_zero :
    HasFDerivAt A.kuranishiMap (0 : A.linear.ker →L[𝕜] A.cokernel) 0 := by
  have hs : HasFDerivAt (A.singular ∘ (↑)) (0 : A.linear.ker →L[𝕜] F) 0 := by
    simpa using A.hasFDerivAt_singular_zero.comp (0 : A.linear.ker)
      A.linear.ker.subtypeL.hasFDerivAt
  have h := (A.cokernel.projectionOntoL _ A.isTopCompl_cokernel_range).hasFDerivAt.comp _ hs
  rwa [ContinuousLinearMap.comp_zero] at h

/-! ### Immersion and submersion forms -/

variable [CompleteSpace E] [CompleteSpace F]

/-- The *immersion equivalence* of an abstract normal form with injective linear part: the
continuous linear equivalence `(u, q) ↦ A.linear u + q` from `E × A.cokernel` onto `F`
(`TauCeti.AbstractNormalForm.immersionEquiv_apply`). It is Mathlib's
`ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl`. -/
def immersionEquiv (h : A.linear.ker = ⊥) : (E × A.cokernel) ≃L[𝕜] F :=
  A.linear.coprodSubtypeLEquivOfIsCompl A.isTopCompl_cokernel_range.isCompl.symm h

@[simp]
theorem immersionEquiv_apply (h : A.linear.ker = ⊥) (p : E × A.cokernel) :
    A.immersionEquiv h p = A.linear p.1 + p.2 :=
  (rfl)

/-- An abstract normal form with injective linear part is `x ↦ (x, 0)` followed by its immersion
equivalence, on its source. -/
theorem eqOn_immersionEquiv (h : A.linear.ker = ⊥) :
    EqOn A (A.immersionEquiv h ∘ (·, 0)) A.source := fun x hx ↦ by
  simp [apply_def, A.singular_eq_zero_of_ker_eq_bot h hx]

/-- The *submersion equivalence* of an abstract normal form with trivial cokernel: the continuous
linear equivalence `u ↦ (A.linear u, pr_ker u)` from `E` onto `F × ker A.linear`, where `pr_ker`
is the projection onto the kernel along the coimage
(`TauCeti.AbstractNormalForm.submersionEquiv_apply`). -/
def submersionEquiv (h : A.cokernel = ⊥) : E ≃L[𝕜] F × A.linear.ker :=
  A.linear.equivProdOfSurjectiveOfIsCompl
    (A.linear.ker.projectionOntoL A.coimage A.isTopCompl_ker_coimage)
    (eq_top_of_bot_isCompl (h ▸ A.isTopCompl_cokernel_range.isCompl))
    (range_projectionOntoL _) (by rw [ker_projectionOntoL]; exact A.isTopCompl_ker_coimage.isCompl)

@[simp]
theorem submersionEquiv_apply (h : A.cokernel = ⊥) (u : E) :
    A.submersionEquiv h u =
      (A.linear u, A.linear.ker.projectionOntoL A.coimage A.isTopCompl_ker_coimage u) :=
  (rfl)

/-- An abstract normal form with trivial cokernel is its submersion equivalence followed by the
first projection, on its source. -/
theorem eqOn_submersionEquiv (h : A.cokernel = ⊥) :
    EqOn A (Prod.fst ∘ A.submersionEquiv h) A.source := fun x hx ↦ by
  simp [apply_def, A.singular_eq_zero_of_cokernel_eq_bot h hx]

end AbstractNormalForm

end TauCeti
