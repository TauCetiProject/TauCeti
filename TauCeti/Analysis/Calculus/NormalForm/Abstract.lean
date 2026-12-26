/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Complemented
public import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Characterization

/-!
# Abstract normal forms

An *abstract normal form* is a map `x ↦ T x + s(x)` on an open neighbourhood of `0` in a normed
space `E`, with values in a normed space `F`, where:

* `T : E →L[𝕜] F` is continuous linear, and `ker T ⊕ Coim = E` and `Coker ⊕ range T = F` are
  chosen topological complements;
* the *singular part* `s` is `C^n`, takes values in the cokernel `Coker`, vanishes on the coimage
  `Coim` and has derivative `0` at `0`.

By convention `s` is `0` outside the neighbourhood, so it takes values in `Coker` and vanishes
on `Coim` everywhere. The coimage and the cokernel are subspaces of `E` and `F`, not quotients.
This is the shape that the normal form theorem of Diez and Rudolph gives a `C^n` map in suitable
charts, when its derivative has a generalized inverse. The component of the map in the range of
`T` is linear; all of its nonlinearity sits in the cokernel component, which is the singular part.

## Main declarations

* `TauCeti.AbstractNormalForm 𝕜 E F n`: the structure, with the map `A x = A.linear x +
  A.singular x` as coercion to a function.
* `TauCeti.AbstractNormalForm.ofLinear`: a continuous linear map with chosen complements of its
  kernel and range, as the abstract normal form with singular part `0`.
* `TauCeti.AbstractNormalForm.hasFDerivAt_zero`: the derivative of `A` at `0` is `A.linear`.
* `TauCeti.AbstractNormalForm.contDiffOn`: `A` is `C^n` on its source.
* `TauCeti.AbstractNormalForm.projectionL_range_apply`: the range component of `A x` is
  `A.linear x`.
* `TauCeti.AbstractNormalForm.apply_eq_zero_iff`: `A x = 0` exactly when `x` lies in the kernel
  of `A.linear` and `A.singular x = 0`.
* `TauCeti.AbstractNormalForm.singular_eq_zero_of_ker_eq_bot` and
  `TauCeti.AbstractNormalForm.singular_eq_zero_of_cokernel_eq_bot`: the singular part vanishes when
  the linear part is injective, and when the cokernel is trivial.
* `TauCeti.AbstractNormalForm.hasGeneralizedInverse_linear`: on Banach spaces, the linear part
  has a generalized inverse.
* `TauCeti.AbstractNormalForm.kuranishiMap`: the singular part on the kernel, as a map into the
  cokernel. The zeros of `A` are the zeros of the Kuranishi map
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
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Corollary 2.6, Definition 3.1, (3.2) and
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

This is [Diez–Rudolph, Definition 3.1]. By convention the singular part is `0` outside `source`,
so that an abstract normal form is determined by its linear part, its complements, its source and
its singular part on the source (`TauCeti.AbstractNormalForm.ext`). -/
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
  singular_mem_cokernel_of_mem_source ⦃x : E⦄ : x ∈ source → singular x ∈ cokernel
  singular_eq_zero_of_mem_source_of_mem_coimage ⦃x : E⦄ :
    x ∈ source → x ∈ coimage → singular x = 0
  singular_eq_zero_of_notMem_source ⦃x : E⦄ : x ∉ source → singular x = 0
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

/-- Two abstract normal forms with the same linear part, complements and source are equal when
their singular parts agree on the source. -/
@[ext]
theorem ext {A B : AbstractNormalForm 𝕜 E F n} (hlinear : A.linear = B.linear)
    (hcoimage : A.coimage = B.coimage) (hcokernel : A.cokernel = B.cokernel)
    (hsource : A.source = B.source) (hsingular : ∀ x ∈ A.source, A.singular x = B.singular x) :
    A = B := by
  have hs : A.singular = B.singular := funext fun x ↦ by
    by_cases hx : x ∈ A.source
    · exact hsingular x hx
    · rw [A.singular_eq_zero_of_notMem_source hx,
        B.singular_eq_zero_of_notMem_source (hsource ▸ hx)]
  cases A
  cases B
  cases hlinear
  cases hcoimage
  cases hcokernel
  cases hsource
  cases hs
  rfl

/-- The singular part takes values in the cokernel. -/
theorem singular_mem_cokernel (x : E) : A.singular x ∈ A.cokernel := by
  by_cases hx : x ∈ A.source
  · exact A.singular_mem_cokernel_of_mem_source hx
  · rw [A.singular_eq_zero_of_notMem_source hx]
    exact zero_mem _

/-- The singular part vanishes on the coimage. -/
theorem singular_eq_zero_of_mem_coimage (hx : x ∈ A.coimage) : A.singular x = 0 := by
  by_cases hxs : x ∈ A.source
  · exact A.singular_eq_zero_of_mem_source_of_mem_coimage hxs hx
  · exact A.singular_eq_zero_of_notMem_source hxs

@[simp]
theorem singular_zero : A.singular 0 = 0 :=
  A.singular_eq_zero_of_mem_coimage A.coimage.zero_mem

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

/-- The component of `A x` in the range of the linear part, along the cokernel, is
`A.linear x`. -/
theorem projectionL_range_apply (x : E) :
    A.linear.range.projectionL A.cokernel A.isTopCompl_cokernel_range.symm (A x) = A.linear x := by
  have hx : A.linear x ∈ A.linear.range := LinearMap.mem_range_self _ x
  rw [apply_def, map_add, (projectionL_eq_self_iff _ _).2 hx,
    projectionL_apply_eq_zero_of_mem_right _ (A.singular_mem_cokernel x), add_zero]

/-- The component of `A x` in the cokernel, along the range of the linear part, is
`A.singular x`. -/
theorem projectionL_cokernel_apply (x : E) :
    A.cokernel.projectionL A.linear.range A.isTopCompl_cokernel_range (A x) = A.singular x := by
  have hx : A.linear x ∈ A.linear.range := LinearMap.mem_range_self _ x
  rw [apply_def, map_add, projectionL_apply_eq_zero_of_mem_right _ hx,
    (projectionL_eq_self_iff _ _).2 (A.singular_mem_cokernel x), zero_add]

/-- `A x` lies in the range of the linear part exactly when the singular part vanishes at `x`. -/
theorem apply_mem_range_iff (x : E) : A x ∈ A.linear.range ↔ A.singular x = 0 := by
  have hx : A.linear x ∈ A.linear.range := LinearMap.mem_range_self _ x
  rw [apply_def, Submodule.add_mem_iff_right _ hx]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zero_mem _⟩
  exact (Submodule.disjoint_def.1 A.isTopCompl_cokernel_range.isCompl.disjoint) _
    (A.singular_mem_cokernel x) h

/-- `A x = 0` exactly when `x` lies in the kernel of the linear part and the singular part
vanishes at `x`. -/
theorem apply_eq_zero_iff (x : E) : A x = 0 ↔ x ∈ A.linear.ker ∧ A.singular x = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hker, hs⟩ ↦ by rwa [apply_def, hs, add_zero]⟩
  have hs : A.singular x = 0 := (A.apply_mem_range_iff x).1 (h ▸ zero_mem _)
  rw [apply_def, hs, add_zero] at h
  exact ⟨h, hs⟩

/-- The singular part vanishes when the cokernel is trivial. -/
theorem singular_eq_zero_of_cokernel_eq_bot (h : A.cokernel = ⊥) : A.singular = 0 :=
  funext fun x ↦ by simpa [h] using A.singular_mem_cokernel x

/-- The singular part vanishes when the linear part is injective, since the coimage is then the
whole space. -/
theorem singular_eq_zero_of_ker_eq_bot (h : A.linear.ker = ⊥) : A.singular = 0 := by
  have hC : A.coimage = ⊤ := eq_top_of_bot_isCompl (h ▸ A.isTopCompl_ker_coimage.isCompl)
  exact funext fun x ↦ A.singular_eq_zero_of_mem_coimage (hC ▸ Submodule.mem_top)

/-! ### Linear normal forms -/

/-- The abstract normal form of a continuous linear map `T`, given a complement `C` of its kernel
and a complement `Q` of its range: linear part `T`, coimage `C`, cokernel `Q`, source the whole
space and singular part `0`. As a map it is `T` (`TauCeti.AbstractNormalForm.ofLinear_apply`). -/
def ofLinear (T : E →L[𝕜] F) (C : Submodule 𝕜 E) (Q : Submodule 𝕜 F) (hC : T.ker.IsTopCompl C)
    (hQ : Q.IsTopCompl T.range) : AbstractNormalForm 𝕜 E F n where
  linear := T
  coimage := C
  cokernel := Q
  isTopCompl_ker_coimage := hC
  isTopCompl_cokernel_range := hQ
  source := univ
  isOpen_source := isOpen_univ
  zero_mem_source := mem_univ 0
  singular := 0
  singular_mem_cokernel_of_mem_source _ _ := zero_mem Q
  singular_eq_zero_of_mem_source_of_mem_coimage _ _ _ := rfl
  singular_eq_zero_of_notMem_source _ _ := rfl
  contDiffOn_singular := contDiffOn_const
  hasFDerivAt_singular_zero := hasFDerivAt_const 0 0

section ofLinear

variable (T : E →L[𝕜] F) (C : Submodule 𝕜 E) (Q : Submodule 𝕜 F) (hC : T.ker.IsTopCompl C)
  (hQ : Q.IsTopCompl T.range)

/-- The linear part of `ofLinear T C Q hC hQ` is `T`. -/
@[simp]
theorem ofLinear_linear : (ofLinear (n := n) T C Q hC hQ).linear = T :=
  (rfl)

/-- The coimage of `ofLinear T C Q hC hQ` is `C`. -/
@[simp]
theorem ofLinear_coimage : (ofLinear (n := n) T C Q hC hQ).coimage = C :=
  (rfl)

/-- The cokernel of `ofLinear T C Q hC hQ` is `Q`. -/
@[simp]
theorem ofLinear_cokernel : (ofLinear (n := n) T C Q hC hQ).cokernel = Q :=
  (rfl)

/-- The source of `ofLinear T C Q hC hQ` is the whole space. -/
@[simp]
theorem ofLinear_source : (ofLinear (n := n) T C Q hC hQ).source = univ :=
  (rfl)

/-- The singular part of `ofLinear T C Q hC hQ` is `0`. -/
@[simp]
theorem ofLinear_singular : (ofLinear (n := n) T C Q hC hQ).singular = 0 :=
  (rfl)

/-- The abstract normal form `ofLinear T C Q hC hQ` is the map `T`. -/
@[simp]
theorem ofLinear_apply (x : E) : ofLinear (n := n) T C Q hC hQ x = T x := by
  rw [apply_def, ofLinear_linear, ofLinear_singular, Pi.zero_apply, add_zero]

end ofLinear

/-! ### The Kuranishi map -/

/-- The *Kuranishi map* of an abstract normal form: the singular part on the kernel of the linear
part, as a map into the cokernel (`TauCeti.AbstractNormalForm.coe_kuranishiMap_apply`). -/
def kuranishiMap (u : A.linear.ker) : A.cokernel :=
  A.cokernel.projectionOntoL A.linear.range A.isTopCompl_cokernel_range (A.singular u)

theorem kuranishiMap_apply (u : A.linear.ker) :
    A.kuranishiMap u =
      A.cokernel.projectionOntoL A.linear.range A.isTopCompl_cokernel_range (A.singular u) :=
  (rfl)

/-- The Kuranishi map is the singular part. -/
@[simp]
theorem coe_kuranishiMap_apply (u : A.linear.ker) : (A.kuranishiMap u : F) = A.singular u := by
  rw [kuranishiMap_apply, coe_projectionOntoL_apply,
    (projectionL_eq_self_iff _ _).2 (A.singular_mem_cokernel u)]

@[simp]
theorem kuranishiMap_zero : A.kuranishiMap 0 = 0 := by
  rw [kuranishiMap_apply, ZeroMemClass.coe_zero, singular_zero, map_zero]

/-- A point of the kernel is a zero of the Kuranishi map exactly when it is a zero of the
abstract normal form. -/
theorem kuranishiMap_eq_zero_iff (u : A.linear.ker) : A.kuranishiMap u = 0 ↔ A u = 0 := by
  rw [← ZeroMemClass.coe_eq_zero, coe_kuranishiMap_apply, A.apply_eq_zero_iff,
    and_iff_right u.property]

/-- The zeros of an abstract normal form are the zeros of its Kuranishi map. -/
theorem apply_eq_zero_iff_exists_kuranishiMap_eq_zero (x : E) :
    A x = 0 ↔ ∃ h : x ∈ A.linear.ker, A.kuranishiMap ⟨x, h⟩ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h, h0⟩ ↦ (A.kuranishiMap_eq_zero_iff ⟨x, h⟩).1 h0⟩
  have h : x ∈ A.linear.ker := ((A.apply_eq_zero_iff x).1 h0).1
  exact ⟨h, (A.kuranishiMap_eq_zero_iff ⟨x, h⟩).2 h0⟩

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

/-! ### Banach spaces -/

variable [CompleteSpace E] [CompleteSpace F]

/-- On Banach spaces, the linear part of an abstract normal form has a generalized inverse: its
kernel and range are closed complemented, by the complements `A.coimage` and `A.cokernel`
([Diez–Rudolph, Corollary 2.6]). -/
theorem hasGeneralizedInverse_linear : A.linear.HasGeneralizedInverse :=
  ContinuousLinearMap.hasGeneralizedInverse_iff_closedComplemented.2
    ⟨A.isTopCompl_ker_coimage.closedComplemented,
      A.isTopCompl_cokernel_range.symm.closedComplemented⟩

/-! ### Immersion and submersion forms -/

/-- The *immersion equivalence* of an abstract normal form with injective linear part: the
continuous linear equivalence `(u, q) ↦ A.linear u + q` from `E × A.cokernel` onto `F`
(`TauCeti.AbstractNormalForm.immersionEquiv_apply`). It is Mathlib's
`ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl`. -/
def immersionEquiv (h : A.linear.ker = ⊥) : (E × A.cokernel) ≃L[𝕜] F :=
  A.linear.coprodSubtypeLEquivOfIsCompl A.isTopCompl_cokernel_range.isCompl.symm h

@[simp]
theorem immersionEquiv_apply (h : A.linear.ker = ⊥) (p : E × A.cokernel) :
    A.immersionEquiv h p = A.linear p.1 + p.2 := by
  rw [immersionEquiv, ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl,
    ContinuousLinearEquiv.coeFn_ofBijective, ContinuousLinearMap.coprod_apply,
    Submodule.subtypeL_apply]

/-- An abstract normal form with injective linear part is `x ↦ (x, 0)` followed by its immersion
equivalence. This holds on every set `s`, not only on the source, because the singular part
vanishes identically; `Set.eqOn_univ` turns the case `s = univ` into an equality of functions. -/
theorem eqOn_immersionEquiv (h : A.linear.ker = ⊥) (s : Set E) :
    EqOn A (A.immersionEquiv h ∘ (·, 0)) s := fun x _ ↦ by
  simp [apply_def, A.singular_eq_zero_of_ker_eq_bot h]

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
      (A.linear u, A.linear.ker.projectionOntoL A.coimage A.isTopCompl_ker_coimage u) := by
  rw [submersionEquiv, ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply]

/-- An abstract normal form with trivial cokernel is its submersion equivalence followed by the
first projection. This holds on every set `s`, not only on the source, because the singular part
vanishes identically; `Set.eqOn_univ` turns the case `s = univ` into an equality of functions. -/
theorem eqOn_submersionEquiv (h : A.cokernel = ⊥) (s : Set E) :
    EqOn A (Prod.fst ∘ A.submersionEquiv h) s := fun x _ ↦ by
  simp [apply_def, A.singular_eq_zero_of_cokernel_eq_bot h]

end AbstractNormalForm

end TauCeti
