/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Nef
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Divisors of fiber type and of canonical type on a surface

Let `X` be an integral projective scheme of dimension two over a field `k` with factorial local
rings, such as a smooth projective surface. A Weil divisor `D = Σᵢ nᵢ Cᵢ` on `X` is **of fiber
type** (`Chow.IsFiberType`) when it is effective, its support `⋃ᵢ Cᵢ` is connected (in particular
`D ≠ 0`), and it meets each of its components trivially, `D · Cᵢ = 0`. When `X` is smooth of
dimension two, `D` is **of canonical type** (`Chow.IsCanonicalType`) when moreover the canonical
class `K_X`, the class of the sheaf of top differential forms, meets each component trivially,
`K_X · Cᵢ = 0`. The fibers of a relatively minimal genus-one fibration are the motivating
examples of divisors of canonical type.

The multiplicity of a divisor of fiber type is the gcd `m` of its coefficients, the content
`WeilDivisor.content D`; its indecomposable divisor `D_ind = Σᵢ (nᵢ / m) Cᵢ` is the primitive part
`WeilDivisor.primPart D`, and its reduced divisor `D_red = Σᵢ Cᵢ` is
`WeilDivisor.ofFinset D.support`. We show:

* the conditions are stable under positive integral multiples and pass to the indecomposable
  divisor, which has content one and satisfies `m • D_ind = D`, and conversely;
* a divisor of fiber type has square zero and nef class, and an effective divisor with connected
  support is of fiber type exactly when its class is nef of square zero;
* on the divisors supported on a divisor `D` of fiber type, the intersection form is negative
  semidefinite and its kernel consists of the integer multiples of `D_ind`: this is Zariski's lemma
  for the fiber `D`;
* a divisor whose components have a negative definite intersection matrix, such as the
  exceptional divisor of a resolution, is not of fiber type.

## References

* M. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §3:
  divisors of fiber type and of canonical type, their multiplicity and indecomposable divisor.
* W. Barth, K. Hulek, C. Peters, A. Van de Ven, *Compact Complex Surfaces*, Lemma III.8.2
  (Zariski's lemma).
* The characterization through nef classes of square zero builds on the nef-boundary
  comparison adapted from
  [QPainleve's Chow/Nef/Boundary.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Nef/Boundary.lean)
  (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped Matrix

universe u

namespace TauCeti.AlgebraicGeometry.Chow

open Scheme.CartierDivisor (toMul_weilToLineBundleClassHom_zsmul)

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- A Weil divisor `D = Σᵢ nᵢ Cᵢ` on a surface `X` is **of fiber type** when `X` has dimension two,
`D` is effective, the union of its components `Cᵢ` is connected, and it meets each of its
components trivially, `D · Cᵢ = 0`. The connectedness forces `D ≠ 0`
(`Chow.IsFiberType.ne_zero`). -/
structure IsFiberType (D : SchemeWeilDivisor X) : Prop where
  /-- A divisor of fiber type lives on a surface. -/
  topologicalKrullDim_eq : topologicalKrullDim X = 2
  /-- A divisor of fiber type is effective. -/
  nonneg : 0 ≤ D
  /-- The union of the components of a divisor of fiber type is connected. -/
  isConnected : _root_.IsConnected (⋃ η : D.support, closure {((η : CodimensionOnePoint X) : X)})
  /-- A divisor of fiber type meets each of its components trivially. -/
  classIntersectionNumber_eq_zero : ∀ η ∈ D.support,
    classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = 0

/-- On a smooth surface, a divisor `D = Σᵢ nᵢ Cᵢ` is **of canonical type** when it is of fiber type
and the canonical class `K_X`, the class of the sheaf of top differential forms, meets each of its
components trivially, `K_X · Cᵢ = 0`. -/
structure IsCanonicalType [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    (D : SchemeWeilDivisor X) : Prop extends IsFiberType k D where
  /-- The canonical class meets each component of a divisor of canonical type trivially. -/
  classIntersectionNumber_canonicalBundle_eq_zero : ∀ η ∈ D.support,
    classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.mk (X.canonicalBundle k 2)) = 0

namespace IsFiberType

variable {k} {D : SchemeWeilDivisor X} (hD : IsFiberType k D)
include hD

omit [X.IsProjectiveOver k] in
/-- A divisor of fiber type is nonzero. -/
theorem ne_zero : D ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := hD.isConnected.nonempty
  obtain ⟨⟨η, hη⟩, -⟩ := Set.mem_iUnion.mp hx
  simp at hη

/-- The class of a divisor of fiber type is orthogonal to its boundary lattice `Σᵢ ℤ[Cᵢ]`. -/
theorem mem_orthogonal_boundaryLattice :
    Scheme.CartierDivisor.weilToLineBundleClassHom X D ∈
      (classIntersectionForm k hD.topologicalKrullDim_eq.le).orthogonal (boundaryLattice D) :=
  (mem_orthogonal_boundaryLattice_iff k _).mpr hD.classIntersectionNumber_eq_zero

/-- A divisor of fiber type has square zero. -/
theorem classIntersectionNumber_self_eq_zero :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = 0 :=
  classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero k _
    hD.mem_orthogonal_boundaryLattice

/-- The class of a divisor of fiber type on a surface is nef. -/
theorem isNef :
    LineBundleClass.IsNef k (X ↘ Spec (.of k))
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul :=
  (isNef_weilToLineBundleClassHom_iff k hD.topologicalKrullDim_eq hD.nonneg).mpr fun η hη ↦
    (hD.classIntersectionNumber_eq_zero η hη).ge

/-- A positive integral multiple of a divisor of fiber type is of fiber type. -/
theorem zsmul {n : ℤ} (hn : 0 < n) : IsFiberType k (n • D) where
  topologicalKrullDim_eq := hD.topologicalKrullDim_eq
  nonneg η := by simpa using mul_nonneg hn.le (hD.nonneg η)
  isConnected := by
    rw [Finsupp.support_smul_eq hn.ne']
    exact hD.isConnected
  classIntersectionNumber_eq_zero η hη := by
    rw [Finsupp.support_smul_eq hn.ne'] at hη
    rw [toMul_weilToLineBundleClassHom_zsmul,
      classIntersectionNumber_zpow_right k hD.topologicalKrullDim_eq.le,
      hD.classIntersectionNumber_eq_zero η hη, mul_zero]

/-- The **indecomposable divisor** `D_ind = Σᵢ (nᵢ / m) Cᵢ` of a divisor of fiber type, its
primitive part, is of fiber type. -/
theorem primPart : IsFiberType k D.primPart where
  topologicalKrullDim_eq := hD.topologicalKrullDim_eq
  nonneg := WeilDivisor.primPart_nonneg hD.nonneg
  isConnected := by
    rw [WeilDivisor.support_primPart]
    exact hD.isConnected
  classIntersectionNumber_eq_zero η hη := by
    rw [WeilDivisor.support_primPart] at hη
    have h := hD.classIntersectionNumber_eq_zero η hη
    rw [← WeilDivisor.content_smul_primPart D, toMul_weilToLineBundleClassHom_zsmul,
      classIntersectionNumber_zpow_right k hD.topologicalKrullDim_eq.le] at h
    exact (mul_eq_zero.mp h).resolve_left (WeilDivisor.content_pos hD.ne_zero).ne'

/-- **Zariski's lemma for a divisor of fiber type.** If `D` is of fiber type, the intersection form
is negative semidefinite on the divisors supported on `D`: every Weil divisor `E` whose
components are among those of `D` has `E · E ≤ 0`. -/
theorem classIntersectionNumber_self_nonpos {E : SchemeWeilDivisor X} (hE : E.support ⊆ D.support) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul ≤ 0 := by
  simpa using classIntersectionForm_self_nonpos_of_mem_boundaryLattice k
    hD.topologicalKrullDim_eq.le hD.nonneg hD.mem_orthogonal_boundaryLattice
    ((boundaryLattice_le_iff.mpr fun η hη ↦ ofMul_primeDivisorClass_mem_boundaryLattice
      (hE hη)) (weilToLineBundleClassHom_mem_boundaryLattice E))

/-- **Zariski's lemma for a divisor of fiber type, equality case.** If `D` is of fiber type, a Weil
divisor `E` whose components are among those of `D` has `E · E = 0` exactly when it is an integer
multiple of the indecomposable divisor `D_ind`, the primitive part of `D`. -/
theorem classIntersectionNumber_self_eq_zero_iff {E : SchemeWeilDivisor X}
    (hE : E.support ⊆ D.support) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul
        (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul = 0 ↔
      ∃ t : ℤ, E = t • D.primPart := by
  have hdim := hD.topologicalKrullDim_eq.le
  have hconn : _root_.IsPreconnected (⋃ η ∈ D.support, closure {(η : X)}) := by
    simpa only [Set.iUnion_subtype] using hD.isConnected.isPreconnected
  rw [← classIntersectionForm_apply k hdim,
    LineBundleClass.weilToLineBundleClassHom_eq_sum_of_support_subset hE,
    classIntersectionForm_sum_self_eq_zero_iff k hdim hD.nonneg hD.mem_orthogonal_boundaryLattice
      ((isPreconnected_biUnion_closure_iff_reflTransGen k hdim).mp hconn),
    WeilDivisor.forall_mul_eq_iff_mem_span_primPart hD.ne_zero, Submodule.mem_span_singleton]
  -- Off the support of `D` the coefficients of `E` and of `D_ind` both vanish.
  refine exists_congr fun t ↦
    ⟨fun h ↦ Finsupp.ext fun x ↦ ?_, fun h ↦ funext fun x ↦ by simp [h]⟩
  by_cases hx : x ∈ D.support
  · exact (congrFun h ⟨x, hx⟩).symm
  · simp [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp fun h ↦ hx (hE h)]

end IsFiberType

/-- A positive integral multiple `n • D` of a Weil divisor is of fiber type exactly when `D` is. -/
theorem isFiberType_zsmul_iff {D : SchemeWeilDivisor X} {n : ℤ} (hn : 0 < n) :
    IsFiberType k (n • D) ↔ IsFiberType k D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.zsmul hn⟩
  have hD : D ≠ 0 := fun hD ↦ h.ne_zero (by rw [hD, smul_zero])
  have h' := h.primPart
  rw [WeilDivisor.primPart_zsmul hn] at h'
  simpa using h'.zsmul (WeilDivisor.content_pos hD)

/-- The primitive part of a Weil divisor is of fiber type exactly when the divisor is. -/
theorem isFiberType_primPart_iff {D : SchemeWeilDivisor X} :
    IsFiberType k D.primPart ↔ IsFiberType k D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.primPart⟩
  have hD : D ≠ 0 := fun hD ↦ h.ne_zero (by rw [hD, WeilDivisor.primPart_zero])
  simpa using h.zsmul (WeilDivisor.content_pos hD)

/-- **Divisors of fiber type are the nef divisors of square zero.** On an integral projective
scheme of dimension two over `k` with factorial local rings, an effective Weil divisor `D` with
connected support is of fiber type exactly when its class is nef of square zero. -/
theorem isFiberType_iff_nonneg_and_isConnected_and_isNef_and_self_eq_zero
    (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X} :
    IsFiberType k D ↔ 0 ≤ D ∧
      _root_.IsConnected (⋃ η : D.support, closure {((η : CodimensionOnePoint X) : X)}) ∧
      LineBundleClass.IsNef k (X ↘ Spec (.of k))
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul ∧
      classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = 0 := by
  refine ⟨fun hD ↦ ⟨hD.nonneg, hD.isConnected, hD.isNef, hD.classIntersectionNumber_self_eq_zero⟩,
    fun ⟨hD₀, hconn, hnef, hsq⟩ ↦ ⟨hX, hD₀, hconn, ?_⟩⟩
  exact (mem_orthogonal_boundaryLattice_iff k hX.le).mp
    ((weilToLineBundleClassHom_mem_orthogonal_boundaryLattice_iff_of_isNef k hX hD₀ hnef).mpr hsq)

/-- **Negative definite configurations are not of fiber type.** On an integral projective scheme
over `k` with factorial local rings, a Weil divisor whose components have a negative definite
intersection matrix, such as the exceptional divisor of a resolution of a surface singularity, is
not of fiber type. -/
theorem not_isFiberType_of_negDef {D : SchemeWeilDivisor X}
    (hneg : Matrix.PosDef
      (-primeIntersectionMatrix k (Subtype.val : D.support → CodimensionOnePoint X))) :
    ¬ IsFiberType k D := by
  intro hD
  -- The vector of multiplicities is nonzero and lies in the kernel of the intersection matrix.
  obtain ⟨η, hη⟩ := Finsupp.support_nonempty_iff.mpr hD.ne_zero
  refine Finsupp.mem_support_iff.mp hη (congrFun (hneg.mulVec_injective (a₁ := fun η ↦ D η)
    (a₂ := 0) ?_) ⟨η, hη⟩)
  rw [Matrix.neg_mulVec, Matrix.mulVec_zero, primeIntersectionMatrix_mulVec_eq_zero k
    hD.topologicalKrullDim_eq.le hD.mem_orthogonal_boundaryLattice, neg_zero]

namespace IsCanonicalType

variable {k} [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] {D : SchemeWeilDivisor X}
  (hD : IsCanonicalType k D)
include hD

/-- The canonical class meets a divisor of canonical type trivially, `K_X · D = 0`. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_canonicalBundle_eq_zero :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
      (LineBundleClass.mk (X.canonicalBundle k 2)) = 0 := by
  rw [classIntersectionNumber_weilToLineBundleClassHom_left k hD.topologicalKrullDim_eq.le]
  exact Finset.sum_eq_zero fun η hη ↦ by
    simp [hD.classIntersectionNumber_canonicalBundle_eq_zero η hη]

/-- A positive integral multiple of a divisor of canonical type is of canonical type. -/
theorem zsmul {n : ℤ} (hn : 0 < n) : IsCanonicalType k (n • D) where
  toIsFiberType := hD.toIsFiberType.zsmul hn
  classIntersectionNumber_canonicalBundle_eq_zero η hη :=
    hD.classIntersectionNumber_canonicalBundle_eq_zero η
      (by rwa [Finsupp.support_smul_eq hn.ne'] at hη)

/-- The indecomposable divisor of a divisor of canonical type, its primitive part, is of canonical
type. -/
theorem primPart : IsCanonicalType k D.primPart where
  toIsFiberType := hD.toIsFiberType.primPart
  classIntersectionNumber_canonicalBundle_eq_zero η hη :=
    hD.classIntersectionNumber_canonicalBundle_eq_zero η
      (by rwa [WeilDivisor.support_primPart] at hη)

end IsCanonicalType

section CanonicalType

variable [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

/-- A positive integral multiple `n • D` of a Weil divisor is of canonical type exactly when `D`
is. -/
theorem isCanonicalType_zsmul_iff {D : SchemeWeilDivisor X} {n : ℤ} (hn : 0 < n) :
    IsCanonicalType k (n • D) ↔ IsCanonicalType k D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.zsmul hn⟩
  have hD : D ≠ 0 := fun hD ↦ h.ne_zero (by rw [hD, smul_zero])
  have h' := h.primPart
  rw [WeilDivisor.primPart_zsmul hn] at h'
  simpa using h'.zsmul (WeilDivisor.content_pos hD)

/-- The primitive part of a Weil divisor is of canonical type exactly when the divisor is. -/
theorem isCanonicalType_primPart_iff {D : SchemeWeilDivisor X} :
    IsCanonicalType k D.primPart ↔ IsCanonicalType k D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.primPart⟩
  have hD : D ≠ 0 := fun hD ↦ h.ne_zero (by rw [hD, WeilDivisor.primPart_zero])
  simpa using h.zsmul (WeilDivisor.content_pos hD)

end CanonicalType

end TauCeti.AlgebraicGeometry.Chow
