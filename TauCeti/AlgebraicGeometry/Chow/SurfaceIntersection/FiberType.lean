/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Nef
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Content
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
import TauCeti.Topology.Connected.Basic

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
  divisor, which has content one and satisfies `m • D_ind = D`;
* a divisor of fiber type has square zero and nef class, and an effective divisor with connected
  support is of fiber type exactly when its class is nef of square zero;
* on the divisors supported on a divisor `D` of fiber type, the intersection form is negative
  semidefinite and its kernel consists of the integer multiples of `D_ind`: this is Zariski's lemma
  for the fiber `D`;
* a divisor whose components have a negative definite intersection matrix, such as the
  exceptional divisor of a resolution, is not of fiber type;
* connectedness of the support can be read off the intersection matrix of the components: two
  distinct components meet exactly when they have positive intersection number.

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

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- A Weil divisor `D = Σᵢ nᵢ Cᵢ` on a surface is **of fiber type** when it is effective, the union
of its components `Cᵢ` is connected, and it meets each of its components trivially,
`D · Cᵢ = 0`. The connectedness forces `D ≠ 0` (`Chow.IsFiberType.ne_zero`). -/
structure IsFiberType (D : SchemeWeilDivisor X) : Prop where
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

/-- The class of an integer multiple of a Weil divisor is the corresponding power of its class. -/
private lemma toMul_weilToLineBundleClassHom_zsmul (n : ℤ) (D : SchemeWeilDivisor X) :
    (Scheme.CartierDivisor.weilToLineBundleClassHom X (n • D)).toMul =
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul ^ n := by
  rw [map_zsmul, toMul_zsmul]

/-- The class of a Weil divisor `E` whose components are among those of `D` is the integer
combination `Σᵢ E(Cᵢ) [Cᵢ]` over the components `Cᵢ` of `D`. -/
private lemma weilToLineBundleClassHom_eq_sum_of_support_subset {D E : SchemeWeilDivisor X}
    (hE : E.support ⊆ D.support) :
    Scheme.CartierDivisor.weilToLineBundleClassHom X E =
      ∑ η : D.support, E η • Additive.ofMul (LineBundleClass.primeDivisorClass η.val) := by
  let f := fun η ↦ E η • Additive.ofMul (LineBundleClass.primeDivisorClass η)
  rw [LineBundleClass.weilToLineBundleClassHom_eq_sum, Finset.sum_coe_sort E.support f,
    Finset.sum_coe_sort D.support f]
  exact Finset.sum_subset hE fun η _ hη ↦ by simp [f, Finsupp.notMem_support_iff.mp hη]

/-- **Connected supports.** On an integral projective scheme of dimension at most two over `k`
with factorial local rings, the union of the components `Cᵢ` of a Weil divisor `D` is connected
exactly when `D ≠ 0` and any two components are joined by a chain of components in which
consecutive ones are distinct with positive intersection number, that is in which consecutive
components meet. -/
theorem isConnected_iUnion_closure_iff (hdim : topologicalKrullDim X ≤ 2)
    {D : SchemeWeilDivisor X} :
    _root_.IsConnected (⋃ η : D.support, closure {((η : CodimensionOnePoint X) : X)}) ↔
      D ≠ 0 ∧ ∀ i j : D.support, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧
        0 < primeIntersectionMatrix k (Subtype.val : D.support → CodimensionOnePoint X) i j)
          i j := by
  let s : D.support → Set X := fun η ↦ closure {((η : CodimensionOnePoint X) : X)}
  -- Distinct components meet exactly when their intersection number is positive.
  have hpos {i j : D.support} (hij : i ≠ j) :
      0 < primeIntersectionMatrix k (Subtype.val : D.support → CodimensionOnePoint X) i j ↔
        (s i ∩ s j).Nonempty := by
    rw [primeIntersectionMatrix_apply]
    exact classIntersectionNumber_primeDivisorClass_pos_iff k hdim (Subtype.val_injective.ne hij)
  have hne (i : D.support) : (s i).Nonempty := ⟨_, subset_closure rfl⟩
  constructor
  · rintro hconn
    refine ⟨fun hD ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hconn.nonempty
      obtain ⟨⟨η, hη⟩, -⟩ := Set.mem_iUnion.mp hx
      simp [hD] at hη
    · have h := (IsPreconnected.transGen_of_iUnion_of_isClosed (locallyFinite_of_finite s)
        hconn.isPreconnected (fun _ ↦ isClosed_closure) i j (hne i) (hne j)).to_reflTransGen
      induction h with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        by_cases h : a = b
        · exact h ▸ ih
        · exact ih.tail ⟨h, (hpos h).mpr hab⟩
  · rintro ⟨hD, hchain⟩
    have : Nonempty D.support := (Finsupp.support_nonempty_iff.mpr hD).to_subtype
    refine IsConnected.iUnion_of_reflTransGen (fun _ ↦ isConnected_singleton.closure)
      fun i j ↦ (hchain i j).lift id fun a b hab ↦ (hpos hab.1).mp hab.2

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
theorem mem_orthogonal_boundaryLattice (hdim : topologicalKrullDim X ≤ 2) :
    Scheme.CartierDivisor.weilToLineBundleClassHom X D ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice D) :=
  (mem_orthogonal_boundaryLattice_iff k hdim).mpr hD.classIntersectionNumber_eq_zero

/-- A divisor of fiber type has square zero. -/
theorem classIntersectionNumber_self_eq_zero (hdim : topologicalKrullDim X ≤ 2) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = 0 :=
  classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero k hdim
    (hD.mem_orthogonal_boundaryLattice hdim)

/-- The class of a divisor of fiber type on a surface is nef. -/
theorem isNef (hX : topologicalKrullDim X = 2) :
    LineBundleClass.IsNef k (X ↘ Spec (.of k))
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul :=
  (isNef_weilToLineBundleClassHom_iff k hX hD.nonneg).mpr fun η hη ↦
    (hD.classIntersectionNumber_eq_zero η hη).ge

/-- A positive integral multiple of a divisor of fiber type is of fiber type. -/
theorem zsmul (hdim : topologicalKrullDim X ≤ 2) {n : ℤ} (hn : 0 < n) :
    IsFiberType k (n • D) where
  nonneg η := by simpa using mul_nonneg hn.le (hD.nonneg η)
  isConnected := by
    rw [Finsupp.support_smul_eq hn.ne']
    exact hD.isConnected
  classIntersectionNumber_eq_zero η hη := by
    rw [Finsupp.support_smul_eq hn.ne'] at hη
    rw [toMul_weilToLineBundleClassHom_zsmul, classIntersectionNumber_zpow_right k hdim,
      hD.classIntersectionNumber_eq_zero η hη, mul_zero]

/-- The **indecomposable divisor** `D_ind = Σᵢ (nᵢ / m) Cᵢ` of a divisor of fiber type, its
primitive part, is of fiber type. -/
theorem primPart (hdim : topologicalKrullDim X ≤ 2) : IsFiberType k D.primPart where
  nonneg := WeilDivisor.primPart_nonneg hD.nonneg
  isConnected := by
    rw [WeilDivisor.support_primPart hD.ne_zero]
    exact hD.isConnected
  classIntersectionNumber_eq_zero η hη := by
    rw [WeilDivisor.support_primPart hD.ne_zero] at hη
    have h := hD.classIntersectionNumber_eq_zero η hη
    rw [← WeilDivisor.content_smul_primPart D, toMul_weilToLineBundleClassHom_zsmul,
      classIntersectionNumber_zpow_right k hdim] at h
    exact (mul_eq_zero.mp h).resolve_left (WeilDivisor.content_pos hD.ne_zero).ne'

/-- **Zariski's lemma for a divisor of fiber type.** If `D` is of fiber type, the intersection form
is negative semidefinite on the divisors supported on `D`: every Weil divisor `E` whose
components are among those of `D` has `E · E ≤ 0`. -/
theorem classIntersectionNumber_self_nonpos (hdim : topologicalKrullDim X ≤ 2)
    {E : SchemeWeilDivisor X} (hE : E.support ⊆ D.support) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul ≤ 0 := by
  simpa using classIntersectionForm_self_nonpos_of_mem_boundaryLattice k hdim hD.nonneg
    (hD.mem_orthogonal_boundaryLattice hdim)
    ((boundaryLattice_le_iff.mpr fun η hη ↦ ofMul_primeDivisorClass_mem_boundaryLattice
      (hE hη)) (weilToLineBundleClassHom_mem_boundaryLattice E))

/-- **Zariski's lemma for a divisor of fiber type, equality case.** If `D` is of fiber type, a Weil
divisor `E` whose components are among those of `D` has `E · E = 0` exactly when it is an integer
multiple of the indecomposable divisor `D_ind`, the primitive part of `D`. -/
theorem classIntersectionNumber_self_eq_zero_iff (hdim : topologicalKrullDim X ≤ 2)
    {E : SchemeWeilDivisor X} (hE : E.support ⊆ D.support) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul
        (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul = 0 ↔
      ∃ t : ℤ, E = t • D.primPart := by
  rw [← classIntersectionForm_apply k hdim, weilToLineBundleClassHom_eq_sum_of_support_subset hE,
    classIntersectionForm_sum_self_eq_zero_iff k hdim hD.nonneg
      (hD.mem_orthogonal_boundaryLattice hdim)
      ((isConnected_iUnion_closure_iff k hdim).mp hD.isConnected).2]
  constructor
  · -- Off the support of `D` both coefficients vanish, so the proportionality holds everywhere.
    intro h
    refine WeilDivisor.exists_eq_zsmul_primPart hD.ne_zero fun x y ↦ ?_
    by_cases hx : x ∈ D.support
    · by_cases hy : y ∈ D.support
      · exact h ⟨x, hx⟩ ⟨y, hy⟩
      · simp [Finsupp.notMem_support_iff.mp hy,
          Finsupp.notMem_support_iff.mp fun h ↦ hy (hE h)]
    · simp [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp fun h ↦ hx (hE h)]
  · rintro ⟨t, rfl⟩ i j
    have hDc (z : CodimensionOnePoint X) : D z = D.content * D.primPart z := by
      rw [← smul_eq_mul, ← Finsupp.smul_apply, WeilDivisor.content_smul_primPart]
    rw [hDc i, hDc j, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

end IsFiberType

/-- **Divisors of fiber type are the nef divisors of square zero.** On an integral projective
scheme of dimension two over `k` with factorial local rings, an effective Weil divisor `D` with
connected support is of fiber type exactly when its class is nef of square zero. -/
theorem isFiberType_iff_isNef (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X} :
    IsFiberType k D ↔ 0 ≤ D ∧
      _root_.IsConnected (⋃ η : D.support, closure {((η : CodimensionOnePoint X) : X)}) ∧
      LineBundleClass.IsNef k (X ↘ Spec (.of k))
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul ∧
      classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = 0 := by
  refine ⟨fun hD ↦ ⟨hD.nonneg, hD.isConnected, hD.isNef hX,
    hD.classIntersectionNumber_self_eq_zero hX.le⟩, fun ⟨hD₀, hconn, hnef, hsq⟩ ↦ ⟨hD₀, hconn, ?_⟩⟩
  exact (mem_orthogonal_boundaryLattice_iff k hX.le).mp
    ((weilToLineBundleClassHom_mem_orthogonal_boundaryLattice_iff_of_isNef k hX hD₀ hnef).mpr hsq)

/-- **Negative definite configurations are not of fiber type.** On an integral projective scheme of
dimension at most two over `k` with factorial local rings, a Weil divisor whose components have a
negative definite intersection matrix, such as the exceptional divisor of a resolution of a
surface singularity, is not of fiber type. -/
theorem not_isFiberType_of_negDef (hdim : topologicalKrullDim X ≤ 2) {D : SchemeWeilDivisor X}
    (hneg : ∀ c : D.support → ℤ, c ≠ 0 →
      c ⬝ᵥ primeIntersectionMatrix k (Subtype.val : D.support → CodimensionOnePoint X) *ᵥ c < 0) :
    ¬ IsFiberType k D := by
  intro hD
  -- The vector of multiplicities is nonzero and lies in the kernel of the intersection matrix.
  have hc : (fun η : D.support ↦ D η) ≠ 0 := by
    obtain ⟨η, hη⟩ := Finsupp.support_nonempty_iff.mpr hD.ne_zero
    exact fun h ↦ Finsupp.mem_support_iff.mp hη (congr_fun h ⟨η, hη⟩)
  have h := hneg _ hc
  rw [primeIntersectionMatrix_mulVec_eq_zero k hdim (hD.mem_orthogonal_boundaryLattice hdim),
    dotProduct_zero] at h
  exact h.false

namespace IsCanonicalType

variable {k} [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] {D : SchemeWeilDivisor X}
  (hD : IsCanonicalType k D)
include hD

/-- The canonical class meets a divisor of canonical type trivially, `K_X · D = 0`. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_canonicalBundle_eq_zero :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
      (LineBundleClass.mk (X.canonicalBundle k 2)) = 0 := by
  rw [classIntersectionNumber_weilToLineBundleClassHom_left k
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)).le]
  exact Finset.sum_eq_zero fun η hη ↦ by
    simp [hD.classIntersectionNumber_canonicalBundle_eq_zero η hη]

/-- A positive integral multiple of a divisor of canonical type is of canonical type. -/
theorem zsmul {n : ℤ} (hn : 0 < n) : IsCanonicalType k (n • D) where
  toIsFiberType := hD.toIsFiberType.zsmul
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)).le hn
  classIntersectionNumber_canonicalBundle_eq_zero η hη :=
    hD.classIntersectionNumber_canonicalBundle_eq_zero η
      (by rwa [Finsupp.support_smul_eq hn.ne'] at hη)

/-- The indecomposable divisor of a divisor of canonical type, its primitive part, is of canonical
type. -/
theorem primPart : IsCanonicalType k D.primPart where
  toIsFiberType := hD.toIsFiberType.primPart
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)).le
  classIntersectionNumber_canonicalBundle_eq_zero η hη :=
    hD.classIntersectionNumber_canonicalBundle_eq_zero η
      (by rwa [WeilDivisor.support_primPart hD.ne_zero] at hη)

end IsCanonicalType

end TauCeti.AlgebraicGeometry.Chow
