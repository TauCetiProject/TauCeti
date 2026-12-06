/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Ample
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.LinearAlgebra.Matrix.NegSemidef
import TauCeti.LinearAlgebra.Span.Primitive
import TauCeti.Topology.Connected.Basic

/-!
# The boundary lattice of a divisor on a surface

Let `S` be an integral projective scheme of dimension at most two over a field `k` with factorial
local rings, such as a smooth projective surface, and let `Y = Σᵢ mᵢ Dᵢ` be a Weil divisor on `S`
with prime components `Dᵢ`. This file studies the sublattices of the Picard group that the
surface intersection pairing attaches to `Y`, as they appear in the theory of rational surfaces
with an anticanonical boundary (Okamoto–Painlevé pairs, where `Y` is an effective anticanonical
divisor and `δ = [Y] = -K_S`).

* The **boundary lattice** `R_∂ = Σᵢ ℤ[Dᵢ] ⊆ Pic(S)`, spanned by the classes of the components
  of `Y`. It contains the class `δ = [Y]` of `Y`.
* Its **orthogonal complement** `R_∂^⊥ = {x ∈ Pic(S) : x · [Dᵢ] = 0 for every i}` for the
  intersection form, Mathlib's `LinearMap.BilinForm.orthogonal`.
* The **intersection matrix** `(Dᵢ · Dⱼ)` of an indexed family of prime divisors, which is
  symmetric with nonnegative off-diagonal entries; for the components of `Y` it computes the
  intersection form on `R_∂`.

When `Y` meets each of its components trivially, `Y · Dᵢ = 0`, that is when `δ ∈ R_∂^⊥`, the class
`δ` lies in `R_∂ ∩ R_∂^⊥`, so `δ · δ = 0`. If moreover `Y` is effective, the intersection form is
negative semidefinite on `R_∂`: the vector of multiplicities `(mᵢ)` is a positive vector in the
kernel of the intersection matrix, whose off-diagonal entries are nonnegative. This is Zariski's
lemma for the components of `Y`. When the support of `Y` is moreover connected, as for the
anticanonical boundary of an Okamoto–Painlevé pair, the kernel consists of the integer vectors
proportional to the multiplicity vector, that is of the multiples of the primitive vector
`(mᵢ / g)` for `g` the greatest common divisor of the multiplicities. Hence the radical
`R_∂ ∩ R_∂^⊥` of the intersection form on `R_∂` is cyclic, spanned by the class
`δ / g = Σᵢ (mᵢ / g) Dᵢ`, and by `δ` when the multiplicities are coprime. On a projective surface
the classes of the components moreover form a basis of `R_∂`, so that the radical has rank one
when `Y` is nonzero.

## Main declarations

* `Chow.primeIntersectionMatrix k p`: the matrix `(Dᵢ · Dⱼ)` of a family `p` of prime divisors,
  symmetric (`Chow.primeIntersectionMatrix_isSymm`), with nonnegative off-diagonal entries for an
  injective family (`Chow.primeIntersectionMatrix_nonneg_of_ne`), and computing the intersection
  form on integer combinations of the `Dᵢ` (`Chow.dotProduct_mulVec_primeIntersectionMatrix`).
* `Chow.boundaryLattice Y`: the span of the classes of the components of `Y`, containing the class
  of `Y` (`Chow.weilToLineBundleClassHom_mem_boundaryLattice`).
* `Chow.boundaryLattice_pullback`: restriction along an open immersion maps the boundary lattice
  onto that of the restricted divisor.
* `Chow.mem_orthogonal_boundaryLattice_iff`: membership in `R_∂^⊥` is orthogonality to every
  component of `Y`.
* `Chow.classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero`: `δ · δ = 0` when
  `δ ∈ R_∂^⊥`.
* `Chow.classIntersectionForm_self_nonpos_of_mem_boundaryLattice`: Zariski's lemma, the
  intersection form is negative semidefinite on `R_∂` when `Y` is effective and `δ ∈ R_∂^⊥`.
* `Chow.classIntersectionNumber_primeDivisorClass_self_eq_zero_iff_of_mem_support`: in that
  situation a component of `Y` has square zero exactly when it meets every other component
  trivially.
* `Chow.isPreconnected_biUnion_closure_iff_reflTransGen`: the support of `Y` is connected exactly
  when the graph of positive intersections between its components is.
* `Chow.primeIntersectionMatrix_mulVec_eq_zero_iff` and
  `Chow.sum_mem_orthogonal_boundaryLattice_iff`: for a connected effective `Y` with `δ ∈ R_∂^⊥`,
  the kernel of the intersection matrix, and the integral relations `Σᵢ cᵢ Dᵢ ∈ R_∂^⊥`, are the
  vectors proportional to the multiplicities of `Y`.
* `Chow.classIntersectionForm_self_eq_zero_iff_mem_orthogonal`: the isotropic vectors of `R_∂` are
  then those of its radical `R_∂ ∩ R_∂^⊥`.
* `Chow.boundaryLattice_inf_orthogonal_eq_span` and
  `Chow.boundaryLattice_inf_orthogonal_eq_span_weilToLineBundleClassHom`: the radical
  `R_∂ ∩ R_∂^⊥` is spanned by the primitive class `δ / g`, for `g` the greatest common divisor of
  the multiplicities, and so by `δ` when they are coprime.
* `Chow.linearIndependent_primeDivisorClass` and `Chow.finrank_boundaryLattice`: on a projective
  surface the classes of the components of such a `Y` are linearly independent, so `R_∂` is free
  on them.

## References

* H. Sakai, *Rational surfaces associated with affine root systems and geometry of the Painlevé
  equations*, Comm. Math. Phys. 220 (2001), §2.
* M.-H. Saito, T. Takebe, H. Terajima, *Deformation of Okamoto–Painlevé pairs and Painlevé
  equations*, J. Algebraic Geom. 11 (2002), Definition 1.1 and Proposition 1.2.
* W. Barth, K. Hulek, C. Peters, A. Van de Ven, *Compact Complex Surfaces*, Lemma III.8.2
  (Zariski's lemma).
* The boundary lattice, its orthogonal complement, and the intersection matrix are adapted from
  [QPainleve's surface intersection theory](https://github.com/q-painleve-lean/QPainleve/blob/4699729cb2fef744c02c7a4af1414badd4ad43cb/QPainleve/AlgebraicGeometry/Chow/SurfaceIntersection.lean).
  The multiplicity-vector kernel argument for Zariski's lemma follows
  [QPainleve's boundary multiplicity results](https://github.com/q-painleve-lean/QPainleve/blob/4699729cb2fef744c02c7a4af1414badd4ad43cb/QPainleve/AlgebraicGeometry/Chow/BoundaryMultiplicity.lean)
  (Apache-2.0).
  The passage from a connected support to a connected intersection graph and the description of
  the kernel of the intersection matrix by the multiplicities are adapted from
  `intersection_connected` and `ker_primeIntersectionMatrix_eq_span_of_nef_square_zero` in
  [the same QPainleve file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/BoundaryMultiplicity.lean)
  (Apache-2.0).
* [The Stacks Project, Lemma 55.2.3, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X).
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped Matrix

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section Matrix

variable [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {ι : Type*} (p : ι → CodimensionOnePoint X)

/-- The **intersection matrix** `(Dᵢ · Dⱼ)` of an indexed family of prime divisors
`Dᵢ = closure {p i}`, for the surface intersection pairing. -/
def primeIntersectionMatrix : Matrix ι ι ℤ :=
  Matrix.of fun i j ↦ classIntersectionNumber k X (LineBundleClass.primeDivisorClass (p i))
    (LineBundleClass.primeDivisorClass (p j))

/-- The entry of the intersection matrix at `(i, j)` is `Dᵢ · Dⱼ`. -/
@[simp]
theorem primeIntersectionMatrix_apply (i j : ι) :
    primeIntersectionMatrix k p i j = classIntersectionNumber k X
      (LineBundleClass.primeDivisorClass (p i)) (LineBundleClass.primeDivisorClass (p j)) :=
  (rfl)

/-- The intersection matrix of a family of prime divisors is symmetric. -/
theorem primeIntersectionMatrix_isSymm : (primeIntersectionMatrix k p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ classIntersectionNumber_comm _ _

end Matrix

section MatrixIntegral

variable [X.IsProjectiveOver k] [IsIntegral X] [IsLocallyNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {ι : Type*} (p : ι → CodimensionOnePoint X)

/-- The off-diagonal entries of the intersection matrix of an injective family of prime divisors
on an integral projective scheme of dimension at most two are nonnegative. -/
theorem primeIntersectionMatrix_nonneg_of_ne (hdim : topologicalKrullDim X ≤ 2)
    (hp : Function.Injective p) {i j : ι} (hij : i ≠ j) :
    0 ≤ primeIntersectionMatrix k p i j :=
  classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim (hp.ne hij)

/-- The intersection matrix computes the intersection form: for integer vectors `x` and `y`,
`xᵀ A y = (Σᵢ xᵢ Dᵢ) · (Σⱼ yⱼ Dⱼ)`. -/
theorem dotProduct_mulVec_primeIntersectionMatrix [Fintype ι] (hdim : topologicalKrullDim X ≤ 2)
    (x y : ι → ℤ) :
    x ⬝ᵥ primeIntersectionMatrix k p *ᵥ y = classIntersectionForm k hdim
      (∑ i, x i • Additive.ofMul (LineBundleClass.primeDivisorClass (p i)))
      (∑ j, y j • Additive.ofMul (LineBundleClass.primeDivisorClass (p j))) := by
  simp only [dotProduct, Matrix.mulVec, primeIntersectionMatrix_apply, map_sum, map_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply, classIntersectionForm_apply, toMul_ofMul,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The intersection matrix applied to an integer vector `c` computes the intersection numbers of
the components with the corresponding combination: `(A c)ᵢ = Dᵢ · (Σⱼ cⱼ Dⱼ)`. -/
theorem primeIntersectionMatrix_mulVec_apply [Fintype ι] (hdim : topologicalKrullDim X ≤ 2)
    (c : ι → ℤ) (i : ι) :
    (primeIntersectionMatrix k p *ᵥ c) i = classIntersectionForm k hdim
      (Additive.ofMul (LineBundleClass.primeDivisorClass (p i)))
      (∑ j, c j • Additive.ofMul (LineBundleClass.primeDivisorClass (p j))) := by
  classical
  have h := dotProduct_mulVec_primeIntersectionMatrix k p hdim (Pi.single i 1) c
  rw [single_dotProduct, one_mul] at h
  simpa only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

end MatrixIntegral

section Boundary

variable [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The **boundary lattice** `R_∂ = Σᵢ ℤ[Dᵢ]` of a Weil divisor `Y = Σᵢ mᵢ Dᵢ`: the sublattice of
the additive Picard group spanned by the classes of the prime components of `Y`. -/
def boundaryLattice (Y : SchemeWeilDivisor X) : Submodule ℤ (Additive (LineBundleClass X)) :=
  Submodule.span ℤ
    (Set.range fun η : Y.support ↦ Additive.ofMul (LineBundleClass.primeDivisorClass η.val))

/-- The class of a component of `Y` lies in the boundary lattice of `Y`. -/
theorem ofMul_primeDivisorClass_mem_boundaryLattice {Y : SchemeWeilDivisor X}
    {η : CodimensionOnePoint X} (hη : η ∈ Y.support) :
    Additive.ofMul (LineBundleClass.primeDivisorClass η) ∈ boundaryLattice Y :=
  Submodule.subset_span ⟨⟨η, hη⟩, rfl⟩

/-- The elements of the boundary lattice are the integer combinations of the classes of the
components. -/
theorem mem_boundaryLattice_iff {Y : SchemeWeilDivisor X} {x : Additive (LineBundleClass X)} :
    x ∈ boundaryLattice Y ↔ ∃ c : Y.support → ℤ,
      ∑ η, c η • Additive.ofMul (LineBundleClass.primeDivisorClass η.val) = x :=
  Submodule.mem_span_range_iff_exists_fun ℤ

/-- The boundary lattice of `Y` lies in a submodule exactly when the classes of all components of
`Y` do. -/
theorem boundaryLattice_le_iff {Y : SchemeWeilDivisor X}
    {N : Submodule ℤ (Additive (LineBundleClass X))} :
    boundaryLattice Y ≤ N ↔
      ∀ η ∈ Y.support, Additive.ofMul (LineBundleClass.primeDivisorClass η) ∈ N := by
  rw [boundaryLattice, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h η hη ↦ h ⟨η, hη⟩, fun h η ↦ h η.val η.property⟩

variable {U : Scheme.{u}} [IsLocallyNoetherian U] [∀ x : U, IsDomain (U.presheaf.stalk x)]
  [∀ x : U, UniqueFactorizationMonoid (U.presheaf.stalk x)] (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction along an open immersion `j : U ⟶ X` maps the boundary lattice of a Weil divisor
`Y` on `X` onto the boundary lattice of the restriction of `Y` to `U`: the classes of the
components of `Y` meeting `U` restrict to the classes of the components of the restriction, and
those of the other components restrict to zero. -/
theorem boundaryLattice_pullback (Y : SchemeWeilDivisor X) :
    boundaryLattice
        (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j) Y) =
      (boundaryLattice Y).map (LineBundleClass.pullbackHom j).toAdditive.toIntLinearMap := by
  refine le_antisymm (boundaryLattice_le_iff.mpr fun y hy ↦ ?_)
    (Submodule.map_le_iff_le_comap.mpr (boundaryLattice_le_iff.mpr fun η hη ↦ ?_))
  · rw [WeilDivisor.mem_support_pullback] at hy
    refine ⟨_, ofMul_primeDivisorClass_mem_boundaryLattice hy, ?_⟩
    simp
  · simp only [Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, LineBundleClass.pullbackHom_apply]
    by_cases hη' : η ∈ Set.range (CodimensionOnePoint.mapOfIsOpenImmersion j)
    · obtain ⟨y, rfl⟩ := hη'
      rw [LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion]
      exact ofMul_primeDivisorClass_mem_boundaryLattice
        ((WeilDivisor.mem_support_pullback _).mpr hη)
    · rw [LineBundleClass.pullback_primeDivisorClass_eq_one_of_notMem_range j
        (mt (CodimensionOnePoint.mem_range_mapOfIsOpenImmersion j).mpr hη'), ofMul_one]
      exact zero_mem _

end Boundary

section BoundaryIntegral

variable [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The class `δ = [Y]` of a Weil divisor lies in its boundary lattice. -/
theorem weilToLineBundleClassHom_mem_boundaryLattice (Y : SchemeWeilDivisor X) :
    Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈ boundaryLattice Y :=
  mem_boundaryLattice_iff.mpr
    ⟨fun η ↦ Y η, (LineBundleClass.weilToLineBundleClassHom_eq_sum Y).symm⟩

variable [X.IsProjectiveOver k]

/-- Membership in the orthogonal complement `R_∂^⊥` of the boundary lattice is orthogonality to
the class of every component of `Y`. -/
theorem mem_orthogonal_boundaryLattice_iff (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} {x : Additive (LineBundleClass X)} :
    x ∈ (classIntersectionForm k hdim).orthogonal (boundaryLattice Y) ↔
      ∀ η ∈ Y.support,
        classIntersectionNumber k X (LineBundleClass.primeDivisorClass η) x.toMul = 0 := by
  constructor
  · intro hx η hη
    simpa using hx _ (ofMul_primeDivisorClass_mem_boundaryLattice hη)
  · intro hx
    have hle : boundaryLattice Y ≤ ((classIntersectionForm k hdim).flip x).ker :=
      boundaryLattice_le_iff.mpr fun η hη ↦ by simpa using hx η hη
    exact fun n hn ↦ by simpa using hle hn

/-- If a Weil divisor `Y` meets each of its components trivially, `Y · Dᵢ = 0`, that is if its
class `δ` lies in `R_∂^⊥`, then `δ · δ = 0`, since also `δ ∈ R_∂`. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero
    (hdim : topologicalKrullDim X ≤ 2) {Y : SchemeWeilDivisor X}
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y)) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X Y).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X Y).toMul = 0 := by
  simpa using hY _ (weilToLineBundleClassHom_mem_boundaryLattice Y)

/-- If a Weil divisor `Y = Σᵢ mᵢ Dᵢ` meets each of its components trivially, `Y · Dᵢ = 0`, that is
if its class lies in `R_∂^⊥`, then its vector of multiplicities `(mᵢ)` lies in the kernel of the
intersection matrix `(Dᵢ · Dⱼ)` of its components. -/
theorem primeIntersectionMatrix_mulVec_eq_zero (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X}
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y)) :
    primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) *ᵥ
      (fun η : Y.support ↦ Y η) = 0 := by
  ext i
  rw [primeIntersectionMatrix_mulVec_apply k _ hdim,
    ← LineBundleClass.weilToLineBundleClassHom_eq_sum, classIntersectionForm_apply, toMul_ofMul]
  exact (mem_orthogonal_boundaryLattice_iff k hdim).mp hY i.val i.property

/-- The kernel condition of `primeIntersectionMatrix_mulVec_eq_zero`, on the left. -/
private theorem vecMul_primeIntersectionMatrix_eq_zero (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X}
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y)) :
    (fun η : Y.support ↦ Y η) ᵥ*
      primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) = 0 := by
  rw [← (primeIntersectionMatrix_isSymm k _).eq, Matrix.vecMul_transpose,
    primeIntersectionMatrix_mulVec_eq_zero k hdim hY]

/-- **Zariski's lemma for the boundary.** Let `Y = Σᵢ mᵢ Dᵢ` be an effective Weil divisor on an
integral projective scheme of dimension at most two with factorial local rings, and suppose that
`Y` meets each of its components trivially, `Y · Dᵢ = 0`, that is that its class lies in
`R_∂^⊥`. Then the intersection form is negative semidefinite on the boundary lattice `R_∂`. -/
theorem classIntersectionForm_self_nonpos_of_mem_boundaryLattice
    (hdim : topologicalKrullDim X ≤ 2) {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    {x : Additive (LineBundleClass X)} (hx : x ∈ boundaryLattice Y) :
    classIntersectionForm k hdim x x ≤ 0 := by
  obtain ⟨c, rfl⟩ := mem_boundaryLattice_iff.mp hx
  rw [← dotProduct_mulVec_primeIntersectionMatrix k _ hdim]
  exact Matrix.dotProduct_mulVec_nonpos_of_mulVec_eq_zero
    (fun i j hij ↦ primeIntersectionMatrix_nonneg_of_ne k _ hdim Subtype.val_injective hij)
    (fun η ↦ (hY₀ η.val).lt_of_ne' (Finsupp.mem_support_iff.mp η.property))
    (primeIntersectionMatrix_mulVec_eq_zero k hdim hY)
    (vecMul_primeIntersectionMatrix_eq_zero k hdim hY) c

/-- **Components of square zero.** Let `Y = Σᵢ mᵢ Dᵢ` be an effective Weil divisor on an integral
projective scheme of dimension at most two with factorial local rings, and suppose that `Y` meets
each of its components trivially, that is that its class lies in `R_∂^⊥`. Then a component
`D` of `Y` has `D · D = 0` exactly when it meets every other component of `Y` trivially. Otherwise
`D · D < 0`, by `classIntersectionForm_self_nonpos_of_mem_boundaryLattice`. -/
theorem classIntersectionNumber_primeDivisorClass_self_eq_zero_iff_of_mem_support
    (hdim : topologicalKrullDim X ≤ 2) {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    {η : CodimensionOnePoint X} (hη : η ∈ Y.support) :
    classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
        (LineBundleClass.primeDivisorClass η) = 0 ↔
      ∀ ξ ∈ Y.support, ξ ≠ η → classIntersectionNumber k X (LineBundleClass.primeDivisorClass ξ)
        (LineBundleClass.primeDivisorClass η) = 0 := by
  classical
  have h := (mem_orthogonal_boundaryLattice_iff k hdim).mp hY η hη
  rw [classIntersectionNumber_comm, classIntersectionNumber_weilToLineBundleClassHom_left k hdim,
    Finsupp.sum, ← Finset.add_sum_erase _ _ hη] at h
  have hterm : ∀ ξ ∈ Y.support.erase η, 0 ≤ Y ξ * classIntersectionNumber k X
      (LineBundleClass.primeDivisorClass ξ) (LineBundleClass.primeDivisorClass η) :=
    fun ξ hξ ↦ mul_nonneg (hY₀ ξ)
      (classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim (Finset.ne_of_mem_erase hξ))
  constructor
  · intro h0 ξ hξ hne
    rw [h0, mul_zero, zero_add, Finset.sum_eq_zero_iff_of_nonneg hterm] at h
    exact (mul_eq_zero.mp (h ξ (Finset.mem_erase.mpr ⟨hne, hξ⟩))).resolve_left
      ((hY₀ ξ).lt_of_ne' (Finsupp.mem_support_iff.mp hξ)).ne'
  · intro h0
    rw [Finset.sum_eq_zero fun ξ hξ ↦ by
      rw [h0 ξ (Finset.mem_of_mem_erase hξ) (Finset.ne_of_mem_erase hξ), mul_zero],
      add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Finsupp.mem_support_iff.mp hη)

/-- **Zariski's lemma for a connected boundary, equality case.** In the situation of
`classIntersectionForm_self_nonpos_of_mem_boundaryLattice`, suppose moreover that the graph on
the components of `Y` with an edge between `Dᵢ ≠ Dⱼ` whenever `Dᵢ · Dⱼ > 0` is connected. Then an
integer combination `x = Σᵢ cᵢ Dᵢ` of the components has `x · x = 0` exactly when the coefficient
vector `(cᵢ)` is proportional to the vector of multiplicities `(mᵢ)` of `Y`, that is
`mⱼ cᵢ = mᵢ cⱼ` for all `i` and `j`. -/
theorem classIntersectionForm_sum_self_eq_zero_iff (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : ∀ i j : Y.support, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧
      0 < primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j) i j)
    (c : Y.support → ℤ) :
    classIntersectionForm k hdim
        (∑ η, c η • Additive.ofMul (LineBundleClass.primeDivisorClass η.val))
        (∑ η, c η • Additive.ofMul (LineBundleClass.primeDivisorClass η.val)) = 0 ↔
      ∀ i j : Y.support, Y j * c i = Y i * c j := by
  rw [← dotProduct_mulVec_primeIntersectionMatrix k _ hdim]
  exact Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero
    (fun i j hij ↦ primeIntersectionMatrix_nonneg_of_ne k _ hdim Subtype.val_injective hij)
    hconn (fun η ↦ (hY₀ η.val).lt_of_ne' (Finsupp.mem_support_iff.mp η.property))
    (primeIntersectionMatrix_mulVec_eq_zero k hdim hY)
    (vecMul_primeIntersectionMatrix_eq_zero k hdim hY) c

end BoundaryIntegral

section BoundaryConnected

/-! ### Connected boundaries

Suppose that the support `⋃ᵢ Dᵢ` of `Y = Σᵢ mᵢ Dᵢ` is connected, as is the case for the
anticanonical boundary of an Okamoto–Painlevé pair. Then the graph on the components of `Y` with an
edge between `Dᵢ ≠ Dⱼ` whenever `Dᵢ · Dⱼ > 0` is connected. If moreover `Y` is effective and meets
each of its components trivially, Zariski's lemma becomes sharp: the integral relations
`Σᵢ cᵢ Dᵢ ∈ R_∂^⊥` are exactly the vectors `(cᵢ)` proportional to `(mᵢ)`. Consequently the radical
`R_∂ ∩ R_∂^⊥` of the intersection form on `R_∂` is the cyclic lattice spanned by `Σᵢ (mᵢ / g) Dᵢ`,
for `g` the greatest common divisor of the multiplicities, that is by `δ = [Y]` when they are
coprime. On a projective surface the classes of the components are moreover linearly independent
in the Picard group, so that `R_∂` is free on them. -/

section Support

variable [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] [X.IsProjectiveOver k]

/-- **A Weil divisor has connected support exactly when its intersection graph is connected.**
On a projective scheme of dimension at most two with factorial local rings, the support
`⋃ᵢ Dᵢ` of a Weil divisor `Y = Σᵢ mᵢ Dᵢ` is preconnected if and only if any two components of `Y`
are joined by a chain of components in which consecutive components are distinct with positive
intersection number. -/
theorem isPreconnected_biUnion_closure_iff_reflTransGen (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} :
    _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)}) ↔
      ∀ i j : Y.support, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧
        0 < primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j)
          i j := by
  have hU : (⋃ η ∈ Y.support, closure {(η : X)}) =
      ⋃ η : Y.support, closure {((η : CodimensionOnePoint X) : X)} :=
    (Set.iUnion_subtype (· ∈ Y.support) fun η ↦ closure {(η.val : X)}).symm
  rw [hU]
  -- Distinct components meet exactly when their intersection number is positive.
  exact isPreconnected_iUnion_iff_reflTransGen (locallyFinite_of_finite _)
    (fun _ ↦ isClosed_closure) (fun _ ↦ isPreconnected_singleton.closure)
    (fun _ ↦ ⟨_, subset_closure rfl⟩)
    fun _ _ hij ↦ classIntersectionNumber_primeDivisorClass_pos_iff k hdim
      (Subtype.coe_injective.ne hij)

end Support

variable [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [X.IsProjectiveOver k]

/-- **The kernel of the intersection matrix of a connected boundary.** Let `Y = Σᵢ mᵢ Dᵢ` be an
effective Weil divisor with preconnected support on an integral projective scheme of dimension at
most two with factorial local rings, and suppose that `Y` meets each of its components trivially,
`Y · Dᵢ = 0`, that is that its class lies in `R_∂^⊥`. Then the kernel of the intersection matrix
`(Dᵢ · Dⱼ)` consists of the integer vectors `(cᵢ)` proportional to the multiplicities `(mᵢ)`, that
is with `mⱼ cᵢ = mᵢ cⱼ` for all `i` and `j`. -/
theorem primeIntersectionMatrix_mulVec_eq_zero_iff (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)})) (c : Y.support → ℤ) :
    primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) *ᵥ c = 0 ↔
      ∀ i j : Y.support, Y j * c i = Y i * c j :=
  Matrix.mulVec_eq_zero_iff_of_mulVec_eq_zero
    (fun _ _ hij ↦ primeIntersectionMatrix_nonneg_of_ne k _ hdim Subtype.val_injective hij)
    ((isPreconnected_biUnion_closure_iff_reflTransGen k hdim).mp hconn)
    (fun η ↦ (hY₀ η.val).lt_of_ne' (Finsupp.mem_support_iff.mp η.property))
    (primeIntersectionMatrix_mulVec_eq_zero k hdim hY)
    (vecMul_primeIntersectionMatrix_eq_zero k hdim hY) c

/-- **The integral relations orthogonal to a connected boundary.** Let `Y = Σᵢ mᵢ Dᵢ` be an
effective Weil divisor with preconnected support on an integral projective scheme of dimension at
most two with factorial local rings, and suppose that `Y` meets each of its components trivially,
`Y · Dᵢ = 0`, that is that its class lies in `R_∂^⊥`. Then an integer combination `Σᵢ cᵢ Dᵢ` of the
components lies in `R_∂^⊥` exactly when `(cᵢ)` is proportional to the multiplicities `(mᵢ)`, that is
`mⱼ cᵢ = mᵢ cⱼ` for all `i` and `j`. -/
theorem sum_mem_orthogonal_boundaryLattice_iff (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)})) (c : Y.support → ℤ) :
    ∑ η, c η • Additive.ofMul (LineBundleClass.primeDivisorClass η.val) ∈
        (classIntersectionForm k hdim).orthogonal (boundaryLattice Y) ↔
      ∀ i j : Y.support, Y j * c i = Y i * c j := by
  rw [← primeIntersectionMatrix_mulVec_eq_zero_iff k hdim hY₀ hY hconn,
    mem_orthogonal_boundaryLattice_iff k hdim]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h η hη ↦ ?_⟩
  · rw [primeIntersectionMatrix_mulVec_apply k _ hdim, classIntersectionForm_apply]
    exact h i.val i.property
  · simpa only [primeIntersectionMatrix_mulVec_apply k _ hdim, classIntersectionForm_apply,
      toMul_ofMul, Pi.zero_apply]
      using congrFun h ⟨η, hη⟩

/-- **The isotropic vectors of a connected boundary lattice form its radical.** In the situation of
`Chow.sum_mem_orthogonal_boundaryLattice_iff`, an element `x` of the boundary lattice `R_∂` has
`x · x = 0` exactly when it lies in `R_∂^⊥`. -/
theorem classIntersectionForm_self_eq_zero_iff_mem_orthogonal (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)}))
    {x : Additive (LineBundleClass X)} (hx : x ∈ boundaryLattice Y) :
    classIntersectionForm k hdim x x = 0 ↔
      x ∈ (classIntersectionForm k hdim).orthogonal (boundaryLattice Y) := by
  obtain ⟨c, rfl⟩ := mem_boundaryLattice_iff.mp hx
  rw [sum_mem_orthogonal_boundaryLattice_iff k hdim hY₀ hY hconn]
  exact classIntersectionForm_sum_self_eq_zero_iff k hdim hY₀ hY
    ((isPreconnected_biUnion_closure_iff_reflTransGen k hdim).mp hconn) c

/-- **The radical of a connected boundary lattice.** In the situation of
`Chow.sum_mem_orthogonal_boundaryLattice_iff`, let `g` be the greatest common divisor of the
multiplicities of `Y`. Then `R_∂ ∩ R_∂^⊥` is the lattice spanned by `Σᵢ (mᵢ / g) Dᵢ`, the class of
the primitive divisor of which `Y` is the `g`-th multiple. -/
theorem boundaryLattice_inf_orthogonal_eq_span (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)})) :
    boundaryLattice Y ⊓ (classIntersectionForm k hdim).orthogonal (boundaryLattice Y) =
      ℤ ∙ ∑ η : Y.support, (Y η / Y.support.gcd Y) •
        Additive.ofMul (LineBundleClass.primeDivisorClass η.val) := by
  -- The integral relations orthogonal to `R_∂` are the multiples of `(mᵢ / g)`.
  have hspan (c : Y.support → ℤ) :
      ∑ η, c η • Additive.ofMul (LineBundleClass.primeDivisorClass η.val) ∈
          (classIntersectionForm k hdim).orthogonal (boundaryLattice Y) ↔
        c ∈ ℤ ∙ fun η : Y.support ↦ Y η / Y.support.gcd Y := by
    rcases isEmpty_or_nonempty Y.support with _ | ⟨⟨η₀⟩⟩
    · simp [Subsingleton.elim c 0]
    have hg : Finset.univ.gcd (fun η : Y.support ↦ Y η) = Y.support.gcd Y := by
      classical
      rw [Finset.univ_eq_attach]
      exact (Finset.gcd_image (f := Y) (g := Subtype.val) _).symm.trans
        (by rw [Finset.attach_image_val])
    rw [sum_mem_orthogonal_boundaryLattice_iff k hdim hY₀ hY hconn, ← hg]
    exact forall_mul_eq_iff_mem_span_div_gcd (fun η : Y.support ↦ Y η)
      ⟨η₀, Finsupp.mem_support_iff.mp η₀.property⟩ c
  refine le_antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ⟨mem_boundaryLattice_iff.mpr ⟨_, rfl⟩, (hspan _).mpr (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨c, rfl⟩ := mem_boundaryLattice_iff.mp hx₁
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ((hspan c).mp hx₂)
  exact Submodule.mem_span_singleton.mpr ⟨t, by simp [Finset.smul_sum, smul_smul]⟩

/-- **The radical of a connected boundary lattice is spanned by `δ`.** In the situation of
`Chow.sum_mem_orthogonal_boundaryLattice_iff`, if the multiplicities of `Y` are coprime, as when
some component has multiplicity one, then `R_∂ ∩ R_∂^⊥ = ℤ δ` for the class `δ = [Y]`. -/
theorem boundaryLattice_inf_orthogonal_eq_span_weilToLineBundleClassHom
    (hdim : topologicalKrullDim X ≤ 2) {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)}))
    (hgcd : Y.support.gcd Y = 1) :
    boundaryLattice Y ⊓ (classIntersectionForm k hdim).orthogonal (boundaryLattice Y) =
      ℤ ∙ Scheme.CartierDivisor.weilToLineBundleClassHom X Y := by
  rw [boundaryLattice_inf_orthogonal_eq_span k hdim hY₀ hY hconn, hgcd,
    LineBundleClass.weilToLineBundleClassHom_eq_sum]
  simp only [Int.ediv_one]

/-- **The components of a connected boundary are linearly independent in the Picard group.** Let
`Y` be an effective Weil divisor with preconnected support on an integral projective surface over
`k` with factorial local rings, and suppose that `Y` meets each of its components trivially. Then
the classes of the components of `Y` are linearly independent over `ℤ`. -/
theorem linearIndependent_primeDivisorClass (hX : topologicalKrullDim X = 2)
    {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hX.le).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)})) :
    LinearIndependent ℤ
      fun η : Y.support ↦ Additive.ofMul (LineBundleClass.primeDivisorClass η.val) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hprop := (sum_mem_orthogonal_boundaryLattice_iff k hX.le hY₀ hY hconn c).mp
    (hc ▸ zero_mem _)
  have hYi : Y i ≠ 0 := Finsupp.mem_support_iff.mp i.property
  -- Scaling the relation by `mᵢ` gives `cᵢ δ = 0`, and `δ` has positive degree against an ample
  -- class.
  have hδ : c i • Scheme.CartierDivisor.weilToLineBundleClassHom X Y = 0 := by
    rw [LineBundleClass.weilToLineBundleClassHom_eq_sum, Finset.smul_sum]
    calc ∑ η : Y.support, c i • Y η • Additive.ofMul (LineBundleClass.primeDivisorClass η.val)
        = Y i • ∑ η : Y.support, c η • Additive.ofMul
            (LineBundleClass.primeDivisorClass η.val) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun η _ ↦ by
            rw [smul_smul, smul_smul]
            exact congrArg (· • _) (congrFun (smul_eq_smul_of_forall_mul_eq_mul hprop i) η).symm
      _ = 0 := by rw [hc, smul_zero]
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  have hpos := classIntersectionNumber_weilToLineBundleClassHom_pos_of_isAmple k hX hY₀
    (fun h ↦ by simp [h] at hYi) hL
  have h := congrArg (fun z ↦ classIntersectionForm k hX.le z (Additive.ofMul
    (LineBundleClass.mk L))) hδ
  simp only [map_zsmul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply,
    classIntersectionForm_apply, toMul_ofMul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hpos.ne'

/-- **The boundary lattice of a connected boundary is free on its components.** In the situation
of `Chow.linearIndependent_primeDivisorClass`, the boundary lattice `R_∂` has rank the number of
components of `Y`. -/
theorem finrank_boundaryLattice (hX : topologicalKrullDim X = 2) {Y : SchemeWeilDivisor X}
    (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hX.le).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ η ∈ Y.support, closure {(η : X)})) :
    Module.finrank ℤ (boundaryLattice Y) = Y.support.card := by
  rw [boundaryLattice, finrank_span_eq_card (linearIndependent_primeDivisorClass k hX hY₀ hY hconn),
    Fintype.card_coe]

end BoundaryConnected

end TauCeti.AlgebraicGeometry.Chow
