/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.Algebra.Ring.NegOnePow

/-!
# Degree-wise cohomology of a linear endomorphism and products on it

Let `D` be a linear endomorphism of a module `M`, and let `G : ℤ → Submodule R M` be a family of
homogeneous pieces. The degree-`i` cocycles of `D` are the elements of `G i` killed by `D`, the
degree-`i` coboundaries are the images under `D` of elements of `G (i - 1)`, and the degree-`i`
cohomology is the quotient of the first by the second (`LinearMap.cohomology`). This is the
cohomology of the cochain convention, in which a differential raises degree by one.

The definitions need no hypothesis on `D` or `G`; in particular `M` need not be the direct sum of
the pieces `G i`. This covers completed modules, in which a completed combination need not be a
sum of homogeneous ones. Unlike `TauCeti.gradedCochainComplex`, which assembles a differential of
degree one into a cochain complex for Mathlib's categorical homology, these are concrete quotients
whose elements are classes of elements of `M`, in the manner of `LinearMap.homology` (the homology
of a square-zero endomorphism, in `TauCeti.Algebra.Homology.SquareZero`).

A bilinear map `μ : M₁ → M₂ → M₀` which shifts degree by `ε` and obeys the Leibniz rule
`D₀ (μ a b) = μ (D₁ a) b + (-1)^i μ a (D₂ b)` for `a` of degree `i` sends two cocycles to a
cocycle, and a cocycle and a coboundary, in either order, to a coboundary. Hence it descends to a
bilinear map `H^i × H^j → H^k` for `k = i + j + ε` (`LinearMap.cohomologyProduct`).

A linear map `f : M₁ → M₀` which preserves degrees and commutes with the endomorphisms on
homogeneous elements, `D₀ (f a) = f (D₁ a)`, sends cocycles to cocycles and coboundaries to
coboundaries, so it induces a linear map on cohomology in each degree (`LinearMap.cohomologyMap`).
Chain homotopic maps induce the same map on cohomology (`LinearMap.cohomologyMap_eq_of_homotopy`),
so a chain homotopy equivalence induces an isomorphism of cohomology in each degree
(`LinearMap.cohomologyEquiv`); for this it suffices that the two composites are the identity up to
coboundaries on cocycles (`LinearMap.leftInverse_cohomologyMap`).
If three such maps intertwine two products up to coboundaries on cocycles, then the induced maps
intertwine the products on cohomology (`LinearMap.cohomologyMap_cohomologyProduct`), and so do
one-sided inverses on cohomology of such maps, in the other direction
(`LinearMap.cohomologyMap_cohomologyProduct_of_leftInverse`).
Likewise, if the two composites `μ' (μ a b) c` and `ν' a (ν b c)` of products differ by a
coboundary on cocycles, then the induced products on cohomology are associative
(`LinearMap.cohomologyProduct_assoc`), and if `μ a b - (-1)^(i j) μ' b a` is a coboundary on
cocycles of degrees `i` and `j`, then they are graded commutative
(`LinearMap.cohomologyProduct_eq_negOnePowCast_smul_cohomologyProduct`). Two products which agree
up to coboundaries on cocycles induce the same product on cohomology
(`LinearMap.cohomologyProduct_eq_of_sub_mem_coboundaries`).

## Main definitions

* `LinearMap.cocycles`, `LinearMap.coboundaries`: the degree-`i` cocycles and coboundaries of a
  linear endomorphism with respect to a family of homogeneous pieces.
* `LinearMap.cohomology`: the degree-`i` cohomology.
* `LinearMap.cohomologyEquivOfEqZero`: the cohomology of the zero endomorphism is the homogeneous
  piece.
* `LinearMap.cohomologyProduct`: the product on cohomology induced by a bilinear map obeying the
  Leibniz rule.
* `LinearMap.cohomologyMap`: the map on cohomology induced by a degree-preserving linear map
  commuting with the endomorphisms.
* `LinearMap.cohomologyEquiv`: the isomorphism on cohomology induced by a homotopy equivalence.

## Main results

* `LinearMap.coboundaries_le_cocycles`: coboundaries are cocycles for a differential of degree
  one.
* `LinearMap.cohomology_mk_eq_zero_iff`, `LinearMap.cohomology_mk_eq_mk_iff`: when the class of
  a cocycle vanishes, and when two classes are equal.
* `LinearMap.cohomology_mk_eq_zero_iff_of_eq_zero`: for the zero endomorphism, only the zero cocycle
  has vanishing class.
* `LinearMap.apply_mem_cocycles`, `LinearMap.apply_mem_coboundaries_of_left`,
  `LinearMap.apply_mem_coboundaries_of_right`: products of cocycles are cocycles, and products
  with a coboundary are coboundaries.
* `LinearMap.cohomologyProduct_mk`: the product on cohomology is computed on representing
  cocycles.
* `LinearMap.cohomologyMap_mk`: the induced map on cohomology is computed on representing cocycles.
* `LinearMap.cohomologyMap_id`, `LinearMap.cohomologyMap_comp`: functoriality of the induced maps.
* `LinearMap.cohomologyMap_comp_cohomologyMap`, `LinearMap.cohomologyMap_cohomologyMap`: composites
  of induced maps, in the orientation used by `simp`.
* `LinearMap.sub_mem_coboundaries_of_homotopy`,
  `LinearMap.cohomologyMap_eq_of_sub_mem_coboundaries`, `LinearMap.cohomologyMap_eq_of_homotopy`:
  homotopy invariance of the induced maps.
* `LinearMap.leftInverse_cohomologyMap`: a left inverse up to coboundaries on cocycles induces a
  left inverse on cohomology.
* `LinearMap.bijective_cohomologyMap`: a homotopy equivalence induces bijections on cohomology.
* `LinearMap.cohomologyMap_cohomologyProduct`: maps intertwining two products up to coboundaries
  intertwine the products on cohomology.
* `LinearMap.cohomologyMap_cohomologyProduct_of_leftInverse`: one-sided inverses of maps
  intertwining the products on cohomology intertwine them in the other direction.
* `LinearMap.cohomologyProduct_assoc`: products whose two composites differ by coboundaries on
  cocycles induce associative products on cohomology.
* `LinearMap.cohomologyProduct_eq_negOnePowCast_smul_cohomologyProduct`: products which commute
  up to the Koszul sign and coboundaries on cocycles induce graded-commutative products on
  cohomology.
* `LinearMap.cohomologyProduct_eq_of_sub_mem_coboundaries`: products which agree up to
  coboundaries on cocycles induce the same product on cohomology.
-/

public section

noncomputable section

open TauCeti

namespace LinearMap

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (D : M →ₗ[R] M) (G : ℤ → Submodule R M) (i : ℤ)

/-- The degree-`i` cocycles of an endomorphism `D` with respect to homogeneous pieces `G`: the
elements of `G i` which `D` sends to zero. -/
def cocycles : Submodule R M :=
  ker D ⊓ G i

/-- The degree-`i` coboundaries of an endomorphism `D` with respect to homogeneous pieces `G`: the
images under `D` of the elements of `G (i - 1)`. -/
def coboundaries : Submodule R M :=
  (G (i - 1)).map D

variable {D G i}

/-- A cocycle of degree `i` is an element of `G i` killed by `D`. -/
@[simp]
theorem mem_cocycles_iff {a : M} : a ∈ D.cocycles G i ↔ D a = 0 ∧ a ∈ G i :=
  Iff.rfl

/-- A coboundary of degree `i` is the image of an element of `G (i - 1)`. -/
@[simp]
theorem mem_coboundaries_iff {a : M} : a ∈ D.coboundaries G i ↔ ∃ x ∈ G (i - 1), D x = a :=
  Iff.rfl

/-- If `D` squares to zero and raises degrees by one on `G (i - 1)`, as a differential of degree
one does, then every degree-`i` coboundary is a cocycle. -/
theorem coboundaries_le_cocycles (hD : ∀ x ∈ G (i - 1), D (D x) = 0)
    (hdeg : ∀ x ∈ G (i - 1), D x ∈ G i) :
    D.coboundaries G i ≤ D.cocycles G i := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hD x hx, hdeg x hx⟩

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (D : M →ₗ[R] M) (G : ℤ → Submodule R M) (i : ℤ)

/-- The degree-`i` cohomology of an endomorphism `D` with respect to homogeneous pieces `G`: its
degree-`i` cocycles modulo those which are degree-`i` coboundaries. -/
abbrev cohomology : Type _ :=
  D.cocycles G i ⧸ (D.coboundaries G i).comap (D.cocycles G i).subtype

variable {D G i}

/-- The class of a cocycle vanishes in cohomology exactly when the cocycle is a coboundary. -/
theorem cohomology_mk_eq_zero_iff {a : D.cocycles G i} :
    (Submodule.Quotient.mk a : D.cohomology G i) = 0 ↔ (a : M) ∈ D.coboundaries G i :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cocycles have the same class in cohomology exactly when their difference is a
coboundary. -/
theorem cohomology_mk_eq_mk_iff {a b : D.cocycles G i} :
    (Submodule.Quotient.mk a : D.cohomology G i) = Submodule.Quotient.mk b ↔
      (a - b : M) ∈ D.coboundaries G i :=
  Submodule.Quotient.eq _

/-- For the zero endomorphism, the class of a cocycle vanishes in cohomology exactly when the
cocycle is zero. -/
theorem cohomology_mk_eq_zero_iff_of_eq_zero (h : D = 0) {a : D.cocycles G i} :
    (Submodule.Quotient.mk a : D.cohomology G i) = 0 ↔ a = 0 := by
  subst h
  rw [cohomology_mk_eq_zero_iff, coboundaries, Submodule.map_zero, Submodule.mem_bot,
    ZeroMemClass.coe_eq_zero]

variable (G i) in
/-- The degree-`i` cohomology of a zero endomorphism is the whole homogeneous piece `G i`: every
element of it is a cocycle, and only `0` is a coboundary. -/
def cohomologyEquivOfEqZero (h : D = 0) : D.cohomology G i ≃ₗ[R] G i :=
  (Submodule.quotEquivOfEqBot _ ((Submodule.eq_bot_iff _).2 fun _ ha ↦
    (cohomology_mk_eq_zero_iff_of_eq_zero h).1 ((Submodule.Quotient.mk_eq_zero _).2 ha))).trans
    (LinearEquiv.ofEq _ _ (by rw [cocycles, h, ker_zero, top_inf_eq]))

/-- `LinearMap.cohomologyEquivOfEqZero` sends the class of a cocycle to the cocycle itself. -/
@[simp]
theorem coe_cohomologyEquivOfEqZero_mk (h : D = 0) (a : D.cocycles G i) :
    (cohomologyEquivOfEqZero G i h (Submodule.Quotient.mk a) : M) = a :=
  (rfl)

/-- The inverse of `LinearMap.cohomologyEquivOfEqZero` sends an element of the homogeneous piece to
its class, as a cocycle of the zero endomorphism. -/
@[simp]
theorem cohomologyEquivOfEqZero_symm_apply (h : D = 0) (x : G i) :
    (cohomologyEquivOfEqZero G i h).symm x =
      Submodule.Quotient.mk ⟨x, mem_cocycles_iff.2 ⟨by rw [h, LinearMap.zero_apply], x.property⟩⟩ :=
  (cohomologyEquivOfEqZero G i h).symm_apply_eq.2 (Subtype.ext rfl)

end Ring

section Product

variable {R M₁ M₂ M₀ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₀] [Module R M₀]
  {D₁ : M₁ →ₗ[R] M₁} {D₂ : M₂ →ₗ[R] M₂} {D₀ : M₀ →ₗ[R] M₀}
  {G₁ : ℤ → Submodule R M₁} {G₂ : ℤ → Submodule R M₂} {G₀ : ℤ → Submodule R M₀}
  (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₀) {ε : ℤ}
  (hdeg : ∀ {i j : ℤ} {a : M₁} {b : M₂}, a ∈ G₁ i → b ∈ G₂ j → μ a b ∈ G₀ (i + j + ε))
  (hL : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → ∀ b,
    D₀ (μ a b) = μ (D₁ a) b + negOnePowCast R i • μ a (D₂ b))
  {i j k : ℤ} (hk : i + j + ε = k)

include hdeg hL hk

/-- The product of two cocycles is a cocycle, of the sum of their degrees and the degree shift
of the product. -/
theorem apply_mem_cocycles {a : M₁} {b : M₂} (ha : a ∈ D₁.cocycles G₁ i)
    (hb : b ∈ D₂.cocycles G₂ j) : μ a b ∈ D₀.cocycles G₀ k := by
  subst hk
  rw [mem_cocycles_iff] at ha hb ⊢
  refine ⟨?_, hdeg ha.2 hb.2⟩
  rw [hL ha.2, ha.1, hb.1]
  simp

/-- The product of a coboundary with a cocycle is a coboundary. -/
theorem apply_mem_coboundaries_of_left {a : M₁} {b : M₂} (ha : a ∈ D₁.coboundaries G₁ i)
    (hb : b ∈ D₂.cocycles G₂ j) : μ a b ∈ D₀.coboundaries G₀ k := by
  subst hk
  obtain ⟨x, hx, rfl⟩ := mem_coboundaries_iff.1 ha
  rw [mem_cocycles_iff] at hb
  refine mem_coboundaries_iff.2 ⟨μ x b, ?_, ?_⟩
  · have he : i - 1 + j + ε = i + j + ε - 1 := by ring
    exact he ▸ hdeg hx hb.2
  · rw [hL hx, hb.1]
    simp

/-- The product of a cocycle with a coboundary is a coboundary. -/
theorem apply_mem_coboundaries_of_right {a : M₁} {b : M₂} (ha : a ∈ D₁.cocycles G₁ i)
    (hb : b ∈ D₂.coboundaries G₂ j) : μ a b ∈ D₀.coboundaries G₀ k := by
  subst hk
  obtain ⟨y, hy, rfl⟩ := mem_coboundaries_iff.1 hb
  rw [mem_cocycles_iff] at ha
  refine mem_coboundaries_iff.2 ⟨negOnePowCast R i • μ a y, Submodule.smul_mem _ _ ?_, ?_⟩
  · have he : i + (j - 1) + ε = i + j + ε - 1 := by ring
    exact he ▸ hdeg ha.2 hy
  · rw [map_smul, hL ha.2, ha.1, smul_add, negOnePowCast_smul_negOnePowCast_smul]
    simp

/-- **The product on cohomology.** A bilinear map of degree shift `ε` obeying the Leibniz rule
with the endomorphisms induces a bilinear map from degree-`i` and degree-`j` cohomology to
degree-`k` cohomology, for `k = i + j + ε`. -/
def cohomologyProduct :
    D₁.cohomology G₁ i →ₗ[R] D₂.cohomology G₂ j →ₗ[R] D₀.cohomology G₀ k :=
  liftQ₂ _ _
    ((mk₂ R (fun (a : D₁.cocycles G₁ i) (b : D₂.cocycles G₂ j) =>
        (⟨μ a b, apply_mem_cocycles μ hdeg hL hk a.property b.property⟩ : D₀.cocycles G₀ k))
      (fun _ _ _ => Subtype.ext (μ.map_add₂ _ _ _))
      (fun _ _ _ => Subtype.ext (μ.map_smul₂ _ _ _))
      (fun _ _ _ => Subtype.ext ((μ _).map_add _ _))
      (fun _ _ _ => Subtype.ext ((μ _).map_smul _ _))).compr₂ (Submodule.mkQ _))
    (fun _ ha => ext fun b => (Submodule.Quotient.mk_eq_zero _).2
      (apply_mem_coboundaries_of_left μ hdeg hL hk ha b.property))
    (fun _ hb => ext fun a => (Submodule.Quotient.mk_eq_zero _).2
      (apply_mem_coboundaries_of_right μ hdeg hL hk a.property hb))

/-- The product on cohomology of the classes of two cocycles is the class of their product. -/
@[simp]
theorem cohomologyProduct_mk (a : D₁.cocycles G₁ i) (b : D₂.cocycles G₂ j) :
    cohomologyProduct μ hdeg hL hk (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨μ a b, apply_mem_cocycles μ hdeg hL hk a.property b.property⟩ :=
  (rfl)

end Product

section Map

variable {R M₁ M₀ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₀]
  [Module R M₀] {D₁ : M₁ →ₗ[R] M₁} {D₀ : M₀ →ₗ[R] M₀}
  {G₁ : ℤ → Submodule R M₁} {G₀ : ℤ → Submodule R M₀} (f : M₁ →ₗ[R] M₀)
  (hdeg : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → f a ∈ G₀ i)
  (hD : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → D₀ (f a) = f (D₁ a)) {i : ℤ}

include hdeg hD

/-- A degree-preserving map commuting with the endomorphisms sends cocycles to cocycles. -/
theorem apply_mem_cocycles_of_mem_cocycles {a : M₁} (ha : a ∈ D₁.cocycles G₁ i) :
    f a ∈ D₀.cocycles G₀ i := by
  rw [mem_cocycles_iff] at ha ⊢
  exact ⟨by rw [hD ha.2, ha.1, map_zero], hdeg ha.2⟩

/-- A degree-preserving map commuting with the endomorphisms sends coboundaries to
coboundaries. -/
theorem apply_mem_coboundaries_of_mem_coboundaries {a : M₁} (ha : a ∈ D₁.coboundaries G₁ i) :
    f a ∈ D₀.coboundaries G₀ i := by
  obtain ⟨x, hx, rfl⟩ := mem_coboundaries_iff.1 ha
  exact mem_coboundaries_iff.2 ⟨f x, hdeg hx, hD hx⟩

variable (i) in
/-- **The map on cohomology.** A linear map which preserves degrees and commutes with the
endomorphisms on homogeneous elements induces a linear map on degree-`i` cohomology. -/
def cohomologyMap : D₁.cohomology G₁ i →ₗ[R] D₀.cohomology G₀ i :=
  Submodule.mapQ _ _ (f.restrict fun _ ha => apply_mem_cocycles_of_mem_cocycles f hdeg hD ha)
    fun _ ha => apply_mem_coboundaries_of_mem_coboundaries (i := i) f hdeg hD ha

/-- The induced map on cohomology sends the class of a cocycle to the class of its image. -/
@[simp]
theorem cohomologyMap_mk (a : D₁.cocycles G₁ i) :
    cohomologyMap f hdeg hD i (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨f a, apply_mem_cocycles_of_mem_cocycles f hdeg hD a.property⟩ :=
  (rfl)

omit hdeg hD in
/-- The identity induces the identity on cohomology. -/
@[simp]
theorem cohomologyMap_id :
    cohomologyMap (LinearMap.id : M₁ →ₗ[R] M₁) (G₀ := G₁) (D₀ := D₁) (fun ha => ha)
      (fun _ => rfl) i = LinearMap.id := by
  ext a
  rfl

variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] {D₂ : M₂ →ₗ[R] M₂}
  {G₂ : ℤ → Submodule R M₂} (g : M₀ →ₗ[R] M₂)
  (hgdeg : ∀ {i : ℤ} {a : M₀}, a ∈ G₀ i → g a ∈ G₂ i)
  (hgD : ∀ {i : ℤ} {a : M₀}, a ∈ G₀ i → D₂ (g a) = g (D₀ a))

/-- The map induced on cohomology by a composite is the composite of the induced maps. -/
theorem cohomologyMap_comp {hgfdeg : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → (g ∘ₗ f) a ∈ G₂ i}
    {hgfD : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → D₂ ((g ∘ₗ f) a) = (g ∘ₗ f) (D₁ a)} :
    cohomologyMap (G₁ := G₁) (G₀ := G₂) (g ∘ₗ f) hgfdeg hgfD i =
      cohomologyMap g hgdeg hgD i ∘ₗ cohomologyMap f hdeg hD i := by
  ext a
  rfl

include hgdeg hgD

/-- The composite of two induced maps on cohomology is the map induced by the composite. This is
`cohomologyMap_comp` read right to left, the orientation usable by `simp`: its left-hand side
mentions the intermediate grading `G₀` and endomorphism `D₀`, which the left-hand side of
`cohomologyMap_comp` does not. -/
@[simp]
theorem cohomologyMap_comp_cohomologyMap :
    cohomologyMap g hgdeg hgD i ∘ₗ cohomologyMap f hdeg hD i =
      cohomologyMap (G₁ := G₁) (G₀ := G₂) (g ∘ₗ f) (fun ha => hgdeg (hdeg ha))
        (fun ha => (hgD (hdeg ha)).trans (congrArg g (hD ha))) i :=
  (cohomologyMap_comp f hdeg hD g hgdeg hgD).symm

/-- Applying two induced maps on cohomology in turn is applying the map induced by the
composite. -/
@[simp]
theorem cohomologyMap_cohomologyMap (c : D₁.cohomology G₁ i) :
    cohomologyMap g hgdeg hgD i (cohomologyMap f hdeg hD i c) =
      cohomologyMap (G₁ := G₁) (G₀ := G₂) (g ∘ₗ f) (fun ha => hgdeg (hdeg ha))
        (fun ha => (hgD (hdeg ha)).trans (congrArg g (hD ha))) i c :=
  congr($(cohomologyMap_comp_cohomologyMap f hdeg hD g hgdeg hgD) c)

end Map

section Homotopy

variable {R M₁ M₀ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₀]
  [Module R M₀] {D₁ : M₁ →ₗ[R] M₁} {D₀ : M₀ →ₗ[R] M₀}
  {G₁ : ℤ → Submodule R M₁} {G₀ : ℤ → Submodule R M₀} {f g : M₁ →ₗ[R] M₀} {i : ℤ}

/-- **A homotopy on cocycles.** If `f - g = D₀ h + h D₁` on degree-`i` elements, for a map `h`
lowering their degree by one, then `f a - g a` is a coboundary for every degree-`i` cocycle `a`. -/
theorem sub_mem_coboundaries_of_homotopy (h : M₁ →ₗ[R] M₀)
    (hh : ∀ {a : M₁}, a ∈ G₁ i → h a ∈ G₀ (i - 1))
    (hfg : ∀ {a : M₁}, a ∈ G₁ i → f a - g a = D₀ (h a) + h (D₁ a))
    {a : M₁} (ha : a ∈ D₁.cocycles G₁ i) : f a - g a ∈ D₀.coboundaries G₀ i := by
  rw [mem_cocycles_iff] at ha
  exact mem_coboundaries_iff.2 ⟨h a, hh ha.2, by rw [hfg ha.2, ha.1, map_zero, add_zero]⟩

variable {hfdeg : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → f a ∈ G₀ i}
  {hfD : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → D₀ (f a) = f (D₁ a)}
  {hgdeg : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → g a ∈ G₀ i}
  {hgD : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → D₀ (g a) = g (D₁ a)}

/-- Two maps which agree up to coboundaries on degree-`i` cocycles induce the same map on
degree-`i` cohomology. -/
theorem cohomologyMap_eq_of_sub_mem_coboundaries
    (hfg : ∀ {a : M₁}, a ∈ D₁.cocycles G₁ i → f a - g a ∈ D₀.coboundaries G₀ i) :
    cohomologyMap (G₁ := G₁) (G₀ := G₀) f hfdeg hfD i =
      cohomologyMap (G₁ := G₁) (G₀ := G₀) g hgdeg hgD i := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  rw [cohomologyMap_mk, cohomologyMap_mk, cohomology_mk_eq_mk_iff]
  exact hfg a.property

/-- **Homotopy invariance.** Chain homotopic maps induce the same map on cohomology: if
`f - g = D₀ h + h D₁` on degree-`i` elements, for a map `h` lowering their degree by one, then `f`
and `g` induce the same map on degree-`i` cohomology. -/
theorem cohomologyMap_eq_of_homotopy (h : M₁ →ₗ[R] M₀)
    (hh : ∀ {a : M₁}, a ∈ G₁ i → h a ∈ G₀ (i - 1))
    (hfg : ∀ {a : M₁}, a ∈ G₁ i → f a - g a = D₀ (h a) + h (D₁ a)) :
    cohomologyMap (G₁ := G₁) (G₀ := G₀) f hfdeg hfD i =
      cohomologyMap (G₁ := G₁) (G₀ := G₀) g hgdeg hgD i :=
  cohomologyMap_eq_of_sub_mem_coboundaries fun ha => sub_mem_coboundaries_of_homotopy h hh hfg ha

end Homotopy

section Equiv

variable {R M₁ M₀ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₀]
  [Module R M₀] {D₁ : M₁ →ₗ[R] M₁} {D₀ : M₀ →ₗ[R] M₀}
  {G₁ : ℤ → Submodule R M₁} {G₀ : ℤ → Submodule R M₀} (f : M₁ →ₗ[R] M₀) (g : M₀ →ₗ[R] M₁)
  (hfdeg : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → f a ∈ G₀ i)
  (hfD : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → D₀ (f a) = f (D₁ a))
  (hgdeg : ∀ {i : ℤ} {a : M₀}, a ∈ G₀ i → g a ∈ G₁ i)
  (hgD : ∀ {i : ℤ} {a : M₀}, a ∈ G₀ i → D₁ (g a) = g (D₀ a)) {i : ℤ}
  (hgf : ∀ {a : M₁}, a ∈ D₁.cocycles G₁ i → g (f a) - a ∈ D₁.coboundaries G₁ i)
  (hfg : ∀ {a : M₀}, a ∈ D₀.cocycles G₀ i → f (g a) - a ∈ D₀.coboundaries G₀ i)

include hgf in
/-- **A left inverse on cohomology.** If `g (f a) - a` is a coboundary for every degree-`i`
cocycle `a`, as when `g ∘ f` is chain homotopic to the identity
(`LinearMap.sub_mem_coboundaries_of_homotopy`), then the map induced by `g` on degree-`i`
cohomology is a left inverse of the map induced by `f`. -/
theorem leftInverse_cohomologyMap :
    Function.LeftInverse (cohomologyMap (G₁ := G₀) (G₀ := G₁) g hgdeg hgD i)
      (cohomologyMap (G₁ := G₁) (G₀ := G₀) f hfdeg hfD i) := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  rw [cohomologyMap_mk, cohomologyMap_mk, cohomology_mk_eq_mk_iff]
  exact hgf a.property

/-- **The isomorphism on cohomology of a homotopy equivalence.** Let `f` and `g` be
degree-preserving maps in opposite directions commuting with the endomorphisms, each a left
inverse of the other up to coboundaries on degree-`i` cocycles, as for a chain homotopy
equivalence (`LinearMap.sub_mem_coboundaries_of_homotopy`). Then the maps they induce on degree-`i`
cohomology are mutually inverse isomorphisms. -/
def cohomologyEquiv : D₁.cohomology G₁ i ≃ₗ[R] D₀.cohomology G₀ i where
  __ := cohomologyMap f hfdeg hfD i
  invFun := cohomologyMap g hgdeg hgD i
  left_inv := leftInverse_cohomologyMap f g hfdeg hfD hgdeg hgD hgf
  right_inv := leftInverse_cohomologyMap g f hgdeg hgD hfdeg hfD hfg

/-- The isomorphism of a homotopy equivalence is the map induced by its forward map. -/
@[simp]
theorem cohomologyEquiv_apply (x : D₁.cohomology G₁ i) :
    cohomologyEquiv f g hfdeg hfD hgdeg hgD hgf hfg x = cohomologyMap f hfdeg hfD i x :=
  (rfl)

/-- The inverse of the isomorphism of a homotopy equivalence is the map induced by its backward
map. -/
@[simp]
theorem cohomologyEquiv_symm_apply (x : D₀.cohomology G₀ i) :
    (cohomologyEquiv f g hfdeg hfD hgdeg hgD hgf hfg).symm x = cohomologyMap g hgdeg hgD i x :=
  (rfl)

include hgdeg hgD hgf hfg in
/-- The map induced on degree-`i` cohomology by a homotopy equivalence is bijective. -/
theorem bijective_cohomologyMap :
    Function.Bijective (cohomologyMap (G₁ := G₁) (G₀ := G₀) f hfdeg hfD i) :=
  (cohomologyEquiv f g hfdeg hfD hgdeg hgD hgf hfg).bijective

end Equiv

section Naturality

variable {R M₁ M₂ M₀ N₁ N₂ N₀ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₀] [Module R N₀]
  {D₁ : M₁ →ₗ[R] M₁} {D₂ : M₂ →ₗ[R] M₂} {D₀ : M₀ →ₗ[R] M₀}
  {E₁ : N₁ →ₗ[R] N₁} {E₂ : N₂ →ₗ[R] N₂} {E₀ : N₀ →ₗ[R] N₀}
  {G₁ : ℤ → Submodule R M₁} {G₂ : ℤ → Submodule R M₂} {G₀ : ℤ → Submodule R M₀}
  {H₁ : ℤ → Submodule R N₁} {H₂ : ℤ → Submodule R N₂} {H₀ : ℤ → Submodule R N₀}
  {μ : M₁ →ₗ[R] M₂ →ₗ[R] M₀} {ν : N₁ →ₗ[R] N₂ →ₗ[R] N₀} {ε : ℤ}
  {hμdeg : ∀ {i j : ℤ} {a : M₁} {b : M₂}, a ∈ G₁ i → b ∈ G₂ j → μ a b ∈ G₀ (i + j + ε)}
  {hμL : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → ∀ b,
    D₀ (μ a b) = μ (D₁ a) b + negOnePowCast R i • μ a (D₂ b)}
  {hνdeg : ∀ {i j : ℤ} {a : N₁} {b : N₂}, a ∈ H₁ i → b ∈ H₂ j → ν a b ∈ H₀ (i + j + ε)}
  {hνL : ∀ {i : ℤ} {a : N₁}, a ∈ H₁ i → ∀ b,
    E₀ (ν a b) = ν (E₁ a) b + negOnePowCast R i • ν a (E₂ b)}
  {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂} {f₀ : M₀ →ₗ[R] N₀}
  {hf₁ : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → f₁ a ∈ H₁ i}
  {hf₁D : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → E₁ (f₁ a) = f₁ (D₁ a)}
  {hf₂ : ∀ {i : ℤ} {a : M₂}, a ∈ G₂ i → f₂ a ∈ H₂ i}
  {hf₂D : ∀ {i : ℤ} {a : M₂}, a ∈ G₂ i → E₂ (f₂ a) = f₂ (D₂ a)}
  {hf₀ : ∀ {i : ℤ} {a : M₀}, a ∈ G₀ i → f₀ a ∈ H₀ i}
  {hf₀D : ∀ {i : ℤ} {a : M₀}, a ∈ G₀ i → E₀ (f₀ a) = f₀ (D₀ a)}

/-- **Naturality of the product on cohomology.** Let `μ` and `ν` be products inducing products on
cohomology, and let `f₁`, `f₂`, `f₀` be degree-preserving maps commuting with the endomorphisms.
If `f₀ (μ a b) - ν (f₁ a) (f₂ b)` is a coboundary for all cocycles `a` and `b`, then the induced
maps on cohomology intertwine the two products. -/
theorem cohomologyMap_cohomologyProduct {i j k : ℤ} (hk : i + j + ε = k)
    (hnat : ∀ {a : M₁} {b : M₂}, a ∈ D₁.cocycles G₁ i → b ∈ D₂.cocycles G₂ j →
      f₀ (μ a b) - ν (f₁ a) (f₂ b) ∈ E₀.coboundaries H₀ k)
    (x : D₁.cohomology G₁ i) (y : D₂.cohomology G₂ j) :
    cohomologyMap f₀ hf₀ hf₀D k (cohomologyProduct μ hμdeg hμL hk x y) =
      cohomologyProduct ν hνdeg hνL hk (cohomologyMap f₁ hf₁ hf₁D i x)
        (cohomologyMap f₂ hf₂ hf₂D j y) := by
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  induction y using Submodule.Quotient.induction_on with | H b => ?_
  rw [cohomologyProduct_mk, cohomologyMap_mk, cohomologyMap_mk, cohomologyMap_mk,
    cohomologyProduct_mk, cohomology_mk_eq_mk_iff]
  exact hnat a.property b.property

variable {g₁ : N₁ →ₗ[R] M₁} {g₂ : N₂ →ₗ[R] M₂} {g₀ : N₀ →ₗ[R] M₀}
  {hg₁ : ∀ {i : ℤ} {a : N₁}, a ∈ H₁ i → g₁ a ∈ G₁ i}
  {hg₁D : ∀ {i : ℤ} {a : N₁}, a ∈ H₁ i → D₁ (g₁ a) = g₁ (E₁ a)}
  {hg₂ : ∀ {i : ℤ} {a : N₂}, a ∈ H₂ i → g₂ a ∈ G₂ i}
  {hg₂D : ∀ {i : ℤ} {a : N₂}, a ∈ H₂ i → D₂ (g₂ a) = g₂ (E₂ a)}
  {hg₀ : ∀ {i : ℤ} {a : N₀}, a ∈ H₀ i → g₀ a ∈ G₀ i}
  {hg₀D : ∀ {i : ℤ} {a : N₀}, a ∈ H₀ i → D₀ (g₀ a) = g₀ (E₀ a)}

/-- **Naturality of the product on cohomology for one-sided inverses.** Let `f₁`, `f₂`, `f₀`
induce maps on cohomology intertwining the products induced by `μ` and `ν`, and let `g₁`, `g₂`
induce right inverses of the maps induced by `f₁`, `f₂` and `g₀` a left inverse of the map induced
by `f₀`, as for homotopy inverses (`LinearMap.leftInverse_cohomologyMap`). Then the maps induced by
`g₁`, `g₂`, `g₀` intertwine the products in the other direction. -/
theorem cohomologyMap_cohomologyProduct_of_leftInverse {i j k : ℤ} (hk : i + j + ε = k)
    (hfg₁ : Function.RightInverse (cohomologyMap (G₁ := H₁) (G₀ := G₁) g₁ hg₁ hg₁D i)
      (cohomologyMap (G₁ := G₁) (G₀ := H₁) f₁ hf₁ hf₁D i))
    (hfg₂ : Function.RightInverse (cohomologyMap (G₁ := H₂) (G₀ := G₂) g₂ hg₂ hg₂D j)
      (cohomologyMap (G₁ := G₂) (G₀ := H₂) f₂ hf₂ hf₂D j))
    (hgf₀ : Function.LeftInverse (cohomologyMap (G₁ := H₀) (G₀ := G₀) g₀ hg₀ hg₀D k)
      (cohomologyMap (G₁ := G₀) (G₀ := H₀) f₀ hf₀ hf₀D k))
    (hnat : ∀ (x : D₁.cohomology G₁ i) (y : D₂.cohomology G₂ j),
      cohomologyMap f₀ hf₀ hf₀D k (cohomologyProduct μ hμdeg hμL hk x y) =
        cohomologyProduct ν hνdeg hνL hk (cohomologyMap f₁ hf₁ hf₁D i x)
          (cohomologyMap f₂ hf₂ hf₂D j y))
    (x : E₁.cohomology H₁ i) (y : E₂.cohomology H₂ j) :
    cohomologyMap g₀ hg₀ hg₀D k (cohomologyProduct ν hνdeg hνL hk x y) =
      cohomologyProduct μ hμdeg hμL hk (cohomologyMap g₁ hg₁ hg₁D i x)
        (cohomologyMap g₂ hg₂ hg₂D j y) := by
  conv_lhs => rw [← hfg₁ x, ← hfg₂ y, ← hnat]
  exact hgf₀ _

end Naturality

section Associativity

variable {R M₁ M₂ M₃ M₁₂ M₂₃ M₀ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  [AddCommGroup M₁₂] [Module R M₁₂] [AddCommGroup M₂₃] [Module R M₂₃]
  [AddCommGroup M₀] [Module R M₀]
  {D₁ : M₁ →ₗ[R] M₁} {D₂ : M₂ →ₗ[R] M₂} {D₃ : M₃ →ₗ[R] M₃} {D₁₂ : M₁₂ →ₗ[R] M₁₂}
  {D₂₃ : M₂₃ →ₗ[R] M₂₃} {D₀ : M₀ →ₗ[R] M₀}
  {G₁ : ℤ → Submodule R M₁} {G₂ : ℤ → Submodule R M₂} {G₃ : ℤ → Submodule R M₃}
  {G₁₂ : ℤ → Submodule R M₁₂} {G₂₃ : ℤ → Submodule R M₂₃} {G₀ : ℤ → Submodule R M₀}
  {μ : M₁ →ₗ[R] M₂ →ₗ[R] M₁₂} {μ' : M₁₂ →ₗ[R] M₃ →ₗ[R] M₀}
  {ν : M₂ →ₗ[R] M₃ →ₗ[R] M₂₃} {ν' : M₁ →ₗ[R] M₂₃ →ₗ[R] M₀} {ε ε' η η' : ℤ}
  {hμdeg : ∀ {i j : ℤ} {a : M₁} {b : M₂}, a ∈ G₁ i → b ∈ G₂ j → μ a b ∈ G₁₂ (i + j + ε)}
  {hμL : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → ∀ b,
    D₁₂ (μ a b) = μ (D₁ a) b + negOnePowCast R i • μ a (D₂ b)}
  {hμ'deg : ∀ {i j : ℤ} {a : M₁₂} {b : M₃}, a ∈ G₁₂ i → b ∈ G₃ j → μ' a b ∈ G₀ (i + j + ε')}
  {hμ'L : ∀ {i : ℤ} {a : M₁₂}, a ∈ G₁₂ i → ∀ b,
    D₀ (μ' a b) = μ' (D₁₂ a) b + negOnePowCast R i • μ' a (D₃ b)}
  {hνdeg : ∀ {i j : ℤ} {a : M₂} {b : M₃}, a ∈ G₂ i → b ∈ G₃ j → ν a b ∈ G₂₃ (i + j + η)}
  {hνL : ∀ {i : ℤ} {a : M₂}, a ∈ G₂ i → ∀ b,
    D₂₃ (ν a b) = ν (D₂ a) b + negOnePowCast R i • ν a (D₃ b)}
  {hν'deg : ∀ {i j : ℤ} {a : M₁} {b : M₂₃}, a ∈ G₁ i → b ∈ G₂₃ j → ν' a b ∈ G₀ (i + j + η')}
  {hν'L : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → ∀ b,
    D₀ (ν' a b) = ν' (D₁ a) b + negOnePowCast R i • ν' a (D₂₃ b)}

/-- **Associativity on cohomology.** Let `μ`, `μ'` and `ν`, `ν'` be products inducing products on
cohomology, composed in the two orders `μ' (μ a b) c` and `ν' a (ν b c)`. If the two composites
differ by a coboundary on cocycles of degrees `i`, `j`, `k`, then the induced products on
cohomology are associative: `([a] [b]) [c] = [a] ([b] [c])`. -/
theorem cohomologyProduct_assoc {i j k l l' m : ℤ} (hl : i + j + ε = l) (hm : l + k + ε' = m)
    (hl' : j + k + η = l') (hm' : i + l' + η' = m)
    (hassoc : ∀ {a : M₁} {b : M₂} {c : M₃}, a ∈ D₁.cocycles G₁ i → b ∈ D₂.cocycles G₂ j →
      c ∈ D₃.cocycles G₃ k → μ' (μ a b) c - ν' a (ν b c) ∈ D₀.coboundaries G₀ m)
    (x : D₁.cohomology G₁ i) (y : D₂.cohomology G₂ j) (z : D₃.cohomology G₃ k) :
    cohomologyProduct μ' hμ'deg hμ'L hm (cohomologyProduct μ hμdeg hμL hl x y) z =
      cohomologyProduct ν' hν'deg hν'L hm' x (cohomologyProduct ν hνdeg hνL hl' y z) := by
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  induction y using Submodule.Quotient.induction_on with | H b => ?_
  induction z using Submodule.Quotient.induction_on with | H c => ?_
  simp only [cohomologyProduct_mk]
  rw [cohomology_mk_eq_mk_iff]
  exact hassoc a.property b.property c.property

end Associativity

section Commutativity

variable {R M₁ M₂ M₀ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₀] [Module R M₀]
  {D₁ : M₁ →ₗ[R] M₁} {D₂ : M₂ →ₗ[R] M₂} {D₀ : M₀ →ₗ[R] M₀}
  {G₁ : ℤ → Submodule R M₁} {G₂ : ℤ → Submodule R M₂} {G₀ : ℤ → Submodule R M₀}
  {μ : M₁ →ₗ[R] M₂ →ₗ[R] M₀} {μ' : M₂ →ₗ[R] M₁ →ₗ[R] M₀} {ε ε' : ℤ}
  {hμdeg : ∀ {i j : ℤ} {a : M₁} {b : M₂}, a ∈ G₁ i → b ∈ G₂ j → μ a b ∈ G₀ (i + j + ε)}
  {hμL : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → ∀ b,
    D₀ (μ a b) = μ (D₁ a) b + negOnePowCast R i • μ a (D₂ b)}
  {hμ'deg : ∀ {i j : ℤ} {a : M₂} {b : M₁}, a ∈ G₂ i → b ∈ G₁ j → μ' a b ∈ G₀ (i + j + ε')}
  {hμ'L : ∀ {i : ℤ} {a : M₂}, a ∈ G₂ i → ∀ b,
    D₀ (μ' a b) = μ' (D₂ a) b + negOnePowCast R i • μ' a (D₁ b)}

/-- **Graded commutativity on cohomology.** Let `μ` and `μ'` be products inducing products on
cohomology, with their inputs in the two orders. If `μ a b - (-1)^(i j) μ' b a` is a coboundary
for all cocycles `a` and `b` of degrees `i` and `j`, then the induced products on cohomology
satisfy `[a] [b] = (-1)^(i j) [b] [a]`. -/
theorem cohomologyProduct_eq_negOnePowCast_smul_cohomologyProduct {i j k : ℤ}
    (hk : i + j + ε = k) (hk' : j + i + ε' = k)
    (hcomm : ∀ {a : M₁} {b : M₂}, a ∈ D₁.cocycles G₁ i → b ∈ D₂.cocycles G₂ j →
      μ a b - negOnePowCast R (i * j) • μ' b a ∈ D₀.coboundaries G₀ k)
    (x : D₁.cohomology G₁ i) (y : D₂.cohomology G₂ j) :
    cohomologyProduct μ hμdeg hμL hk x y =
      negOnePowCast R (i * j) • cohomologyProduct μ' hμ'deg hμ'L hk' y x := by
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  induction y using Submodule.Quotient.induction_on with | H b => ?_
  rw [cohomologyProduct_mk, cohomologyProduct_mk, ← Submodule.Quotient.mk_smul,
    cohomology_mk_eq_mk_iff]
  exact hcomm a.property b.property

end Commutativity

section Agreement

variable {R M₁ M₂ M₀ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₀] [Module R M₀]
  {D₁ : M₁ →ₗ[R] M₁} {D₂ : M₂ →ₗ[R] M₂} {D₀ : M₀ →ₗ[R] M₀}
  {G₁ : ℤ → Submodule R M₁} {G₂ : ℤ → Submodule R M₂} {G₀ : ℤ → Submodule R M₀}
  {μ μ' : M₁ →ₗ[R] M₂ →ₗ[R] M₀} {ε ε' : ℤ}
  {hμdeg : ∀ {i j : ℤ} {a : M₁} {b : M₂}, a ∈ G₁ i → b ∈ G₂ j → μ a b ∈ G₀ (i + j + ε)}
  {hμL : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → ∀ b,
    D₀ (μ a b) = μ (D₁ a) b + negOnePowCast R i • μ a (D₂ b)}
  {hμ'deg : ∀ {i j : ℤ} {a : M₁} {b : M₂}, a ∈ G₁ i → b ∈ G₂ j → μ' a b ∈ G₀ (i + j + ε')}
  {hμ'L : ∀ {i : ℤ} {a : M₁}, a ∈ G₁ i → ∀ b,
    D₀ (μ' a b) = μ' (D₁ a) b + negOnePowCast R i • μ' a (D₂ b)}

/-- **Products agreeing up to coboundaries induce the same product on cohomology.** Let `μ` and
`μ'` be products between the same modules inducing products on cohomology. If `μ a b - μ' a b` is
a coboundary for all cocycles `a` and `b` of degrees `i` and `j`, then the induced products
`H^i × H^j → H^k` are equal. -/
theorem cohomologyProduct_eq_of_sub_mem_coboundaries {i j k : ℤ} (hk : i + j + ε = k)
    (hk' : i + j + ε' = k)
    (hsub : ∀ {a : M₁} {b : M₂}, a ∈ D₁.cocycles G₁ i → b ∈ D₂.cocycles G₂ j →
      μ a b - μ' a b ∈ D₀.coboundaries G₀ k) :
    cohomologyProduct μ hμdeg hμL hk = cohomologyProduct μ' hμ'deg hμ'L hk' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  induction y using Submodule.Quotient.induction_on with | H b => ?_
  rw [cohomologyProduct_mk, cohomologyProduct_mk, cohomology_mk_eq_mk_iff]
  exact hsub a.property b.property

end Agreement

end LinearMap
