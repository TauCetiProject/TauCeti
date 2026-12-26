/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.K2
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Quotient

/-!
# The boundary map `K₂(R ⧸ I) → K₁(R, I)`

Let `f : R →+* S` be a surjective homomorphism of associative unital rings, with kernel the
two-sided ideal `I`; the main case is the quotient map `R → R ⧸ I`. The homomorphism of Steinberg
groups `St(f) : St(R) → St(S)` is surjective, so every element `x` of `K₂(S) ⊆ St(S)` lifts to some
`y ∈ St(R)`. The image of `y` in `GL_∞(R)` reduces to the image of `x` in `GL_∞(S)`, which is the
identity, so it lies in the congruence subgroup `GL_∞(R, I)`. Its class in the relative group
`K₁(R, I) = GL_∞(R, I) / E_∞(R, I)` is the **boundary** `∂ x`.

The class does not depend on the lift. Two lifts differ by an element of the kernel of `St(f)`,
which is the normal closure of the roots `x_{ij}(a)` with `a ∈ I`
(`TauCeti.IndexedSteinbergGroup.ker_map_of_surjective`), and `St(R) → GL_∞(R)` carries this normal
closure onto the relative elementary subgroup `E_∞(R, I)`
(`TauCeti.SteinbergGroup.map_toStableGL_rootNormalClosure`,
`TauCeti.SteinbergGroup.map_toStableGL_ker_map`). Since `St(R)` maps onto `E_∞(R)`
rather than onto `GL_∞(R)`, this uses that `E_∞(R, I)` is also the normal closure of the
elementary matrices with parameter in `I` inside `E_∞(R)`.

The boundary continues the exact sequence `K₁(R, I) → K₁(R) → K₁(R ⧸ I)` of
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal` to the left:

```text
K₂(R) ──K₂(f)──▶ K₂(R ⧸ I) ──∂──▶ K₁(R, I) ──▶ K₁(R) ──K₁(f)──▶ K₁(R ⧸ I)
```

is exact at `K₂(R ⧸ I)`, at `K₁(R, I)` and at `K₁(R)`. At `K₂(R ⧸ I)`: if `∂ x` vanishes, the image
of a lift `y` is the image of some `k` in the kernel of `St(f)`, and `y k⁻¹` is a lift of `x`
lying in `K₂(R)`. At `K₁(R, I)`: a class of `K₁(R, I)` vanishing in `K₁(R)` is represented by an
elementary matrix congruent to `1`, which is the image of some `y ∈ St(R)`, and then `St(f)(y)`
lies in `K₂(R ⧸ I)` with boundary the given class.

## Main definitions

* `TauCeti.AlgebraicK2.boundary`: the boundary homomorphism `K₂(S) → K₁(R, ker f)` of a
  surjective ring homomorphism `f : R →+* S`.
* `TauCeti.AlgebraicK2.quotientBoundary`: the boundary homomorphism `K₂(R ⧸ I) → K₁(R, I)` of a
  two-sided ideal `I`, the boundary of the quotient map transported along `ker (R → R ⧸ I) = I`.

## Main results

* `TauCeti.SteinbergGroup.map_toStableGL_rootNormalClosure`: `St(R) → GL_∞(R)` maps the normal
  closure of the roots with coefficient in `I` onto `E_∞(R, I)`.
* `TauCeti.SteinbergGroup.map_toStableGL_ker_map`: for surjective `f`, `St(R) → GL_∞(R)` maps the
  kernel of `St(f)` onto `E_∞(R, ker f)`.
* `TauCeti.AlgebraicK2.boundary_mk`: the boundary of `St(f)(y) ∈ K₂(S)` is the class of the image
  of `y` in `GL_∞(R)`, whatever the lift `y`.
* `TauCeti.AlgebraicK2.exists_eq_mk_of_surjective`: for surjective `f`, every element of `K₂(S)`
  has the form `St(f)(y)`, so `boundary_mk` applies to it.
* `TauCeti.AlgebraicK2.mulExact_map_boundary`: exactness of `K₂(R) → K₂(S) → K₁(R, ker f)` at
  `K₂(S)`.
* `TauCeti.AlgebraicK2.mulExact_boundary_toAlgebraicK1`: exactness of
  `K₂(S) → K₁(R, ker f) → K₁(R)` at `K₁(R, ker f)`.
* `TauCeti.AlgebraicK2.map_surjective_iff_toAlgebraicK1_injective`,
  `TauCeti.AlgebraicK2.map_mk'_surjective_iff_toAlgebraicK1_injective`: `K₂(R) → K₂(R ⧸ I)` is
  surjective exactly when `K₁(R, I) → K₁(R)` is injective.
* `TauCeti.idealAlgebraicK1.toAlgebraicK1_ker_injective_of_subsingleton`,
  `TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_subsingleton`: `K₁(R, I) → K₁(R)` is
  injective when `K₂(R ⧸ I)` is trivial.
* `TauCeti.AlgebraicK2.quotientBoundary_mk`, `TauCeti.AlgebraicK2.mulExact_map_quotientBoundary`,
  `TauCeti.AlgebraicK2.mulExact_quotientBoundary_toAlgebraicK1`: the same statements for the
  quotient form `K₂(R ⧸ I) → K₁(R, I)`, which continue
  `TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map_mk'` to the left.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §6.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Theorem 5.7.1.
-/

public section

noncomputable section

open TwoSidedIdeal

namespace TauCeti

open StableGeneralLinearGroup

variable {R S : Type*} [Ring R] [Ring S]

namespace SteinbergGroup

/-- The canonical homomorphism `St(R) → GL_∞(R)` carries the normal closure of the roots
`x_{ij}(a)` with `a ∈ I` onto the relative elementary subgroup `E_∞(R, I)`. -/
theorem map_toStableGL_rootNormalClosure (I : TwoSidedIdeal R) :
    (IndexedSteinbergGroup.rootNormalClosure ℕ (I : Set R)).map (toStableGL R) =
      relativeElementarySubgroup I := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 <|
    IndexedSteinbergGroup.rootNormalClosure_le_iff.2 fun i j hij a ha ↦ ?_) ?_
  · rw [Subgroup.mem_comap, toStableGL_x]
    exact stableTransvection_mem_relativeElementarySubgroup _ ha
  · -- Both sides are images of normal closures under `St(R) → E_∞(R) → GL_∞(R)`.
    rw [relativeElementarySubgroup_eq_map_normalClosure, ← subtype_comp_toElementarySubgroup,
      ← Subgroup.map_map]
    refine Subgroup.map_mono ?_
    have : ((IndexedSteinbergGroup.rootNormalClosure ℕ (I : Set R)).map
        (toElementarySubgroup R)).Normal :=
      Subgroup.Normal.map inferInstance _ toElementarySubgroup_surjective
    refine Subgroup.normalClosure_le_normal ?_
    rintro ⟨g, hg⟩ ⟨⟨⟨i, j⟩, hij⟩, a, ha, rfl⟩
    exact ⟨_, IndexedSteinbergGroup.x_mem_rootNormalClosure hij ha,
      Subtype.ext ((coe_toElementarySubgroup _).trans (toStableGL_x hij a))⟩

/-- For a surjective ring homomorphism `f : R →+* S`, the canonical homomorphism
`St(R) → GL_∞(R)` carries the kernel of `St(f) : St(R) → St(S)` onto `E_∞(R, ker f)`. -/
theorem map_toStableGL_ker_map {f : R →+* S} (hf : Function.Surjective f) :
    (IndexedSteinbergGroup.map (ι := ℕ) f).ker.map (toStableGL R) =
      relativeElementarySubgroup (ker f) := by
  rw [IndexedSteinbergGroup.ker_map_of_surjective hf, ← map_toStableGL_rootNormalClosure]
  congr 2
  ext
  simp [mem_ker]

/-- An element of `St(R)` whose image in `St(S)` lies in `K₂(S)` maps into the congruence subgroup
`GL_∞(R, ker f)`. -/
theorem toStableGL_mem_congruenceSubgroup_ker (f : R →+* S) {y : SteinbergGroup R}
    (hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker) :
    toStableGL R y ∈ congruenceSubgroup (ker f) := by
  rwa [← ker_map, MonoidHom.mem_ker, ← toStableGL_map]

end SteinbergGroup

namespace AlgebraicK2

open SteinbergGroup

variable {f : R →+* S} (hf : Function.Surjective f)

/-- The class in `K₁(R, ker f)` of the image in `GL_∞(R)` of an element of `St(R)` lifting
`K₂(S)`. -/
private def liftClass (f : R →+* S) :
    (toStableGL S).ker.comap (IndexedSteinbergGroup.map f) →* idealAlgebraicK1 (ker f) :=
  (idealAlgebraicK1.mk (ker f)).comp
    (((toStableGL R).comp (Subgroup.subtype _)).codRestrict _ fun y ↦
      toStableGL_mem_congruenceSubgroup_ker f y.property)

/-- `liftClass f y` is the class in `K₁(R, ker f)` of the image of `y` in `GL_∞(R)`. -/
private theorem liftClass_apply (y : (toStableGL S).ker.comap (IndexedSteinbergGroup.map f)) :
    liftClass f y = idealAlgebraicK1.mk (ker f)
      ⟨toStableGL R y, toStableGL_mem_congruenceSubgroup_ker f y.property⟩ := by
  simp [liftClass, MonoidHom.codRestrict_apply]

include hf in
/-- Lifts of the identity of `K₂(S)` have trivial class: they lie in the kernel of `St(f)`, whose
image in `GL_∞(R)` is `E_∞(R, ker f)`. -/
private theorem ker_subgroupComap_le_ker_liftClass :
    ((IndexedSteinbergGroup.map f).subgroupComap (toStableGL S).ker).ker ≤ (liftClass f).ker := by
  intro y hy
  have hk : IndexedSteinbergGroup.map f (y : SteinbergGroup R) = 1 :=
    (MonoidHom.subgroupComap_apply_coe _ _ y).symm.trans
      (congrArg Subtype.val (MonoidHom.mem_ker.1 hy))
  rw [MonoidHom.mem_ker, liftClass_apply, idealAlgebraicK1.mk_eq_one_iff,
    ← map_toStableGL_ker_map hf]
  exact Subgroup.mem_map_of_mem _ (MonoidHom.mem_ker.2 hk)

/-- The **boundary homomorphism** `K₂(S) → K₁(R, ker f)` of a surjective ring homomorphism
`f : R →+* S`: an element of `K₂(S) ⊆ St(S)` is lifted to `St(R)`, and the image of the lift in
`GL_∞(R)` is congruent to `1` modulo `ker f`; its class in `K₁(R, ker f)` does not depend on the
lift (`TauCeti.AlgebraicK2.boundary_mk`). For the quotient map `R → R ⧸ I`, whose kernel is `I`
(`TwoSidedIdeal.ker_ringCon_mk'`), this gives the boundary `K₂(R ⧸ I) → K₁(R, I)`
(`TauCeti.AlgebraicK2.quotientBoundary`). -/
def boundary : AlgebraicK2 S →* idealAlgebraicK1 (ker f) :=
  ((IndexedSteinbergGroup.map f).subgroupComap (toStableGL S).ker).liftOfSurjective
    ((IndexedSteinbergGroup.map f).subgroupComap_surjective _
      (IndexedSteinbergGroup.map_surjective hf))
    ⟨liftClass f, ker_subgroupComap_le_ker_liftClass hf⟩

/-- **The boundary does not depend on the lift.** For every `y ∈ St(R)` whose image `St(f)(y)`
lies in `K₂(S)`, the boundary of `St(f)(y)` is the class in `K₁(R, ker f)` of the image of `y` in
`GL_∞(R)`. -/
@[simp]
theorem boundary_mk (y : SteinbergGroup R)
    (hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker) :
    boundary hf (⟨IndexedSteinbergGroup.map f y, hy⟩ : AlgebraicK2 S) =
      idealAlgebraicK1.mk (ker f) ⟨toStableGL R y, toStableGL_mem_congruenceSubgroup_ker f hy⟩ := by
  have hx : (⟨IndexedSteinbergGroup.map f y, hy⟩ : AlgebraicK2 S) =
      (IndexedSteinbergGroup.map f).subgroupComap (toStableGL S).ker ⟨y, hy⟩ :=
    Subtype.ext (MonoidHom.subgroupComap_apply_coe _ (toStableGL S).ker ⟨y, hy⟩).symm
  rw [hx, boundary, MonoidHom.liftOfRightInverse_comp_apply, liftClass_apply]

include hf in
/-- For surjective `f`, every element of `K₂(S)` is `St(f)(y)` for some `y ∈ St(R)`. Together
with `TauCeti.AlgebraicK2.boundary_mk` this computes the boundary of an arbitrary element. -/
theorem exists_eq_mk_of_surjective (x : AlgebraicK2 S) :
    ∃ (y : SteinbergGroup R) (hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker),
      x = ⟨IndexedSteinbergGroup.map f y, hy⟩ := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := (IndexedSteinbergGroup.map f).subgroupComap_surjective _
    (IndexedSteinbergGroup.map_surjective hf) x
  exact ⟨y, hy, Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)⟩

/-- **Exactness of `K₂(R) → K₂(S) → K₁(R, ker f)` at `K₂(S)`** for a surjective ring homomorphism
`f`: an element of `K₂(S)` has trivial boundary exactly when it comes from `K₂(R)`. -/
theorem mulExact_map_boundary : Function.MulExact (map f) (boundary hf) := by
  intro x
  obtain ⟨y, hy, rfl⟩ := exists_eq_mk_of_surjective hf x
  rw [boundary_mk, idealAlgebraicK1.mk_eq_one_iff, ← map_toStableGL_ker_map hf]
  constructor
  · -- Correct the lift `y` by an element `k` of the kernel of `St(f)` with the same image.
    rintro ⟨k, hk, hyk⟩
    refine ⟨⟨y * k⁻¹, ?_⟩, Subtype.ext ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hyk, mul_inv_cancel]
    · rw [coe_map_apply, map_mul, map_inv, MonoidHom.mem_ker.1 hk, inv_one, mul_one]
  · rintro ⟨z, hz⟩
    rw [Subtype.ext_iff, coe_map_apply] at hz
    refine ⟨y * (z : SteinbergGroup R)⁻¹, MonoidHom.mem_ker.2 ?_, ?_⟩
    · rw [map_mul, map_inv, hz, mul_inv_cancel]
    · rw [map_mul, map_inv, toStableGL_coe, inv_one, mul_one]

/-- **Exactness of `K₂(S) → K₁(R, ker f) → K₁(R)` at `K₁(R, ker f)`** for a surjective ring
homomorphism `f`: a class of `K₁(R, ker f)` dies in `K₁(R)` exactly when it is a boundary. -/
theorem mulExact_boundary_toAlgebraicK1 :
    Function.MulExact (boundary hf) (idealAlgebraicK1.toAlgebraicK1 (ker f)) := by
  intro z
  obtain ⟨⟨g, hg⟩, rfl⟩ := idealAlgebraicK1.mk_surjective z
  rw [idealAlgebraicK1.toAlgebraicK1_mk_eq_one_iff, ← range_toStableGL]
  constructor
  · -- An elementary representative lifts to `St(R)`, and the lift reduces into `K₂(S)`.
    rintro ⟨y, rfl⟩
    have hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker := by
      rwa [MonoidHom.mem_ker, toStableGL_map, ← MonoidHom.mem_ker, ker_map]
    exact ⟨⟨_, hy⟩, boundary_mk hf y hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := exists_eq_mk_of_surjective hf x
    rw [boundary_mk, idealAlgebraicK1.mk_eq_mk_iff] at hx
    have he := relativeElementarySubgroup_le_elementarySubgroup hx
    rw [← range_toStableGL] at he
    simpa using mul_mem (MonoidHom.mem_range.2 ⟨y, rfl⟩) he

/-- The boundary vanishes on the image of `K₂(R)`. -/
@[simp]
theorem boundary_map (x : AlgebraicK2 R) : boundary hf (map f x) = 1 :=
  ((mulExact_map_boundary hf) (map f x)).2 ⟨x, rfl⟩

/-- Boundaries vanish in `K₁(R)`. -/
@[simp]
theorem toAlgebraicK1_boundary (x : AlgebraicK2 S) :
    idealAlgebraicK1.toAlgebraicK1 (ker f) (boundary hf x) = 1 :=
  ((mulExact_boundary_toAlgebraicK1 hf) (boundary hf x)).2 ⟨x, rfl⟩

include hf in
/-- For a surjective ring homomorphism `f : R →+* S`, the map `K₂(R) → K₂(S)` is surjective exactly
when `K₁(R, ker f) → K₁(R)` is injective. -/
theorem map_surjective_iff_toAlgebraicK1_injective :
    Function.Surjective (map f) ↔
      Function.Injective (idealAlgebraicK1.toAlgebraicK1 (ker f)) :=
  (mulExact_map_boundary hf).surjective_iff_injective (mulExact_boundary_toAlgebraicK1 hf)

/-! ### The quotient form `K₂(R ⧸ I) → K₁(R, I)` -/

section Quotient

variable (I : TwoSidedIdeal R)

/-- The **boundary homomorphism** `K₂(R ⧸ I) → K₁(R, I)` of a two-sided ideal `I`: the boundary
`TauCeti.AlgebraicK2.boundary` of the quotient map `R → R ⧸ I`, transported along the equality
`ker (R → R ⧸ I) = I` (`TwoSidedIdeal.ker_ringCon_mk'`). -/
def quotientBoundary : AlgebraicK2 I.ringCon.Quotient →* idealAlgebraicK1 I :=
  (idealAlgebraicK1.map (RingHom.id R) fun _ hx ↦ (mem_comap _).2 ((ker_ringCon_mk' I).le hx)).comp
    (boundary I.ringCon.mk'_surjective)

/-- The boundary of `St(R → R ⧸ I)(y) ∈ K₂(R ⧸ I)` is the class in `K₁(R, I)` of the image of `y`
in `GL_∞(R)`, whatever the lift `y`. -/
@[simp]
theorem quotientBoundary_mk (y : SteinbergGroup R)
    (hy : IndexedSteinbergGroup.map I.ringCon.mk' y ∈ (toStableGL I.ringCon.Quotient).ker) :
    quotientBoundary I (⟨IndexedSteinbergGroup.map I.ringCon.mk' y, hy⟩ : AlgebraicK2 _) =
      idealAlgebraicK1.mk I
        ⟨toStableGL R y, ker_ringCon_mk' I ▸ toStableGL_mem_congruenceSubgroup_ker _ hy⟩ := by
  rw [quotientBoundary, MonoidHom.comp_apply, boundary_mk, idealAlgebraicK1.map_mk]
  simp

/-- A property of the boundary of `R → R ⧸ I`, stated for an arbitrary target ideal, transfers to
`quotientBoundary I`: generalising the ideal `ker (R → R ⧸ I) = I` turns the transport into the
identity. -/
private theorem quotientBoundary_of_boundary
    {P : ∀ J : TwoSidedIdeal R, (AlgebraicK2 I.ringCon.Quotient →* idealAlgebraicK1 J) → Prop}
    (h : P _ (boundary I.ringCon.mk'_surjective)) : P I (quotientBoundary I) := by
  suffices key : ∀ (J : TwoSidedIdeal R) (hJ : ker I.ringCon.mk' = J),
      P J ((idealAlgebraicK1.map (RingHom.id R) fun _ hx ↦ (mem_comap _).2 (hJ.le hx)).comp
        (boundary I.ringCon.mk'_surjective)) from
    key I (ker_ringCon_mk' I)
  rintro _ rfl
  rwa [idealAlgebraicK1.map_id, MonoidHom.id_comp]

/-- **Exactness of `K₂(R) → K₂(R ⧸ I) → K₁(R, I)` at `K₂(R ⧸ I)`**: an element of `K₂(R ⧸ I)` has
trivial boundary exactly when it comes from `K₂(R)`. -/
theorem mulExact_map_quotientBoundary :
    Function.MulExact (map I.ringCon.mk') (quotientBoundary I) :=
  quotientBoundary_of_boundary I (P := fun _ g ↦ Function.MulExact (map I.ringCon.mk') g)
    (mulExact_map_boundary _)

/-- **Exactness of `K₂(R ⧸ I) → K₁(R, I) → K₁(R)` at `K₁(R, I)`**: a class of `K₁(R, I)` dies in
`K₁(R)` exactly when it is a boundary. This continues
`TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map_mk'` to the left. -/
theorem mulExact_quotientBoundary_toAlgebraicK1 :
    Function.MulExact (quotientBoundary I) (idealAlgebraicK1.toAlgebraicK1 I) :=
  quotientBoundary_of_boundary I
    (P := fun J g ↦ Function.MulExact g (idealAlgebraicK1.toAlgebraicK1 J))
    (mulExact_boundary_toAlgebraicK1 _)

/-- The boundary `K₂(R ⧸ I) → K₁(R, I)` vanishes on the image of `K₂(R)`. -/
@[simp]
theorem quotientBoundary_map (x : AlgebraicK2 R) : quotientBoundary I (map I.ringCon.mk' x) = 1 :=
  ((mulExact_map_quotientBoundary I) (map I.ringCon.mk' x)).2 ⟨x, rfl⟩

/-- Boundaries of `K₂(R ⧸ I)` vanish in `K₁(R)`. -/
@[simp]
theorem toAlgebraicK1_quotientBoundary (x : AlgebraicK2 I.ringCon.Quotient) :
    idealAlgebraicK1.toAlgebraicK1 I (quotientBoundary I x) = 1 :=
  ((mulExact_quotientBoundary_toAlgebraicK1 I) (quotientBoundary I x)).2 ⟨x, rfl⟩

/-- The map `K₂(R) → K₂(R ⧸ I)` is surjective exactly when `K₁(R, I) → K₁(R)` is injective. -/
theorem map_mk'_surjective_iff_toAlgebraicK1_injective :
    Function.Surjective (map I.ringCon.mk') ↔
      Function.Injective (idealAlgebraicK1.toAlgebraicK1 I) :=
  (mulExact_map_quotientBoundary I).surjective_iff_injective
    (mulExact_quotientBoundary_toAlgebraicK1 I)

end Quotient

end AlgebraicK2

namespace idealAlgebraicK1

variable {R S : Type*} [Ring R] [Ring S]

/-- For a surjective ring homomorphism `f : R →+* S` with `K₂(S)` trivial, the forgetful map
`K₁(R, ker f) → K₁(R)` is injective. -/
theorem toAlgebraicK1_ker_injective_of_subsingleton {f : R →+* S} (hf : Function.Surjective f)
    [Subsingleton (AlgebraicK2 S)] : Function.Injective (toAlgebraicK1 (ker f)) :=
  (AlgebraicK2.map_surjective_iff_toAlgebraicK1_injective hf).1
    (Function.surjective_to_subsingleton _)

/-- For a two-sided ideal `I` with `K₂(R ⧸ I)` trivial, the forgetful map `K₁(R, I) → K₁(R)` is
injective. -/
theorem toAlgebraicK1_injective_of_subsingleton (I : TwoSidedIdeal R)
    [Subsingleton (AlgebraicK2 I.ringCon.Quotient)] : Function.Injective (toAlgebraicK1 I) :=
  (AlgebraicK2.map_mk'_surjective_iff_toAlgebraicK1_injective I).1
    (Function.surjective_to_subsingleton _)

end idealAlgebraicK1

end TauCeti
