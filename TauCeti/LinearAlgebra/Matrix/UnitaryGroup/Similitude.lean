/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Similitude groups of a sesquilinear form in matrix coordinates

Let `A` be a commutative algebra over a commutative semiring `K`, let `σ : A →+* A` be a ring
endomorphism and let `Q` be a square matrix over `A`, the Gram matrix of the `σ`-sesquilinear form
`B(x, y) = σ(x)ᵀ Q y`. A **similitude** of `Q` with multiplier `c ∈ Kˣ` is an invertible matrix `g`
with `σ(g)ᵀ Q g = c Q`, that is, with `B(g x, g y) = c B(x, y)` for all `x, y`. The pairs `(g, c)`
form a subgroup `Matrix.similitudeGroupOf K σ Q` of `GL n A × Kˣ`, and the multiplier is a group
homomorphism to `Kˣ` whose kernel consists of the isometries of `Q`.

This is the group of points of a unitary similitude group. For a CM field `F` with complex
conjugation `σ`, the antidiagonal skew-hermitian matrix `Q` and a commutative `ℚ`-algebra `R`, the
points over `R` of the unitary similitude group of the skew-hermitian space `F^{2n}` are
`similitudeGroupOf R σ_R Q` over `A = F ⊗_ℚ R` with `σ_R = σ ⊗ id`; the multiplier is the
similitude character, and its kernel is the unitary group. Taking for `K` the ring of
`σ`-invariant elements of `A` gives instead the similitudes with any `σ`-invariant multiplier.
When `A` is a star ring and `σ` is its conjugation, the kernel is the unitary group
`Matrix.unitaryGroupOf Q` of the form (`Matrix.similitudeGroupOf.range_ofUnitaryGroupOf`). Over a
commutative ring this is the matrix form of the similitude group `LinearMap.similitudeGroup` of the
sesquilinear map `Matrix.toLinearMapₛₗ₂' A σ (RingHom.id A) Q`
(`Matrix.mem_similitudeGroupOf_iff_mem_similitudeGroup`).

Over a finite separable extension of fields `F / K` with a `K`-algebra endomorphism `σ` of `F`,
being a similitude with multiplier in `K` can be read off the `K`-valued form
`Tr_{F/K} B(x, y)` (`Matrix.sesqTraceForm`): `(g, c)` is a similitude exactly when
`Tr B(g x, g y) = c Tr B(x, y)` for all `x, y`
(`Matrix.mem_similitudeGroupOf_iff_sesqTraceForm`), since the trace form of `F / K` is
nondegenerate.

## Main definitions

* `Matrix.similitudeGroupOf K σ Q`: the pairs `(g, c) ∈ GL n A × Kˣ` with `σ(g)ᵀ Q g = c Q`.
* `Matrix.similitudeGroupOf.toGL`, `Matrix.similitudeGroupOf.multiplier`: the two projections,
  as group homomorphisms.
* `Matrix.similitudeGroupOf.ofUnitaryGroupOf`: for a star ring, the inclusion `g ↦ (g, 1)` of the
  unitary group of `Q`.
* `Matrix.sesqTraceForm K σ Q`: the `K`-bilinear form `(x, y) ↦ Tr_{A/K}(σ(x)ᵀ Q y)`.

## Main results

* `Matrix.mem_similitudeGroupOf_iff_forall`: similitudes are the matrices multiplying every value
  of the form by the multiplier.
* `Matrix.mem_similitudeGroupOf_iff_mem_similitudeGroup`: the comparison with
  `LinearMap.similitudeGroup`.
* `Matrix.mk_one_mem_similitudeGroupOf_iff`: the elements of multiplier `1` are the isometries.
* `Matrix.similitudeGroupOf.range_ofUnitaryGroupOf`: for a star ring the unitary group is the
  kernel of the multiplier.
* `Matrix.similitudeGroupOf.toGL_injective`: for an invertible `Q` over a nonempty index type and
  an injective `algebraMap K A`, a similitude is determined by its matrix.
* `Matrix.mk_scalar_mem_similitudeGroupOf`: a scalar matrix `a` is a similitude with multiplier
  `σ(a) a`.
* `Matrix.mem_similitudeGroupOf_iff_transpose_mul_mul_map`: for an involutive `K`-algebra map `σ`
  fixing `Q`, the defining equation may equally be written `gᵀ Q σ(g) = c Q`.
* `Matrix.mem_similitudeGroupOf_iff_sesqTraceForm`: over a finite separable field extension,
  similitudes are detected by the trace form.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

namespace Matrix

open GeneralLinearGroup

variable {n A : Type*} [Fintype n] [DecidableEq n] [CommSemiring A]

section Group

variable (K : Type*) [CommSemiring K] [Algebra K A] (σ : A →+* A) (Q : Matrix n n A)

/-- The **similitude group** of the `σ`-sesquilinear form `B(x, y) = σ(x)ᵀ Q y` with multipliers in
`Kˣ`: the pairs `(g, c)` of an invertible matrix `g` and a unit `c` of `K` with
`σ(g)ᵀ Q g = c Q`. For the antidiagonal skew-hermitian form of a CM field this is the group of
points of the quasi-split unitary similitude group, `c` being the similitude factor. -/
def similitudeGroupOf : Subgroup (GL n A × Kˣ) where
  carrier := {p | ((p.1 : Matrix n n A).map σ)ᵀ * Q * p.1 = (p.2 : K) • Q}
  one_mem' := by simp [Matrix.map_one _ (map_zero σ) (map_one σ)]
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.map_mul,
      transpose_mul] at hp hq ⊢
    calc ((q.1 : Matrix n n A).map σ)ᵀ * ((p.1 : Matrix n n A).map σ)ᵀ * Q * (p.1 * q.1)
        = ((q.1 : Matrix n n A).map σ)ᵀ * (((p.1 : Matrix n n A).map σ)ᵀ * Q * p.1) * q.1 := by
          simp only [Matrix.mul_assoc]
      _ = ((p.2 : K) * q.2) • Q := by
          rw [hp, Matrix.mul_smul, Matrix.smul_mul, hq, smul_smul]
  inv_mem' {p} hp := by
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv] at hp ⊢
    have hσ : ((p.1 : Matrix n n A).map σ) * ((↑p.1⁻¹ : Matrix n n A).map σ) = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero σ) (map_one σ)]
    calc ((↑p.1⁻¹ : Matrix n n A).map σ)ᵀ * Q * ↑p.1⁻¹
        = (↑p.2⁻¹ : K) • (((↑p.1⁻¹ : Matrix n n A).map σ)ᵀ * ((p.2 : K) • Q) * ↑p.1⁻¹) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]
      _ = (↑p.2⁻¹ : K) • Q := by
          rw [← hp]
          congr 1
          calc ((↑p.1⁻¹ : Matrix n n A).map σ)ᵀ * (((p.1 : Matrix n n A).map σ)ᵀ * Q * p.1) *
                ↑p.1⁻¹
              = (((p.1 : Matrix n n A).map σ) * ((↑p.1⁻¹ : Matrix n n A).map σ))ᵀ * Q *
                  ((p.1 : Matrix n n A) * ↑p.1⁻¹) := by
                simp only [transpose_mul, Matrix.mul_assoc]
            _ = Q := by rw [hσ, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

variable {K σ Q}

/-- Membership in `similitudeGroupOf K σ Q` is the equation `σ(g)ᵀ Q g = c Q`. -/
@[simp]
theorem mem_similitudeGroupOf_iff {p : GL n A × Kˣ} :
    p ∈ similitudeGroupOf K σ Q ↔ ((p.1 : Matrix n n A).map σ)ᵀ * Q * p.1 = (p.2 : K) • Q :=
  Iff.rfl

/-- **Similitudes multiply the form by their multiplier.** A pair `(g, c)` lies in
`similitudeGroupOf K σ Q` exactly when `B(g x, g y) = c B(x, y)` for the `σ`-sesquilinear form
`B(x, y) = σ(x)ᵀ Q y` and all `x, y`. -/
theorem mem_similitudeGroupOf_iff_forall {p : GL n A × Kˣ} :
    p ∈ similitudeGroupOf K σ Q ↔ ∀ x y : n → A,
      (σ ∘ ((p.1 : Matrix n n A) *ᵥ x)) ⬝ᵥ (Q *ᵥ ((p.1 : Matrix n n A) *ᵥ y)) =
        algebraMap K A p.2 * ((σ ∘ x) ⬝ᵥ (Q *ᵥ y)) := by
  rw [mem_similitudeGroupOf_iff, ← algebraMap_smul A (p.2 : K) Q, transpose_map_mul_mul_eq_smul_iff]

/-- The elements of multiplier `1` are the isometries `σ(g)ᵀ Q g = Q` of the form. -/
theorem mk_one_mem_similitudeGroupOf_iff {g : GL n A} :
    (g, 1) ∈ similitudeGroupOf K σ Q ↔ ((g : Matrix n n A).map σ)ᵀ * Q * g = Q := by
  simp

/-- **Scalar similitudes.** A scalar matrix `a` is a similitude with multiplier `c` whenever
`σ(a) a = c`; for instance the image of `r ∈ Kˣ`, if fixed by `σ`, has multiplier `r²`. -/
theorem mk_scalar_mem_similitudeGroupOf {a : Aˣ} {c : Kˣ} (h : σ a * a = algebraMap K A c) :
    (GeneralLinearGroup.scalar n a, c) ∈ similitudeGroupOf K σ Q := by
  rw [mem_similitudeGroupOf_iff, coe_scalar, ← algebraMap_smul A (c : K) Q, ← h]
  ext i j
  simp [scalar_apply, mul_comm, mul_left_comm]

/-- **Comparison with `LinearMap.similitudeGroup`.** Over a commutative ring, `(g, c)` lies in
`similitudeGroupOf K σ Q` exactly when the linear automorphism `x ↦ g x` together with `c` lies in
the similitude group of the sesquilinear map `Matrix.toLinearMapₛₗ₂' A σ (RingHom.id A) Q`. -/
theorem mem_similitudeGroupOf_iff_mem_similitudeGroup {A : Type*} [CommRing A] [Algebra K A]
    {σ : A →+* A} {Q : Matrix n n A} {p : GL n A × Kˣ} :
    p ∈ similitudeGroupOf K σ Q ↔
      (LinearMap.GeneralLinearGroup.generalLinearEquiv A (n → A) (GeneralLinearGroup.toLin p.1),
        p.2) ∈ (toLinearMapₛₗ₂' A σ (RingHom.id A) Q).similitudeGroup K := by
  rw [mem_similitudeGroupOf_iff_forall, LinearMap.mem_similitudeGroup_iff]
  refine forall₂_congr fun x y ↦ ?_
  simp only [toLinearMapₛₗ₂'_apply', LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    GeneralLinearGroup.toLin_apply, mulVecLin_apply, Units.smul_def, Algebra.smul_def]

namespace similitudeGroupOf

variable (K σ Q)

/-- The matrix of a similitude, as a group homomorphism. -/
def toGL : similitudeGroupOf K σ Q →* GL n A :=
  (MonoidHom.fst _ _).comp (similitudeGroupOf K σ Q).subtype

/-- The **multiplier** (similitude factor) of a similitude, as a group homomorphism. -/
def multiplier : similitudeGroupOf K σ Q →* Kˣ :=
  (MonoidHom.snd _ _).comp (similitudeGroupOf K σ Q).subtype

variable {K σ Q}

@[simp]
theorem toGL_apply (p : similitudeGroupOf K σ Q) :
    toGL K σ Q p = (p : GL n A × Kˣ).1 := (rfl)

@[simp]
theorem multiplier_apply (p : similitudeGroupOf K σ Q) :
    multiplier K σ Q p = (p : GL n A × Kˣ).2 := (rfl)

/-- A similitude is determined by its matrix and its multiplier. -/
@[ext]
theorem ext {p q : similitudeGroupOf K σ Q} (h₁ : toGL K σ Q p = toGL K σ Q q)
    (h₂ : multiplier K σ Q p = multiplier K σ Q q) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A similitude scales the Gram matrix by its multiplier. -/
theorem transpose_map_mul_mul_eq_smul (p : similitudeGroupOf K σ Q) :
    (((toGL K σ Q p : GL n A) : Matrix n n A).map σ)ᵀ * Q * (toGL K σ Q p : GL n A) =
      (multiplier K σ Q p : K) • Q :=
  p.property

/-- **A similitude is determined by its matrix** once `Q` is invertible, the index type is
nonempty and `algebraMap K A` is injective: then `c Q = σ(g)ᵀ Q g` determines `c`. Over the empty
index type every unit of `K` is the multiplier of the identity. -/
theorem toGL_injective [Nonempty n] (hQ : IsUnit Q)
    (hK : Function.Injective (algebraMap K A)) : Function.Injective (toGL K σ Q) := by
  intro p q h
  refine ext h (Units.ext (hK ?_))
  have hpq : (algebraMap K A (multiplier K σ Q p) • (1 : Matrix n n A)) * Q =
      (algebraMap K A (multiplier K σ Q q) • (1 : Matrix n n A)) * Q := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, algebraMap_smul,
      algebraMap_smul, ← transpose_map_mul_mul_eq_smul, ← transpose_map_mul_mul_eq_smul, h]
  obtain ⟨i⟩ := ‹Nonempty n›
  simpa using congrFun (congrFun (hQ.mul_left_injective hpq) i) i

end similitudeGroupOf

end Group

/-! ### The unitary group of a star ring as the kernel of the multiplier -/

namespace similitudeGroupOf

variable (K : Type*) [CommSemiring K] [Algebra K A] [StarRing A] (Q : Matrix n n A)

/-- For a star ring, the inclusion `g ↦ (g, 1)` of the unitary group `star g * Q * g = Q` of `Q`
into its similitude group for the conjugation `starRingEnd A`. -/
def ofUnitaryGroupOf : unitaryGroupOf Q →* similitudeGroupOf K (starRingEnd A) Q where
  toFun g := ⟨((g : GL n A), 1), by
    rw [mk_one_mem_similitudeGroupOf_iff, transpose_map_starRingEnd, ← star_eq_conjTranspose]
    exact mem_unitaryGroupOf_iff.mp g.property⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one 1).symm)

@[simp]
theorem coe_ofUnitaryGroupOf (g : unitaryGroupOf Q) :
    (ofUnitaryGroupOf K Q g : GL n A × Kˣ) = ((g : GL n A), 1) := (rfl)

/-- The inclusion of the unitary group into the similitude group is injective. -/
theorem ofUnitaryGroupOf_injective : Function.Injective (ofUnitaryGroupOf K Q) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun p : similitudeGroupOf K (starRingEnd A) Q ↦
    (p : GL n A × Kˣ).1) h)

/-- **The unitary group is the kernel of the multiplier.** For a star ring, the similitudes of
multiplier `1` for the conjugation `starRingEnd A` are exactly the elements of
`Matrix.unitaryGroupOf Q`. -/
theorem range_ofUnitaryGroupOf :
    (ofUnitaryGroupOf K Q).range = (multiplier K (starRingEnd A) Q).ker := by
  ext p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    rw [MonoidHom.mem_ker, multiplier_apply, coe_ofUnitaryGroupOf]
  · have hp1 : (p : GL n A × Kˣ).2 = 1 := by rwa [MonoidHom.mem_ker, multiplier_apply] at hp
    have hmem := p.property
    rw [mem_similitudeGroupOf_iff, hp1, Units.val_one, one_smul,
      transpose_map_starRingEnd, ← star_eq_conjTranspose] at hmem
    exact ⟨⟨(p : GL n A × Kˣ).1, mem_unitaryGroupOf_iff.mpr hmem⟩,
      Subtype.ext (Prod.ext rfl hp1.symm)⟩

end similitudeGroupOf

/-! ### The defining equation in the transposed orientation -/

section Involution

variable {K : Type*} [CommSemiring K] [Algebra K A] {σ : A →ₐ[K] A} {Q : Matrix n n A}

/-- **The transposed orientation.** If `σ` is an involutive `K`-algebra map fixing `Q`, then
`(g, c)` is a similitude exactly when `gᵀ Q σ(g) = c Q`, the form `B'(x, y) = xᵀ Q σ(y)` being
scaled instead. -/
theorem mem_similitudeGroupOf_iff_transpose_mul_mul_map (hσ : Function.Involutive σ)
    (hQ : Q.map σ = Q) {p : GL n A × Kˣ} :
    p ∈ similitudeGroupOf K (σ : A →+* A) Q ↔
      (p.1 : Matrix n n A)ᵀ * Q * (p.1 : Matrix n n A).map σ = (p.2 : K) • Q := by
  have hmap (M : Matrix n n A) :
      (((M.map σ)ᵀ * Q * M).map σ) = Mᵀ * Q * M.map σ := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, map_map, hσ.comp_self, map_id, hQ]
  have hsmul : ((p.2 : K) • Q).map σ = (p.2 : K) • Q := by
    conv_rhs => rw [← hQ]
    ext i j
    simp
  rw [mem_similitudeGroupOf_iff, ← (map_injective hσ.injective).eq_iff, AlgHom.coe_toRingHom,
    hmap, hsmul]

end Involution

/-! ### The trace form -/

section Trace

variable (K : Type*) {F : Type*} [CommRing K] [CommRing F] [Algebra K F]

omit [DecidableEq n] in
/-- The **trace form** of the `σ`-sesquilinear form of `Q`: the `K`-bilinear form
`(x, y) ↦ Tr_{F/K}(σ(x)ᵀ Q y)` on `n → F`, for a `K`-algebra endomorphism `σ` of `F`. For complex
conjugation on a CM field `F`, `K = ℚ` and the antidiagonal skew-hermitian matrix `Q`, this is the
alternating form `tr_{F/ℚ} ⟨x, y⟩` of the unitary similitude datum. -/
noncomputable def sesqTraceForm (σ : F →ₐ[K] F) (Q : Matrix n n F) :
    LinearMap.BilinForm K (n → F) :=
  LinearMap.mk₂ K (fun x y ↦ Algebra.trace K F ((σ ∘ x) ⬝ᵥ (Q *ᵥ y)))
    (fun x x' y ↦ by
      rw [show σ ∘ (x + x') = σ ∘ x + σ ∘ x' from funext fun _ ↦ map_add σ _ _, add_dotProduct,
        map_add])
    (fun c x y ↦ by
      rw [show σ ∘ (c • x) = c • (σ ∘ x) from funext fun _ ↦ map_smul σ _ _, smul_dotProduct,
        map_smul])
    (fun x y y' ↦ by rw [mulVec_add, dotProduct_add, map_add])
    (fun c x y ↦ by rw [mulVec_smul, dotProduct_smul, map_smul])

variable {K}

omit [DecidableEq n] in
@[simp]
theorem sesqTraceForm_apply (σ : F →ₐ[K] F) (Q : Matrix n n F) (x y : n → F) :
    sesqTraceForm K σ Q x y = Algebra.trace K F ((σ ∘ x) ⬝ᵥ (Q *ᵥ y)) := (rfl)

/-- **Similitudes are detected by the trace form.** For a finite separable extension of fields
`F / K` and a `K`-algebra endomorphism `σ` of `F`, a pair `(g, c) ∈ GL n F × Kˣ` is a similitude of
`Q` exactly when it scales the `K`-valued trace form by `c`, since the trace form of `F / K` is
nondegenerate. -/
theorem mem_similitudeGroupOf_iff_sesqTraceForm {K F : Type*} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] {σ : F →ₐ[K] F} {Q : Matrix n n F}
    {p : GL n F × Kˣ} :
    p ∈ similitudeGroupOf K (σ : F →+* F) Q ↔ ∀ x y : n → F,
      sesqTraceForm K σ Q ((p.1 : Matrix n n F) *ᵥ x) ((p.1 : Matrix n n F) *ᵥ y) =
        (p.2 : K) • sesqTraceForm K σ Q x y := by
  simp only [mem_similitudeGroupOf_iff_forall, AlgHom.coe_toRingHom, sesqTraceForm_apply]
  refine ⟨fun h x y ↦ by rw [h, ← Algebra.smul_def, map_smul], fun h x y ↦ ?_⟩
  -- scaling `y` by `a ∈ F` scales both sides by `a`, so their difference is orthogonal to all of
  -- `F` for the trace form
  refine sub_eq_zero.mp ((traceForm_nondegenerate K F).1 _ fun a ↦ ?_)
  have ha := h x (a • y)
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul] at ha
  rw [Algebra.traceForm_apply, sub_mul, map_sub, sub_eq_zero, mul_comm _ a, ha, mul_assoc,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm a]

end Trace

end Matrix
