/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Center
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Basic identities for bilinear forms

Away from characteristic two a bilinear form cannot be both symmetric and alternating without
being zero: alternation at `x + y` gives `B x y + B y x = 0`, symmetry turns this into
`2 * B x y = 0`, and cancelling the `2` leaves `B x y = 0`.

That cancellation is all the hypothesis on the scalars there is: `2` has to be regular, and nothing
is asked of any other element, so the statement covers commutative semirings, and rings with zero
divisors elsewhere.  Over a field, or over any domain, `(IsRegular.of_ne_zero h).left` supplies the
hypothesis from `h : (2 : R) ≠ 0`.

A bilinear map with additively torsion-free values, such as an integral intersection form,
vanishes on elements of finite additive order, so its values depend on each argument only modulo
torsion. In particular, for a hyperbolic pair `v, t` of a `ℤ`-valued form (`v · v = t · t = 0`,
`v · t = t · v = 1`), every class `a v + c t` modulo torsion has square `2ac`, so the form is even
when `v, t` span modulo torsion.

For a left-separating alternating bilinear map on a module with a two-element basis, its value
on that basis has trivial scalar annihilator. This holds over any commutative semiring and for
maps valued in an arbitrary module.

## Main results

* `LinearMap.exists_apply_apply_eq_one_iff`: a bilinear pairing of two vector spaces attains the
  value one exactly when it is nonzero.
* `LinearMap.BilinForm.exists_eq_smul_one_of_commute_smulRight_flip`: commuting with all
  rank-one operators `z ↦ B z v • v` of a nonzero form forces an endomorphism to be scalar.

* `LinearMap.BilinForm.IsAlt.add_flip_eq_zero`: an alternating form and its flip sum to zero.
* `TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt`: a symmetric alternating form over a commutative
  semiring in which `2` is regular is zero.
* `TauCeti.BilinForm.nondegenerate_smul_iff`: scalar multiplication by a regular element
  preserves nondegeneracy.
* `TauCeti.BilinForm.nondegenerate_neg_iff`: negating a bilinear form preserves nondegeneracy.
* `Module.Basis.dualBasis_smul_apply`: the dual basis of a scalar multiple of a form.
* `LinearMap.BilinForm.restrict_eq_compl₁₂`: restriction is pullback along inclusion.
* `LinearMap.BilinForm.anisotropic_toQuadraticMap_iff`: anisotropy is diagonal vanishing
  only at zero.
* `LinearMap.BilinForm.nondegenerate_of_anisotropic`: an anisotropic diagonal implies
  nondegeneracy without symmetry.
* `LinearMap.BilinForm.anisotropic_toQuadraticMap_compl₁₂`: injective pullback preserves
  anisotropy of the diagonal.
* `LinearMap.BilinForm.anisotropic_toQuadraticMap_restrict`: an anisotropic form stays anisotropic
  on every submodule.
* `LinearMap.BilinForm.inf_eq_bot_of_forall_apply_self_eq_zero`: a subspace on which the diagonal
  has no nonzero zeros meets every subspace of isotropic vectors trivially.
* `LinearMap.BilinForm.compLeft_eq_comp`, `LinearMap.BilinForm.flip_eq_linearMap_flip`:
  `B.compLeft f` and `B.flip` as the corresponding operations on bilinear maps.
* `LinearMap.BilinForm.exists_transpose`: a nondegenerate form on a finite-dimensional space has
  a linear automorphism `τ` with `B (τ x) y = B y x`.
* `IsSMulRegular.isSymm_smul_iff`: rescaling by a scalar acting injectively on `R`
  preserves and reflects symmetry.
* `IsSMulRegular.isAlt_smul_iff`, `LinearMap.BilinForm.isAlt_units_smul_iff`: rescaling by a
  scalar acting injectively on `R`, in particular by a unit, preserves and reflects alternation.
* `LinearMap.BilinForm.exists_smul_eq_of_forall_dvd`: a form all of whose values are divisible
  by a regular element `a` is `a` times a form.
* `LinearMap.BilinForm.eq_of_smul_eq`: rescaling by a left-regular element determines a bilinear
  form uniquely.
* `LinearMap.BilinForm.flip_eq_smul_iff_restrict_of_exists_eq_smul`: a nonzero restriction
  determines the scalar when the flip of a bilinear form over a field is proportional to it.
* `LinearMap.BilinForm.IsRefl.compl₁₂`: pullback preserves reflexivity.
* `LinearMap.BilinForm.IsSymm.compl₁₂`: pullback preserves symmetry.
* `LinearMap.BilinForm.isSymm_of_finrank_eq_one`: a bilinear form on a free module of rank one is
  symmetric.
* `LinearMap.BilinForm.IsSymm.apply_add_self`: polarization of a symmetric bilinear form.
* `LinearMap.BilinForm.IsSymm.polar_toQuadraticMap`: the polar form of the quadratic form of a
  symmetric bilinear form `B` is `2 B`.
* `LinearMap.BilinForm.IsSymm.apply_toDual_symm_comm`: the inverse `V* → V` of a symmetric
  nondegenerate form is symmetric.
* `LinearMap.BilinForm.IsAlt.exists_sub_flip_eq`: on a projective module every alternating form
  is `B - B.flip` for some form `B`, in every characteristic.
* `LinearMap.BilinForm.IsSymm.exists_add_flip_eq`: on a projective module every symmetric form
  with even diagonal is `B + B.flip` for some form `B`, in every characteristic.
* `LinearMap.apply_eq_apply_of_isOfFinAddOrder_sub_left`,
  `LinearMap.apply_eq_apply_of_isOfFinAddOrder_sub_right`: a bilinear map with additively
  torsion-free values sees each argument only modulo elements of finite additive order.
* `LinearMap.BilinForm.apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub`: `x · x = 2ac` for
  `x = a v + c t` modulo torsion, where `v, t` is a hyperbolic pair of a `ℤ`-valued form.
* `LinearMap.IsRefl.apply_eq_zero_of_mem_ker`: a vector in the kernel of a reflexive form is
  orthogonal to every vector on either side.
* `LinearMap.BilinForm.even_apply_self_of_isOfFinAddOrder_span`: a `ℤ`-valued form spanned modulo
  torsion by a hyperbolic pair is even.
* `LinearMap.IsAlt.eq_zero_of_smul_apply_basis_eq_zero`: the value of a left-separating
  alternating bilinear map on a two-element basis has trivial scalar annihilator.
* `LinearMap.IsAlt.apply_smul_add_smul`: an alternating bilinear map on two combinations of a
  pair of vectors is the determinant of the coefficient matrix times its value on the pair, and
  `LinearMap.IsAlt.apply_smul_add_smul_det` its form with coefficients the columns of an
  endomorphism of `R × R`, and `LinearMap.IsAlt.apply_eq_det_smul_basis` its coordinate
  expansion in a two-element basis.
-/

public section

namespace LinearMap.IsAlt

/-- The value of a left-separating alternating bilinear map on a two-element basis has trivial
scalar annihilator, over any commutative semiring. -/
theorem eq_zero_of_smul_apply_basis_eq_zero {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (b : Module.Basis (Fin 2) R M) {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt)
    (hω : ω.SeparatingLeft) {r : R} (hr : r • ω (b 0) (b 1) = 0) : r = 0 := by
  have hb : r • b 0 = 0 := hω _ fun y ↦ by
    conv_lhs => rw [← b.sum_repr y]
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.smul_apply, halt (b 0), hr, smul_zero,
      add_zero]
  simpa using congr(b.repr $hb 0)

/-- An alternating bilinear map on two combinations `a v + b w` and `c v + d w` of a pair of
vectors is the determinant `a d - b c` of the coefficient matrix times its value on the pair. -/
theorem apply_smul_add_smul {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt) (v w : M)
    (a b c d : R) :
    ω (a • v + b • w) (c • v + d • w) = (a * d - b * c) • ω v w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, halt.self_eq_zero,
    smul_zero, zero_add, add_zero, ← halt.neg v w, smul_neg, sub_smul, mul_smul]
  rw [smul_comm d a, smul_comm c b, add_comm, ← sub_eq_add_neg]

/-- `LinearMap.IsAlt.apply_smul_add_smul` with coefficients the images of the coordinate
directions under an endomorphism `B` of `R × R`: the coefficient is `det B`. -/
theorem apply_smul_add_smul_det {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt)
    (B : (R × R) →ₗ[R] R × R) (v w : M) :
    ω ((B (1, 0)).1 • v + (B (1, 0)).2 • w) ((B (0, 1)).1 • v + (B (0, 1)).2 • w) =
      LinearMap.det B • ω v w := by
  rw [halt.apply_smul_add_smul, LinearMap.det_finTwoProd]

/-- Evaluating an alternating bilinear map on two vectors expanded in a two-element basis
gives the determinant of their coordinate matrix times the value on the basis pair. -/
theorem apply_eq_det_smul_basis {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] {ω : M →ₗ[R] M →ₗ[R] N} (hω : ω.IsAlt)
    (e : Module.Basis (Fin 2) R M) (v₁ v₂ : M) :
    ω v₁ v₂ = (e.repr v₁ 0 * e.repr v₂ 1 - e.repr v₁ 1 * e.repr v₂ 0) • ω (e 0) (e 1) := by
  conv_lhs => rw [← e.sum_repr v₁, ← e.sum_repr v₂, Fin.sum_univ_two, Fin.sum_univ_two]
  exact hω.apply_smul_add_smul (e 0) (e 1) _ _ _ _

end LinearMap.IsAlt

namespace LinearMap.BilinForm

/-- A vector is orthogonal to its image under the square of a skew-adjoint operator. -/
theorem IsAlt.apply_apply_apply_eq_zero_of_mem_skewAdjoint {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M} (hB : B.IsAlt) {X : Module.End R M}
    (hX : X ∈ B.skewAdjointSubmodule) (v : M) : B v (X (X v)) = 0 := by
  have h : B (X v) (X v) = -B v (X (X v)) := by
    simpa using (mem_skewAdjointSubmodule (B := B) X).mp hX v (X v)
  rw [hB.self_eq_zero] at h
  exact neg_eq_zero.mp h.symm

/-- A bilinear form on a free module of rank one over a commutative semiring is symmetric. -/
theorem isSymm_of_finrank_eq_one {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module.Free R M] (B : LinearMap.BilinForm R M)
    (h : Module.finrank R M = 1) : B.IsSymm := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
  · exact (isSymm_iff_basis (Module.basisUnique (Fin 1) h)).2 fun i j ↦ by
      rw [Subsingleton.elim i j]

/-- An alternating bilinear form is skew-symmetric, `B + B.flip = 0`, over any commutative
semiring (Mathlib's `LinearMap.IsAlt.neg` needs additive inverses). -/
theorem IsAlt.add_flip_eq_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {B : LinearMap.BilinForm R M} (hB : B.IsAlt) : B + B.flip = 0 := by
  ext x y
  have := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at this
  simpa [add_comm] using this

/-- Restriction to a submodule is pullback along its inclusion in both arguments. -/
theorem restrict_eq_compl₁₂ {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (W : Submodule R M) :
    B.restrict W = B.compl₁₂ W.subtype W.subtype := by
  rfl

/-- The diagonal of a bilinear form is anisotropic exactly when it vanishes only at zero. -/
theorem anisotropic_toQuadraticMap_iff {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (B : LinearMap.BilinForm R M) :
    B.toQuadraticMap.Anisotropic ↔ ∀ x, B x x = 0 → x = 0 := by
  simp only [QuadraticMap.Anisotropic, LinearMap.BilinMap.toQuadraticMap_apply]

/-- A bilinear form with anisotropic diagonal is nondegenerate, without symmetry. -/
theorem nondegenerate_of_anisotropic {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (B : LinearMap.BilinForm R M)
    (hB : B.toQuadraticMap.Anisotropic) : B.Nondegenerate :=
  ⟨LinearMap.BilinForm.separatingLeft_of_anisotropic hB,
    fun x hx ↦ (B.anisotropic_toQuadraticMap_iff.mp hB) x (hx x)⟩

/-- An injective pullback preserves anisotropy of the diagonal of a bilinear form. -/
theorem anisotropic_toQuadraticMap_compl₁₂ {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (B : LinearMap.BilinForm R M) (hB : B.toQuadraticMap.Anisotropic)
    (f : N →ₗ[R] M) (hf : Function.Injective f) :
    (LinearMap.BilinMap.toQuadraticMap (B.compl₁₂ f f)).Anisotropic := by
  rw [LinearMap.BilinMap.toQuadraticMap_comp_same]
  exact hB.comp f hf

/-- An anisotropic form, a positive definite one for instance, stays anisotropic on every
submodule. -/
theorem anisotropic_toQuadraticMap_restrict {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (B : LinearMap.BilinForm R M)
    (hB : B.toQuadraticMap.Anisotropic) (W : Submodule R M) :
    (B.restrict W).toQuadraticMap.Anisotropic :=
  B.anisotropic_toQuadraticMap_compl₁₂ hB _ W.injective_subtype

/-- Restriction to a submodule commutes with scalar multiplication of a bilinear form. -/
@[simp]
theorem restrict_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (r : R) (B : LinearMap.BilinForm R M) (N : Submodule R M) :
    (r • B).restrict N = r • B.restrict N := by
  ext x y
  simp

/-- Divisibility of self-pairings transports across a rescaling by a non-zero-divisor. -/
theorem forall_dvd_iff_of_smul_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {B C : LinearMap.BilinForm R M} {a : R} (ha : IsLeftRegular a) (hC : a • C = B) (r : R) :
    (∀ x, r ∣ C x x) ↔ ∀ x, r * a ∣ B x x := by
  subst B
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_comm r a, ha.dvd_cancel_left]

/-- Divisibility of self-pairings on a submodule `P` by `r * a` is equivalent to divisibility by
`r` for any `a`-rescaling `C` of `B.restrict P` when `a` is left-regular. -/
theorem forall_dvd_restrict_iff_of_smul_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} {P : Submodule R M} {C : LinearMap.BilinForm R P}
    {a : R} (ha : IsLeftRegular a) (hC : a • C = B.restrict P) (r : R) :
    (∀ x : P, r ∣ C x x) ↔ ∀ v ∈ P, r * a ∣ B v v := by
  rw [forall_dvd_iff_of_smul_eq ha hC r, Subtype.forall]
  simp [restrict_apply]

/-- Rescaling by a left-regular element determines a bilinear form uniquely. -/
theorem eq_of_smul_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {a : R} (ha : IsLeftRegular a) {B C₁ C₂ : LinearMap.BilinForm R M}
    (h₁ : a • C₁ = B) (h₂ : a • C₂ = B) : C₁ = C₂ :=
  LinearMap.ext₂ fun x y ↦ ha (by
    simpa using (LinearMap.congr_fun₂ h₁ x y).trans (LinearMap.congr_fun₂ h₂ x y).symm)

/-- Rescaling by a scalar `a` that acts injectively on `R`, such as a regular element of `R`,
neither creates nor destroys symmetry of a bilinear form. -/
@[simp]
theorem _root_.IsSMulRegular.isSymm_smul_iff {α R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Monoid α] [DistribMulAction α R] [SMulCommClass R α R] {a : α}
    (ha : IsSMulRegular R a)
    {C : LinearMap.BilinForm R M} : (a • C).IsSymm ↔ C.IsSymm :=
  ⟨fun hC ↦ ⟨fun x y ↦ ha (by simpa only [LinearMap.smul_apply] using hC.eq x y)⟩,
    IsSymm.smul a⟩

/-- Rescaling by a scalar `a` that acts injectively on `R`, such as a regular element of `R`,
neither creates nor destroys alternation of a bilinear form. -/
@[simp]
theorem _root_.IsSMulRegular.isAlt_smul_iff {α R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Monoid α] [DistribMulAction α R] [SMulCommClass R α R] {a : α}
    (ha : IsSMulRegular R a)
    {C : LinearMap.BilinForm R M} : (a • C).IsAlt ↔ C.IsAlt :=
  ⟨fun hC x ↦ ha (by simpa only [LinearMap.smul_apply, smul_zero] using hC x), IsAlt.smul a⟩

/-- Scaling a bilinear form by a unit does not change whether it is alternating. -/
@[simp]
theorem isAlt_units_smul_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (u : Rˣ) (B : LinearMap.BilinForm R M) : (u • B).IsAlt ↔ B.IsAlt :=
  (IsSMulRegular.all u).isAlt_smul_iff

/-- If `a` is a regular element dividing every value of `B`, then `B` is `a` times a bilinear
form. -/
theorem exists_smul_eq_of_forall_dvd {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} {a : R} (ha : IsLeftRegular a)
    (h : ∀ x y, a ∣ B x y) : ∃ C : LinearMap.BilinForm R M, a • C = B := by
  -- `B` factors through multiplication by `a`, an injective endomorphism of `R` whose range
  -- contains every value of `B`.
  have hi : Function.Injective (DistribSMul.toLinearMap R R a) :=
    fun r s hrs ↦ ha (by simpa using hrs)
  refine ⟨B.codRestrict₂ _ hi fun x y ↦ ?_, LinearMap.ext₂ fun x y ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h x y
    exact LinearMap.mem_range.mpr ⟨c, by simp [hc]⟩
  · simpa using B.codRestrict₂_apply _ hi _ x y

/-- A subspace on whose nonzero vectors the diagonal of a bilinear form does not vanish meets every
subspace of isotropic vectors (those `x` with `B x x = 0`) trivially. -/
theorem inf_eq_bot_of_forall_apply_self_eq_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} {N W : Submodule R M}
    (hN : ∀ x ∈ N, x ≠ 0 → B x x ≠ 0) (hW : ∀ x ∈ W, B x x = 0) : N ⊓ W = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx ↦ by_contra fun hx0 ↦
    hN x (Submodule.mem_inf.1 hx).1 hx0 (hW x (Submodule.mem_inf.1 hx).2)

/-- `B.compLeft f` is the composition `B ∘ₗ f` of linear maps. -/
theorem compLeft_eq_comp {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (f : M →ₗ[R] M) : B.compLeft f = B ∘ₗ f := by
  ext x y
  simp [compLeft_apply]

/-- The transpose `B.flip` of a bilinear form is the transpose `LinearMap.flip B` of the
underlying bilinear map. -/
theorem flip_eq_linearMap_flip {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) : B.flip = LinearMap.flip B := by
  ext x y
  simp

/-- For a nondegenerate bilinear form `B` on a finite-dimensional vector space there is a linear
automorphism `τ` with `B (τ x) y = B y x`: the composite of `B.flip.toDual` with the inverse of
`B.toDual`. -/
theorem exists_transpose {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) :
    ∃ τ : V ≃ₗ[K] V, ∀ x y, B (τ x) y = B y x :=
  ⟨B.flip.toDual hB.flip ≪≫ₗ (B.toDual hB).symm, fun x y ↦ by simp [toDual_def]⟩

end LinearMap.BilinForm

namespace LinearMap.BilinForm.IsRefl

/-- Pullback along a linear map preserves reflexivity of a bilinear form. -/
theorem compl₁₂ {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {B : LinearMap.BilinForm R M}
    (hB : B.IsRefl) (f : N →ₗ[R] M) : (B.compl₁₂ f f).IsRefl := by
  intro x y h
  simp only [LinearMap.compl₁₂_apply] at h ⊢
  exact hB _ _ h

end LinearMap.BilinForm.IsRefl

namespace LinearMap.BilinForm.IsSymm

/-- Pullback along a linear map preserves symmetry of a bilinear form. -/
theorem compl₁₂ {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {B : LinearMap.BilinForm R M}
    (hB : LinearMap.BilinForm.IsSymm B) (f : N →ₗ[R] M) :
    LinearMap.BilinForm.IsSymm (B.compl₁₂ f f) :=
  ⟨fun x y ↦ hB.eq (f x) (f y)⟩

/-- Polarization of a symmetric bilinear form over a commutative semiring. -/
theorem apply_add_self {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} (hB : B.IsSymm) (x y : M) :
    B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
  simp only [map_add, LinearMap.add_apply, hB.eq y x]
  ring

/-- The polar form of the quadratic form `x ↦ B x x` of a symmetric bilinear form `B` is `2 B`. -/
theorem polar_toQuadraticMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} (hB : B.IsSymm) (x y : M) :
    QuadraticMap.polar B.toQuadraticMap x y = 2 * B x y := by
  rw [LinearMap.BilinMap.polar_toQuadraticMap, hB.eq y x, two_mul]

/-- **The inverse of a symmetric form is symmetric.** For a symmetric nondegenerate form `B` on a
finite-dimensional space, the inverse of `x ↦ B x` satisfies `ν (B⁻¹ ν') = ν' (B⁻¹ ν)` for all
covectors `ν` and `ν'`. -/
theorem apply_toDual_symm_comm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.IsSymm)
    (hB' : B.Nondegenerate) (ν ν' : Module.Dual K V) :
    ν ((B.toDual hB').symm ν') = ν' ((B.toDual hB').symm ν) := by
  rw [← LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB') ν,
    ← LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB') ν', hB.eq]

end LinearMap.BilinForm.IsSymm

namespace LinearMap.BilinForm.IsAlt

/-- On a free module, an alternating form is `B - B.flip` for the strictly upper triangular part
`B` of the form with respect to a well-ordered basis. -/
private theorem exists_sub_flip_eq_of_free {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [Module.Free R M] {A : LinearMap.BilinForm R M} (hA : A.IsAlt) :
    ∃ B : LinearMap.BilinForm R M, B - B.flip = A := by
  classical
  let b := Module.Free.chooseBasis R M
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  let B : LinearMap.BilinForm R M :=
    b.constr R fun i => b.constr R fun j => if i < j then A (b i) (b j) else 0
  have key (i j) : B (b i) (b j) = if i < j then A (b i) (b j) else 0 := by
    simp [B, Module.Basis.constr_basis]
  refine ⟨B, LinearMap.BilinForm.ext_basis b fun i j => ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, key]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt]
  · simp [hA.self_eq_zero]
  · -- polarization: `A (b i + b j) (b i + b j) = 0` gives `A (b i) (b j) = -A (b j) (b i)`
    have h0 := hA.self_eq_zero (b i + b j)
    simp only [map_add, LinearMap.add_apply, hA.self_eq_zero, zero_add, add_zero] at h0
    simp only [h, h.not_gt, ↓reduceIte, zero_sub]
    linear_combination -h0

/-- **Every alternating form on a projective module is `B - B.flip` for some form `B`**, in every
characteristic and in any rank. -/
theorem exists_sub_flip_eq {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [Module.Projective R M] {A : LinearMap.BilinForm R M} (hA : A.IsAlt) :
    ∃ B : LinearMap.BilinForm R M, B - B.flip = A := by
  -- `M` is a retract `M → (M →₀ R) → M` of a free module, where the strictly upper triangular
  -- part of the pulled-back form in a well-ordered basis works.
  obtain ⟨s, hπ⟩ := Module.projective_def.mp ‹Module.Projective R M›
  set π := Finsupp.linearCombination R (_root_.id : M → M)
  obtain ⟨B, hB⟩ := exists_sub_flip_eq_of_free (A := A.compl₁₂ π π) fun z => hA (π z)
  refine ⟨B.compl₁₂ s s, LinearMap.ext₂ fun x y => ?_⟩
  simpa [hπ x, hπ y] using LinearMap.congr_fun₂ hB (s x) (s y)

end LinearMap.BilinForm.IsAlt

namespace LinearMap.BilinForm.IsSymm

/-- On a free module, a symmetric form with even diagonal is `B + B.flip` for the upper triangular
form `B` with respect to a well-ordered basis whose diagonal entries are halves of those of the
given form. -/
private theorem exists_add_flip_eq_of_free {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module.Free R M] {A : LinearMap.BilinForm R M} (hA : A.IsSymm)
    (heven : ∀ x, Even (A x x)) : ∃ B : LinearMap.BilinForm R M, B + B.flip = A := by
  classical
  let b := Module.Free.chooseBasis R M
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  choose h hh using fun i => heven (b i)
  let B : LinearMap.BilinForm R M :=
    b.constr R fun i => b.constr R fun j =>
      if i = j then h i else if i < j then A (b i) (b j) else 0
  have key (i j) : B (b i) (b j) =
      if i = j then h i else if i < j then A (b i) (b j) else 0 := by
    simp [B, Module.Basis.constr_basis]
  refine ⟨B, LinearMap.BilinForm.ext_basis b fun i j => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.BilinForm.flip_apply, key]
  rcases lt_trichotomy i j with h' | rfl | h'
  · simp [h', h'.ne, h'.ne', h'.not_gt]
  · simp [hh]
  · simp [h'.ne', h'.ne, h', h'.not_gt, hA.eq (b j) (b i)]

/-- **A symmetric form with even diagonal on a projective module is `B + B.flip`** for some
form `B`, in every characteristic and in any rank. Conversely `B + B.flip` is symmetric
(`LinearMap.BilinForm.isSymm_add_flip`) and its diagonal `B x x + B x x` is even. -/
theorem exists_add_flip_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module.Projective R M] {A : LinearMap.BilinForm R M} (hA : A.IsSymm)
    (heven : ∀ x, Even (A x x)) : ∃ B : LinearMap.BilinForm R M, B + B.flip = A := by
  -- `M` is a retract `M → (M →₀ R) → M` of a free module, where the free case applies to the
  -- pulled-back form.
  obtain ⟨s, hπ⟩ := Module.projective_def.mp ‹Module.Projective R M›
  set π := Finsupp.linearCombination R (_root_.id : M → M)
  obtain ⟨B, hB⟩ := exists_add_flip_eq_of_free (A := A.compl₁₂ π π) (hA.compl₁₂ π)
    fun z => heven (π z)
  refine ⟨B.compl₁₂ s s, LinearMap.ext₂ fun x y => ?_⟩
  simpa [hπ x, hπ y] using LinearMap.congr_fun₂ hB (s x) (s y)

end LinearMap.BilinForm.IsSymm

namespace LinearMap

variable {R M N P : Type*} [CommSemiring R] [AddCommGroup P] [IsAddTorsionFree P] [Module R P]

/-- A bilinear map with additively torsion-free values sees its left argument only modulo
elements of finite additive order. -/
theorem apply_eq_apply_of_isOfFinAddOrder_sub_left [AddCommGroup M] [Module R M]
    [AddCommMonoid N] [Module R N]
    (B : M →ₗ[R] N →ₗ[R] P) {x x' : M} (h : IsOfFinAddOrder (x - x')) (y : N) :
    B x y = B x' y := by
  simpa [sub_eq_zero] using ((B.flip y).toAddMonoidHom.isOfFinAddOrder h).eq_zero'

/-- A bilinear map with additively torsion-free values sees its right argument only modulo
elements of finite additive order. -/
theorem apply_eq_apply_of_isOfFinAddOrder_sub_right [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] N →ₗ[R] P) {y y' : N} (h : IsOfFinAddOrder (y - y')) (x : M) :
    B x y = B x y' := by
  simpa [sub_eq_zero] using ((B x).toAddMonoidHom.isOfFinAddOrder h).eq_zero'

/-- A vector in the kernel of a reflexive sesquilinear form is orthogonal to every vector on
either side; in particular `B y x = 0`. -/
theorem IsRefl.apply_eq_zero_of_mem_ker {R₁ M₁ : Type*} [CommSemiring R₁] [AddCommMonoid M₁]
    [Module R₁ M₁] [AddCommMonoid M] [Module R M] {I₁ I₂ : R₁ →+* R}
    {B : M₁ →ₛₗ[I₁] M₁ →ₛₗ[I₂] M} (hB : B.IsRefl) (y : M₁) {x : M₁} (hx : x ∈ ker B) :
    B y x = 0 :=
  hB x y <| LinearMap.congr_fun (mem_ker.1 hx) y

end LinearMap

namespace LinearMap.BilinForm

variable {H : Type*} [AddCommGroup H] [Module ℤ H] {B : LinearMap.BilinForm ℤ H} {v t x : H}
  {a c : ℤ}

/-- A class `x = a v + c t` modulo torsion, for a hyperbolic pair `v, t` of a `ℤ`-valued form,
has square `2ac`. -/
theorem apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub (hv : B v v = 0) (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1) (hx : IsOfFinAddOrder (x - (a • v + c • t))) :
    B x x = 2 * a * c := by
  rw [B.apply_eq_apply_of_isOfFinAddOrder_sub_left hx,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_right hx]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv, ht,
    hvt, htv]
  ring

/-- If every class is an integral combination of a hyperbolic pair `v, t` modulo torsion, the
`ℤ`-valued form is even. -/
theorem even_apply_self_of_isOfFinAddOrder_span (hv : B v v = 0) (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) (x : H) :
    Even (B x x) := by
  obtain ⟨a, c, hx⟩ := hspan x
  rw [apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub hv ht hvt htv hx, mul_assoc]
  exact even_two_mul _

end LinearMap.BilinForm

namespace TauCeti

open LinearMap (BilinForm)

namespace BilinForm

/-- **Away from characteristic two a symmetric alternating form is zero**: symmetry and alternation
force `2 * B x y = 0`, and a regular `2` cancels. -/
theorem eq_zero_of_isSymm_of_isAlt {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (h2 : IsLeftRegular (2 : R)) {B : BilinForm R M} (hsymm : B.IsSymm)
    (halt : B.IsAlt) : B = 0 := by
  refine LinearMap.ext₂ fun x y ↦ h2 ?_
  -- alternation at `x + y` gives `B x y + B y x = 0`, and symmetry turns `B y x` into `B x y`
  have h := halt.self_eq_zero (x + y)
  simp only [map_add, LinearMap.add_apply, halt.self_eq_zero, zero_add, add_zero,
    hsymm.eq y x] at h
  simpa [two_mul] using h

/-- A scalar multiple of a bilinear form by a regular element is nondegenerate if and only if
the original form is nondegenerate. -/
@[simp]
theorem nondegenerate_smul_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : BilinForm R M} {c : R} (hc : IsRegular c) :
    (c • B).Nondegenerate ↔ B.Nondegenerate := by
  -- `c • B` and `B` vanish at the same pairs, since `c` is regular
  have h (x y : M) : (c • B) x y = 0 ↔ B x y = 0 := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hc.left.mul_left_eq_zero_iff]
  simp only [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight, h]

/-- Negating a bilinear form preserves nondegeneracy. -/
@[simp]
theorem nondegenerate_neg_iff {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] {B : BilinForm R M} :
    (-B).Nondegenerate ↔ B.Nondegenerate := by
  rw [← neg_one_smul R B]
  exact nondegenerate_smul_iff (isUnit_neg_one : IsUnit (-1 : R)).isRegular

end BilinForm

end TauCeti

namespace LinearMap.BilinForm

/-- If the flip of a bilinear form over a field is proportional to the form, its scalar is
detected on any subspace where the restriction is nonzero. No Lie action, finite-dimensionality
or nondegeneracy is required. -/
theorem flip_eq_smul_iff_restrict_of_exists_eq_smul {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {B : LinearMap.BilinForm K M}
    (hflip : ∃ c : K, B.flip = c • B) (W : Submodule K M) (hW : B.restrict W ≠ 0)
    (s : K) : B.flip = s • B ↔ (B.restrict W).flip = s • B.restrict W := by
  have restrict (c : K) (h : B.flip = c • B) :
      (B.restrict W).flip = c • B.restrict W := by
    ext x y
    simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.BilinForm.flip_apply,
      LinearMap.domRestrict_apply, LinearMap.smul_apply] using
      congrArg (fun F : LinearMap.BilinForm K M ↦ F x y) h
  refine ⟨restrict s, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := hflip
  have cancel : Function.Injective (fun c : K ↦ c • B.restrict W) :=
    smul_left_injective K (m := B.restrict W) hW
  have hcs : c = s := cancel ((restrict c hc).symm.trans h)
  exact hcs ▸ hc

end LinearMap.BilinForm

namespace Module.Basis

/-- The basis dual to `b` for a nonzero scalar multiple `c • B` of a nondegenerate bilinear form
is `c⁻¹` times the basis dual to `b` for `B`. -/
@[simp]
theorem dualBasis_smul_apply {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (c : K) (hc : c ≠ 0) (i : ι) :
    LinearMap.BilinForm.dualBasis (c • B)
        ((TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)).mpr hB) b i =
      c⁻¹ • LinearMap.BilinForm.dualBasis B hB b i := by
  -- `c⁻¹ • B.dualBasis hB b` pairs with `b` under `c • B` as the dual basis does
  refine congrFun (((c • B).dualBasis_eq_iff _ b fun i ↦ c⁻¹ • B.dualBasis hB b i).mpr
    fun i j ↦ ?_) i
  simp [LinearMap.BilinForm.apply_dualBasis_left, hc]

end Module.Basis

/-- A bilinear pairing of two vector spaces attains the value one exactly when it is nonzero. -/
theorem LinearMap.exists_apply_apply_eq_one_iff {K V W : Type*} [Semifield K] [AddCommMonoid V]
    [Module K V] [AddCommMonoid W] [Module K W] {B : V →ₗ[K] W →ₗ[K] K} :
    (∃ p q, B p q = 1) ↔ B ≠ 0 := by
  constructor
  · rintro ⟨p, q, h⟩ rfl
    simp at h
  · intro hB
    obtain ⟨p, hp⟩ : ∃ p, B p ≠ 0 := DFunLike.ne_iff.mp hB
    obtain ⟨q, hq⟩ := (LinearMap.surjective_iff_ne_zero.mpr hp) 1
    exact ⟨p, q, hq⟩

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

/-- An endomorphism commuting with all `z ↦ B z v • v` for a nonzero bilinear form is scalar.
The form may be degenerate and the vector space may be infinite-dimensional. -/
theorem exists_eq_smul_one_of_commute_smulRight_flip {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : BilinForm K V} (hB : B ≠ 0) (G : Module.End K V)
    (hG : ∀ v, Commute G ((B.flip v).smulRight v)) : ∃ c : K, G = c • 1 := by
  obtain ⟨p, q, hpq⟩ := exists_apply_apply_eq_one_iff.2 hB
  have h (z v : V) : B z v • G v = B (G z) v • v := by
    simpa only [mul_apply_eq_comp, smulRight_apply, flip_apply, map_smul] using
      LinearMap.congr_fun (hG v).eq z
  apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
  intro v
  suffices ∃ a : K, G v = a • v by
    obtain ⟨a, ha⟩ := this
    rw [LinearIndependent.pair_iff]
    push Not
    exact ⟨a, -1, by rw [ha, neg_one_smul, add_neg_cancel], by simp⟩
  by_cases hv : ∃ z, B z v ≠ 0
  · obtain ⟨z, hz⟩ := hv
    refine ⟨B (G ((B z v)⁻¹ • z)) v, ?_⟩
    have he := h ((B z v)⁻¹ • z) v
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hz, one_smul]
      using he
  · push Not at hv
    refine ⟨B (G p) q, ?_⟩
    have hq : G q = B (G p) q • q := by simpa only [hpq, one_smul] using h p q
    simpa only [map_add, hv, zero_add, hpq, one_smul, smul_add, hq, add_left_inj]
      using h p (v + q)

end LinearMap.BilinForm
