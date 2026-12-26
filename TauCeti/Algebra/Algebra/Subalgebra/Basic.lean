/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Subalgebras over different base rings, and division by natural numbers

Mathlib's `Subalgebra.equivOfEq` identifies two equal subalgebras of an algebra `A` over one and
the same base ring `R`. Two subalgebras of `A` over *different* base rings cannot be equal, since
they live in different types, but they can still have the same underlying set, and then they are
the same subsemiring of `A`. This file records the resulting ring isomorphism, which is
`RingEquiv.subsemiringCongr` on the underlying subsemirings, together with the fact that it is
compatible with the two inclusions into `A`.

Transporting the ambient algebra by an algebra equivalence is semilinear over the induced
equivalence of a subalgebra with its image.

A subalgebra over `K` is also closed under division by a natural number `m` that is a unit in `K`:
it contains `m * t` exactly when it contains `t`.

An element of a subalgebra which is cancellable in the ambient algebra is cancellable in the
subalgebra.

Any subalgebra contained in the range of an injective algebra homomorphism lifts uniquely to
a homomorphism into the source algebra (`Subalgebra.codRestrictOfInjective`).
An injective algebra homomorphism is an equivalence onto any subalgebra equal to its range
(`AlgHom.equivOfRangeEq`). Two algebra homomorphisms agree on the range of a homomorphism `f`
exactly when they agree after composition with `f` (`AlgHom.comp_val_range_eq_iff`).
The range of an algebra homomorphism is the same whether it is taken as a linear map or as an
algebra homomorphism (`AlgHom.range_toLinearMap`).

The vectors of a basis of a subalgebra `O`, viewed in `A`, span the underlying submodule of `O`, and
their right translates span the right translate of `O`.

## Main results

* `Subalgebra.equivMapSemilinear`: ambient semilinear transport over the equivalence of a
  subalgebra with its image.

* `Subalgebra.ringEquivOfSetEq`: the ring isomorphism between two subalgebras of `A`, over possibly
  different base rings, with the same underlying set.
* `Subalgebra.coe_ringEquivOfSetEq_apply` and `Subalgebra.coe_ringEquivOfSetEq_symm_apply`: the
  isomorphism and its inverse commute with the inclusions into `A`.
* `Subalgebra.coe_toSubmoduleEquiv_apply` and `Subalgebra.coe_toSubmoduleEquiv_symm_apply`:
  Mathlib's identification of a subalgebra with its underlying submodule, and its inverse, commute
  with the inclusions into `A`.
* `Subalgebra.toSubmodule_map_restrictScalars_algEquiv`: the submodule underlying the image of a
  subalgebra under an algebra equivalence over a larger base ring.
* `Subalgebra.inclusion_comp_inclusion`: successive subalgebra inclusions compose to the
  inclusion given by transitivity.
* `Subalgebra.natCast_mul_mem_iff`: if `(m : K)` is a unit, a `K`-subalgebra contains `m * t`
  exactly when it contains `t`.
* `Subalgebra.isSMulRegular_of_coe`: an element of a subalgebra which is regular in the ambient
  algebra is regular in the subalgebra.
* `Subalgebra.codRestrictOfInjective`: lift a subalgebra contained in the range of an injective
  algebra homomorphism into the source algebra.
* `AlgHom.range_toLinearMap`: the range of the underlying linear map of an algebra homomorphism is
  the submodule underlying its range.
* `AlgHom.subalgebraComap`: the restriction of an algebra homomorphism to the preimage of a
  subalgebra, with values in that subalgebra.
* `AlgHom.equivOfRangeEq`: an injective homomorphism gives an equivalence with a specified
  subalgebra equal to its range.
* `AlgHom.comp_val_range_eq_iff`: two homomorphisms agree on the range of `f` exactly when
  they agree after composition with `f`.
* `Module.Basis.span_range_coe_subalgebra`: the vectors of a basis of a subalgebra span its
  underlying submodule.
* `Module.Basis.mem_span_range_mul_iff`: for a basis `b` of a subalgebra `O`, the span of the
  products `b i * μ` is `O * μ`.
-/

public section

namespace Subalgebra

/-- The identification of the underlying submodule of a subalgebra with the subalgebra preserves
the element of the ambient algebra. -/
@[simp]
theorem coe_toSubmoduleEquiv_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) (x : S.toSubmodule) : (S.toSubmoduleEquiv x : A) = x := (rfl)

/-- The identification of a subalgebra with its underlying submodule preserves the element of the
ambient algebra. -/
@[simp]
theorem coe_toSubmoduleEquiv_symm_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) (x : S) : (S.toSubmoduleEquiv.symm x : A) = x := (rfl)

/-- Two subalgebra inclusions compose to the inclusion given by transitivity. -/
@[simp]
theorem inclusion_comp_inclusion {R B : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] {A C D : Subalgebra R B} (hAC : A ≤ C) (hCD : C ≤ D) :
    (Subalgebra.inclusion hCD).comp (Subalgebra.inclusion hAC) =
      Subalgebra.inclusion (hAC.trans hCD) :=
  AlgHom.ext (Subalgebra.inclusion_inclusion hAC hCD)

section Transport

variable {R D E : Type*} [CommSemiring R] [Semiring D] [Semiring E]
  [Algebra R D] [Algebra R E]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Transport the ambient algebra semilinearly over the induced equivalence of subalgebras. -/
def equivMapSemilinear (O : Subalgebra R D) (f : D ≃ₐ[R] E) :
    D ≃ₛₗ[((f.subalgebraMap O).toRingEquiv : O →+* O.map f.toAlgHom)] E :=
  { f.toEquiv with
    map_add' := f.map_add
    map_smul' := fun b x => by
      -- Expose the algebra-equivalence projection so its image-coercion equation applies.
      change f (b • x) = (f.subalgebraMap O b) • f x
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      simp only [AlgEquiv.subalgebraMap_apply_coe] }

/-- The ambient semilinear transport acts by the original algebra equivalence. -/
@[simp↓]
theorem equivMapSemilinear_apply (O : Subalgebra R D) (f : D ≃ₐ[R] E) (x : D) :
    O.equivMapSemilinear f x = f x := by rfl

/-- The inverse ambient semilinear transport acts by the inverse algebra equivalence. -/
@[simp↓]
theorem equivMapSemilinear_symm_apply (O : Subalgebra R D) (f : D ≃ₐ[R] E) (y : E) :
    (O.equivMapSemilinear f).symm y = f.symm y := by rfl

/-- Pointwise ambient transport over the induced equivalence of a subalgebra with its image. -/
def equivMapPiSemilinear (O : Subalgebra R D) (f : D ≃ₐ[R] E) (ι : Type*) :=
  LinearEquiv.piCongrRightₛₗ (fun _ : ι => O.equivMapSemilinear f)

/-- Pointwise ambient transport applies the algebra equivalence at each coordinate. -/
@[simp↓]
theorem equivMapPiSemilinear_apply (O : Subalgebra R D) (f : D ≃ₐ[R] E)
    {ι : Type*} (x : ι → D) (i : ι) : O.equivMapPiSemilinear f ι x i = f (x i) := by
  simp only [equivMapPiSemilinear, LinearEquiv.piCongrRightₛₗ_apply, equivMapSemilinear_apply]

/-- Inverse pointwise ambient transport applies the inverse algebra equivalence. -/
@[simp↓]
theorem equivMapPiSemilinear_symm_apply (O : Subalgebra R D) (f : D ≃ₐ[R] E)
    {ι : Type*} (x : ι → E) (i : ι) :
    (O.equivMapPiSemilinear f ι).symm x i = f.symm (x i) := by
  simp only [equivMapPiSemilinear, LinearEquiv.piCongrRightₛₗ_symm_apply,
    equivMapSemilinear_symm_apply]

end Transport

section SubalgebraComap

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- An algebra homomorphism restricts to a homomorphism from the preimage of a subalgebra of the
codomain to that subalgebra. This is the version for algebras of `LinearMap.submoduleComap`; the
restriction to the image of a subalgebra of the domain is `AlgHom.subalgebraMap`. -/
def _root_.AlgHom.subalgebraComap (f : A →ₐ[R] B) (S : Subalgebra R B) : S.comap f →ₐ[R] S :=
  (f.comp (S.comap f).val).codRestrict S fun x ↦ (S.mem_comap f x).mp x.property

/-- The restriction to a preimage is given by the original homomorphism. -/
@[simp]
theorem _root_.AlgHom.subalgebraComap_coe_apply (f : A →ₐ[R] B) (S : Subalgebra R B)
    (x : S.comap f) : (f.subalgebraComap S x : B) = f x :=
  (rfl)

/-- The underlying function of the restriction to a preimage is `Set.restrictPreimage`. This gives
access to the topological properties of restrictions to preimages. -/
theorem _root_.AlgHom.coe_subalgebraComap (f : A →ₐ[R] B) (S : Subalgebra R B) :
    ⇑(f.subalgebraComap S) = (S : Set B).restrictPreimage f :=
  (rfl)

/-- The restriction of a surjective homomorphism to the preimage of a subalgebra is surjective. -/
theorem _root_.AlgHom.subalgebraComap_surjective {f : A →ₐ[R] B} (hf : Function.Surjective f)
    (S : Subalgebra R B) : Function.Surjective (f.subalgebraComap S) :=
  f.toLinearMap.submoduleComap_surjective_of_surjective (Subalgebra.toSubmodule S) hf

end SubalgebraComap

variable {R₁ R₂ A : Type*} [CommSemiring R₁] [CommSemiring R₂] [Semiring A] [Algebra R₁ A]
  [Algebra R₂ A]

/-- Two subalgebras of `A`, over possibly different base rings, with the same underlying set are
isomorphic as rings: the identity of `A` restricted to that set. This is the counterpart of
`Subalgebra.equivOfEq` for subalgebras over different base rings, and is
`RingEquiv.subsemiringCongr` on the underlying subsemirings. -/
def ringEquivOfSetEq (S₁ : Subalgebra R₁ A) (S₂ : Subalgebra R₂ A) (h : (S₁ : Set A) = S₂) :
    S₁ ≃+* S₂ :=
  RingEquiv.subsemiringCongr (s := S₁.toSubsemiring) (t := S₂.toSubsemiring) (SetLike.ext' h)

@[simp]
theorem coe_ringEquivOfSetEq_apply (S₁ : Subalgebra R₁ A) (S₂ : Subalgebra R₂ A)
    (h : (S₁ : Set A) = S₂) (a : S₁) : (ringEquivOfSetEq S₁ S₂ h a : A) = a :=
  (rfl)

@[simp]
theorem coe_ringEquivOfSetEq_symm_apply (S₁ : Subalgebra R₁ A) (S₂ : Subalgebra R₂ A)
    (h : (S₁ : Set A) = S₂) (b : S₂) : ((ringEquivOfSetEq S₁ S₂ h).symm b : A) = b :=
  (rfl)

/-- A subalgebra over `K` contains `m * t` exactly when it contains `t`, provided the natural
number `m` is invertible in `K`. -/
theorem natCast_mul_mem_iff {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    (T : Subalgebra K L) {m : ℕ} (hm : IsUnit (m : K)) {t : L} : (m : L) * t ∈ T ↔ t ∈ T := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K]
  exact Submodule.smul_mem_iff_of_isUnit (Subalgebra.toSubmodule T) hm

/-- An element of a subalgebra which is a regular element of the ambient algebra is a regular
element of the subalgebra. -/
theorem isSMulRegular_of_coe {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    {S : Subalgebra R B} {x : S} (hx : IsSMulRegular B (x : B)) : IsSMulRegular S x :=
  fun _ _ h ↦ Subtype.val_injective (hx (congrArg Subtype.val h))

section CodRestrictOfInjective

variable {R A A' B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring A'] [Algebra R A'] [Semiring B] [Algebra R B]

/-- Lift a subalgebra `A₀` of `B` into `A` along an injective homomorphism `ι : A →ₐ[R] B`
whose range contains `A₀`. -/
noncomputable def codRestrictOfInjective (A₀ : Subalgebra R B) (ι : A →ₐ[R] B)
    (hι : Function.Injective ι) (h : A₀ ≤ ι.range) : A₀ →ₐ[R] A :=
  (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (Subalgebra.inclusion h)

/-- Post-composing `Subalgebra.codRestrictOfInjective` with `ι` recovers the inclusion into `B`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply (A₀ : Subalgebra R B) (ι : A →ₐ[R] B)
    (hι : Function.Injective ι) (h : A₀ ≤ ι.range) (x : A₀) :
    ι (A₀.codRestrictOfInjective ι hι h x) = (x : B) := by
  rw [← AlgEquiv.ofInjective_apply ι hι]
  simp [codRestrictOfInjective]

/-- `Subalgebra.codRestrictOfInjective` is injective. -/
theorem codRestrictOfInjective_injective (A₀ : Subalgebra R B) (ι : A →ₐ[R] B)
    (hι : Function.Injective ι) (h : A₀ ≤ ι.range) :
    Function.Injective (A₀.codRestrictOfInjective ι hι h) := by
  intro x y hxy
  apply Subtype.ext
  have h' := congrArg ι hxy
  simpa only [codRestrictOfInjective_comp_apply] using h'

/-- Any algebra map into `A` lifting the inclusion of `A₀` equals
`Subalgebra.codRestrictOfInjective`. -/
theorem eq_codRestrictOfInjective (A₀ : Subalgebra R B) (ι : A →ₐ[R] B)
    (hι : Function.Injective ι) (h : A₀ ≤ ι.range)
    (φ : A₀ →ₐ[R] A) (hφ : ∀ x, ι (φ x) = (x : B)) :
    φ = A₀.codRestrictOfInjective ι hι h := by
  ext x
  apply hι
  rw [hφ, codRestrictOfInjective_comp_apply]

/-- An element of `A` whose image under `ι` equals an element of `A₀` is the value of
`Subalgebra.codRestrictOfInjective` on that element. -/
theorem codRestrictOfInjective_eq_of_apply_eq (A₀ : Subalgebra R B) (ι : A →ₐ[R] B)
    (hι : Function.Injective ι) (h : A₀ ≤ ι.range)
    {x : A₀} {a : A} (ha : ι a = (x : B)) :
    A₀.codRestrictOfInjective ι hι h x = a :=
  hι ((codRestrictOfInjective_comp_apply A₀ ι hι h x).trans ha.symm)

/-- Lifting `A₀` into `A` and mapping into `A'` agrees with lifting directly into `A'`. -/
theorem comp_codRestrictOfInjective (A₀ : Subalgebra R B) (f : A →ₐ[R] A')
    (hf : Function.Injective f) (ι : A' →ₐ[R] B) (hι : Function.Injective ι)
    (h : A₀ ≤ (ι.comp f).range) :
    f.comp (A₀.codRestrictOfInjective (ι.comp f) (hι.comp hf) h) =
      A₀.codRestrictOfInjective ι hι (h.trans (AlgHom.range_comp_le_range f ι)) := by
  refine A₀.eq_codRestrictOfInjective ι hι _ _ fun x ↦ ?_
  simpa only [AlgHom.comp_apply] using
    codRestrictOfInjective_comp_apply A₀ (ι.comp f) (hι.comp hf) h x

end CodRestrictOfInjective

/-- The underlying submodule of the image of an `R`-subalgebra under an equivalence of `S`-algebras is
the image of its underlying submodule under the equivalence of `S`-modules, restricted to `R`. -/
theorem toSubmodule_map_restrictScalars_algEquiv {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring A] [Semiring B] [Algebra R S] [Algebra S A] [Algebra S B] [Algebra R A] [Algebra R B]
    [IsScalarTower R S A] [IsScalarTower R S B] (e : A ≃ₐ[S] B) (O : Subalgebra R A) :
    toSubmodule (O.map (e.restrictScalars R : A →ₐ[R] B)) =
      (toSubmodule O).map (e.toLinearEquiv.restrictScalars R).toLinearMap := by
  ext
  simp

end Subalgebra

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- The range of an algebra homomorphism as a linear map is the submodule underlying its range as a
subalgebra. -/
theorem range_toLinearMap (f : A →ₐ[R] B) :
    LinearMap.range f.toLinearMap = Subalgebra.toSubmodule f.range := by
  ext x
  simp only [LinearMap.mem_range, toLinearMap_apply, Subalgebra.mem_toSubmodule, mem_range]

/-- An injective algebra homomorphism identifies its domain with any subalgebra equal to its
range. -/
noncomputable def equivOfRangeEq (f : A →ₐ[R] B) (hf : Function.Injective f)
    {S : Subalgebra R B} (hS : f.range = S) : A ≃ₐ[R] S :=
  (AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ hS)

/-- The equivalence with a specified range acts by the original homomorphism. -/
@[simp]
theorem coe_equivOfRangeEq_apply (f : A →ₐ[R] B) (hf : Function.Injective f)
    {S : Subalgebra R B} (hS : f.range = S) (x : A) :
    (f.equivOfRangeEq hf hS x : B) = f x := (rfl)

/-- Two algebra homomorphisms agree on the range of an algebra homomorphism `f` exactly when
they agree after composition with `f`. -/
theorem comp_val_range_eq_iff {C : Type*} [Semiring C] [Algebra R C] {f : A →ₐ[R] B}
    {g g' : B →ₐ[R] C} :
    g.comp f.range.val = g'.comp f.range.val ↔ g.comp f = g'.comp f := by
  rw [← cancel_right f.rangeRestrict_surjective, comp_assoc, comp_assoc, val_comp_rangeRestrict]

end AlgHom

namespace Module.Basis

/-- The vectors of a basis of a subalgebra `O`, viewed in the ambient algebra, span the underlying
submodule of `O`. -/
theorem span_range_coe_subalgebra {S A ι : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
    {O : Subalgebra S A} (b : Module.Basis ι S O) :
    Submodule.span S (Set.range fun i ↦ (b i : A)) = Subalgebra.toSubmodule O := by
  simpa only [map_apply, Subalgebra.coe_toSubmoduleEquiv_symm_apply] using
    (b.map O.toSubmoduleEquiv.symm).span_range_coe

/-- For a basis `b` of a subalgebra `O` and an element `μ`, the span of the products `b i * μ` is
the set `O * μ` of products `o * μ` with `o ∈ O`. -/
theorem mem_span_range_mul_iff {S A ι : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
    {O : Subalgebra S A} (b : Module.Basis ι S O) {μ x : A} :
    x ∈ Submodule.span S (Set.range fun i => (b i : A) * μ) ↔ ∃ o : O, (o : A) * μ = x := by
  have h : (Set.range fun i => (b i : A) * μ) =
      (LinearMap.mulRight S μ ∘ₗ O.val.toLinearMap) '' Set.range b := by
    rw [← Set.range_comp]
    simp only [Function.comp_def, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val, LinearMap.mulRight_apply]
  rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, LinearMap.mem_range]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
    LinearMap.mulRight_apply]

end Module.Basis
