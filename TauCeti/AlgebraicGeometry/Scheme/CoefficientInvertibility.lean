/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.Noetherian.ULift

/-!
# Invertible coefficient orders on schemes

A coefficient order is invertible on a scheme when it is a unit in every local
ring. The class `Scheme.IsInvertibleOn` records this condition for torsion coefficients.
We give equivalent tests using global sections, affine opens, residue characteristics,
and the existence of the structure morphism to `Spec ℤ[1/n]`. On a nonempty scheme
over a field, invertibility is equivalent to the order being nonzero in that field.
The local tests impose no Noetherian or quasi-compactness assumptions and apply also
to the empty scheme. In general, `n` is invertible on the basic open set of the global
function `n`, which consists of the points with `n` nonzero in the residue field, and it is
invertible on `Spec R[1/n]` for every ring `R`. Every ring in which `n ≠ 0` is
invertible receives a ring map from a Noetherian domain of characteristic zero in which `n` is
invertible (`AlgebraicGeometry.Scheme.exists_ringHom_of_forall_natCast_residueField_ne_zero`).

Invertibility pulls back along every scheme morphism, also for an integer
(`AlgebraicGeometry.Scheme.Hom.isUnit_intCast`). It is detected by surjective
morphisms, and can be checked on any open cover. Divisors of an invertible order are
again invertible, as required when changing torsion coefficients. The localization is
universe-lifted so that its spectrum has the same universe as the scheme.

## References

* The Stacks Project, Section 59.28, *Kummer theory* (tag 03PK), for the invertibility
  hypothesis on torsion orders.
* Mathlib's `RingedSpace.isUnit_of_isUnit_germ` and the universal property of localization
  supply the local-to-global and factorization constructions.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (n : ℕ) (X : Scheme.{u})

/-- A coefficient order is invertible on a scheme if it is a unit in every local ring.
Equivalently, it is a unit in every residue field. -/
class IsInvertibleOn : Prop where
  /-- The coefficient order is a unit in every local ring. -/
  isUnit_stalk : ∀ x : X, IsUnit (n : X.presheaf.stalk x)

/-- Invertibility of an order is equivalent to its being a unit in every stalk. -/
theorem isInvertibleOn_iff_forall_isUnit_stalk :
    IsInvertibleOn n X ↔ ∀ x : X, IsUnit (n : X.presheaf.stalk x) :=
  ⟨fun h ↦ h.isUnit_stalk, fun h ↦ ⟨h⟩⟩

/-- Invertibility of an order is equivalent to its being a unit in global sections. -/
theorem isInvertibleOn_iff_isUnit : IsInvertibleOn n X ↔ IsUnit (n : Γ(X, ⊤)) := by
  rw [isInvertibleOn_iff_forall_isUnit_stalk]
  constructor
  · intro h
    apply X.toRingedSpace.isUnit_of_isUnit_germ ⊤ n
    intro x hx
    simpa using h x
  · intro h x
    simpa using h.map (X.presheaf.germ ⊤ x trivial).hom

/-- An invertible order is a unit in the sections over every open. -/
theorem IsInvertibleOn.isUnit [IsInvertibleOn n X] (U : X.Opens) :
    IsUnit (n : Γ(X, U)) := by
  simpa using ((isInvertibleOn_iff_isUnit n X).mp inferInstance).map
    (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom

/-- It suffices to test invertibility on the rings of sections of affine opens. -/
theorem isInvertibleOn_iff_forall_isUnit_affineOpens :
    IsInvertibleOn n X ↔ ∀ U : X.affineOpens, IsUnit (n : Γ(X, U.val)) := by
  constructor
  · intro h U
    exact h.isUnit n X U.val
  · intro h
    constructor
    intro x
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    simpa using (h ⟨U, hU⟩).map (X.presheaf.germ U x hxU).hom

/-- Residue fields detect invertibility, including in residue characteristic zero. -/
theorem isInvertibleOn_iff_forall_residueField_ne_zero :
    IsInvertibleOn n X ↔ ∀ x : X, (n : X.residueField x) ≠ 0 := by
  rw [isInvertibleOn_iff_isUnit, X.isUnit_iff_forall_evaluation_ne_zero]
  simp only [map_natCast]
  exact ⟨fun h x ↦ h ⟨x, trivial⟩, fun h x ↦ h x⟩

variable {X} in
/-- The open subscheme `X[1/m]` on which an integer `m` is invertible, the basic open set of the
global function `m`, consists of the points in whose residue field `m` is nonzero. -/
theorem mem_basicOpen_intCast_iff {m : ℤ} {x : X} :
    x ∈ X.basicOpen (m : Γ(X, ⊤)) ↔ (m : X.residueField x) ≠ 0 := by
  rw [← X.evaluation_ne_zero_iff_mem_basicOpen x trivial, map_intCast]

variable {X} in
/-- The integer `m` is nonzero in every residue field of the open subscheme `X[1/m]`. -/
theorem intCast_residueField_basicOpen_intCast_ne_zero {m : ℤ} (x : X.basicOpen (m : Γ(X, ⊤))) :
    (m : (X.basicOpen (m : Γ(X, ⊤))).toScheme.residueField x) ≠ 0 :=
  (X.basicOpen (m : Γ(X, ⊤))).ι.intCast_residueField_ne_zero_iff.mpr
    (mem_basicOpen_intCast_iff.mp x.property)

variable {n X} in
/-- The open subscheme `X[1/n]` on which `n` is invertible, the basic open set of the global
function `n`, consists of the points in whose residue field `n` is nonzero. -/
theorem mem_basicOpen_natCast_iff {x : X} :
    x ∈ X.basicOpen (n : Γ(X, ⊤)) ↔ (n : X.residueField x) ≠ 0 := by
  exact_mod_cast mem_basicOpen_intCast_iff (m := n) (x := x)

variable {n X} in
/-- The natural number `n` is nonzero in every residue field of the open subscheme `X[1/n]`. -/
theorem natCast_residueField_basicOpen_natCast_ne_zero (x : X.basicOpen (n : Γ(X, ⊤))) :
    (n : (X.basicOpen (n : Γ(X, ⊤))).toScheme.residueField x) ≠ 0 :=
  (X.basicOpen (n : Γ(X, ⊤))).ι.natCast_residueField_ne_zero_iff.mpr
    (mem_basicOpen_natCast_iff.mp x.property)

/-- For coprime `m` and `n`, the open subschemes on which `m` and `n` are invertible cover `X`. -/
theorem basicOpen_natCast_sup_basicOpen_natCast_eq_top {m n : ℕ} (h : m.Coprime n) :
    X.basicOpen (m : Γ(X, ⊤)) ⊔ X.basicOpen (n : Γ(X, ⊤)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  by_contra hx
  rw [TopologicalSpace.Opens.mem_sup, not_or, mem_basicOpen_natCast_iff,
    mem_basicOpen_natCast_iff, not_not, not_not] at hx
  exact h.cast.ne_zero_or_ne_zero.elim (· hx.1) (· hx.2)

/-- The inverse image of the open subscheme on which `n` is invertible is the open subscheme on
which `n` is invertible. -/
-- high priority: the simp lemma `Scheme.preimage_basicOpen` also applies, and leaves `f.app ⊤ n`
@[simp high]
theorem Hom.preimage_basicOpen_natCast {X Y : Scheme.{u}} (f : Y ⟶ X) (n : ℕ) :
    f ⁻¹ᵁ X.basicOpen (n : Γ(X, ⊤)) = Y.basicOpen (n : Γ(Y, ⊤)) := by
  rw [Scheme.preimage_basicOpen_top, map_natCast]

/-- An integer is a unit in the global sections exactly when it is nonzero in every residue
field. -/
theorem isUnit_intCast_top_iff_forall_residueField_ne_zero (m : ℤ) :
    IsUnit (m : Γ(X, ⊤)) ↔ ∀ x : X, (m : X.residueField x) ≠ 0 := by
  rw [X.isUnit_iff_forall_evaluation_ne_zero]
  simp only [map_intCast]
  exact ⟨fun h x ↦ h ⟨x, trivial⟩, fun h x ↦ h x⟩

/-- The residue characteristic must not divide the order. For characteristic zero this
condition says precisely that the order is nonzero. -/
theorem isInvertibleOn_iff_forall_ringChar_not_dvd :
    IsInvertibleOn n X ↔ ∀ x : X, ¬ringChar (X.residueField x) ∣ n := by
  simp only [isInvertibleOn_iff_forall_residueField_ne_zero, ne_eq, ringChar.spec]

/-- On an affine spectrum, invertibility is the usual ring-theoretic condition. -/
@[simp]
theorem isInvertibleOn_Spec_iff (R : CommRingCat.{u}) :
    IsInvertibleOn n (Spec R) ↔ IsUnit (n : R) := by
  exact (isInvertibleOn_iff_isUnit n (Spec R)).trans (CommRingCat.isUnit_natCast_ΓSpec_iff R n)

/-- The order `n` is invertible on `Spec R[1/n]`, for every commutative ring `R`. -/
instance isInvertibleOn_Spec_localizationAway {R : Type u} [CommRing R] :
    IsInvertibleOn n (Spec (.of (Localization.Away (n : R)))) :=
  (isInvertibleOn_Spec_iff _ _).mpr <| by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n : R)) (n : R)

variable {n} in
/-- The natural number `n` is nonzero in every residue field of `Spec R[1/n]`. -/
theorem natCast_residueField_Spec_localizationAway_ne_zero {R : Type u} [CommRing R]
    (x : Spec (.of (Localization.Away (n : R)))) :
    (n : (Spec (.of (Localization.Away (n : R)))).residueField x) ≠ 0 :=
  (isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp inferInstance x

variable {n X}

/-- Invertibility of an order is preserved by arbitrary scheme pullback. -/
theorem IsInvertibleOn.of_hom {Y : Scheme.{u}} (f : Y ⟶ X) [IsInvertibleOn n X] :
    IsInvertibleOn n Y := by
  constructor
  intro y
  simpa using (IsInvertibleOn.isUnit_stalk (n := n) (f y)).map (f.stalkMap y).hom

/-- A level invertible in the coefficient ring stays nonzero in every residue field
of any scheme over it. -/
theorem Hom.natCast_residueField_ne_zero_of_invertible
    {R : Type u} [CommRing R] (s : X ⟶ Spec (.of R))
    (n : ℕ) [Invertible (n : R)] (x : X) : (n : X.residueField x) ≠ 0 := by
  have : IsInvertibleOn n (Spec (.of R)) :=
    (isInvertibleOn_Spec_iff _ _).mpr (isUnit_of_invertible _)
  exact (isInvertibleOn_iff_forall_residueField_ne_zero n X).mp
    (IsInvertibleOn.of_hom s) x

/-- An integer that is a unit in the global functions of `X` is one on every scheme over `X`. For a
natural number this is `AlgebraicGeometry.Scheme.IsInvertibleOn.of_hom`. -/
theorem Hom.isUnit_intCast {Y : Scheme.{u}} (f : Y ⟶ X) {m : ℤ} (hm : IsUnit (m : Γ(X, ⊤))) :
    IsUnit (m : Γ(Y, ⊤)) := by
  simpa using hm.map f.appTop.hom

/-- A jointly surjective family of morphisms detects invertibility of an order;
no flatness is needed. -/
theorem isInvertibleOn_of_jointlySurjective {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) (hf : ∀ x, ∃ i y, f i y = x)
    [∀ i, IsInvertibleOn n (Y i)] : IsInvertibleOn n X := by
  constructor
  intro x
  obtain ⟨i, y, rfl⟩ := hf x
  exact (isUnit_map_iff ((f i).stalkMap y).hom _).mp
    (by simpa using IsInvertibleOn.isUnit_stalk (n := n) y)

/-- A surjective morphism detects invertibility of an order; no flatness is needed. -/
theorem isInvertibleOn_iff_of_surjective {Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : Function.Surjective f) : IsInvertibleOn n Y ↔ IsInvertibleOn n X := by
  constructor
  · intro h
    let : ∀ _ : Unit, IsInvertibleOn n Y := fun _ ↦ h
    exact isInvertibleOn_of_jointlySurjective (fun _ : Unit ↦ f) (fun x ↦ ⟨(), hf x⟩)
  · intro h
    exact IsInvertibleOn.of_hom f

/-- Every divisor of an invertible order is invertible. -/
theorem IsInvertibleOn.of_dvd {m : ℕ} [IsInvertibleOn n X] (hmn : m ∣ n) :
    IsInvertibleOn m X := by
  constructor
  intro x
  exact isUnit_of_dvd_unit (map_dvd (Nat.castRingHom _) hmn)
    (IsInvertibleOn.isUnit_stalk (n := n) x)

variable (n X)

/-- A product of orders is invertible exactly when both factors are. -/
@[simp]
theorem isInvertibleOn_mul_iff (m n : ℕ) :
    IsInvertibleOn (m * n) X ↔ IsInvertibleOn m X ∧ IsInvertibleOn n X := by
  simp only [isInvertibleOn_iff_isUnit, Nat.cast_mul, IsUnit.mul_iff]

/-- The order one is invertible on every scheme, including the empty scheme. -/
@[simp]
instance isInvertibleOn_one : IsInvertibleOn 1 X where
  isUnit_stalk x := by simp

/-- Every order is invertible on the empty scheme. -/
instance isInvertibleOn_of_isEmpty [IsEmpty X] : IsInvertibleOn n X where
  isUnit_stalk x := isEmptyElim x

/-- Zero is invertible precisely on the empty scheme. -/
@[simp]
theorem isInvertibleOn_zero_iff : IsInvertibleOn 0 X ↔ IsEmpty X := by
  constructor
  · intro h
    exact ⟨fun x ↦ ((isInvertibleOn_iff_forall_residueField_ne_zero 0 X).mp h x)
      (Nat.cast_zero)⟩
  · intro h
    infer_instance

/-- Restriction to an open subscheme preserves invertibility. -/
instance isInvertibleOn_toScheme (U : X.Opens) [IsInvertibleOn n X] :
    IsInvertibleOn n U.toScheme :=
  IsInvertibleOn.of_hom U.ι

/-- Invertibility can be tested on any family of opens covering the scheme. -/
theorem isInvertibleOn_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) : IsInvertibleOn n X ↔ ∀ i, IsInvertibleOn n (U i).toScheme := by
  constructor
  · intro h i
    infer_instance
  · intro h
    let : ∀ i, IsInvertibleOn n (U i).toScheme := h
    apply isInvertibleOn_of_jointlySurjective (fun i ↦ (U i).ι)
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU.ge (Set.mem_univ x))
    exact ⟨i, ⟨x, hi⟩, Scheme.Opens.ι_apply (U i) _⟩

/-- On a nonempty scheme over a field, an order is invertible exactly when its image
in the field is nonzero. Nonemptiness is essential: every order is invertible on the
empty scheme. -/
theorem isInvertibleOn_iff_ne_zero {k : Type u} [Field k] [Nonempty X]
    (f : X ⟶ Spec (.of k)) : IsInvertibleOn n X ↔ (n : k) ≠ 0 := by
  rw [isInvertibleOn_iff_of_surjective f (Function.surjective_to_subsingleton f),
    isInvertibleOn_Spec_iff, isUnit_iff_ne_zero]

/-- Over a field of characteristic `p`, invertibility on a nonempty scheme is equivalent
to nondivisibility by `p`, also when `p = 0`. -/
theorem isInvertibleOn_iff_not_dvd {k : Type u} [Field k] [Nonempty X]
    (f : X ⟶ Spec (.of k)) (p : ℕ) [CharP k p] : IsInvertibleOn n X ↔ ¬p ∣ n := by
  rw [isInvertibleOn_iff_ne_zero n X f, ne_eq, CharP.cast_eq_zero_iff k p]

/-- The canonical morphism to `Spec ℤ[1/n]` when `n` is invertible on `X`. -/
noncomputable def toSpecIntLocalization [IsInvertibleOn n X] :
    X ⟶ Spec (.of (Localization.Away (n : ULift.{u} ℤ))) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom <|
    IsLocalization.Away.lift (n : ULift.{u} ℤ)
      (g := (Int.castRingHom Γ(X, ⊤)).comp ULift.ringEquiv.toRingHom)
      (by simpa using (isInvertibleOn_iff_isUnit n X).mp inferInstance))

/-- There is at most one morphism to `Spec ℤ[1/n]`. -/
instance subsingleton_hom_Spec_intLocalization :
    Subsingleton (X ⟶ Spec (.of (Localization.Away (n : ULift.{u} ℤ)))) := by
  refine ⟨fun f g ↦ ext_of_isAffine ?_⟩
  rw [← cancel_epi (ΓSpecIso (.of (Localization.Away (n : ULift.{u} ℤ)))).inv]
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (n : ULift.{u} ℤ))
  exact congrArg CommRingCat.Hom.hom
    (CommRingCat.isInitial.hom_ext (CommRingCat.ofHom _) (CommRingCat.ofHom _))

/-- An order is invertible exactly when the scheme admits its unique structure morphism
to `Spec ℤ[1/n]`; its composite to `Spec ℤ` is necessarily the structure morphism. -/
theorem isInvertibleOn_iff_nonempty_hom_Spec_intLocalization :
    IsInvertibleOn n X ↔
      Nonempty (X ⟶ Spec (.of (Localization.Away (n : ULift.{u} ℤ)))) := by
  constructor
  · intro h
    exact ⟨X.toSpecIntLocalization n⟩
  · rintro ⟨f⟩
    exact IsInvertibleOn.of_hom f

variable {n} in
/-- **Reduction to characteristic zero.** If `n ≠ 0` is invertible on `Spec R`, then there is a ring
map to `R` from a Noetherian domain `R₀` of characteristic zero such that `n` is invertible on
`Spec R₀`. So a statement on all such rings `R` which is stable under change of the ring can be
proved for such domains only. -/
theorem exists_ringHom_of_forall_natCast_residueField_ne_zero [NeZero n] {R : Type u} [CommRing R]
    (hn : ∀ x : Spec (.of R), (n : (Spec (.of R)).residueField x) ≠ 0) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsNoetherianRing R₀) (_ : IsDomain R₀) (_ : CharZero R₀),
      (∀ x : Spec (.of R₀), (n : (Spec (.of R₀)).residueField x) ≠ 0) ∧ Nonempty (R₀ →+* R) := by
  have : IsInvertibleOn n (Spec (.of R)) :=
    (isInvertibleOn_iff_forall_residueField_ne_zero _ _).mpr hn
  have : CharZero (ULift.{u} ℤ) := CharP.charP_to_charZero _
  have hle : Submonoid.powers (n : ULift.{u} ℤ) ≤ nonZeroDivisors _ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr (NeZero.ne n))
  exact ⟨Localization.Away (n : ULift.{u} ℤ), inferInstance,
    IsLocalization.isNoetherianRing (.powers (n : ULift.{u} ℤ)) _ inferInstance,
    IsLocalization.isDomain_localization hle,
    charZero_of_injective_algebraMap (IsLocalization.injective _ hle),
    natCast_residueField_Spec_localizationAway_ne_zero,
    ⟨(Spec.preimage ((Spec (.of R)).toSpecIntLocalization n)).hom⟩⟩

end AlgebraicGeometry.Scheme
