/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction

import TauCeti.RingTheory.Ideal.Operations

/-!
# Unimodular elements: scalar extension, unit rescaling, and local coordinates

Complements to `Mathlib.LinearAlgebra.Unimodular`. Unimodularity of an element `v` of an
`R`-module (some linear functional takes the value `1` at `v`) is invariant under linear
equivalences and under multiplication by units, so each unit multiple or linear-automorphism image
of a unimodular vector can be used as a generator when constructing projective orbit morphisms.
Extending scalars preserves unimodularity, including along maps to
noncommutative algebras. A coordinate vector `v : ι → R` with a unit coordinate is unimodular.
Over a directly finite local semiring the converse holds for finitely many coordinates: `v` is
unimodular exactly when one of its coordinates is a unit. In particular this applies to local
commutative rings, where it normalizes homogeneous coordinates of points of projective schemes,
and, since the rows of an invertible matrix are unimodular, it gives every such row a unit entry.

## Main results

* `Module.IsUnimodular.map_linearEquiv` and `LinearEquiv.isUnimodular_apply_iff`: semilinear
  equivalences preserve unimodularity.
* `Units.isUnimodular_smul_iff`: unit rescaling leaves unimodularity unchanged.
* `TauCeti.Module.unimodularSubMulAction`: the unimodular vectors, stable under unit rescaling;
  its orbits under the units are the unimodular vectors up to a unit, such as the points of the
  projective line `ℙ¹(R)` for `M = R²` over a local ring.
* `TauCeti.Module.unimodularOneZero`: the unimodular vector `(1, 0)` of `R²`, representing the
  point `(1 : 0)` of `ℙ¹(R)`.
* `Module.IsUnimodular.one_tmul`: scalar extension preserves a unimodular vector.
* `Module.IsUnimodular.smul_left_injective`: scalar multiplication on a unimodular vector is
  injective.
* `IsUnit.isUnimodular_pi`: a coordinate vector with a unit coordinate is unimodular.
* `Module.isUnimodular_mk_one`: a vector `(v, 1)` of `M × R` is unimodular.
* `Module.Basis.isUnimodular`: every vector of a basis is unimodular.
* `MonoidAlgebra.isUnimodular_single`: the basis vectors `single i 1` of a monoid algebra are
  unimodular.
* `Matrix.GeneralLinearGroup.isUnimodular_apply` and `Matrix.isUnimodular_apply_of_isUnit_det`:
  every row of an invertible square matrix is unimodular, and
  `Matrix.GeneralLinearGroup.isUnimodular_vecMul_iff`: right-multiplying by an invertible matrix
  preserves unimodularity; over a commutative semiring so does left-multiplying a column vector,
  `Matrix.GeneralLinearGroup.isUnimodular_mulVec_iff`.
* `TauCeti.Module.isUnimodular_pi_iff`: a finitely indexed coordinate vector `v : ι → R` over a
  semiring is unimodular if and only if `∑ i, v i * b i = 1` for some `b`.
* `TauCeti.Module.isUnimodular_pi_of_span_range_eq_top` and
  `TauCeti.Module.isUnimodular_pi_iff_span_range_eq_top`: over a commutative semiring, a
  coordinate family generating the unit ideal is unimodular, with equivalence on finite index
  types.
* `TauCeti.Module.isUnimodular_iff_exists_isUnit`: over a directly finite local semiring, a vector
  with finitely many coordinates is unimodular if and only if one of its coordinates is a unit.
* `Module.IsUnimodular.ringHom_comp`: applying a ring homomorphism to the coordinates preserves
  unimodularity, and `RingEquiv.isUnimodular_comp_iff`: applying a ring isomorphism leaves it
  unchanged.
* `TauCeti.Module.isUnimodular_pi_prod_iff`, `TauCeti.Module.isUnimodular_pi_pi_iff`: a
  coordinate vector over a product `R × S`, or over a product `∀ j, R j` of a family, is
  unimodular exactly when each of its components is.
* `Module.IsUnimodular.existsUnique_forall_eq_mul_of_mul_eq_mul` and
  `Module.IsUnimodular.forall_mul_eq_mul_iff_exists_units`: over a commutative semiring, a
  coordinate family `b` satisfying `∀ i j, b i * a j = b j * a i` against a unimodular family `a`
  is a unique scalar multiple of `a`; two unimodular families satisfy
  `∀ i j, b i * a j = b j * a i` exactly when they differ by a unit.
* `LinearMap.kerProdEquivOfApplyEqOne`: if a linear functional `f` takes the value `1` at `v`, then
  `ker f × R ≃ M` by `(x, a) ↦ x + a • v`. Consequently `ker f` is finite when `M` is
  (`LinearMap.finite_ker_of_apply_eq_one`).
* `Module.IsUnimodular.notMem_smul_top`: a unimodular element does not lie in `I • M` for a
  proper two-sided ideal `I`.
-/

public section

open scoped TensorProduct

namespace Module.IsUnimodular

/-- A unimodular vector over a nontrivial semiring is nonzero. -/
theorem ne_zero {R M : Type*} [Semiring R] [Nontrivial R] [AddCommMonoid M]
    [Module R M] {m : M} (hm : Module.IsUnimodular R m) : m ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm
  simp at hf

/-- Extending scalars preserves a unimodular vector. No flatness or commutativity of the target
algebra is needed. -/
theorem one_tmul {R S M : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] {m : M}
    (hm : Module.IsUnimodular R m) : Module.IsUnimodular S (1 ⊗ₜ[R] m : S ⊗[R] M) := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hm
  exact Module.isUnimodular_of_apply_eq_one
    (f := (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp (φ.baseChange S))
    (by simp [hφ])

end Module.IsUnimodular

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Every semilinear equivalence preserves unimodularity. -/
theorem Module.IsUnimodular.map_linearEquiv {S N : Type*} [Semiring S]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid N] [Module S N] {m : M} (hm : Module.IsUnimodular R m) (e : M ≃ₛₗ[σ] N) :
    Module.IsUnimodular S (e m) := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm
  exact Module.isUnimodular_of_apply_eq_one
    (f := σ.toSemilinearMap.comp (f.comp e.symm.toLinearMap)) (by simp [hf])

/-- Applying a semilinear equivalence leaves unimodularity unchanged. -/
@[simp]
theorem LinearEquiv.isUnimodular_apply_iff {S N : Type*} [Semiring S]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid N] [Module S N] (e : M ≃ₛₗ[σ] N) {m : M} :
    Module.IsUnimodular S (e m) ↔ Module.IsUnimodular R m :=
  ⟨fun hm ↦ by simpa using hm.map_linearEquiv e.symm, fun hm ↦ hm.map_linearEquiv e⟩

/-- Unit rescaling leaves unimodularity unchanged. -/
@[simp]
theorem Units.isUnimodular_smul_iff (c : Rˣ) {m : M} :
    Module.IsUnimodular R (c • m) ↔ Module.IsUnimodular R m := by
  have forward (c : Rˣ) {m : M} (hm : Module.IsUnimodular R m) :
      Module.IsUnimodular R (c • m) := by
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm
    exact Module.isUnimodular_of_apply_eq_one
      (f := (LinearMap.mulRight R (↑c⁻¹ : R)).comp f) (by
        simp [LinearMap.mulRight_apply, Units.smul_def, hf])
  exact ⟨fun h ↦ by simpa using forward c⁻¹ h, forward c⟩

/-- A coordinate vector with a unit coordinate is unimodular. -/
theorem IsUnit.isUnimodular_pi {ι : Type*} {v : ι → R} {i : ι} (hi : IsUnit (v i)) :
    Module.IsUnimodular R v :=
  Module.isUnimodular_of_apply_eq_one
    (f := (LinearMap.mulRight R (↑hi.unit⁻¹ : R)).comp (LinearMap.proj i)) (by simp)

/-- A vector `(v, 1)` of `M × R` is unimodular. Over a field, `(v, 1)` is the normalized
representative of a line in the affine chart where the last coordinate is nonzero. -/
@[simp]
theorem Module.isUnimodular_mk_one (v : M) : Module.IsUnimodular R ((v, 1) : M × R) :=
  Module.isUnimodular_of_apply_eq_one (f := LinearMap.snd R M R) (LinearMap.snd_apply R M R (v, 1))

/-- Every vector of a basis is unimodular. -/
@[simp]
theorem Module.Basis.isUnimodular {ι : Type*} (b : Module.Basis ι R M) (i : ι) :
    Module.IsUnimodular R (b i) :=
  Module.isUnimodular_of_apply_eq_one (f := b.coord i) (by simp)

/-- Scalar multiplication on a unimodular vector is injective. -/
theorem Module.IsUnimodular.smul_left_injective {v : M} (hv : Module.IsUnimodular R v) :
    Function.Injective (fun r : R ↦ r • v) := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hv
  intro r s hrs
  simpa [hf] using congrArg f hrs

/-- The basis vectors `single i 1` of a monoid algebra are unimodular. -/
theorem MonoidAlgebra.isUnimodular_single {ι : Type*} (i : ι) :
    Module.IsUnimodular R (MonoidAlgebra.single i (1 : R)) :=
  (MonoidAlgebra.basis ι R).isUnimodular i

end Semiring

namespace TauCeti.Module

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The unimodular vectors of `M`, which are stable under multiplication by the units of `R`
(`Units.isUnimodular_smul_iff`). Its orbits under `Rˣ` are the unimodular vectors up to a unit;
for `M = R²` over a commutative local ring they are the points of the projective line `ℙ¹(R)`. -/
def unimodularSubMulAction : SubMulAction Rˣ M where
  carrier := {v | Module.IsUnimodular R v}
  smul_mem' c _ hv := (Units.isUnimodular_smul_iff c).mpr hv

variable {R M}

@[simp]
theorem mem_unimodularSubMulAction {v : M} :
    v ∈ unimodularSubMulAction R M ↔ Module.IsUnimodular R v :=
  Iff.rfl

variable (R) in
/-- The unimodular vector `(1, 0)` of `R²`, representing the point `(1 : 0)` of `ℙ¹(R)`. -/
def unimodularOneZero : unimodularSubMulAction R (Fin 2 → R) :=
  ⟨![1, 0], mem_unimodularSubMulAction.mpr (IsUnit.isUnimodular_pi (i := 0) (by simp))⟩

@[simp]
theorem coe_unimodularOneZero : (unimodularOneZero R : Fin 2 → R) = ![1, 0] :=
  (rfl)

end TauCeti.Module

section Matrix

open scoped Matrix

/-- Right-multiplying a row vector by an invertible matrix over a semiring preserves
unimodularity. -/
@[simp]
theorem Matrix.GeneralLinearGroup.isUnimodular_vecMul_iff {R m : Type*} [Semiring R] [Fintype m]
    [DecidableEq m] (g : Matrix.GeneralLinearGroup m R) {v : m → R} :
    Module.IsUnimodular R (v ᵥ* (g : Matrix m m R)) ↔ Module.IsUnimodular R v := by
  have hv : Matrix.toLinearEquivRight'OfInv (Units.inv_mul g) (Units.mul_inv g) v =
      v ᵥ* (g : Matrix m m R) :=
    funext fun i ↦ by rw [Matrix.toLinearEquivRight'OfInv_apply, Matrix.toLinearMapRight'_apply]
  rw [← hv, LinearEquiv.isUnimodular_apply_iff]

/-- Over a commutative semiring, left-multiplying a column vector by an invertible matrix
preserves unimodularity. -/
@[simp]
theorem Matrix.GeneralLinearGroup.isUnimodular_mulVec_iff {R m : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] (g : Matrix.GeneralLinearGroup m R) {v : m → R} :
    Module.IsUnimodular R ((g : Matrix m m R) *ᵥ v) ↔ Module.IsUnimodular R v := by
  simpa using (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map (Matrix.toLinAlgEquiv' (R := R) (n := m)).toMonoidHom g)).isUnimodular_apply_iff

/-- Every row of an invertible matrix over a semiring is unimodular. -/
theorem Matrix.GeneralLinearGroup.isUnimodular_apply {R m : Type*} [Semiring R] [Fintype m]
    [DecidableEq m] (g : Matrix.GeneralLinearGroup m R) (i : m) :
    Module.IsUnimodular R (g i) := by
  have h : Module.IsUnimodular R (Pi.single i (1 : R)) :=
    IsUnit.isUnimodular_pi (i := i) (by simp)
  simpa [Matrix.single_vecMul, Matrix.row_def] using
    (g.isUnimodular_vecMul_iff (v := Pi.single i 1)).mpr h

/-- Every row of a square matrix of unit determinant is unimodular. -/
theorem Matrix.isUnimodular_apply_of_isUnit_det {R m : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] {σ : Matrix m m R} (hσ : IsUnit σ.det) (l : m) :
    Module.IsUnimodular R (σ l) := by
  have hu : IsUnit σ := (Matrix.isUnit_iff_isUnit_det σ).mpr hσ
  simpa [hu.unit_spec] using Matrix.GeneralLinearGroup.isUnimodular_apply hu.unit l

end Matrix

namespace TauCeti.Module

/-- Over any semiring, a finitely indexed coordinate vector `v : ι → R` is unimodular if and only
if its coordinates generate `R` as a right ideal, that is `∑ i, v i * b i = 1` for some `b`. -/
theorem isUnimodular_pi_iff {R ι : Type*} [Semiring R] [Fintype ι] {v : ι → R} :
    Module.IsUnimodular R v ↔ ∃ b : ι → R, ∑ i, v i * b i = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp h
    rw [LinearMap.pi_apply_eq_sum_univ] at hf
    refine ⟨fun i ↦ f (Pi.single i 1), Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hf⟩
    rw [smul_eq_mul]
    congr 1
    exact congrArg f (funext fun j ↦ by simp [Pi.single_apply, eq_comm])
  · rintro ⟨b, hb⟩
    refine Module.isUnimodular_of_apply_eq_one
      (f := ∑ i : ι, (LinearMap.mulRight R (b i)).comp (LinearMap.proj i)) ?_
    simpa [LinearMap.sum_apply, LinearMap.mulRight_apply] using hb

/-- Over a commutative semiring, a coordinate family whose entries generate the unit ideal is
unimodular, even when the index type is infinite. -/
theorem isUnimodular_pi_of_span_range_eq_top {R ι : Type*} [CommSemiring R] {v : ι → R}
    (hv : Ideal.span (Set.range v) = ⊤) : Module.IsUnimodular R v := by
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    ((Ideal.eq_top_iff_one _).mp hv)
  refine Module.isUnimodular_of_apply_eq_one
    (f := s.sum fun i r ↦ r • LinearMap.proj (R := R) (φ := fun _ : ι ↦ R) i) ?_
  simpa [Finsupp.sum_apply] using hs

/-- Over a commutative semiring, a finitely indexed coordinate vector `v : ι → R` is unimodular if
and only if its coordinates generate the unit ideal. -/
theorem isUnimodular_pi_iff_span_range_eq_top {R ι : Type*} [CommSemiring R] [Finite ι]
    {v : ι → R} : Module.IsUnimodular R v ↔ Ideal.span (Set.range v) = ⊤ := by
  rw [Module.Basis.isUnimodular_iff_span_repr_eq_top (b := Pi.basisFun R ι),
    show ⇑((Pi.basisFun R ι).repr v) = v from funext (Pi.basisFun_repr R ι v)]

/-- Over a directly finite local semiring, a vector with finitely many coordinates is unimodular
if and only if one of its coordinates is a unit. -/
theorem isUnimodular_iff_exists_isUnit {R ι : Type*} [Semiring R] [IsLocalRing R]
    [IsDedekindFiniteMonoid R] [Finite ι]
    {v : ι → R} : Module.IsUnimodular R v ↔ ∃ i, IsUnit (v i) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi.isUnimodular_pi⟩
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := isUnimodular_pi_iff.mp h
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (hb ▸ isUnit_one)
  exact ⟨i, isUnit_of_mul_isUnit_left hi⟩

end TauCeti.Module

/-- Applying a ring homomorphism to the coordinates of a unimodular vector gives a unimodular
vector. -/
theorem Module.IsUnimodular.ringHom_comp {R S ι : Type*} [Semiring R] [Semiring S] [Finite ι]
    (f : R →+* S) {v : ι → R} (hv : Module.IsUnimodular R v) :
    Module.IsUnimodular S (f ∘ v) := by
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := TauCeti.Module.isUnimodular_pi_iff.mp hv
  exact TauCeti.Module.isUnimodular_pi_iff.mpr ⟨f ∘ b, by simp [← map_mul, ← map_sum, hb]⟩

/-- Applying a ring isomorphism to the coordinates leaves unimodularity unchanged. -/
@[simp]
theorem RingEquiv.isUnimodular_comp_iff {R S ι : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {v : ι → R} :
    Module.IsUnimodular S (e ∘ v) ↔ Module.IsUnimodular R v := by
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv e.symm
  let rows : (ι → R) ≃ₛₗ[(e : R →+* S)] (ι → S) :=
    { AddEquiv.piCongrRight (fun _ ↦ e.toAddEquiv) with
      map_smul' := fun a w ↦ funext fun i ↦ e.map_mul a (w i) }
  have hrows : rows v = e ∘ v :=
    funext fun i ↦ AddEquiv.piCongrRight_apply (fun _ ↦ e.toAddEquiv) v i
  rw [← hrows, rows.isUnimodular_apply_iff]

-- Restrict a witness to a ring factor by extending rows by zero before applying the functional,
-- then projecting its value to the same factor.
private theorem TauCeti.Module.isUnimodular_comp_of_factor {R S ι : Type*}
    [Semiring R] [Semiring S]
    (proj : S →+* R) (insert : R →+ S) (hproj : ∀ a, proj (insert a) = a)
    (hmul : ∀ a x, insert (a * proj x) = insert a * x)
    {w : ι → S} (hw : Module.IsUnimodular S w) : Module.IsUnimodular R (proj ∘ w) := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hw
  have hsmul (a : R) (v : ι → S) :
      insert ∘ (a • (proj ∘ v)) = insert a • v :=
    funext fun i ↦ hmul a (v i)
  let restrict := proj.toAddMonoidHom.comp (f.toAddMonoidHom.comp (insert.compLeft ι))
  have hrestrict (v : ι → R) : restrict v = proj (f (insert ∘ v)) := by
    have hinsert : (insert.compLeft ι) v = insert ∘ v :=
      funext fun i ↦ AddMonoidHom.compLeft_apply insert ι v i
    simp [restrict, hinsert]
  have hrestrict_smul (a : R) (v : ι → S) :
      restrict (a • (proj ∘ v)) = a * proj (f v) := by
    rw [hrestrict, hsmul, map_smul]
    simp only [smul_eq_mul, map_mul, hproj]
  have hlinear (a : R) (v : ι → R) : restrict (a • v) = a • restrict v := by
    have hv : proj ∘ (insert ∘ v) = v := funext fun i ↦ hproj (v i)
    simpa only [hv, ← hrestrict, smul_eq_mul] using hrestrict_smul a (insert ∘ v)
  have hvalue : restrict (proj ∘ w) = 1 := by
    simpa only [one_smul, hf, map_one, one_mul] using hrestrict_smul 1 w
  exact Module.isUnimodular_iff.mpr ⟨{ toAddHom := restrict, map_smul' := hlinear }, hvalue⟩

/-- A row over a family of semirings is unimodular exactly when its projection to every
factor is unimodular. -/
@[simp]
theorem TauCeti.Module.isUnimodular_pi_pi_iff {ι κ : Type*} {B : κ → Type*}
    [∀ k, Semiring (B k)]
    {v : ι → ∀ k, B k} :
    Module.IsUnimodular (∀ k, B k) v ↔ ∀ k, Module.IsUnimodular (B k) (fun i ↦ v i k) := by
  classical
  constructor
  · intro hv k
    exact isUnimodular_comp_of_factor (Pi.evalRingHom B k) (AddMonoidHom.single B k)
      (fun a ↦ Pi.single_eq_same k a) (fun a x ↦ Pi.single_mul_left (f := x) a) hv
  · intro h
    choose f hf using fun k ↦ Module.isUnimodular_iff.mp (h k)
    exact Module.isUnimodular_iff.mpr ⟨{
      toAddHom := AddMonoidHom.pi fun k ↦
        (f k).toAddMonoidHom.comp ((Pi.evalAddMonoidHom B k).compLeft ι)
      map_smul' := fun a w ↦ funext fun k ↦ (f k).map_smul (a k) (fun i ↦ w i k) },
      funext hf⟩

/-- A coordinate vector over a product of semirings is unimodular exactly when both of its
components are. -/
@[simp]
theorem TauCeti.Module.isUnimodular_pi_prod_iff {R : Type u} {S : Type v} {ι : Type*}
    [Semiring R] [Semiring S] {w : ι → R × S} :
    Module.IsUnimodular (R × S) w ↔
      Module.IsUnimodular R (Prod.fst ∘ w) ∧ Module.IsUnimodular S (Prod.snd ∘ w) := by
  constructor
  · intro hw
    exact ⟨isUnimodular_comp_of_factor (RingHom.fst R S) (AddMonoidHom.inl R S)
        (fun a ↦ by simp) (fun a x ↦ by simp [Prod.ext_iff]) hw,
      isUnimodular_comp_of_factor (RingHom.snd R S) (AddMonoidHom.inr R S)
        (fun a ↦ by simp) (fun a x ↦ by simp [Prod.ext_iff]) hw⟩
  · rintro ⟨hR, hS⟩
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hR
    obtain ⟨g, hg⟩ := Module.isUnimodular_iff.mp hS
    refine Module.isUnimodular_iff.mpr ⟨{
      toAddHom := (f.toAddMonoidHom.comp ((AddMonoidHom.fst R S).compLeft ι)).prod
        (g.toAddMonoidHom.comp ((AddMonoidHom.snd R S).compLeft ι))
      map_smul' := fun a x ↦ Prod.ext (f.map_smul a.1 (Prod.fst ∘ x))
        (g.map_smul a.2 (Prod.snd ∘ x)) }, Prod.ext hf hg⟩

namespace Module.IsUnimodular

variable {R ι : Type*} [CommSemiring R]

/-- Over a commutative semiring, if `a : ι → R` is unimodular and `b : ι → R` satisfies the
cross-product identity `∀ i j, b i * a j = b j * a i`, then `b` is a unique scalar multiple of
`a`. -/
theorem existsUnique_forall_eq_mul_of_mul_eq_mul {a b : ι → R}
    (ha : Module.IsUnimodular R a) (hab : ∀ i j, b i * a j = b j * a i) :
    ∃! u : R, ∀ j, b j = u * a j := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp ha
  refine ⟨f b, fun j ↦ ?_, fun u hu ↦ ?_⟩
  · have hsmul : a j • b = b j • a :=
      funext fun i ↦ by simpa [mul_comm] using hab i j
    have hval := congrArg f hsmul
    simpa [map_smul, hf, mul_comm] using hval.symm
  · have hb : b = u • a := funext hu
    simp [hb, hf]

/-- Over a commutative semiring, two unimodular coordinate families `a, b : ι → R` satisfy the
cross-product identity `∀ i j, b i * a j = b j * a i` if and only if they differ by multiplication
by a unit. -/
theorem forall_mul_eq_mul_iff_exists_units {a b : ι → R}
    (ha : Module.IsUnimodular R a) (hb : Module.IsUnimodular R b) :
    (∀ i j, b i * a j = b j * a i) ↔ ∃ c : Rˣ, ∀ i, b i = c * a i := by
  constructor
  · intro hab
    obtain ⟨u, hu, -⟩ := ha.existsUnique_forall_eq_mul_of_mul_eq_mul hab
    obtain ⟨g, hg⟩ := Module.isUnimodular_iff.mp hb
    have hgu : u * g a = 1 := by
      have hb_eq : b = u • a := funext hu
      simpa [hb_eq, map_smul, smul_eq_mul] using hg
    exact ⟨⟨u, g a, hgu, by rw [mul_comm, hgu]⟩, hu⟩
  · rintro ⟨c, hc⟩ i j
    rw [hc i, hc j, mul_right_comm, mul_assoc]

end Module.IsUnimodular

namespace LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If a linear functional `f` takes the value `1` at `v`, then `M` is the direct sum of the kernel
of `f` and the free line `R v`: `(x, a) ↦ x + a • v` is an isomorphism `ker f × R ≃ M`, with
inverse `m ↦ (m - f m • v, f m)`. -/
def kerProdEquivOfApplyEqOne {f : M →ₗ[R] R} {v : M} (hf : f v = 1) : (ker f × R) ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap ((ker f).subtype.coprod (toSpanSingleton R M v))
    ((codRestrict (ker f) (id - toSpanSingleton R M v ∘ₗ f)
      (fun m ↦ by simp [mem_ker, hf])).prod f)
    (LinearMap.ext fun m ↦ by simp)
    (LinearMap.ext fun x ↦ by ext <;> simp [mem_ker.mp x.1.property, hf])

/-- `LinearMap.kerProdEquivOfApplyEqOne` sends `(x, a)` to `x + a • v`. -/
@[simp]
theorem kerProdEquivOfApplyEqOne_apply {f : M →ₗ[R] R} {v : M} (hf : f v = 1)
    (x : ker f × R) : kerProdEquivOfApplyEqOne hf x = x.1 + x.2 • v :=
  (rfl)

/-- The kernel component of the inverse of `LinearMap.kerProdEquivOfApplyEqOne` at `m` is
`m - f m • v`. -/
@[simp]
theorem coe_kerProdEquivOfApplyEqOne_symm_apply_fst {f : M →ₗ[R] R} {v : M} (hf : f v = 1)
    (m : M) : (((kerProdEquivOfApplyEqOne hf).symm m).1 : M) = m - f m • v :=
  (rfl)

/-- The `R`-component of the inverse of `LinearMap.kerProdEquivOfApplyEqOne` at `m` is `f m`. -/
@[simp]
theorem kerProdEquivOfApplyEqOne_symm_apply_snd {f : M →ₗ[R] R} {v : M} (hf : f v = 1)
    (m : M) : ((kerProdEquivOfApplyEqOne hf).symm m).2 = f m :=
  (rfl)

/-- If a linear functional `f` on a finite module `M` takes the value `1` at `v`, then `ker f` is
finite: it is a direct summand of `M` (`LinearMap.kerProdEquivOfApplyEqOne`). -/
theorem finite_ker_of_apply_eq_one [Module.Finite R M] {f : M →ₗ[R] R} {v : M} (hf : f v = 1) :
    Module.Finite R (ker f) :=
  .of_surjective (fst R _ R ∘ₗ (kerProdEquivOfApplyEqOne hf).symm.toLinearMap)
    (Prod.fst_surjective.comp (kerProdEquivOfApplyEqOne hf).symm.surjective)

end LinearMap

namespace Module

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {v : M}

/-- A unimodular element does not lie in `I • M` for a proper two-sided ideal `I`. -/
theorem IsUnimodular.notMem_smul_top (hv : IsUnimodular R v) {I : Ideal R} [I.IsTwoSided]
    (hI : I ≠ ⊤) : v ∉ I • (⊤ : Submodule R M) := by
  obtain ⟨f, hf⟩ := isUnimodular_iff.1 hv
  exact fun h ↦ hI ((Ideal.eq_top_iff_one I).2 (hf ▸ f.apply_mem_of_mem_smul_top h))

end Module
