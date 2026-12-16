/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.CentralSimple.Subfield
public import TauCeti.Algebra.QuadraticAlgebra.Hilbert90
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Quaternion algebras as Hermitian planes

Let `E = QuadraticAlgebra R a b`, with `ω² = a + b ω`, and `B = ℍ[R,a,b,c]`, with `i² = a + b i`
and `j² = c`. Sending `ω` to `i` embeds `E` in `B`
(`TauCeti.QuaternionAlgebra.ofQuadraticAlgebra`), and `j α = σ(α) j` for `α ∈ E`, where `σ` is
the conjugation of `E`. So `B = E ⊕ j E`, and right multiplication makes `B` a free right
`E`-module of rank two with basis `1, j`. This right module is `TauCeti.BaseChangeModule f` for the
embedding `f`, whose `E`-action is right multiplication through `f`. It carries the `σ`-Hermitian
form

`H(p + j q, r + j s) = σ(p) r - c σ(q) s`,

the `E`-component of `star x * y` (`TauCeti.QuaternionAlgebra.hermitianForm`).

The pair `(β, α) ∈ Bˣ × Eˣ` acts on the plane by `x ↦ β x α⁻¹`. This action is `E`-linear, and it
is a similitude of `H` with multiplier `Nrd(β) N(α)⁻¹`, where `Nrd` is the reduced norm of `B`
and `N` the norm of `E`. Its `E`-determinant is `Nrd(β) α⁻²`. When `2` is regular in `R`, the
action is trivial exactly for the pairs `(t, t)` with `t ∈ Rˣ`. Over a field `K` with `E` a field
and `c ≠ 0`, every similitude arises this way, so the unitary similitude group of the plane is
`(Bˣ × Eˣ) / Kˣ` on rational points. These are the quaternionic Hermitian planes whose orthogonal
sum `B₁ ⊥ B₂` is the four-dimensional Hermitian space of the exceptional isomorphism
`PGU_E(B₁ ⊥ B₂) ≃ PGU_B(⋀²(B₁ ⊥ B₂))°`.

## Main definitions

* `TauCeti.QuaternionAlgebra.ofQuadraticAlgebra`: the embedding `E →ₐ[R] B`, `ω ↦ i`.
* `TauCeti.QuaternionAlgebra.planeBasis`: the basis `1, j` of `B` as a right `E`-module.
* `TauCeti.QuaternionAlgebra.hermitianForm`: the Hermitian form `H`.
* `TauCeti.QuaternionAlgebra.planeAction`: the action `x ↦ β x α⁻¹` of `Bˣ × Eˣ`.
* `TauCeti.QuaternionAlgebra.planeSimilitude`: the same action as a homomorphism into the
  similitude group of `H`.

## Main results

* `TauCeti.QuaternionAlgebra.hermitianForm_apply_add_mul`: the coordinate formula for `H`.
* `TauCeti.QuaternionAlgebra.isSymm_hermitianForm`: `H` is Hermitian.
* `TauCeti.QuaternionAlgebra.similitudeMultiplier_planeSimilitude`: the multiplier of `(β, α)` is
  `Nrd(β) N(α)⁻¹`.
* `TauCeti.QuaternionAlgebra.det_planeAction`: the `E`-determinant of `(β, α)` is `Nrd(β) α⁻²`.
* `TauCeti.QuaternionAlgebra.planeAction_eq_one_iff`: `(β, α)` acts trivially exactly when `β = α`
  and `α` is fixed by `σ`; `TauCeti.QuaternionAlgebra.ker_planeSimilitude`: if `2` is regular in
  `R`, the kernel consists of the pairs `(t, t)` with `t ∈ Rˣ`.
* `TauCeti.QuaternionAlgebra.planeSimilitude_surjective`: over a field, with `E` a field and
  `c ≠ 0`, every similitude of `H` is `x ↦ β x α⁻¹`.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*,
  §4.1 and §5.3.1.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 2 and §5.2.
-/

public section

open scoped Quaternion QuadraticAlgebra

namespace TauCeti

namespace QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {R : Type*} [CommRing R] {a b : R} (c : R)

/-! ### The quadratic subalgebra -/

/-- The embedding of the quadratic algebra `R[ω]`, `ω² = a + b ω`, into `ℍ[R,a,b,c]` sending `ω`
to `i`. -/
def ofQuadraticAlgebra : QuadraticAlgebra R a b →ₐ[R] ℍ[R,a,b,c] :=
  QuadraticAlgebra.lift ⟨⟨0, 1, 0, 0⟩, by ext <;> simp⟩

theorem ofQuadraticAlgebra_apply (z : QuadraticAlgebra R a b) :
    ofQuadraticAlgebra c z = ⟨z.re, z.im, 0, 0⟩ := by
  ext <;> simp [ofQuadraticAlgebra, QuadraticAlgebra.lift_apply_apply]

@[simp]
theorem re_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).re = z.re := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imI_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imI = z.im := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imJ_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imJ = 0 := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imK_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imK = 0 := by
  rw [ofQuadraticAlgebra_apply]

/-- The embedding of `R[ω]` into `ℍ[R,a,b,c]` is injective. -/
theorem ofQuadraticAlgebra_injective :
    Function.Injective (ofQuadraticAlgebra (a := a) (b := b) c) := fun z w h => by
  have hre := congrArg re h
  have him := congrArg imI h
  simp only [re_ofQuadraticAlgebra, imI_ofQuadraticAlgebra] at hre him
  ext <;> assumption

/-- The embedding commutes with the conjugations of `R[ω]` and `ℍ[R,a,b,c]`. -/
@[simp]
theorem star_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    star (ofQuadraticAlgebra c z) = ofQuadraticAlgebra c (star z) := by
  ext <;> simp

/-- The reduced norm of `ℍ[R,a,b,c]` restricts to the norm of `R[ω]`. -/
@[simp]
theorem normForm_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    normForm a b c (ofQuadraticAlgebra c z) = z.norm := by
  simp [normForm_apply_coordinates, QuadraticAlgebra.norm_def]
  ring

/-- `j α = σ(α) j` for `α` in the quadratic subalgebra. -/
theorem j_mul_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c z =
      ofQuadraticAlgebra c (star z) * ⟨0, 0, 1, 0⟩ := by
  ext <;> simp

/-! ### The plane -/

local notation "E" => QuadraticAlgebra R a b

/-- The quaternion algebra `ℍ[R,a,b,c]` regarded as a right module over its quadratic subalgebra
`R[ω]`, which acts by right multiplication through `ω ↦ i`. -/
local notation "U" => BaseChangeModule (ofQuadraticAlgebra (a := a) (b := b) c)

/-- The identification of `ℍ[R,a,b,c]` with the plane `U`. -/
local notation "ofU" => BaseChangeModule.of (ofQuadraticAlgebra (a := a) (b := b) c)

/-- The coordinates of `x = p + j q` in the basis `1, j`. -/
private def planeEquivFun : U ≃ₗ[E] (Fin 2 → E) where
  toFun x := ![⟨((ofU).symm x).re, ((ofU).symm x).imI⟩,
    ⟨((ofU).symm x).imJ + b * ((ofU).symm x).imK,
      -((ofU).symm x).imK⟩]
  invFun v := ofU
    (ofQuadraticAlgebra c (v 0) + ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c (v 1))
  map_add' x y := by
    ext i : 1
    fin_cases i <;> ext <;> simp <;> ring
  map_smul' z x := by
    obtain ⟨x, rfl⟩ := (ofU).surjective x
    ext i : 1
    fin_cases i <;> ext <;> simp <;> ring
  left_inv x := by
    obtain ⟨x, rfl⟩ := (ofU).surjective x
    simp only [LinearEquiv.symm_apply_apply]
    congr 1
    ext <;> simp
  right_inv v := by
    ext i : 1
    fin_cases i <;> ext <;> simp

variable (a b) in
/-- The basis `1, j` of `ℍ[R,a,b,c]` as a right module over `R[ω]`. -/
noncomputable def planeBasis : Module.Basis (Fin 2) E U :=
  .ofEquivFun (planeEquivFun c)

/-- The coordinates of a quaternion `p + j q` in the basis `1, j` are `p` and `q`. -/
@[simp]
theorem planeBasis_repr_of (x : ℍ[R,a,b,c]) :
    (planeBasis a b c).repr (ofU x) =
      Finsupp.equivFunOnFinite.symm ![⟨x.re, x.imI⟩, ⟨x.imJ + b * x.imK, -x.imK⟩] := by
  ext i : 1
  fin_cases i <;> simp [planeBasis, planeEquivFun]

@[simp]
theorem planeBasis_zero : planeBasis a b c 0 = ofU 1 := by
  simp [planeBasis, planeEquivFun]

@[simp]
theorem planeBasis_one : planeBasis a b c 1 = ofU ⟨0, 0, 1, 0⟩ := by
  simp [planeBasis, planeEquivFun]

instance : Module.Free E U := .of_basis (planeBasis a b c)

instance : Module.Finite E U := .of_basis (planeBasis a b c)

/-! ### The Hermitian form -/

/-- The `R[ω]`-component `p` of a quaternion `p + j q`. -/
private def component (x : ℍ[R,a,b,c]) : E := ⟨x.re, x.imI⟩

private theorem component_add (x y : ℍ[R,a,b,c]) :
    component c (x + y) = component c x + component c y := by
  ext <;> simp [component]

private theorem component_mul_ofQuadraticAlgebra (x : ℍ[R,a,b,c]) (z : E) :
    component c (x * ofQuadraticAlgebra c z) = component c x * z := by
  ext <;> simp [component]

private theorem component_ofQuadraticAlgebra_mul (z : E) (x : ℍ[R,a,b,c]) :
    component c (ofQuadraticAlgebra c z * x) = z * component c x := by
  ext <;> simp [component]

private theorem component_star (x : ℍ[R,a,b,c]) : component c (star x) = star (component c x) := by
  ext <;> simp [component]

private theorem component_coe_mul (r : R) (x : ℍ[R,a,b,c]) :
    component c ((r : ℍ[R,a,b,c]) * x) = algebraMap R E r * component c x := by
  ext <;> simp [component]

private theorem ofU_symm_smul (z : E) (x : U) :
    (ofU).symm (z • x) = (ofU).symm x * ofQuadraticAlgebra c z := by
  obtain ⟨x, rfl⟩ := (ofU).surjective x
  rw [BaseChangeModule.lsmul_of, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable (a b) in
/-- The Hermitian form of `ℍ[R,a,b,c]` as a right `R[ω]`-module: `H(x, y)` is the
`R[ω]`-component of `star x * y`, so that `H(p + j q, r + j s) = σ(p) r - c σ(q) s`
(`TauCeti.QuaternionAlgebra.hermitianForm_apply_add_mul`). It is conjugate-linear in the first
variable. -/
noncomputable def hermitianForm : U →ₗ⋆[E] U →ₗ[E] E :=
  LinearMap.mk₂'ₛₗ (starRingEnd E) (RingHom.id E)
    (fun x y => component c (star ((ofU).symm x) * (ofU).symm y))
    (fun x x' y => by rw [map_add, star_add, add_mul, component_add])
    (fun z x y => by
      rw [ofU_symm_smul, star_mul, star_ofQuadraticAlgebra, mul_assoc,
        component_ofQuadraticAlgebra_mul, starRingEnd_apply, smul_eq_mul])
    (fun x y y' => by rw [map_add, mul_add, component_add])
    (fun z x y => by
      rw [ofU_symm_smul, ← mul_assoc, component_mul_ofQuadraticAlgebra, RingHom.id_apply,
        smul_eq_mul, mul_comm])

/-- `H(x, y)` is the `R[ω]`-component of `star x * y`. -/
theorem hermitianForm_of_of (x y : ℍ[R,a,b,c]) :
    hermitianForm a b c (ofU x) (ofU y) = ⟨(star x * y).re, (star x * y).imI⟩ := by
  simp [hermitianForm, component]

/-- **The Hermitian form in coordinates**: `H(p + j q, r + j s) = σ(p) r - c σ(q) s`. -/
theorem hermitianForm_apply_add_mul (p q r s : E) :
    hermitianForm a b c (ofU (ofQuadraticAlgebra c p + ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c q))
        (ofU (ofQuadraticAlgebra c r + ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c s)) =
      star p * r - algebraMap R E c * (star q * s) := by
  rw [hermitianForm_of_of]
  ext <;> simp <;> ring

/-- The Hermitian form on the diagonal is the reduced norm. -/
theorem hermitianForm_of_self (x : ℍ[R,a,b,c]) :
    hermitianForm a b c (ofU x) (ofU x) = algebraMap R E (normForm a b c x) := by
  simp only [hermitianForm, LinearMap.mk₂'ₛₗ_apply, LinearEquiv.symm_apply_apply,
    star_mul_self]
  ext <;> simp [component]

/-- The form `H` is Hermitian: `H(y, x) = σ(H(x, y))`. -/
theorem isSymm_hermitianForm : (hermitianForm a b c).IsSymm := by
  refine LinearMap.isSymm_def.mpr fun x y => ?_
  simp only [hermitianForm, LinearMap.mk₂'ₛₗ_apply, starRingEnd_apply, ← component_star,
    star_mul, star_star]

/-- Left multiplication by `β` multiplies the Hermitian form by the reduced norm of `β`. -/
theorem hermitianForm_mul_mul (β x y : ℍ[R,a,b,c]) :
    hermitianForm a b c (ofU (β * x)) (ofU (β * y)) =
      normForm a b c β • hermitianForm a b c (ofU x) (ofU y) := by
  simp only [hermitianForm, LinearMap.mk₂'ₛₗ_apply, LinearEquiv.symm_apply_apply, star_mul]
  rw [mul_assoc, ← mul_assoc (star β), star_mul_self, ← mul_assoc, ← coe_commutes, mul_assoc,
    component_coe_mul, Algebra.smul_def]

/-! ### The action of `Bˣ × Eˣ` -/

open scoped TensorProduct in
/-- The pair `(β, α)` as the unit `α⁻¹ ⊗ β` of `R[ω] ⊗[R] ℍ[R,a,b,c]`, which acts on the plane by
`x ↦ β x α⁻¹`. -/
private noncomputable def unitsHom : ℍ[R,a,b,c]ˣ × Eˣ →* (E ⊗[R] ℍ[R,a,b,c])ˣ :=
  MonoidHom.noncommCoprod
    (Units.map (Algebra.TensorProduct.includeRight : ℍ[R,a,b,c] →ₐ[R] E ⊗[R] ℍ[R,a,b,c]))
    ((Units.map (Algebra.TensorProduct.includeLeft : E →ₐ[R] E ⊗[R] ℍ[R,a,b,c])).comp
      invMonoidHom)
    (fun β α => Commute.units_val_iff.mp <| by
      simp [commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul])

open scoped TensorProduct in
private theorem coe_unitsHom (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    (unitsHom c g : E ⊗[R] ℍ[R,a,b,c]) = ((g.2⁻¹ : Eˣ) : E) ⊗ₜ (g.1 : ℍ[R,a,b,c]) := by
  simp [unitsHom, Algebra.TensorProduct.tmul_mul_tmul]

variable (a b) in
/-- The action of `(β, α) ∈ ℍ[R,a,b,c]ˣ × R[ω]ˣ` on the plane by `x ↦ β x α⁻¹`, as a homomorphism
into the group of `R[ω]`-linear automorphisms. -/
noncomputable def planeAction : ℍ[R,a,b,c]ˣ × Eˣ →* (U ≃ₗ[E] U) :=
  (DistribMulAction.toModuleAut E U).comp (unitsHom c)

@[simp]
theorem planeAction_apply_of (g : ℍ[R,a,b,c]ˣ × Eˣ) (x : ℍ[R,a,b,c]) :
    planeAction a b c g (ofU x) = ofU (g.1 * x * ofQuadraticAlgebra c ((g.2⁻¹ : Eˣ) : E)) := by
  simp [planeAction, Units.smul_def, coe_unitsHom, BaseChangeModule.smul_of]

/-- The `R[ω]`-determinant of `x ↦ β x α⁻¹` is `Nrd(β) α⁻²`. -/
theorem det_planeAction (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    LinearMap.det (planeAction a b c g : U →ₗ[E] U) =
      algebraMap R E (normForm a b c g.1) * ((g.2⁻¹ : Eˣ) : E) ^ 2 := by
  rw [← LinearMap.det_toMatrix (planeBasis a b c), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, planeBasis_zero,
    planeBasis_one, planeAction_apply_of, planeBasis_repr_of]
  ext <;> simp [normForm_apply_coordinates, sq] <;> ring

/-- The multiplier `Nrd(β) N(α)⁻¹` of the pair `(β, α)`. -/
private noncomputable def planeMultiplier : ℍ[R,a,b,c]ˣ × Eˣ →* Rˣ :=
  (Units.map (normFormMonoidHom a b c)).comp (MonoidHom.fst _ _) *
    (Units.map (QuadraticAlgebra.norm : E →* R)).comp (MonoidHom.snd _ _ )⁻¹

private theorem coe_planeMultiplier (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    (planeMultiplier c g : R) = normForm a b c g.1 * QuadraticAlgebra.norm ((g.2⁻¹ : Eˣ) : E) := by
  simp [planeMultiplier, ← map_inv]

private theorem planeAction_mem_similitudeGroup (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    (planeAction a b c g, planeMultiplier c g) ∈ (hermitianForm a b c).similitudeGroup R := by
  rw [LinearMap.mem_similitudeGroup_iff]
  intro x y
  obtain ⟨x, rfl⟩ := (ofU).surjective x
  obtain ⟨y, rfl⟩ := (ofU).surjective y
  simp only [planeAction_apply_of]
  rw [← BaseChangeModule.lsmul_of, ← BaseChangeModule.lsmul_of, LinearMap.map_smulₛₗ₂,
    LinearMap.map_smul, hermitianForm_mul_mul, starRingEnd_apply, smul_eq_mul, smul_eq_mul,
    Units.smul_def, coe_planeMultiplier, Algebra.smul_def, Algebra.smul_def, map_mul,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  ring

variable (a b) in
/-- The action `x ↦ β x α⁻¹` of `(β, α) ∈ ℍ[R,a,b,c]ˣ × R[ω]ˣ` as a homomorphism into the
similitude group of the Hermitian form, with multiplier `Nrd(β) N(α)⁻¹`
(`TauCeti.QuaternionAlgebra.similitudeMultiplier_planeSimilitude`). Over a field this is the map
from `Bˣ × Eˣ` to the rational points of the unitary similitude group `GU_E(B)`. -/
noncomputable def planeSimilitude : ℍ[R,a,b,c]ˣ × Eˣ →* (hermitianForm a b c).similitudeGroup R :=
  ((planeAction a b c).prod (planeMultiplier c)).codRestrict _ (planeAction_mem_similitudeGroup c)

@[simp]
theorem coe_planeSimilitude (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    (planeSimilitude a b c g : (U ≃ₗ[E] U) × Rˣ) =
      (planeAction a b c g, Units.map (normFormMonoidHom a b c) g.1 *
        (Units.map (QuadraticAlgebra.norm : E →* R) g.2)⁻¹) := by
  simp [planeSimilitude, planeMultiplier]

/-- **The multiplier of `(β, α)` is `Nrd(β) N(α)⁻¹`.** -/
theorem similitudeMultiplier_planeSimilitude (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    (hermitianForm a b c).similitudeMultiplier R (planeSimilitude a b c g) =
      Units.map (normFormMonoidHom a b c) g.1 * (Units.map (QuadraticAlgebra.norm : E →* R) g.2)⁻¹
    := by
  simp

/-- A scalar of `R[ω]` fixed by the conjugation is central in `ℍ[R,a,b,c]`. -/
private theorem ofQuadraticAlgebra_mul_comm_of_star_eq {z : E} (hz : star z = z)
    (x : ℍ[R,a,b,c]) : ofQuadraticAlgebra c z * x = x * ofQuadraticAlgebra c z := by
  have h1 := congrArg QuadraticAlgebra.re hz
  have h2 := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h1 h2
  ext <;> simp
  · ring
  · ring
  · linear_combination (-x.imJ) * h1 - a * x.imK * h2
  · linear_combination x.imK * h1 - x.imJ * h2

/-- **The kernel of the action.** The pair `(β, α)` acts trivially exactly when `β` is the image
of `α` and `α` is fixed by the conjugation of `R[ω]`. -/
theorem planeAction_eq_one_iff (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    planeAction a b c g = 1 ↔
      (g.1 : ℍ[R,a,b,c]) = ofQuadraticAlgebra c g.2 ∧ star (g.2 : E) = g.2 := by
  constructor
  · intro h
    have h1 := congrArg (ofU).symm (LinearEquiv.congr_fun h (ofU 1))
    have hj := congrArg (ofU).symm (LinearEquiv.congr_fun h (ofU ⟨0, 0, 1, 0⟩))
    simp only [planeAction_apply_of, LinearEquiv.symm_apply_apply, one_apply_eq_self,
      mul_one] at h1 hj
    have hβ : (g.1 : ℍ[R,a,b,c]) = ofQuadraticAlgebra c g.2 := by
      rw [← mul_one (g.1 : ℍ[R,a,b,c]), ← map_one (ofQuadraticAlgebra c), ← Units.inv_mul g.2,
        map_mul, ← mul_assoc, h1, one_mul]
    refine ⟨hβ, ?_⟩
    rw [hβ] at hj
    have hcomm : ofQuadraticAlgebra c (g.2 : E) * ⟨0, 0, 1, 0⟩ =
        ofQuadraticAlgebra c (star (g.2 : E)) * ⟨0, 0, 1, 0⟩ :=
      calc ofQuadraticAlgebra c (g.2 : E) * ⟨0, 0, 1, 0⟩
          = ofQuadraticAlgebra c (g.2 : E) * ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c ↑g.2⁻¹ *
              ofQuadraticAlgebra c (g.2 : E) := by
            rw [mul_assoc _ (ofQuadraticAlgebra c _), ← map_mul, Units.inv_mul, map_one, mul_one]
        _ = ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c (g.2 : E) := by rw [hj]
        _ = ofQuadraticAlgebra c (star (g.2 : E)) * ⟨0, 0, 1, 0⟩ := j_mul_ofQuadraticAlgebra c _
    have hJ := congrArg imJ hcomm
    have hK := congrArg imK hcomm
    simp only [ofQuadraticAlgebra_apply, mk_mul_mk] at hJ hK
    ext
    · linear_combination -hJ
    · linear_combination -hK
  · rintro ⟨hβ, hα⟩
    ext x
    obtain ⟨x, rfl⟩ := (ofU).surjective x
    rw [planeAction_apply_of, hβ, ofQuadraticAlgebra_mul_comm_of_star_eq c hα, mul_assoc,
      ← map_mul, Units.mul_inv, map_one, mul_one, one_apply_eq_self]

/-- A pair acts trivially as a similitude exactly when it acts trivially on the plane: the
multiplier `Nrd(β) N(α)⁻¹` of a trivially acting pair is automatically `1`. -/
theorem planeSimilitude_eq_one_iff (g : ℍ[R,a,b,c]ˣ × Eˣ) :
    planeSimilitude a b c g = 1 ↔ planeAction a b c g = 1 := by
  refine ⟨fun h => by simpa using congrArg ((hermitianForm a b c).similitudeToLinearEquiv R) h,
    fun h => ?_⟩
  obtain ⟨hβ, -⟩ := (planeAction_eq_one_iff c g).mp h
  refine LinearMap.similitudeGroup_ext _ _ (by simpa using h) ?_
  rw [similitudeMultiplier_planeSimilitude, map_one, mul_inv_eq_one]
  ext
  rw [Units.coe_map, Units.coe_map, normFormMonoidHom_apply, hβ, normForm_ofQuadraticAlgebra]

/-- **The kernel of the action.** If `2` is regular in `R`, the pair `(β, α)` acts trivially on
the plane exactly when `β = α = t` for a unit `t` of `R`. -/
theorem ker_planeSimilitude (h2 : IsRegular (2 : R)) :
    (planeSimilitude a b c).ker =
      ((Units.map (algebraMap R ℍ[R,a,b,c]).toMonoidHom).prod
        (Units.map (algebraMap R E).toMonoidHom)).range := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, planeSimilitude_eq_one_iff,
    planeAction_eq_one_iff]
  constructor
  · rintro ⟨hβ, hα⟩
    have him : (g.2 : E).im = 0 := by
      have := congrArg QuadraticAlgebra.im hα
      rw [QuadraticAlgebra.im_star] at this
      exact h2.left (by linear_combination -this : 2 * (g.2 : E).im = 2 * 0)
    have hre : (g.2 : E) = algebraMap R E (g.2 : E).re := by
      ext <;> simp [him]
    have hunit : IsUnit (g.2 : E).re := by
      have := (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp g.2.isUnit)
      rwa [hre, QuadraticAlgebra.norm_algebraMap, isUnit_pow_iff two_ne_zero] at this
    have hι : ofQuadraticAlgebra c (g.2 : E) = algebraMap R ℍ[R,a,b,c] (g.2 : E).re := by
      conv_lhs => rw [hre]
      exact (ofQuadraticAlgebra c).commutes _
    refine ⟨hunit.unit, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · simp [hβ, hι]
    · simpa using hre.symm
  · rintro ⟨t, rfl⟩
    refine ⟨?_, by ext <;> simp⟩
    simp

/-! ### Surjectivity over a field -/

section Field

variable {K : Type*} [Field K] {a b : K} (c : K)

local notation "L" => QuadraticAlgebra K a b

/-- The plane `ℍ[K,a,b,c]` over the quadratic algebra `L = K(ω)`. -/
local notation "V" => BaseChangeModule (ofQuadraticAlgebra (a := a) (b := b) c)

/-- The identification of `ℍ[K,a,b,c]` with the plane `V`. -/
local notation "ofV" => BaseChangeModule.of (ofQuadraticAlgebra (a := a) (b := b) c)

private theorem hermitianForm_ne_zero : hermitianForm a b c ≠ 0 := fun h => by
  have := LinearMap.congr_fun₂ h (ofV 1) (ofV 1)
  simp [hermitianForm_of_self] at this

/-- An isometry of the plane fixing `1` is conjugation `x ↦ δ x δ⁻¹` by a unit `δ` of `L`: it
sends `j` to `j γ` with `N(γ) = 1`, and Hilbert 90 writes `γ = σ(δ) / δ`. -/
private theorem exists_eq_planeAction_of_isometry [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] (hc : c ≠ 0)
    (g : V ≃ₗ[L] V) (hiso : ∀ x y, hermitianForm a b c (g x) (g y) = hermitianForm a b c x y)
    (h1 : g (ofV 1) = ofV 1) :
    ∃ δ : Lˣ, g = planeAction a b c (Units.map (ofQuadraticAlgebra c).toMonoidHom δ, δ) := by
  -- The image `y` of `j` is orthogonal to `1`, so it is `j γ`.
  set y := (ofV).symm (g (ofV ⟨0, 0, 1, 0⟩))
  have hgy : g (ofV ⟨0, 0, 1, 0⟩) = ofV y := ((ofV).apply_symm_apply _).symm
  have h1y := hiso (ofV 1) (ofV ⟨0, 0, 1, 0⟩)
  rw [h1, hgy, hermitianForm_of_of, hermitianForm_of_of] at h1y
  have hre := congrArg QuadraticAlgebra.re h1y
  have him := congrArg QuadraticAlgebra.im h1y
  simp only [star_one, one_mul] at hre him
  set γ : L := ⟨y.imJ + b * y.imK, -y.imK⟩
  have hyγ : y = ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c γ := by
    ext <;> simp [γ, hre, him]
  -- Comparing `H(y, y) = H(j, j) = -c` gives `N(γ) = 1`.
  have hγ : QuadraticAlgebra.norm γ = 1 := by
    have hjj := hiso (ofV ⟨0, 0, 1, 0⟩) (ofV ⟨0, 0, 1, 0⟩)
    rw [hgy, hermitianForm_of_self, hermitianForm_of_self, hyγ, normForm_mul,
      normForm_ofQuadraticAlgebra] at hjj
    have hj : normForm a b c (⟨0, 0, 1, 0⟩ : ℍ[K,a,b,c]) = -c := by
      simp [normForm_apply_coordinates]
    rw [hj] at hjj
    exact mul_left_cancel₀ (neg_ne_zero.mpr hc)
      (((algebraMap K L).injective hjj).trans (mul_one _).symm)
  -- By Hilbert 90, `γ = σ(δ) / δ`; conjugation by `δ` agrees with `g` on the basis `1, j`.
  obtain ⟨δ, hδ⟩ := QuadraticAlgebra.exists_star_eq_mul_of_norm_eq_one hγ
  refine ⟨δ, (planeBasis a b c).ext' fun i => ?_⟩
  fin_cases i
  · simp [h1, ← map_mul]
  · simp only [Fin.mk_one, planeBasis_one, hgy, planeAction_apply_of, hyγ]
    congr 1
    have hδj : ofQuadraticAlgebra c (δ : L) * ⟨0, 0, 1, 0⟩ =
        ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c (star (δ : L)) := by
      rw [j_mul_ofQuadraticAlgebra, star_star]
    have hw : ((Units.map (ofQuadraticAlgebra c).toMonoidHom δ : ℍ[K,a,b,c]ˣ) : ℍ[K,a,b,c]) =
        ofQuadraticAlgebra c (δ : L) := by
      simp
    rw [hw, hδj, mul_assoc, ← map_mul, hδ, mul_assoc, Units.mul_inv, mul_one]

/-- **Every similitude of the plane comes from a pair `(β, α)`.** If `L = K(ω)` is a field and
`c ≠ 0`, every similitude of the Hermitian form on `ℍ[K,a,b,c]` is `x ↦ β x α⁻¹` for some
`(β, α) ∈ ℍ[K,a,b,c]ˣ × Lˣ`. Together with `TauCeti.QuaternionAlgebra.ker_planeSimilitude`, this
identifies the unitary similitude group of the plane with `(ℍ[K,a,b,c]ˣ × Lˣ) / Kˣ`. -/
theorem planeSimilitude_surjective [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] (hc : c ≠ 0) :
    Function.Surjective (planeSimilitude a b c) := by
  rintro ⟨⟨g, ν⟩, hs⟩
  rw [LinearMap.mem_similitudeGroup_iff] at hs
  -- The image `β₀` of `1` is a unit of reduced norm `ν`.
  set β₀ := (ofV).symm (g (ofV 1))
  have hgβ₀ : g (ofV 1) = ofV β₀ := ((ofV).apply_symm_apply _).symm
  have hnorm : normForm a b c β₀ = ν := by
    have := hs (ofV 1) (ofV 1)
    rw [hgβ₀, hermitianForm_of_self, hermitianForm_of_self, normForm_one, map_one,
      Units.smul_def, Algebra.smul_def, mul_one] at this
    exact (algebraMap K L).injective this
  have hunit : IsUnit β₀ := (isUnit_iff_normForm_isUnit a b c β₀).mpr (hnorm ▸ ν.isUnit)
  set u : ℍ[K,a,b,c]ˣ := hunit.unit
  have hu : (u : ℍ[K,a,b,c]) = β₀ := hunit.unit_spec
  -- `P = (u⁻¹, 1)` undoes `β₀`, so `P ∘ g` is an isometry fixing `1`.
  set P := planeAction a b c (u⁻¹, 1)
  have hP : ∀ x : ℍ[K,a,b,c], P (ofV x) = ofV (↑u⁻¹ * x) := fun x => by
    simp [P, planeAction_apply_of]
  have hiso : ∀ x y, hermitianForm a b c ((P * g) x) ((P * g) y) = hermitianForm a b c x y := by
    intro x y
    obtain ⟨X, hX⟩ := (ofV).surjective (g x)
    obtain ⟨Y, hY⟩ := (ofV).surjective (g y)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hX, ← hY, hP, hP, hermitianForm_mul_mul, hX, hY,
      hs, Units.smul_def, smul_smul, ← hnorm, ← hu, normForm_units_inv_mul, one_smul]
  have hP1 : (P * g) (ofV 1) = ofV 1 := by
    rw [mul_apply_eq_comp, hgβ₀, hP, ← hu, Units.inv_mul]
  obtain ⟨δ, hδ⟩ := exists_eq_planeAction_of_isometry c hc (P * g) hiso hP1
  -- So `g = (u, 1) (P ∘ g)` is the action of `(u δ, δ)`.
  refine ⟨(u * Units.map (ofQuadraticAlgebra c).toMonoidHom δ, δ),
    LinearMap.similitudeToLinearEquiv_injective _ K (hermitianForm_ne_zero c) ?_⟩
  have hsplit : ((u * Units.map (ofQuadraticAlgebra c).toMonoidHom δ, δ) : ℍ[K,a,b,c]ˣ × Lˣ) =
      (u, 1) * (Units.map (ofQuadraticAlgebra c).toMonoidHom δ, δ) := by
    simp
  simp only [LinearMap.similitudeToLinearEquiv_apply, coe_planeSimilitude]
  rw [hsplit, map_mul, ← hδ, ← mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel, one_mul,
    Prod.mk_one_one, map_one, one_mul]

end Field

end QuaternionAlgebra

end TauCeti
