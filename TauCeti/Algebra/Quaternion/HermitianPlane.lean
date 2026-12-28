/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.CentralSimple.Subfield
public import TauCeti.Algebra.QuadraticAlgebra.Hilbert90
public import TauCeti.Algebra.Quaternion.QuadraticSubalgebra
public import TauCeti.LinearAlgebra.ExteriorPower.PlaneStar
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Quaternion algebras as Hermitian planes

Let `E = QuadraticAlgebra R a b`, with `ω² = a + b ω`, and `B = ℍ[R,a,b,c]`, with `i² = a + b i`
and `j² = c`. Sending `ω` to `i` embeds `E` in `B`
(`TauCeti.QuaternionAlgebra.ofQuadraticAlgebra`, in
`TauCeti.Algebra.Quaternion.QuadraticSubalgebra`), and `j α = σ(α) j` for `α ∈ E`, where `σ` is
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
and `c ≠ 0`, every similitude arises this way, so, when `2 ≠ 0` in `K`, the unitary similitude
group of the plane is `(Bˣ × Eˣ) / Kˣ` on rational points. These are the quaternionic Hermitian
planes whose orthogonal sum `B₁ ⊥ B₂` is the four-dimensional Hermitian space of the exceptional
isomorphism `PGU_E(B₁ ⊥ B₂) ≃ PGU_B(⋀²(B₁ ⊥ B₂))°`.

Relative to the trivialisation of `⋀²` sending `1 ∧ j` to `1`, the form `H` has volume `-c`, and
its plane operator `L` (`LinearMap.planeStar`), characterised by `vol (L x ∧ y) = H(x, y)`, is
right multiplication by `-j`; so `L ∘ L = c`.

## Main definitions

* `TauCeti.QuaternionAlgebra.planeBasis`: the basis `1, j` of `B` as a right `E`-module.
* `TauCeti.QuaternionAlgebra.hermitianForm`: the Hermitian form `H`.
* `TauCeti.QuaternionAlgebra.planeAction`: the action `x ↦ β x α⁻¹` of `Bˣ × Eˣ`.
* `TauCeti.QuaternionAlgebra.planeSimilitude`: the same action as a homomorphism into the
  similitude group of `H`.

## Main results

* `TauCeti.QuaternionAlgebra.hermitianForm_apply_add_mul`: the coordinate formula for `H`.
* `TauCeti.QuaternionAlgebra.hermitianForm_planeBasis`: `H` is `diag(1, -c)` in the basis `1, j`.
* `TauCeti.QuaternionAlgebra.isSymm_hermitianForm`: `H` is Hermitian.
* `TauCeti.QuaternionAlgebra.similitudeMultiplier_planeSimilitude`: the multiplier of `(β, α)` is
  `Nrd(β) N(α)⁻¹`.
* `TauCeti.QuaternionAlgebra.det_planeAction`: the `E`-determinant of `(β, α)` is `Nrd(β) α⁻²`.
* `TauCeti.QuaternionAlgebra.planeAction_eq_one_iff`: `(β, α)` acts trivially exactly when `β = α`
  and `α` is fixed by `σ`; `TauCeti.QuaternionAlgebra.ker_planeSimilitude`: if `2` is regular in
  `R`, the kernel consists of the pairs `(t, t)` with `t ∈ Rˣ`.
* `TauCeti.QuaternionAlgebra.planeSimilitude_surjective`: over a field, with `E` a field and
  `c ≠ 0`, every similitude of `H` is `x ↦ β x α⁻¹`.
* `TauCeti.QuaternionAlgebra.sesqVolume_hermitianForm`: the volume of `H` is `-c`.
* `TauCeti.QuaternionAlgebra.planeStar_hermitianForm_of`: the plane operator of `H` is
  `x ↦ -x j`; `TauCeti.QuaternionAlgebra.planeStar_planeStar_hermitianForm`: its square is `c`.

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
      simp [ofU_symm_smul, component_ofQuadraticAlgebra_mul, mul_assoc, starRingEnd_apply])
    (fun x y y' => by rw [map_add, mul_add, component_add])
    (fun z x y => by
      simp [ofU_symm_smul, ← mul_assoc, component_mul_ofQuadraticAlgebra, mul_comm])

/-- `H(x, y)` is the `R[ω]`-component of `star x * y`. -/
@[simp]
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

/-- **The Gram matrix of `H` in the basis `1, j`** is `diag(1, -c)`. -/
theorem hermitianForm_planeBasis (i k : Fin 2) :
    hermitianForm a b c (planeBasis a b c i) (planeBasis a b c k) =
      Matrix.diagonal ![1, -algebraMap R E c] i k := by
  fin_cases i <;> fin_cases k <;> ext <;> simp [Matrix.diagonal]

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
  have h : star x * star β * (β * y) = (normForm a b c β : ℍ[R,a,b,c]) * (star x * y) := by
    rw [mul_assoc, ← mul_assoc (star β), star_mul_self, (coe_commute _ _).symm.left_comm]
  simp only [hermitianForm, LinearMap.mk₂'ₛₗ_apply, LinearEquiv.symm_apply_apply, star_mul, h,
    component_coe_mul, Algebra.smul_def]

/-- Right multiplication by `z` and `w` in `R[ω]` multiplies the Hermitian form by `σ(z) w`. -/
private theorem hermitianForm_mul_ofQuadraticAlgebra (x y : ℍ[R,a,b,c]) (z w : E) :
    hermitianForm a b c (ofU (x * ofQuadraticAlgebra c z)) (ofU (y * ofQuadraticAlgebra c w)) =
      star z * w * hermitianForm a b c (ofU x) (ofU y) := by
  rw [← BaseChangeModule.lsmul_of, ← BaseChangeModule.lsmul_of]
  simp only [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, starRingEnd_apply, smul_eq_mul, mul_assoc]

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
  -- `β x α⁻¹` scales `H` by `Nrd(β)` on the left and by `σ(α⁻¹) α⁻¹ = N(α⁻¹)` on the right.
  simp only [planeAction_apply_of, hermitianForm_mul_ofQuadraticAlgebra, hermitianForm_mul_mul,
    Units.smul_def, coe_planeMultiplier, Algebra.smul_def, map_mul,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  ring

/-- If `g` is a similitude with multiplier `Nrd(u)`, then `x ↦ u⁻¹ g(x)` is an isometry: left
multiplication by `u⁻¹` scales the form by `Nrd(u)⁻¹`, which cancels the multiplier. -/
private theorem isometry_planeAction_inv_mul {g : U ≃ₗ[E] U} {u : ℍ[R,a,b,c]ˣ}
    (hg : (g, Units.map (normFormMonoidHom a b c) u) ∈ (hermitianForm a b c).similitudeGroup R)
    (x y : U) :
    hermitianForm a b c ((planeAction a b c (u⁻¹, 1) * g) x)
        ((planeAction a b c (u⁻¹, 1) * g) y) = hermitianForm a b c x y := by
  have h := mul_mem (planeAction_mem_similitudeGroup c (u⁻¹, 1)) hg
  have h1 : planeMultiplier c (u⁻¹, 1) * Units.map (normFormMonoidHom a b c) u = 1 := by
    simp [planeMultiplier]
  rw [Prod.mk_mul_mk, h1, LinearMap.mem_similitudeGroup_iff] at h
  simpa using h x y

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
      simpa [mul_assoc] using congrArg (· * ofQuadraticAlgebra c (g.2 : E)) h1
    refine ⟨hβ, ?_⟩
    rw [hβ] at hj
    have hcomm : ofQuadraticAlgebra c (g.2 : E) * ⟨0, 0, 1, 0⟩ =
        ofQuadraticAlgebra c (star (g.2 : E)) * ⟨0, 0, 1, 0⟩ :=
      calc ofQuadraticAlgebra c (g.2 : E) * ⟨0, 0, 1, 0⟩
          = ofQuadraticAlgebra c (g.2 : E) * ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c ↑g.2⁻¹ *
              ofQuadraticAlgebra c (g.2 : E) := by
            simp [mul_assoc]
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
    simp [hβ, ofQuadraticAlgebra_mul_comm_of_star_eq c hα, mul_assoc]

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
  simp [hβ]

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

/-! ### The plane operator -/

section PlaneStar

/-- **The volume of the plane**: relative to the trivialisation sending `1 ∧ j` to `1`, the
Hermitian form `diag(1, -c)` has volume `-c`. -/
theorem sesqVolume_hermitianForm :
    (hermitianForm a b c).sesqVolume (planeBasis a b c).exteriorPowerTopEquiv =
      -algebraMap R E c := by
  rw [LinearMap.sesqVolume_exteriorPowerTopEquiv, Matrix.det_fin_two]
  simp [LinearMap.toMatrix₂_apply]

variable [Nontrivial R]

variable (a b) in
/-- The plane `ℍ[R,a,b,c]` has rank two over `R[ω]`. -/
theorem finrank_plane : Module.finrank E U = 2 := by
  rw [Module.finrank_eq_card_basis (planeBasis a b c), Fintype.card_fin]

/-- **The plane operator is right multiplication by `-j`**: relative to the trivialisation sending
`1 ∧ j` to `1`, the plane operator `L` of the Hermitian form, characterised by
`vol (L x ∧ y) = H(x, y)`, sends `x` to `-x j`. In particular `L 1 = -j` and `L j = -c`. -/
@[simp]
theorem planeStar_hermitianForm_of (x : ℍ[R,a,b,c]) :
    (hermitianForm a b c).planeStar (planeBasis a b c).exteriorPowerTopEquiv (finrank_plane a b c)
      (ofU x) = ofU (-(x * ⟨0, 0, 1, 0⟩)) := by
  have h := (hermitianForm a b c).smul_planeStar (planeBasis a b c).exteriorPowerTopEquiv
    (finrank_plane a b c) (planeBasis a b c) (ofU x)
  rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Module.Basis.det_self, one_smul] at h
  rw [h, planeBasis_zero, planeBasis_one, hermitianForm_of_of, hermitianForm_of_of,
    BaseChangeModule.lsmul_of, BaseChangeModule.lsmul_of, ← map_sub]
  congr 1
  ext <;> simp

/-- **The square of the plane operator** is `c`: relative to the trivialisation sending `1 ∧ j` to
`1`, the plane operator `L` of the Hermitian form `diag(1, -c)` satisfies `L (L x) = c x`, minus
the volume `-c` of the form. -/
theorem planeStar_planeStar_hermitianForm (x : U) :
    (hermitianForm a b c).planeStar (planeBasis a b c).exteriorPowerTopEquiv (finrank_plane a b c)
      ((hermitianForm a b c).planeStar (planeBasis a b c).exteriorPowerTopEquiv
        (finrank_plane a b c) x) = algebraMap R E c • x := by
  rw [(isSymm_hermitianForm c).planeStar_planeStar, sesqVolume_hermitianForm, neg_neg]

end PlaneStar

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
  simp at this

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
    rw [hw, hδj, mul_assoc, ← map_mul, hδ, Units.mul_inv_cancel_right]

/-- **Every similitude of the plane comes from a pair `(β, α)`.** If `L = K(ω)` is a field and
`c ≠ 0`, every similitude of the Hermitian form on `ℍ[K,a,b,c]` is `x ↦ β x α⁻¹` for some
`(β, α) ∈ ℍ[K,a,b,c]ˣ × Lˣ`. When `2 ≠ 0` in `K`, together with
`TauCeti.QuaternionAlgebra.ker_planeSimilitude`, this identifies the unitary similitude group of the
plane with `(ℍ[K,a,b,c]ˣ × Lˣ) / Kˣ`. -/
theorem planeSimilitude_surjective [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] (hc : c ≠ 0) :
    Function.Surjective (planeSimilitude a b c) := by
  rintro ⟨⟨g, ν⟩, hs⟩
  -- The image `β₀` of `1` is a unit of reduced norm `ν`.
  set β₀ := (ofV).symm (g (ofV 1))
  have hgβ₀ : g (ofV 1) = ofV β₀ := ((ofV).apply_symm_apply _).symm
  have hnorm : normForm a b c β₀ = ν := by
    have := LinearMap.mem_similitudeGroup_iff.mp hs (ofV 1) (ofV 1)
    simp only [hgβ₀, hermitianForm_of_self, normForm_one, map_one, Units.smul_def,
      Algebra.smul_def, mul_one] at this
    exact (algebraMap K L).injective this
  have hunit : IsUnit β₀ := (isUnit_iff_normForm_isUnit a b c β₀).mpr (hnorm ▸ ν.isUnit)
  set u : ℍ[K,a,b,c]ˣ := hunit.unit
  have hu : (u : ℍ[K,a,b,c]) = β₀ := hunit.unit_spec
  have hν : ν = Units.map (normFormMonoidHom a b c) u := Units.ext (by simp [hu, hnorm])
  -- `P = (u⁻¹, 1)` undoes `β₀`, so `P ∘ g` is an isometry fixing `1`.
  set P := planeAction a b c (u⁻¹, 1)
  have hP1 : (P * g) (ofV 1) = ofV 1 := by
    simp [P, hgβ₀, ← hu]
  obtain ⟨δ, hδ⟩ := exists_eq_planeAction_of_isometry c hc (P * g)
    (isometry_planeAction_inv_mul c (hν ▸ hs)) hP1
  -- So `g = (u, 1) (P ∘ g)` is the action of `(u δ, δ)`.
  refine ⟨(u * Units.map (ofQuadraticAlgebra c).toMonoidHom δ, δ),
    LinearMap.similitudeToLinearEquiv_injective _ K (hermitianForm_ne_zero c) ?_⟩
  have hsplit : ((u * Units.map (ofQuadraticAlgebra c).toMonoidHom δ, δ) : ℍ[K,a,b,c]ˣ × Lˣ) =
      (u, 1) * (Units.map (ofQuadraticAlgebra c).toMonoidHom δ, δ) := by
    simp
  simp only [LinearMap.similitudeToLinearEquiv_apply, coe_planeSimilitude]
  rw [hsplit, map_mul, ← hδ]
  simp [P, ← mul_assoc, ← map_mul, Prod.mk_one_one]

end Field

end QuaternionAlgebra

end TauCeti
