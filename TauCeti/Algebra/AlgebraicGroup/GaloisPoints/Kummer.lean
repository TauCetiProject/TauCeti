/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.RootsOfUnity
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
import TauCeti.RingTheory.Invariant.Units
import TauCeti.Topology.Algebra.GroupAction.Discrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.InvariantCosets

/-!
# Kummer theory for the group scheme `μ_n`

Let `L/k` be a Galois extension of fields, finite or infinite, and `n` a natural number. This file
computes the Galois cohomology `H¹(Gal(L/k), μ_n(L))` of the group scheme `μ_n`, with coordinate
Hopf algebra `k[ℤ/n]`: it is the group of the classes in `kˣ/(kˣ)ⁿ` whose elements are `n`th powers
in `L`. The class of `a = αⁿ` corresponds to the class of the cocycle `σ ↦ σ(α)/α`. If `n` is
invertible in `k` and `L` is a separable closure of `k`, this gives `H¹(k, μ_n) ≃* kˣ/(kˣ)ⁿ`.

## Main definitions

* `TauCeti.GaloisPoints.kummerCocycle`: the cocycle `σ ↦ σ(α)/α` with values in `μ_n(L)`, for a
  unit `α` of a field extension `L/k` with `αⁿ ∈ kˣ`. For `n = 0` assume `α` is integral over `k`.
* `TauCeti.GaloisPoints.toPowerClass`: the homomorphism `H¹(Gal(L/k), μ_n(L)) →* kˣ/(kˣ)ⁿ`, for
  `L/k` Galois.
* `TauCeti.GaloisPoints.kummerEquiv`: the isomorphism `kˣ/(kˣ)ⁿ ≃* H¹(Gal(L/k), μ_n(L))`, for
  `L/k` Galois such that each unit of `k` is an `n`th power in `L`.
* `TauCeti.GaloisPoints.absoluteKummerEquiv`: the case where `L` is the separable closure and `n`
  is invertible in `k`.

## Main results

* `TauCeti.GaloisPoints.mk_kummerCocycle_eq_mk_kummerCocycle_iff`: for `L/k` Galois, two Kummer
  cocycles are cohomologous exactly when their elements of `kˣ` have the same class.
* `TauCeti.GaloisPoints.exists_kummerCocycle_eq`: for `L/k` Galois, each cocycle is a Kummer
  cocycle.
* `TauCeti.GaloisPoints.toPowerClass_injective` and
  `TauCeti.GaloisPoints.powerClassHom_mem_range_toPowerClass_iff`: for `L/k` Galois,
  `toPowerClass` is injective. Its image consists of the classes of the units of `k` that are
  `n`th powers in `L`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.1.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Springer, 2008, (6.2.1).
-/

public section

namespace TauCeti

namespace GaloisPoints

open NonabelianH1 Topology

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {n : ℕ}

/-- Use the discrete topology on units for continuous Galois cohomology. -/
local instance : TopologicalSpace Lˣ := ⊥
local instance : DiscreteTopology Lˣ := ⟨rfl⟩
local instance [Algebra.IsIntegral k L] : ContinuousSMul (L ≃ₐ[k] L) Lˣ :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
    x.stabilizer_isOpen_of_isIntegral (Algebra.IsIntegral.isIntegral _)

/-- The point inclusion with the discrete topology on both groups. -/
private noncomputable def toUnitsContinuous :
    GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L →ₜ* Lˣ :=
  ⟨toUnits, continuous_of_discreteTopology⟩

/-- The continuous inclusion has the same values as the algebraic one. -/
private theorem toUnitsContinuous_apply
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnitsContinuous x = toUnits x := rfl

/-- The inclusion into the discrete group of units is a topological embedding. -/
private theorem toUnitsEmbedding :
    IsEmbedding (toUnitsContinuous (k := k) (L := L) (n := n)) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (f := toUnitsContinuous (k := k) (L := L) (n := n))
    continuous_of_discreteTopology toUnits_injective fun _ _ ↦ isClosed_discrete _).isEmbedding

/-- Equivariance in the form required by the connecting cocycle. -/
private theorem toUnitsCompatible (σ : L ≃ₐ[k] L)
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnitsContinuous (ContinuousMonoidHom.id _ σ • x) = σ • toUnitsContinuous x := by
  rw [ContinuousMonoidHom.coe_id, id_eq, toUnitsContinuous_apply, toUnitsContinuous_apply,
    toUnits_smul]

/-- The ratio of a root and its conjugate belongs to the image of the inclusion. -/
private theorem ratio_mem_range {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) (σ : L ≃ₐ[k] L) :
    α⁻¹ * σ • α ∈ Set.range (toUnitsContinuous (k := k) (n := n)) := by
  rw [mul_comm]
  exact ⟨(rootsOfUnityEquiv k L n).symm ⟨_, smul_mul_inv_mem_rootsOfUnity hα σ⟩,
    by rw [toUnitsContinuous_apply, toUnits_apply, MulEquiv.apply_symm_apply]⟩

/-- The **Kummer cocycle** `σ ↦ σ(α)/α` for `αⁿ = a ∈ kˣ` in a field extension `L/k`.
For `n = 0` assume that `α` is integral. Positive powers already imply integrality. -/
noncomputable def kummerCocycle (α : Lˣ) (a : kˣ)
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (h₀ : n = 0 → IsIntegral k (α : L)) :
    Cocycle (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) := by
  have hi : IsIntegral k (α : L) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact h₀ hn
    · apply IsIntegral.of_pow hn
      rw [← Units.val_pow_eq_pow_val, hα, Units.coe_map]
      exact isIntegral_algebraMap
  -- The connecting construction only needs the orbit of this root to be continuous.
  refine Cocycle.liftOfMemRange toUnitsContinuous toUnitsEmbedding toUnitsCompatible
    ⟨fun σ ↦ α⁻¹ * σ • α, ?_, ?_⟩ (ratio_mem_range hα)
  · exact ((isLocallyConstant_smul_of_isOpen_stabilizer
      (α.stabilizer_isOpen_of_isIntegral hi)).comp (α⁻¹ * ·)).continuous
  · intro σ τ
    simp only [mul_smul, smul_mul', smul_inv', mul_assoc, mul_inv_cancel_left]

/-- The value of the Kummer cocycle at `σ` is the root of unity `σ(α)/α`. -/
@[simp]
theorem rootsOfUnityEquiv_kummerCocycle {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (h₀ : n = 0 → IsIntegral k (α : L)) (σ : L ≃ₐ[k] L) :
    (rootsOfUnityEquiv k L n (kummerCocycle α a hα h₀ σ) : Lˣ) = σ • α / α := by
  rw [← toUnits_apply, ← toUnitsContinuous_apply, kummerCocycle]
  rw [Cocycle.apply_liftOfMemRange, Cocycle.coe_mk, div_eq_mul_inv, mul_comm]

/-- The Kummer cocycle of a product is the product of the Kummer cocycles. -/
theorem kummerCocycle_mul {α β : Lˣ} {a b : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (hβ : β ^ n = Units.map (algebraMap k L).toMonoidHom b)
    (hα₀ : n = 0 → IsIntegral k (α : L)) (hβ₀ : n = 0 → IsIntegral k (β : L)) :
    kummerCocycle (α * β) (a * b) (by rw [mul_pow, hα, hβ, map_mul])
      (fun h ↦ by rw [Units.val_mul]; exact (hα₀ h).mul (hβ₀ h)) =
      kummerCocycle α a hα hα₀ * kummerCocycle β b hβ hβ₀ :=
  Cocycle.ext fun σ ↦ toUnits_injective <| by
    rw [Cocycle.mul_apply, map_mul]
    simp only [toUnits_apply, rootsOfUnityEquiv_kummerCocycle, smul_mul', mul_div_mul_comm]

/-- A fixed unit has fixed underlying value. -/
private theorem smul_val_eq_of_smul_eq (σ : L ≃ₐ[k] L) {u : Lˣ} (h : σ • u = u) :
    σ • (u : L) = u := by
  simpa only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass,
    AlgEquiv.smul_def] using congrArg Units.val h

variable [IsGalois k L]

/-- Over a Galois extension the entire unit action is continuous, so the Kummer cocycle
agrees with the connecting cocycle of the inclusion of `μ_n(L)`. -/
private theorem kummerCocycle_eq_connecting {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (h₀ : n = 0 → IsIntegral k (α : L)) :
    kummerCocycle α a hα h₀ =
      Cocycle.connecting toUnitsCompatible toUnitsEmbedding α (ratio_mem_range hα) := by
  apply (Cocycle.eq_connecting_iff toUnitsCompatible toUnitsEmbedding (ratio_mem_range hα)).mpr
  intro σ
  rw [toUnitsContinuous_apply, toUnits_apply, rootsOfUnityEquiv_kummerCocycle,
    div_eq_mul_inv, mul_comm]

/-- **Two Kummer cocycles are cohomologous** exactly when the elements of `kˣ` that define them
differ by an `n`th power in `kˣ`. -/
theorem mk_kummerCocycle_eq_mk_kummerCocycle_iff {α β : Lˣ} {a b : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (hβ : β ^ n = Units.map (algebraMap k L).toMonoidHom b) :
    NonabelianH1.mk (kummerCocycle α a hα (fun _ ↦ Algebra.IsIntegral.isIntegral _)) =
        NonabelianH1.mk (kummerCocycle β b hβ (fun _ ↦ Algebra.IsIntegral.isIntegral _)) ↔
      powerClassHom kˣ n a = powerClassHom kˣ n b := by
  rw [kummerCocycle_eq_connecting hα (fun _ ↦ Algebra.IsIntegral.isIntegral _),
    kummerCocycle_eq_connecting hβ (fun _ ↦ Algebra.IsIntegral.isIntegral _),
    mk_connecting_eq_mk_connecting_iff toUnitsCompatible toUnitsEmbedding
      (ratio_mem_range hα) (ratio_mem_range hβ)]
  simp only [powerClassHom_apply]
  rw [QuotientGroup.eq, mem_powerSubgroup_iff]
  constructor
  · rintro ⟨u, hu, ζ, hζ⟩
    obtain ⟨t, ht⟩ := Algebra.IsInvariant.exists_unitsMap_eq (A := k) (G := L ≃ₐ[k] L)
      (u := u) fun σ ↦ smul_val_eq_of_smul_eq σ (hu σ)
    refine ⟨t, Units.map_injective (f := (algebraMap k L).toMonoidHom)
      (algebraMap k L).injective ?_⟩
    have hz : toUnitsContinuous ζ ^ n = 1 := by
      rw [toUnitsContinuous_apply, toUnits_pow_eq_one]
    calc
      Units.map (algebraMap k L).toMonoidHom (t ^ n) =
          Units.map (algebraMap k L).toMonoidHom t ^ n := map_pow _ _ _
      _ = u ^ n := congrArg (· ^ n) ht
      _ = (α ^ n)⁻¹ * β ^ n := by
        rw [hζ, mul_pow, hz, mul_one, mul_pow]
        rw [mul_comm (u ^ n), inv_mul_cancel_left]
      _ = Units.map (algebraMap k L).toMonoidHom (a⁻¹ * b) := by
        rw [hα, hβ, map_mul, map_inv]
  · rintro ⟨t, ht⟩
    have hb : b = a * t ^ n := by rw [ht, mul_inv_cancel_left]
    have hζ : β / (α * Units.map (algebraMap k L).toMonoidHom t) ∈ rootsOfUnity n L := by
      rw [mem_rootsOfUnity, div_pow, mul_pow, hα, hβ]
      rw [hb, map_mul, map_pow, div_self']
    refine ⟨Units.map (algebraMap k L).toMonoidHom t,
      fun σ ↦ by rw [RingHom.toMonoidHom_eq_coe, AlgEquiv.smul_units_map_algebraMap],
      (rootsOfUnityEquiv k L n).symm ⟨_, hζ⟩, ?_⟩
    rw [toUnitsContinuous_apply, toUnits_apply, MulEquiv.apply_symm_apply]
    rw [mul_comm _ α]
    exact (mul_div_cancel (α * Units.map (algebraMap k L).toMonoidHom t) β).symm

/-- **Each cocycle with values in `μ_n(L)` is a Kummer cocycle** `σ ↦ σ(α)/α` with
`αⁿ ∈ kˣ`. -/
theorem exists_kummerCocycle_eq
    (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L)) :
    ∃ (a : kˣ) (α : Lˣ) (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a),
      kummerCocycle α a hα (fun _ ↦ Algebra.IsIntegral.isIntegral _) = c := by
  obtain ⟨α, hα⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant
    (f := fun σ ↦ toUnits (c σ))
    (fun σ τ ↦ by beta_reduce; rw [c.apply_mul, map_mul, toUnits_smul, mul_comm])
    (((IsLocallyConstant.iff_continuous _).mpr c.continuous).comp toUnits)
  -- Take values only after proving the equality of units needed for descent.
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.exists_unitsMap_eq (A := k) (G := L ≃ₐ[k] L)
    (u := α ^ n) fun σ ↦ smul_val_eq_of_smul_eq σ (show σ • α ^ n = α ^ n from by
      rw [smul_pow', ← div_eq_one, ← div_pow, hα, toUnits_pow_eq_one])
  refine ⟨a, α, ha.symm, Cocycle.ext fun σ ↦ toUnits_injective ?_⟩
  rw [toUnits_apply, rootsOfUnityEquiv_kummerCocycle, hα]

/-- The class in `kˣ/(kˣ)ⁿ` of an element whose Kummer cocycle is `c`. -/
private noncomputable def cocyclePowerClass
    (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L)) :
    powerClassQuotient kˣ n :=
  powerClassHom kˣ n (exists_kummerCocycle_eq c).choose

/-- Taking the power class of a Kummer cocycle recovers its defining class. -/
private theorem cocyclePowerClass_kummerCocycle {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    cocyclePowerClass (kummerCocycle α a hα (fun _ ↦ Algebra.IsIntegral.isIntegral _)) =
      powerClassHom kˣ n a := by
  obtain ⟨β, hβ, h⟩ :=
    (exists_kummerCocycle_eq
      (kummerCocycle α a hα (fun _ ↦ Algebra.IsIntegral.isIntegral _))).choose_spec
  exact (mk_kummerCocycle_eq_mk_kummerCocycle_iff hβ hα).mp (congrArg NonabelianH1.mk h)

variable (k L n) in
/-- The homomorphism `H¹(Gal(L/k), μ_n(L)) →* kˣ/(kˣ)ⁿ` that sends the class of the Kummer cocycle
`σ ↦ σ(α)/α` to the class of `αⁿ`. -/
noncomputable def toPowerClass :
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) →*
      powerClassQuotient kˣ n :=
  MonoidHom.mk' (NonabelianH1.lift cocyclePowerClass fun c d h ↦ by
    obtain ⟨a, α, hα, rfl⟩ := exists_kummerCocycle_eq c
    obtain ⟨b, β, hβ, rfl⟩ := exists_kummerCocycle_eq d
    rw [cocyclePowerClass_kummerCocycle, cocyclePowerClass_kummerCocycle,
      ← mk_kummerCocycle_eq_mk_kummerCocycle_iff hα hβ]
    exact mk_eq_mk_iff.mpr h) fun x y ↦ by
    induction x using NonabelianH1.induction_on with | mk c => ?_
    induction y using NonabelianH1.induction_on with | mk d => ?_
    obtain ⟨a, α, hα, rfl⟩ := exists_kummerCocycle_eq c
    obtain ⟨b, β, hβ, rfl⟩ := exists_kummerCocycle_eq d
    rw [← mk_mul]
    simp only [lift_mk]
    rw [← kummerCocycle_mul hα hβ (fun _ ↦ Algebra.IsIntegral.isIntegral _)
      (fun _ ↦ Algebra.IsIntegral.isIntegral _)]
    simp only [cocyclePowerClass_kummerCocycle, map_mul]

/-- The class of the Kummer cocycle `σ ↦ σ(α)/α` with `αⁿ = a` goes to the class of `a`. -/
@[simp]
theorem toPowerClass_mk_kummerCocycle {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    toPowerClass k L n
        (NonabelianH1.mk (kummerCocycle α a hα (fun _ ↦ Algebra.IsIntegral.isIntegral _))) =
      powerClassHom kˣ n a :=
  (lift_mk _ _ _).trans (cocyclePowerClass_kummerCocycle hα)

/-- `H¹(Gal(L/k), μ_n(L))` embeds into `kˣ/(kˣ)ⁿ`. -/
theorem toPowerClass_injective : Function.Injective (toPowerClass k L n) := fun x y h ↦ by
  induction x using NonabelianH1.induction_on with | mk c => ?_
  induction y using NonabelianH1.induction_on with | mk d => ?_
  obtain ⟨a, α, hα, rfl⟩ := exists_kummerCocycle_eq c
  obtain ⟨b, β, hβ, rfl⟩ := exists_kummerCocycle_eq d
  rw [toPowerClass_mk_kummerCocycle, toPowerClass_mk_kummerCocycle] at h
  exact (mk_kummerCocycle_eq_mk_kummerCocycle_iff hα hβ).mpr h

/-- The image of `H¹(Gal(L/k), μ_n(L))` in `kˣ/(kˣ)ⁿ` consists of the classes of the units of `k`
that are `n`th powers in `L`. -/
theorem powerClassHom_mem_range_toPowerClass_iff {a : kˣ} :
    powerClassHom kˣ n a ∈ (toPowerClass k L n).range ↔
      ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a := by
  refine ⟨?_, fun ⟨α, hα⟩ ↦ ⟨_, toPowerClass_mk_kummerCocycle hα⟩⟩
  rintro ⟨x, hx⟩
  induction x using NonabelianH1.induction_on with | mk c => ?_
  obtain ⟨b, β, hβ, rfl⟩ := exists_kummerCocycle_eq c
  rw [toPowerClass_mk_kummerCocycle, powerClassHom_apply, powerClassHom_apply, QuotientGroup.eq,
    mem_powerSubgroup_iff] at hx
  obtain ⟨t, ht⟩ := hx
  exact ⟨β * Units.map (algebraMap k L).toMonoidHom t, by
    rw [mul_pow, hβ, ← map_pow, ← map_mul]
    rw [ht, mul_inv_cancel_left]⟩

/-- The **Kummer isomorphism** `kˣ/(kˣ)ⁿ ≃* H¹(Gal(L/k), μ_n(L))` for the group scheme `μ_n` and a
Galois extension `L/k` in which each unit of `k` has an `n`th root. -/
noncomputable def kummerEquiv
    (h : ∀ a : kˣ, ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    powerClassQuotient kˣ n ≃*
      NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :=
  (MulEquiv.ofBijective (toPowerClass k L n) ⟨toPowerClass_injective, fun x ↦ by
    obtain ⟨a, rfl⟩ := powerClassHom_surjective kˣ n x
    exact powerClassHom_mem_range_toPowerClass_iff.mpr (h a)⟩).symm

/-- The inverse of the Kummer isomorphism is `toPowerClass`. -/
@[simp]
theorem kummerEquiv_symm_apply
    (h : ∀ a : kˣ, ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (x : NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L)) :
    (kummerEquiv h).symm x = toPowerClass k L n x :=
  (rfl)

/-- The Kummer isomorphism sends the class of `a = αⁿ` to the class of `σ ↦ σ(α)/α`. -/
theorem kummerEquiv_powerClassHom
    (h : ∀ a : kˣ, ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a) {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    kummerEquiv h (powerClassHom kˣ n a) =
      NonabelianH1.mk (kummerCocycle α a hα (fun _ ↦ Algebra.IsIntegral.isIntegral _)) := by
  rw [← MulEquiv.eq_symm_apply, kummerEquiv_symm_apply, toPowerClass_mk_kummerCocycle]

section SeparableClosure

omit [IsGalois k L]

variable (k n) in
/-- The Kummer isomorphism `kˣ/(kˣ)ⁿ ≃* H¹(k, μ_n)` for the group scheme `μ_n` and the absolute
Galois group of `k`, if `n` is invertible in `k`. -/
noncomputable def absoluteKummerEquiv (hn : IsUnit (n : k)) :
    powerClassQuotient kˣ n ≃* NonabelianH1 (AbsoluteGaloisGroup k)
      (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) (SeparableClosure k)) :=
  kummerEquiv (exists_pow_eq_units_map hn)

/-- The inverse of the absolute Kummer isomorphism is `toPowerClass`. -/
@[simp]
theorem absoluteKummerEquiv_symm_apply (hn : IsUnit (n : k))
    (x : NonabelianH1 (AbsoluteGaloisGroup k)
      (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) (SeparableClosure k))) :
    (absoluteKummerEquiv k n hn).symm x = toPowerClass k (SeparableClosure k) n x :=
  kummerEquiv_symm_apply _ x

/-- The absolute Kummer isomorphism sends the class of `a = αⁿ` to the class of `σ ↦ σ(α)/α`. -/
theorem absoluteKummerEquiv_powerClassHom (hn : IsUnit (n : k)) {α : (SeparableClosure k)ˣ}
    {a : kˣ} (hα : α ^ n = Units.map (algebraMap k (SeparableClosure k)).toMonoidHom a) :
    absoluteKummerEquiv k n hn (powerClassHom kˣ n a) =
      NonabelianH1.mk (kummerCocycle α a hα (fun _ ↦ Algebra.IsIntegral.isIntegral _)) :=
  kummerEquiv_powerClassHom _ hα

end SeparableClosure

end GaloisPoints

end TauCeti
