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
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic

/-!
# Kummer theory for the group scheme `μ_n`

Let `L/k` be a Galois extension of fields, finite or infinite, and `n` a natural number. This file
computes the Galois cohomology `H¹(Gal(L/k), μ_n(L))` of the group scheme `μ_n`, with coordinate
Hopf algebra `k[ℤ/n]`: it is the group of the classes in `kˣ/(kˣ)ⁿ` whose elements are `n`th powers
in `L`. The class of `a = αⁿ` corresponds to the class of the cocycle `σ ↦ σ(α)/α`. If `n` is
invertible in `k` and `L` is a separable closure of `k`, this gives `H¹(k, μ_n) ≃* kˣ/(kˣ)ⁿ`.

## Main definitions

* `TauCeti.GaloisPoints.kummerCocycle`: the cocycle `σ ↦ σ(α)/α` with values in `μ_n(L)`, for a
  unit `α` of an algebraic extension `L/k` with `αⁿ ∈ kˣ`.
* `TauCeti.GaloisPoints.kummerClass`: the homomorphism `H¹(Gal(L/k), μ_n(L)) →* kˣ/(kˣ)ⁿ`, for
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
* `TauCeti.GaloisPoints.kummerClass_injective` and
  `TauCeti.GaloisPoints.powerClassHom_mem_range_kummerClass_iff`: for `L/k` Galois, `kummerClass` is
  injective, and its image consists of the classes of the units of `k` that are `n`th powers in `L`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.1.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Springer, 2008, (6.2.1).
-/

public section

namespace TauCeti

namespace GaloisPoints

open NonabelianH1

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {n : ℕ}

private theorem smul_units_map (σ : L ≃ₐ[k] L) (a : kˣ) :
    σ • Units.map (algebraMap k L).toMonoidHom a = Units.map (algebraMap k L).toMonoidHom a :=
  Units.ext <| by simp [AlgEquiv.smul_units_def]

private theorem units_map_injective :
    Function.Injective (Units.map (algebraMap k L).toMonoidHom) :=
  Units.map_injective (algebraMap k L).injective

private theorem exists_units_map_eq [IsGalois k L] {u : Lˣ} (hu : ∀ σ : L ≃ₐ[k] L, σ • u = u) :
    ∃ a : kˣ, Units.map (algebraMap k L).toMonoidHom a = u := by
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (u : L)).mpr fun σ ↦ by
    simpa [AlgEquiv.smul_units_def] using congrArg Units.val (hu σ)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by rw [← ha, map_zero])
  exact ⟨Units.mk0 a ha0, Units.ext ha⟩

private theorem smul_div_mem_rootsOfUnity {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) (σ : L ≃ₐ[k] L) :
    σ • α / α ∈ rootsOfUnity n L := by
  rw [mem_rootsOfUnity, div_pow, ← smul_pow', hα, smul_units_map, div_self']

/-- The inclusion of the points of `μ_n` into the units. -/
private noncomputable def toUnits :
    GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L →* Lˣ :=
  (rootsOfUnity n L).subtype.comp (rootsOfUnityEquiv k L n).toMonoidHom

private theorem toUnits_apply (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnits x = (rootsOfUnityEquiv k L n x : Lˣ) :=
  rfl

private theorem toUnits_injective :
    Function.Injective
      (toUnits : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L →* Lˣ) :=
  Subtype.val_injective.comp (rootsOfUnityEquiv k L n).injective

private theorem toUnits_smul (σ : L ≃ₐ[k] L)
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnits (σ • x) = σ • toUnits x := by
  rw [toUnits_apply, rootsOfUnityEquiv_smul, rootsOfUnity.coe_smul, toUnits_apply]

private theorem toUnits_pow (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnits x ^ n = 1 :=
  (mem_rootsOfUnity n _).mp (rootsOfUnityEquiv k L n x).property

private theorem isLocallyConstant_smul_div [Algebra.IsIntegral k L] (α : Lˣ) :
    IsLocallyConstant fun σ : L ≃ₐ[k] L ↦ σ • α / α := by
  let _ : TopologicalSpace Lˣ := ⊥
  have : DiscreteTopology Lˣ := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[k] L) Lˣ := continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
    x.stabilizer_isOpen_of_isIntegral (Algebra.IsIntegral.isIntegral _)
  exact (IsLocallyConstant.iff_continuous _).mpr (by fun_prop)

/-- The **Kummer cocycle** `σ ↦ σ(α)/α` with values in `μ_n(L)`, for a unit `α` of `L` whose `n`th
power is an element `a` of `kˣ`. -/
noncomputable def kummerCocycle [Algebra.IsIntegral k L] (α : Lˣ) (a : kˣ)
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    Cocycle (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) where
  toFun σ := (rootsOfUnityEquiv k L n).symm ⟨σ • α / α, smul_div_mem_rootsOfUnity hα σ⟩
  continuous_toFun := (IsLocallyConstant.desc _ toUnits (by
    convert isLocallyConstant_smul_div (k := k) α using 1
    ext1 σ
    rw [Function.comp_apply, toUnits_apply, MulEquiv.apply_symm_apply])
    toUnits_injective).continuous
  map_mul' σ τ := toUnits_injective <| by
    simp [toUnits_apply, mul_smul, smul_div']

/-- The value of the Kummer cocycle at `σ` is the root of unity `σ(α)/α`. -/
@[simp]
theorem rootsOfUnityEquiv_kummerCocycle [Algebra.IsIntegral k L] {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) (σ : L ≃ₐ[k] L) :
    (rootsOfUnityEquiv k L n (kummerCocycle α a hα σ) : Lˣ) = σ • α / α := by
  rw [kummerCocycle, Cocycle.coe_mk, MulEquiv.apply_symm_apply]

private theorem toUnits_kummerCocycle [Algebra.IsIntegral k L] {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) (σ : L ≃ₐ[k] L) :
    toUnits (kummerCocycle α a hα σ) = σ • α / α :=
  rootsOfUnityEquiv_kummerCocycle hα σ

/-- The Kummer cocycle of a product is the product of the Kummer cocycles. -/
theorem kummerCocycle_mul [Algebra.IsIntegral k L] {α β : Lˣ} {a b : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (hβ : β ^ n = Units.map (algebraMap k L).toMonoidHom b) :
    kummerCocycle (α * β) (a * b) (by rw [mul_pow, hα, hβ, map_mul]) =
      kummerCocycle α a hα * kummerCocycle β b hβ :=
  Cocycle.ext fun σ ↦ toUnits_injective <| by
    rw [Cocycle.mul_apply, map_mul, toUnits_kummerCocycle, toUnits_kummerCocycle,
      toUnits_kummerCocycle, smul_mul', mul_div_mul_comm]

variable [IsGalois k L]

/-- **Two Kummer cocycles are cohomologous** exactly when the elements of `kˣ` that define them
differ by an `n`th power in `kˣ`. -/
theorem mk_kummerCocycle_eq_mk_kummerCocycle_iff {α β : Lˣ} {a b : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (hβ : β ^ n = Units.map (algebraMap k L).toMonoidHom b) :
    NonabelianH1.mk (kummerCocycle α a hα) = NonabelianH1.mk (kummerCocycle β b hβ) ↔
      powerClassHom kˣ n a = powerClassHom kˣ n b := by
  rw [mk_eq_mk_iff, powerClassHom_apply, powerClassHom_apply, QuotientGroup.eq,
    mem_powerSubgroup_iff]
  constructor
  · rintro ⟨ζ, hζ⟩
    obtain ⟨t, ht⟩ := exists_units_map_eq (k := k) (u := β / (α * toUnits ζ)) fun σ ↦ by
      have h := congrArg toUnits (hζ σ)
      rw [map_mul, map_mul, map_inv, toUnits_smul, toUnits_kummerCocycle, toUnits_kummerCocycle,
        div_eq_iff_eq_mul] at h
      rw [smul_div', smul_mul', h]
      ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    refine ⟨t, units_map_injective (L := L) ?_⟩
    rw [map_pow, ht, div_pow, mul_pow, toUnits_pow, mul_one, hα, hβ, map_mul, map_inv,
      div_eq_mul_inv, mul_comm]
  · rintro ⟨t, ht⟩
    have hb : b = a * t ^ n := by rw [ht, mul_inv_cancel_left]
    have hζ : β / (α * Units.map (algebraMap k L).toMonoidHom t) ∈ rootsOfUnity n L := by
      rw [mem_rootsOfUnity, div_pow, mul_pow, hα, hβ, hb, map_mul, map_pow, div_self']
    refine ⟨(rootsOfUnityEquiv k L n).symm ⟨_, hζ⟩, fun σ ↦ toUnits_injective ?_⟩
    rw [map_mul, map_mul, map_inv, toUnits_smul, toUnits_kummerCocycle, toUnits_kummerCocycle,
      toUnits_apply, MulEquiv.apply_symm_apply, smul_div', smul_mul', smul_units_map]
    ext
    simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp

/-- **Each cocycle with values in `μ_n(L)` is a Kummer cocycle** `σ ↦ σ(α)/α` with
`αⁿ ∈ kˣ`. -/
theorem exists_kummerCocycle_eq
    (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L)) :
    ∃ (a : kˣ) (α : Lˣ) (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a),
      kummerCocycle α a hα = c := by
  obtain ⟨α, hα⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant
    (f := fun σ ↦ toUnits (c σ))
    (fun σ τ ↦ by beta_reduce; rw [c.apply_mul, map_mul, toUnits_smul, mul_comm])
    (((IsLocallyConstant.iff_continuous _).mpr c.continuous).comp toUnits)
  obtain ⟨a, ha⟩ := exists_units_map_eq (k := k) (u := α ^ n) fun σ ↦ by
    rw [smul_pow', ← div_eq_one, ← div_pow, hα, toUnits_pow]
  refine ⟨a, α, ha.symm, Cocycle.ext fun σ ↦ toUnits_injective ?_⟩
  rw [toUnits_kummerCocycle, hα]

/-- The class in `kˣ/(kˣ)ⁿ` of an element whose Kummer cocycle is `c`. -/
private noncomputable def cocyclePowerClass
    (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L)) :
    powerClassQuotient kˣ n :=
  powerClassHom kˣ n (exists_kummerCocycle_eq c).choose

private theorem cocyclePowerClass_kummerCocycle {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    cocyclePowerClass (kummerCocycle α a hα) = powerClassHom kˣ n a := by
  obtain ⟨β, hβ, h⟩ := (exists_kummerCocycle_eq (kummerCocycle α a hα)).choose_spec
  exact (mk_kummerCocycle_eq_mk_kummerCocycle_iff hβ hα).mp (congrArg NonabelianH1.mk h)

variable (k L n) in
/-- The homomorphism `H¹(Gal(L/k), μ_n(L)) →* kˣ/(kˣ)ⁿ` that sends the class of the Kummer cocycle
`σ ↦ σ(α)/α` to the class of `αⁿ`. -/
noncomputable def kummerClass :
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
    rw [← mk_mul, lift_mk, lift_mk, lift_mk, ← kummerCocycle_mul,
      cocyclePowerClass_kummerCocycle, cocyclePowerClass_kummerCocycle,
      cocyclePowerClass_kummerCocycle, map_mul]

/-- The class of the Kummer cocycle `σ ↦ σ(α)/α` with `αⁿ = a` goes to the class of `a`. -/
@[simp]
theorem kummerClass_mk_kummerCocycle {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    kummerClass k L n (NonabelianH1.mk (kummerCocycle α a hα)) = powerClassHom kˣ n a :=
  (lift_mk _ _ _).trans (cocyclePowerClass_kummerCocycle hα)

/-- `H¹(Gal(L/k), μ_n(L))` embeds into `kˣ/(kˣ)ⁿ`. -/
theorem kummerClass_injective : Function.Injective (kummerClass k L n) := fun x y h ↦ by
  induction x using NonabelianH1.induction_on with | mk c => ?_
  induction y using NonabelianH1.induction_on with | mk d => ?_
  obtain ⟨a, α, hα, rfl⟩ := exists_kummerCocycle_eq c
  obtain ⟨b, β, hβ, rfl⟩ := exists_kummerCocycle_eq d
  rw [kummerClass_mk_kummerCocycle, kummerClass_mk_kummerCocycle] at h
  exact (mk_kummerCocycle_eq_mk_kummerCocycle_iff hα hβ).mpr h

/-- The image of `H¹(Gal(L/k), μ_n(L))` in `kˣ/(kˣ)ⁿ` consists of the classes of the units of `k`
that are `n`th powers in `L`. -/
theorem powerClassHom_mem_range_kummerClass_iff {a : kˣ} :
    powerClassHom kˣ n a ∈ (kummerClass k L n).range ↔
      ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a := by
  refine ⟨?_, fun ⟨α, hα⟩ ↦ ⟨_, kummerClass_mk_kummerCocycle hα⟩⟩
  rintro ⟨x, hx⟩
  induction x using NonabelianH1.induction_on with | mk c => ?_
  obtain ⟨b, β, hβ, rfl⟩ := exists_kummerCocycle_eq c
  rw [kummerClass_mk_kummerCocycle, powerClassHom_apply, powerClassHom_apply, QuotientGroup.eq,
    mem_powerSubgroup_iff] at hx
  obtain ⟨t, ht⟩ := hx
  exact ⟨β * Units.map (algebraMap k L).toMonoidHom t, by
    rw [mul_pow, hβ, ← map_pow, ← map_mul, ht, mul_inv_cancel_left]⟩

/-- The **Kummer isomorphism** `kˣ/(kˣ)ⁿ ≃* H¹(Gal(L/k), μ_n(L))` for the group scheme `μ_n` and a
Galois extension `L/k` in which each unit of `k` has an `n`th root. -/
noncomputable def kummerEquiv
    (h : ∀ a : kˣ, ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    powerClassQuotient kˣ n ≃*
      NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :=
  (MulEquiv.ofBijective (kummerClass k L n) ⟨kummerClass_injective, fun x ↦ by
    obtain ⟨a, rfl⟩ := powerClassHom_surjective kˣ n x
    exact powerClassHom_mem_range_kummerClass_iff.mpr (h a)⟩).symm

/-- The inverse of the Kummer isomorphism is `kummerClass`. -/
@[simp]
theorem kummerEquiv_symm_apply
    (h : ∀ a : kˣ, ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a)
    (x : NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L)) :
    (kummerEquiv h).symm x = kummerClass k L n x :=
  (rfl)

/-- The Kummer isomorphism sends the class of `a = αⁿ` to the class of `σ ↦ σ(α)/α`. -/
theorem kummerEquiv_powerClassHom
    (h : ∀ a : kˣ, ∃ α : Lˣ, α ^ n = Units.map (algebraMap k L).toMonoidHom a) {α : Lˣ} {a : kˣ}
    (hα : α ^ n = Units.map (algebraMap k L).toMonoidHom a) :
    kummerEquiv h (powerClassHom kˣ n a) = NonabelianH1.mk (kummerCocycle α a hα) := by
  rw [← MulEquiv.eq_symm_apply, kummerEquiv_symm_apply, kummerClass_mk_kummerCocycle]

section SeparableClosure

omit [IsGalois k L]

variable (k n) in
/-- The Kummer isomorphism `kˣ/(kˣ)ⁿ ≃* H¹(k, μ_n)` for the group scheme `μ_n` and the absolute
Galois group of `k`, if `n` is invertible in `k`. -/
noncomputable def absoluteKummerEquiv (hn : IsUnit (n : k)) :
    powerClassQuotient kˣ n ≃* NonabelianH1 (AbsoluteGaloisGroup k)
      (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) (SeparableClosure k)) :=
  kummerEquiv (exists_pow_eq_units_map hn)

/-- The inverse of the absolute Kummer isomorphism is `kummerClass`. -/
@[simp]
theorem absoluteKummerEquiv_symm_apply (hn : IsUnit (n : k))
    (x : NonabelianH1 (AbsoluteGaloisGroup k)
      (GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) (SeparableClosure k))) :
    (absoluteKummerEquiv k n hn).symm x = kummerClass k (SeparableClosure k) n x :=
  kummerEquiv_symm_apply _ x

/-- The absolute Kummer isomorphism sends the class of `a = αⁿ` to the class of `σ ↦ σ(α)/α`. -/
theorem absoluteKummerEquiv_powerClassHom (hn : IsUnit (n : k)) {α : (SeparableClosure k)ˣ}
    {a : kˣ} (hα : α ^ n = Units.map (algebraMap k (SeparableClosure k)).toMonoidHom a) :
    absoluteKummerEquiv k n hn (powerClassHom kˣ n a) = NonabelianH1.mk (kummerCocycle α a hα) :=
  kummerEquiv_powerClassHom _ hα

end SeparableClosure

end GaloisPoints

end TauCeti
