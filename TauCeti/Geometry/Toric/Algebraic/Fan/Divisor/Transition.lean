/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.AffineChart
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Sections

/-!
# Cartier transition units for toric divisors

On a common face of two cones, the difference of the Cartier weights gives a monomial unit in
the face ring. Multiplication by this unit changes the local frame of the divisor section
module. These units are compatible with changes of coefficients and satisfy the cocycle law
on triple overlaps.

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.2.6 and Theorem 4.2.8.
* W. Fulton, *Introduction to Toric Varieties*, §3.3.
-/

public section

open AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric.Fan

section TransitionUnits

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {N V : Type*} [AddCommGroup N]
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}

/-- The overlap transition unit `χ^{m - n}` in `R[(σ ⊓ τ)ᵛ]ˣ` relating a Cartier frame `m` on `σ`
to a Cartier frame `n` on `τ`. -/
noncomputable def cartierTransitionUnit (R : Type*) [CommSemiring R] {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ :=
  Units.mkOfMulEqOne (single ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ 1)
    (single ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ 1) (by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      have h0 : (⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ :
          dualSemigroup Φ.lattice (σ ⊓ τ).val) +
          ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ = 0 := by ext x; simp
      rw [h0, ← AddMonoidAlgebra.one_def])

/-- The underlying monomial of `cartierTransitionUnit`. -/
@[simp]
theorem cartierTransitionUnit_val {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    ((cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val)) =
      single ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ 1 := (rfl)

/-- The underlying monomial of the inverse of `cartierTransitionUnit`. -/
@[simp]
theorem cartierTransitionUnit_inv_val {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (((cartierTransitionUnit R hm hn)⁻¹ : (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ) :
        affineChartRing R Φ.lattice (σ ⊓ τ).val) =
      single ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ 1 := (rfl)

/-- Comparing a Cartier frame with itself yields the identity transition unit. -/
@[simp]
theorem cartierTransitionUnit_self {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    cartierTransitionUnit R hm hm = 1 := by
  ext1
  have h0 : (⟨m - m, sub_mem_dualSemigroup_inf hm hm⟩ :
      dualSemigroup Φ.lattice (σ ⊓ σ).val) = 0 := by ext x; simp
  simp only [Units.val_one, cartierTransitionUnit_val]
  rw [h0, ← AddMonoidAlgebra.one_def]

/-- Change of coefficient rings carries `cartierTransitionUnit R` to `cartierTransitionUnit S`. -/
theorem mapRingHom_cartierTransitionUnit (φ : R →+* S) {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    Units.map (AddMonoidAlgebra.mapRingHom (dualSemigroup Φ.lattice (σ ⊓ τ).val) φ).toMonoidHom
        (cartierTransitionUnit R hm hn) =
      cartierTransitionUnit S hm hn := by
  ext1; simp [AddMonoidAlgebra.mapRingHom_single]

end TransitionUnits

section OverlapAlgebra

variable (R : Type*) [CommSemiring R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- **Triple-overlap cocycle identity**: on any cone `δ` contained in the pairwise overlaps of
`σ`, `τ`, `υ`, the transition units satisfy `g_{στ} * g_{τυ} = g_{συ}`. -/
theorem cartierTransitionUnit_mul_cocycle {σ τ υ δ : Φ.cones} {a : Φ.Ray → ℤ} {m n k : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ)
    (hk : ∀ ρ : Φ.Ray, ρ.toCone ≤ υ → k ρ.primitiveGenerator = -a ρ)
    (hστ : δ ≤ σ ⊓ τ) (hτυ : δ ≤ τ ⊓ υ) :
    Units.map
        (faceAffineChartRingMap R Φ.lattice
          (Φ.isFaceOf_of_le (σ ⊓ τ).property δ.property hστ)).toMonoidHom'
        (cartierTransitionUnit R hm hn) *
      Units.map
        (faceAffineChartRingMap R Φ.lattice
          (Φ.isFaceOf_of_le (τ ⊓ υ).property δ.property hτυ)).toMonoidHom'
        (cartierTransitionUnit R hn hk) =
      Units.map (faceAffineChartRingMap R Φ.lattice
          (Φ.isFaceOf_of_le (σ ⊓ υ).property δ.property
            (le_inf (hστ.trans inf_le_left) (hτυ.trans inf_le_right)))).toMonoidHom'
        (cartierTransitionUnit R hm hk) := by
  ext1
  apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  simp only [Units.val_mul, Units.coe_map, AlgHom.toMonoidHom', MonoidHom.coe_ofClass,
    AlgHom.coe_toRingHom]
  -- Bundle `mapDomain Subtype.val` as a ring homomorphism so `map_mul` applies.
  change mapDomainRingHom R (dualSemigroup Φ.lattice δ.val).subtype (_ * _) =
    mapDomainRingHom R (dualSemigroup Φ.lattice δ.val).subtype _
  simp only [map_mul, mapDomain_faceAffineChartRingMap]
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, cartierTransitionUnit_val,
    AddMonoidAlgebra.mapDomain_single, AddSubmonoid.subtype_apply,
    AddMonoidAlgebra.single_mul_single, mul_one, sub_add_sub_cancel]

/-- On an overlap cone `δ ≤ σ ⊓ τ`, passing between restricted Cartier frames multiplies by the
transition unit `χ^{m - n}`. -/
theorem coneDivisorSectionsCartierEquiv_symm_restrict_cartierEquiv {σ τ δ : Φ.cones}
    {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ)
    (hδ : δ ≤ σ ⊓ τ) (x : affineChartRing R Φ.lattice σ.val) :
    (coneDivisorSectionsCartierEquiv (R := R)
        (fun ρ hρ ↦ hn ρ (hρ.trans (hδ.trans inf_le_right)))).symm
        (Φ.coneDivisorSectionsRestrict (hδ.trans inf_le_left) a
          (coneDivisorSectionsCartierEquiv (R := R) hm x)) =
      faceAffineChartRingMap R Φ.lattice (Φ.isFaceOf_of_le σ.property δ.property
        (hδ.trans inf_le_left)) x *
        faceAffineChartRingMap R Φ.lattice (Φ.isFaceOf_of_le (σ ⊓ τ).property δ.property hδ)
          (cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val) := by
  apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  -- Bundle `mapDomain Subtype.val` on the product side so `map_mul` applies.
  change _ = mapDomainRingHom R (dualSemigroup Φ.lattice δ.val).subtype (_ * _)
  simp only [map_mul, mapDomain_faceAffineChartRingMap]
  simp only [mapDomain_coneDivisorSectionsCartierEquiv_symm, coe_coneDivisorSectionsRestrict,
    coe_coneDivisorSectionsCartierEquiv, AddMonoidAlgebra.mapDomainRingHom_apply,
    cartierTransitionUnit_val, AddMonoidAlgebra.mapDomain_single, AddSubmonoid.subtype_apply,
    mul_assoc,
    AddMonoidAlgebra.single_mul_single, mul_one, sub_eq_add_neg]

end OverlapAlgebra

end TauCeti.Toric.Fan
