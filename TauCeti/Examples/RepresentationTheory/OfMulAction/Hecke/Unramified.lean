/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.HeckeSum
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Normal

/-!
# The Hecke-sum direction for an unramified character of `F^×`

Let `G = ℚ_p^×`, `U = ℤ_p^×` and `χ : G → ℚ^×` the unramified character with `χ(p) = 2`,
`χ(x) = 2^{v(x)}`, acting on the line `V = ℚ`. Every vector is `U`-invariant. Since `G` is
commutative, the double coset `U p U` is the single coset `p U`, and:

* the right operator of `[U p U]` on the invariant line is multiplication by `χ(p)⁻¹ = 1/2`
  (`rightAction_unramifiedRep`);
* the Hecke sum of `q_v : δ_x ↦ χ(x)⁻¹ v` over the double coset of `p`, evaluated at `δ_1`, is
  `v / 2` (`heckeSum_heckeTestMap_unramifiedRep`);
* on the generator, `q_v(δ_p) = v / 2` (`heckeTestMap_unramifiedRep_single_p`).

The first two hold for any commutative group, subgroup `U` and character trivial on `U`
(`rightAction_of_le_ker`, `heckeSum_heckeTestMap_of_le_ker`).
-/

public section

noncomputable section

open MulAction Representation

namespace TauCeti.HeckeAlgebraLevel.UnramifiedCheck

section General

variable {G : Type*} [CommGroup G] {U : Subgroup G} (χ : G →* ℚˣ) (hχ : U ≤ χ.ker)

/-- The representation of `G` on the line `ℚ` through a character `χ`. -/
def charRep : Representation ℚ G ℚ :=
  (DistribMulAction.toModuleEnd ℚ ℚ).comp ((Units.coeHom ℚ).comp χ)

@[simp]
theorem charRep_apply (g : G) (v : ℚ) : charRep χ g v = χ g * v :=
  (rfl)

include hχ in
/-- Every vector of the line is invariant under a subgroup in the kernel of `χ`. -/
theorem mem_invariants_charRep (v : ℚ) :
    v ∈ invariants ((charRep χ).comp U.subtype) := fun u ↦ by
  simp [show χ u = 1 from hχ u.property]

include hχ in
/-- **The right operator of `[UgU]` is `χ(g)⁻¹`** on the line, for `χ` trivial on `U`. -/
theorem rightAction_of_le_ker (g : G) (v : ℚ) :
    (rightAction (charRep χ) (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
      (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩) ⟨v, mem_invariants_charRep χ hχ v⟩ : ℚ) =
      (χ g : ℚ)⁻¹ * v := by
  rw [coe_rightAction_indicator_orbit, charRep_apply, map_inv, Units.val_inv_eq_inv_val]

/-- For a commutative group the decomposition quotients of `U` are trivial, hence finite. -/
instance instFiniteDecompQuotient (g : G) : Finite (DoubleCoset.DecompQuotient U U g) := by
  unfold DoubleCoset.DecompQuotient
  rw [(inferInstance : U.Normal).conjAct, Subgroup.subgroupOf_self]
  infer_instance

include hχ in
/-- **The Hecke sum of `q_v` is `χ(g)⁻¹ v`.** For the double coset `D = U g U`, the Hecke sum of
`q_v : δ_x ↦ χ(x)⁻¹ v` over the right cosets of `D`, evaluated at `δ_1`, is `χ(g)⁻¹ v`. -/
theorem heckeSum_heckeTestMap_of_le_ker (g : G) (v : ℚ) :
    HeckeCoset.heckeSum (HeckeCoset.mk U U (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G)))
        ((leftRegular ℚ G).comp (⊤ : Submonoid G).subtype) (Submonoid.mem_top _) le_top
        (heckeTestMap (charRep χ) v) (MonoidAlgebra.single 1 1) =
      (χ g : ℚ)⁻¹ * v := by
  set D := HeckeCoset.mk U U (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G))
  have h := heckeSum_heckeTestMap_single_one (charRep χ) D ⟨v, mem_invariants_charRep χ hχ v⟩
  rw [rightAction_of_le_ker χ hχ] at h
  refine h.trans ?_
  -- The chosen representative of `D` lies in `U g U`, where `χ` is `χ(g)`.
  have hmem : ((Quotient.out D : (⊤ : Submonoid G)) : G) ∈ DoubleCoset.doubleCoset g U U := by
    rw [← HeckeCoset.rep_def]
    simpa [D] using HeckeCoset.rep_mem D
  obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.1 hmem
  rw [hab, map_mul, map_mul, show χ a = 1 from hχ ha, show χ b = 1 from hχ hb, one_mul, mul_one]

end General

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_p^×`, as a subgroup of `ℚ_p^×`. -/
def unitsPadicInt : Subgroup ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).range

/-- The valuation `ℚ_p^× → ℤ`. -/
def valuationHom : ℚ_[p]ˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (x : ℚ_[p]).valuation
  map_one' := by simp
  map_mul' x y := by rw [Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero, ofAdd_add]

/-- The unramified character `χ(x) = 2^{v(x)}` of `ℚ_p^×`. -/
def unramifiedChar : ℚ_[p]ˣ →* ℚˣ :=
  (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp (valuationHom p)

theorem coe_unramifiedChar (x : ℚ_[p]ˣ) :
    (unramifiedChar p x : ℚ) = 2 ^ (x : ℚ_[p]).valuation := by
  simp [unramifiedChar, valuationHom]

/-- `χ` is unramified: it is trivial on `ℤ_p^×`. -/
theorem unitsPadicInt_le_ker : unitsPadicInt p ≤ (unramifiedChar p).ker := by
  rintro _ ⟨u, rfl⟩
  rw [MonoidHom.mem_ker, Units.ext_iff, coe_unramifiedChar, Units.coe_map]
  have h := PadicInt.valuation_mul (p := p) u.ne_zero u⁻¹.ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  simp [Nat.eq_zero_of_add_eq_zero_right h.symm]

/-- The uniformizer `p` of `ℚ_p`, as a unit. -/
def uniformizer : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem unramifiedChar_uniformizer : (unramifiedChar p (uniformizer p) : ℚ) = 2 := by
  rw [coe_unramifiedChar, uniformizer, Units.val_mk0, Padic.valuation_p, zpow_one]

/-- **The right operator of `[U p U]` is `1/2`** on the invariant line of the unramified
character with `χ(p) = 2`. -/
theorem rightAction_unramifiedRep (v : ℚ) :
    (rightAction (charRep (unramifiedChar p)) (MulOpposite.op ⟨_,
      PermutationHecke.indicator_orbit_mem (((1 : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ unitsPadicInt p),
        ((uniformizer p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ unitsPadicInt p))⟩)
      ⟨v, mem_invariants_charRep _ (unitsPadicInt_le_ker p) v⟩ : ℚ) = v / 2 := by
  rw [rightAction_of_le_ker _ (unitsPadicInt_le_ker p), unramifiedChar_uniformizer, inv_mul_eq_div]

/-- **The Hecke sum of `q_v` over `U p U` at `δ_1` is `v / 2`.** -/
theorem heckeSum_heckeTestMap_unramifiedRep (v : ℚ) :
    HeckeCoset.heckeSum (HeckeCoset.mk (unitsPadicInt p) (unitsPadicInt p)
        (⟨uniformizer p, Submonoid.mem_top _⟩ : (⊤ : Submonoid ℚ_[p]ˣ)))
        ((leftRegular ℚ ℚ_[p]ˣ).comp (⊤ : Submonoid ℚ_[p]ˣ).subtype) (Submonoid.mem_top _) le_top
        (heckeTestMap (charRep (unramifiedChar p)) v) (MonoidAlgebra.single 1 1) = v / 2 := by
  rw [heckeSum_heckeTestMap_of_le_ker _ (unitsPadicInt_le_ker p), unramifiedChar_uniformizer,
    inv_mul_eq_div]

/-- **`q_v(δ_p) = v / 2`.** -/
theorem heckeTestMap_unramifiedRep_single_p (v : ℚ) :
    heckeTestMap (charRep (unramifiedChar p)) v (MonoidAlgebra.single (uniformizer p) 1) =
      v / 2 := by
  rw [heckeTestMap_single, one_smul, charRep_apply, map_inv, Units.val_inv_eq_inv_val,
    unramifiedChar_uniformizer, inv_mul_eq_div]

end Padic

end TauCeti.HeckeAlgebraLevel.UnramifiedCheck
