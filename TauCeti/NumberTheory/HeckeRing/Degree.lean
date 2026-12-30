/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Action
public import Mathlib.Data.Finsupp.Weight
import TauCeti.NumberTheory.HeckeRing.Representation

/-!
# Hecke rings: the degree homomorphism

The degree of a double coset `HgH = ⊔ᵢ σᵢgH` is the number of left cosets in its
decomposition, `deg(HgH) = [H : H ∩ gHg⁻¹]`. Extended linearly it gives the degree
homomorphism `deg : 𝕋 Δ H R →+* R` of the Hecke ring (Proposition 3.3 of
[Shimura][shimura1971]). Multiplicativity is proved through the module of left cosets:
`deg f` is the coefficient sum of `f • [H]`, and the action satisfies the compatibility law
`op (f * g) • m = op g • (op f • m)` — `mul_smul` of the opposite ring
(Proposition 3.4) — so the coefficient sum multiplies.

Ported from the AINTLIB `LeanModularForms` project
(`HeckeRIngs/AbstractHeckeRing/Degree.lean` and the compatibility law of
`HeckeRIngs/AbstractHeckeRing/Associativity.lean`,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>). The
compatibility law is exposed through the `Module (𝕋 Δ H R)ᵐᵒᵖ` instance, rather than through
AINTLIB's reversed scalar action.

## Main definitions

* `LeftCosetModule.deg`: the degree homomorphism `𝕋 Δ H R →+* R` over any semiring of
  coefficients, built on Mathlib's
  coefficient sum `Finsupp.degree` of the left-coset module.

## Main results

* `LeftCosetModule.degree_single_smul_single`: the coefficient sum of a basis element acting
  on a basis element is the degree of the double coset times the product of coefficients.
* `LeftCosetModule.degree_smul`: acting by `t` multiplies the coefficient sum by `deg t`.
* `LeftCosetModule.deg_single`, `RingHom` laws of `deg`: Proposition 3.3.
* `HeckeCosetModule.mul_single_single_of_mulMap_eq_of_degree`: if one product lands in a
  double coset of product degree, the mixed convolution of the two unit basis elements is its
  unit basis element.
* `HeckeCosetModule.single_mul_single_of_mulMap_eq_of_degree`: the Hecke ring specialization.
-/

public section

open DoubleCoset Subgroup

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}

namespace LeftCosetModule

open HeckeCoset

open scoped HeckeCosetModule Pointwise

variable [IsHeckeTriple Δ H H] {R : Type*}

section NonUnital

variable [NonUnitalNonAssocSemiring R]

/-- The coefficient sum of the action of a ring basis element on a module basis element:
the degree of the double coset appears as the orbit size. Only the additive structure and
the single product `b * a` are involved, so no unit or associativity is needed. -/
-- not `@[simp]`: the left-hand side is itself reduced by `single_smul_single`, `map_sum`,
-- `Finsupp.degree_single` and `Finset.sum_const`, so the env linter rejects it as a
-- non-normal form
lemma degree_single_smul_single (D : HeckeCoset Δ H H) (q : HeckeCoset Δ ⊥ H)
    (a b : R) :
    Finsupp.degree (MulOpposite.op (HeckeCosetModule.single R D a) •
      Finsupp.single q b) = (D.degree : ℕ) • (b * a) := by
  classical
  rw [single_smul_single, map_sum]
  simp [HeckeCoset.degree_eq_card_decompQuotient, smulOrbit_card]

end NonUnital

variable [Semiring R]

/-- The coefficient sum is multiplicative against the action: the orbit-sum coefficient is
independent of the acted-on coset, so the action factors through its value on the identity
coset. Stated before `deg` exists; `degree_smul` is the public form. -/
private lemma degree_smul_eq_degree_mul (t : 𝕋 Δ H R) (m : LeftCosetModule Δ H R) :
    Finsupp.degree (MulOpposite.op t • m) =
      Finsupp.degree m *
        Finsupp.degree (MulOpposite.op t • (Finsupp.single 1 1 : LeftCosetModule Δ H R)) := by
  induction t using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd t₁ t₂ h₁ h₂ =>
    rw [MulOpposite.op_add, add_smul, add_smul, map_add, map_add, h₁, h₂, mul_add]
  | hsingle D a =>
    induction m using Finsupp.induction_linear with
    | zero => rw [smul_zero, map_zero, zero_mul]
    | add m₁ m₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂, add_mul]
    | single q c =>
      rw [degree_single_smul_single, degree_single_smul_single, Finsupp.degree_single,
        one_mul, mul_smul_comm]

variable (Δ H R) in
/-- **The degree homomorphism** (Shimura, Proposition 3.3): the coefficient sum of the
action on the identity coset, as a ring homomorphism `𝕋 Δ H R →+* R`. On a basis element
it is the degree of the double coset — the number of left cosets in its decomposition —
scaled by the coefficient; multiplicativity is the compatibility law `mul_smul` of the
`Module (𝕋 Δ H R)ᵐᵒᵖ` instance. -/
noncomputable def deg : 𝕋 Δ H R →+* R where
  toFun t := Finsupp.degree (MulOpposite.op t •
    (Finsupp.single 1 1 : LeftCosetModule Δ H R))
  map_one' := by
    rw [HeckeCosetModule.one_def, degree_single_smul_single, HeckeCoset.degree_one]
    simp
  map_mul' f g := by
    rw [MulOpposite.op_mul, mul_smul, degree_smul_eq_degree_mul]
  map_zero' := by
    rw [MulOpposite.op_zero, zero_smul, map_zero]
  map_add' f g := by rw [MulOpposite.op_add, add_smul, map_add]

/-- The defining equation of `deg`. -/
lemma deg_apply (t : 𝕋 Δ H R) :
    deg Δ H R t =
      Finsupp.degree (MulOpposite.op t •
        (Finsupp.single 1 1 : LeftCosetModule Δ H R)) := (rfl)

/-- The coefficient sum is multiplicative against the action: acting by `t` multiplies the
coefficient sum by `deg t`. -/
lemma degree_smul (t : 𝕋 Δ H R) (m : LeftCosetModule Δ H R) :
    Finsupp.degree (MulOpposite.op t • m) = Finsupp.degree m * deg Δ H R t :=
  degree_smul_eq_degree_mul t m

/-- The degree of a basis element: the degree of its double coset, scaled by the
coefficient. -/
@[simp] lemma deg_single (D : HeckeCoset Δ H H) (a : R) :
    deg Δ H R (HeckeCosetModule.single R D a) = D.degree • a := by
  rw [deg_apply, degree_single_smul_single, one_mul]

end LeftCosetModule

namespace HeckeCosetModule

open scoped HeckeCosetModule

section Mixed

variable {H₁ H₂ H₃ : Subgroup G} [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]

open Classical Representation in
/-- The sum of multiplicity-weighted degrees for two composable double cosets equals the
product of the two input degrees. -/
private lemma multiplicity_degree_sum (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) :
    ∑ D ∈ Finset.univ.image (HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep),
      D.degree * multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (D.rep : G) =
        D₁.degree * D₂.degree := by
  classical
  -- Adapt the degree calculation in `HeckeRing.GL2.multiplicity_degree_sum_eq`
  -- (GL2/MultiplicationTable.lean). At mixed levels, the trivial representation
  -- replaces the degree homomorphism of a single Hecke ring.
  have : IsHeckeTriple Δ H₁ H₃ := IsHeckeTriple.trans (H₂ := H₂)
  let ρ := Representation.trivial ℤ G ℤ
  let v : invariants (ρ.comp H₃.subtype) := ⟨1, (mem_invariants _ _).mpr fun g ↦
    trivial_apply ℤ (g : G) (1 : ℤ)⟩
  have hd := DFunLike.congr_fun (HeckeCoset.invariantsHecke_comp D₁ D₂ ρ) v
  have hmul : mul ℤ (single ℤ D₁ 1) (single ℤ D₂ 1) =
      structureConstants ℤ H₁ H₂ H₃ D₁.rep D₂.rep := by
    rw [mul_single_single]
    exact (one_smul ℤ _).trans (one_smul ℤ _)
  have hs : (structureConstants ℤ H₁ H₂ H₃ D₁.rep D₂.rep).support =
      Finset.univ.image (HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep) := by
    ext D
    rw [mem_support_iff, structureConstants_apply, HeckeCoset.mem_image_mulMap_iff]
    exact Nat.cast_ne_zero
  rw [LinearMap.comp_apply, hmul, sum_def, hs] at hd
  have he := congrArg Subtype.val hd
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    HeckeCoset.invariantsHecke_apply, ρ, trivial_apply, Finset.sum_const, Finset.card_univ,
    ← HeckeCoset.degree_eq_card_decompQuotient, v, nsmul_eq_mul, _root_.mul_one,
    smul_eq_mul, structureConstants_apply] at he
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, Nat.cast_mul, he]
  exact Finset.sum_congr rfl fun D _ ↦ by rw [Nat.cast_mul, mul_comm]

/-- **A product at full degree.** If one pair in the coset decomposition of `D₁ · D₂` lands
in `D₃` and the degree of `D₃` is the product of their degrees, the corresponding unit basis
elements multiply to the unit basis element at `D₃` over any coefficient semiring. -/
theorem mul_single_single_of_mulMap_eq_of_degree (R : Type*) [Semiring R]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) (D₃ : HeckeCoset Δ H₁ H₃)
    (hmulMap : ∃ p, HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep p = D₃)
    (hdegree : D₃.degree = D₁.degree * D₂.degree) :
    mul R (single R D₁ 1) (single R D₂ 1) = single R D₃ 1 := by
  classical
  have : IsHeckeTriple Δ H₁ H₃ := IsHeckeTriple.trans (H₂ := H₂)
  let S : Finset (HeckeCoset Δ H₁ H₃) :=
    Finset.univ.image (HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep)
  let m (D : HeckeCoset Δ H₁ H₃) :=
    multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (D.rep : G)
  have hmem : D₃ ∈ S := by
    obtain ⟨p, hp⟩ := hmulMap
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  have hpos : ∀ D ∈ S, 0 < m D := fun D hD ↦
    Nat.pos_of_ne_zero ((HeckeCoset.mem_image_mulMap_iff D₁.rep D₂.rep D).mp hD)
  have hd : ∑ D ∈ S, D.degree * m D = D₃.degree := by
    rw [hdegree]
    exact multiplicity_degree_sum D₁ D₂
  rw [← Finset.sum_erase_add S _ hmem] at hd
  have hle := Nat.le_mul_of_pos_right D₃.degree (hpos D₃ hmem)
  have hz : ∑ D ∈ S.erase D₃, D.degree * m D = 0 := by omega
  have hone : m D₃ = 1 := by
    rw [hz, zero_add] at hd
    exact Nat.eq_of_mul_eq_mul_left D₃.degree_pos (hd.trans (_root_.mul_one _).symm)
  have hall : ∀ p, HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep p = D₃ := by
    intro p
    by_contra hp
    have hD := Finset.mem_image_of_mem (HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep)
      (Finset.mem_univ p)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hz
      _ (Finset.mem_erase.mpr ⟨hp, hD⟩)
    exact (Nat.mul_pos (HeckeCoset.degree_pos _) (hpos _ hD)).ne' hzero
  rw [mul_single_single_eq_single_of_mulMap_eq R D₁ D₂ D₃ hall]
  unfold m at hone
  rw [hone, Nat.cast_one]

end Mixed

variable [IsHeckeTriple Δ H H]

/-- The product criterion at full degree for the Hecke ring of a single subgroup. -/
theorem single_mul_single_of_mulMap_eq_of_degree (R : Type*) [Semiring R]
    (D₁ D₂ D₃ : HeckeCoset Δ H H)
    (hmulMap : ∃ p, HeckeCoset.mulMap H H H D₁.rep D₂.rep p = D₃)
    (hdegree : D₃.degree = D₁.degree * D₂.degree) :
    single R D₁ 1 * single R D₂ 1 = single R D₃ 1 := by
  rw [mul_def]
  exact mul_single_single_of_mulMap_eq_of_degree R D₁ D₂ D₃ hmulMap hdegree

-- A nonunit output degree in the coefficient semiring, with both input degrees greater than one.
example (D₁ D₂ D₃ : HeckeCoset Δ H H)
    (hmulMap : ∃ p, HeckeCoset.mulMap H H H D₁.rep D₂.rep p = D₃)
    (h₁ : D₁.degree = 2) (h₂ : D₂.degree = 3) (h₃ : D₃.degree = 6) :
    single ℕ D₁ 1 * single ℕ D₂ 1 = single ℕ D₃ 1 := by
  apply single_mul_single_of_mulMap_eq_of_degree ℕ D₁ D₂ D₃ hmulMap
  rw [h₁, h₂, h₃]

end HeckeCosetModule
